import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16644333688) (lf 90119) (lf 90119)) (lf 7084274890716363292816) (lf 127008023060679) (lf 134706483585203)) (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 1008921229187940496) (lf 3482023)) (node (lf 47830836371463) (lf 12685090997) (lf 136904298930389) (lf 3490135)) (node (lf 103914654638235) (lf 35738221912093) (lf 62129454243881) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 15638077641) (lf 134706483601589)) (node (node (lf 82209907429036952849055752) (lf 16643981413) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11745452175) (lf 1089988771796639890) (lf 3522847)) (node (lf 31338296188951) (lf 12416639127) (lf 14094516378) (lf 3424615)) (node (lf 17044242358287) (lf 139101174472861) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 110511187370119) (lf 123157785346106) (lf 110511187370119) (lf 110511187370119)) (lf 127005875364007) (lf 6241787981) (lf 136905574121656)) (node (node (lf 5570224147) (lf 138554706460786) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 48934106488855) (lf 3522871)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 15101198496) (lf 3449251)) (node (lf 18144022437905) (lf 864793395251757214) (lf 139104396091627) (lf 102265185058846))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (lf 15637815465) (lf 7583965261) (lf 14020088509751603462204)) (node (lf 86321931657363) (lf 133602810945683) (lf 66526963769431) (lf 3162439)) (node (lf 10537361547) (lf 12685107355) (lf 1892455) (lf 102264245534736)) (node (lf 88521357631633) (lf 614467) (lf 1657386792527724592) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 12886327360) (lf 1204359) (lf 1204359)) (lf 417827) (lf 126458200129735) (lf 134156727763122)) (node (node (lf 2080497671) (lf 138552827412566) (lf 2080497671) (lf 2080497671)) (lf 11611234445) (lf 47834460741651) (lf 3293455)) (node (lf 118208171548823) (lf 16443220149) (lf 123709622395033) (lf 3375457)) (node (lf 103914654638229) (lf 106115557187757) (lf 132506789404873) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 1876149) (lf 8560262142083443769480) (lf 9298276040563618513108)) (node (node (lf 114909770817679) (lf 131956831289446) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446957) (lf 7852433491) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 53332555702301) (lf 3342697)) (node (lf 1288046537603203086) (lf 9298023808194401697964) (lf 130307900334251) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 128655343566906) (lf 110512261177481) (lf 110512261177481)) (lf 8486322021408760414342) (lf 13758980237) (lf 1024115)) (node (lf 10134659219) (lf 8855301943827497320616) (lf 1540279456911376406) (lf 3375425)) (node (lf 1269787) (lf 136902151184553) (lf 133606435250403) (lf 3187075)) (node (lf 53328528793617) (lf 11806208974138999439392) (lf 139104127639725) (lf 123155906297886))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 6510223377) (lf 16980541628)) (node (lf 117110136348821) (lf 6863008549520194945170) (lf 66526963769429) (lf 3342667)) (node (lf 12550660251) (lf 12550824091) (lf 1612345298024710182) (lf 123154966773776)) (node (lf 123705863954577) (lf 11953940565911115726914) (lf 132507057660081) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 1425509) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 5973286983) (lf 68727597867123)) (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 133605092925651) (lf 3424537)) (node (lf 118208171532423) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3490145)) (node (lf 720662262378037388) (lf 139100906021045) (lf 136905372803273) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 15772262603) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849709) (lf 14564368595) (lf 3326247)) (node (lf 101715094446217) (lf 66524816023607) (lf 53332555800609) (lf 3441009)) (node (lf 10671579287) (lf 1581231) (lf 129758144512170) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (lf 7046766631) (lf 1062963875027697804) (lf 942139)) (node (lf 10403111059) (lf 63225610018867) (lf 972895731106496662) (lf 3506497)) (node (lf 32437673615379) (lf 9150449853405433594024) (lf 827491) (lf 3416479)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 132507057627309) (lf 128653464518686))) (node (node (node (lf 95117487743115) (lf 16107044931) (lf 95117487743115) (lf 95117487743115)) (lf 129205167038635) (lf 132506252353741) (lf 3162371)) (node (lf 17044108140563) (lf 8929061901273685835922) (lf 136903762043093) (lf 3490127)) (node (lf 1286173) (lf 1548349) (lf 127558852821190) (lf 131951059927056)) (node (lf 123705863938201) (lf 1745101) (lf 132506722107568) (lf 15033720928)))) (node (node (node (node (lf 1543626759) (lf 16107552880) (lf 1543626759) (lf 1543626759)) (lf 1384611) (lf 14564270279) (lf 136905641320661)) (node (node (lf 26940249612303) (lf 15704342629) (lf 26940249612303) (lf 26940249612303)) (lf 11879702699) (lf 16309215443) (lf 3359007)) (node (lf 7896026202252887867526) (lf 12416639155) (lf 1720522) (lf 3228003)) (node (lf 846764701413179532) (lf 106115557138589) (lf 9150666052579048063176) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 1679437) (lf 1693419987324829752)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 14564368533) (lf 3359031)) (node (lf 119307817394313) (lf 136901614297269) (lf 1585320401054597152) (lf 3539313)) (node (lf 18144022470681) (lf 1532063) (lf 1941613) (lf 10603487262))) (node (node (node (lf 10403029131) (lf 12885729344) (lf 10403029131) (lf 10403029131)) (lf 11342766217) (lf 183623811121166) (lf 8389566557)) (node (lf 14161240211) (lf 92487031319405306755432466) (lf 1777753) (lf 3227973)) (node (lf 10671595675) (lf 3959840795) (lf 1876195) (lf 86871082516496)) (node (lf 35736342700049) (lf 12953526433) (lf 9298240007367613317292) (lf 138549069316126))) (node (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 129205167022219) (lf 123709085524113) (lf 3293443)) (node (lf 47832447000599) (lf 12416622771) (lf 123709622509721) (lf 3342675)) (node (lf 85835946946058649289785356) (lf 68723839311931) (lf 127008761233574) (lf 85772107743256)) (node (lf 106113677861009) (lf 5839069255) (lf 7852679219) (lf 16107044899))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (lf 8265006124671624741008) (lf 118210990497927) (lf 133605898215603)) (node (node (lf 1140973579) (lf 131955757547606) (lf 1140973579) (lf 1140973579)) (lf 7315267629) (lf 1080978823225868432) (lf 3514795)) (node (lf 47832447049751) (lf 12416622741) (lf 123709622493337) (lf 3539287)) (node (lf 86322065875085) (lf 68723839311917) (lf 108807751456828358694338600) (lf 102264782405656))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 1876137) (lf 14027399305) (lf 139104933028053)) (node (node (lf 97316511015053) (lf 16644874360) (lf 97316511015053) (lf 97316511015053)) (lf 11745419407) (lf 1744981) (lf 3178789)) (node (lf 48929945346057) (lf 12282388647) (lf 68725987057749) (lf 3457383)) (node (lf 1288047087694594070) (lf 139100905971869) (lf 7315742795) (lf 102265050841116))) (node (node (node (lf 110512261111943) (lf 12483076154) (lf 110512261111943) (lf 110512261111943)) (lf 127005338427527) (lf 7315628109) (lf 136905573990584)) (node (node (lf 3422773267) (lf 138555109113976) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 47834326425623) (lf 3359035)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 123709555343520) (lf 3473785)) (node (lf 35736342749209) (lf 1581121) (lf 132507057873101) (lf 105563719991326))) (node (node (node (lf 13624270987) (lf 133053792796736) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 6510223433) (lf 139104664527037)) (node (lf 117108257235091) (lf 133603213631667) (lf 53332287348761) (lf 3162443)) (node (lf 12550643867) (lf 103916399648923) (lf 57731273252903) (lf 105562780467216)) (node (lf 123705863954589) (lf 680003) (lf 1657386792259289136) (lf 12482723875)))) (node (node (node (node (lf 1335431) (lf 1425475) (lf 1335431) (lf 1335431)) (lf 811043) (lf 117661167575174) (lf 1099011914909499570)) (node (node (lf 9961376916589078724614) (lf 15369764960) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 15906218155) (lf 63227757748243) (lf 3457297)) (node (lf 100615582834823) (lf 16443154581) (lf 136904298930329) (lf 3408225)) (node (lf 103914654638221) (lf 106115557187741) (lf 132506789404841) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 12214640694) (lf 11208351879) (lf 11208351879)) (lf 1026919682631073954) (lf 1663051) (lf 9298276040563618513076)) (node (node (lf 97316510998665) (lf 133056342933606) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446953) (lf 6241853525) (lf 3326245)) (node (lf 84122774184073) (lf 35737953558581) (lf 68725987057693) (lf 3244397)) (node (lf 88521357615255) (lf 9298010295745849426076) (lf 130307900137643) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 131953878499386) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 15906513101) (lf 1024107)) (node (lf 10403094675) (lf 8855301943827363070096) (lf 1540278906820018198) (lf 3408193)) (node (lf 17044376608787) (lf 136902151184537) (lf 1053968771944571042) (lf 3219847)) (node (lf 53330676293663) (lf 1441187618913452080) (lf 130307900154029) (lf 10604027934))) (node (node (node (lf 15944059559947) (lf 15033172035) (lf 15944059559947) (lf 15944059559947)) (lf 10994736873683535806474) (lf 7583965201) (lf 16980476092)) (node (lf 954862087250813074) (lf 8929061901273753084066) (lf 66526963769417) (lf 3359055)) (node (lf 12550627475) (lf 12550758555) (lf 128108608643271) (lf 15369109520)) (node (lf 123708011454623) (lf 1679561) (lf 132506990739664) (lf 14362001443)))) (node (node (node (node (lf 89070240874630) (lf 1876142) (lf 89070240874630) (lf 89070240874630)) (lf 1859747) (lf 7047094345) (lf 66528306159701)) (node (node (lf 96216999387271) (lf 133055940280416) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 118211795902611) (lf 3522841)) (node (lf 118209782145159) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3514795)) (node (lf 846764701413228692) (lf 103916399599773) (lf 136905372803241) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 10846928731713944436742) (lf 13758980235) (lf 1693419988130267224)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 16443416787) (lf 3309867)) (node (lf 119307280490633) (lf 66524279136281) (lf 1585320401323098192) (lf 3457393)) (node (lf 10671579279) (lf 1581215) (lf 129758144315562) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (lf 7046897705) (lf 183623811153990) (lf 876603)) (node (lf 12013723795) (lf 32439284424723) (lf 118761685926038) (lf 3522881)) (node (lf 32437673615371) (lf 1531963) (lf 860261) (lf 3383707)) (node (lf 35736342732817) (lf 12953559225) (lf 139104127393965) (lf 131951999451166))) (node (node (node (lf 112711552835723) (lf 16241279043) (lf 112711552835723) (lf 112711552835723)) (lf 129204227498123) (lf 123709085556881) (lf 3187075)) (node (lf 30238650343447) (lf 4094074931) (lf 119311441764505) (lf 3539279)) (node (lf 33537051025429) (lf 35738222026805) (lf 127558852821158) (lf 133050571571216)) (node (lf 106113677893777) (lf 1876173) (lf 1990771) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 16241770610) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 15638012103) (lf 136905641320629)) (node (node (lf 44533509398537) (lf 15705350250) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 14430134419) (lf 3440927)) (node (lf 7896026205551489900678) (lf 101717107957927) (lf 1720474) (lf 3309923)) (node (lf 1302559) (lf 139101174472885) (lf 8855486620552901755048) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (lf 127005338443943) (lf 5436448843) (lf 136905641238745)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 16443416725) (lf 3424567)) (node (lf 119309428007049) (lf 101717107875993) (lf 15101264080) (lf 3252619)) (node (lf 18144022470673) (lf 1499311) (lf 68727060930667) (lf 10940039198))) (node (node (node (lf 11476770955) (lf 15369502784) (lf 11476770955) (lf 11476770955)) (lf 15637749927) (lf 183623408467982) (lf 8389566525)) (node (lf 14161436819) (lf 133602945179827) (lf 53332287348821) (lf 3260741)) (node (lf 102814874558611) (lf 11584825526706189451290) (lf 1908965) (lf 10939924496)) (node (lf 53328528744465) (lf 12953460897) (lf 1974385) (lf 1425443))) (node (node (node (lf 112711552966797) (lf 14362124374) (lf 112711552966797) (lf 112711552966797)) (lf 6862972516324592599178) (lf 132505178546321) (lf 3326211)) (node (lf 30238650327059) (lf 12685058227) (lf 136903762043081) (lf 3359063)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 1908841) (lf 86871619387416)) (node (lf 123705863905425) (lf 6912925767) (lf 7718199347) (lf 16241279011))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215238710) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 127007083520135) (lf 134156727894226)) (node (node (lf 2080514063) (lf 133055269191766) (lf 2080514063) (lf 2080514063)) (lf 11879686315) (lf 1728595) (lf 3547567)) (node (lf 118207768879251) (lf 16443187381) (lf 136903762026649) (lf 3244381)) (node (lf 103914386186389) (lf 68723839311901) (lf 108807751488355205353373736) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 1482925) (lf 15638143177) (lf 139104933028021)) (node (node (lf 114908697059469) (lf 16912449637) (lf 114908697059469) (lf 114908697059469)) (lf 792729753094504590) (lf 5973385299) (lf 3195173)) (node (lf 48929945329673) (lf 12282388631) (lf 53332555767837) (lf 3506535)) (node (lf 1288047087694594062) (lf 139100905906333) (lf 7181459531) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 15369453626) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 14027432139) (lf 1121530463204868280)) (node (lf 5570256915) (lf 132504104607889) (lf 1540279456911474758) (lf 3277117)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 1859683) (lf 3506553)) (node (lf 53328528793625) (lf 35738222010417) (lf 132507057873069) (lf 10603749406))) (node (node (node (lf 11476885643) (lf 136352327729216) (lf 11476885643) (lf 11476885643)) (lf 15637749897) (lf 7583965257) (lf 16980541676)) (node (lf 99516339658901) (lf 133602945163411) (lf 66526426882121) (lf 3244363)) (node (lf 10671579283) (lf 103916399583387) (lf 1612345848116297798) (lf 9664225296)) (node (lf 88521357598865) (lf 811075) (lf 132507057856721) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 14362722390) (lf 1204363) (lf 1204363)) (lf 1368227) (lf 126457260597382) (lf 133605831098546)) (node (node (lf 87420906365067) (lf 126458870415456) (lf 87420906365067) (lf 87420906365067)) (lf 12685025453) (lf 12470512450370236071954) (lf 3522833)) (node (lf 118207768879239) (lf 9002857885867424759956) (lf 136903761928345) (lf 3440993)) (node (lf 103914386137229) (lf 139101174472891) (lf 136904835915977) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 15369420854) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 5167996939) (lf 9150688575524852891828)) (node (node (lf 97317584773261) (lf 136354877866086) (lf 97317584773261) (lf 97317584773261)) (lf 62126769446929) (lf 7852499029) (lf 3211559)) (node (lf 101715094462613) (lf 35737953558569) (lf 12839492372788570325020) (lf 3285391)) (node (lf 88521357615247) (lf 1581243) (lf 129207851638955) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384489) (lf 14027432077) (lf 1024059)) (node (lf 12013707411) (lf 1466419) (lf 119311441748167) (lf 3440961)) (node (lf 17044376608779) (lf 136901614182553) (lf 1089997568963535010) (lf 3342715)) (node (lf 18143888220177) (lf 1441187618913452064) (lf 139104396091597) (lf 15369224222))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 129204361732267) (lf 62128917192777) (lf 139104597409980)) (node (lf 954862087519248530) (lf 8929043885775664726162) (lf 66526963769369) (lf 3440975)) (node (lf 12550627467) (lf 102816351084699) (lf 128108608643239) (lf 126453501706256)) (node (lf 88521223381137) (lf 1745097) (lf 132506990739632) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 15436464230) (lf 1105927) (lf 1105927)) (lf 434221) (lf 7047159881) (lf 68727597867093)) (node (node (lf 96217938911367) (lf 136354475212896) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 16309199059) (lf 3244315)) (node (lf 6715326495144419672198) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3539297)) (node (lf 846764701413228684) (lf 139100906021037) (lf 132506789159081) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 133053121708086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144904496058220550) (lf 15772246155) (lf 1693419988130267192)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 14295916693) (lf 3277107)) (node (lf 119309428007061) (lf 66524816023577) (lf 1585320401323098144) (lf 3482023)) (node (lf 720663361889681550) (lf 1532087) (lf 1062978719843958954) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 117660629778496) (lf 5033287691) (lf 5033287691)) (lf 11879653543) (lf 1504246260973486094) (lf 1702428836518248506)) (node (lf 14161207443) (lf 63225878470707) (lf 118761685827734) (lf 3547567)) (node (lf 10404224881745549475850) (lf 4094124083) (lf 893029) (lf 83572547584016)) (node (lf 53328528777233) (lf 12953559217) (lf 8855504637150434525356) (lf 133051511095326))) (node (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 129205167055019) (lf 132505178579089) (lf 3227907)) (node (lf 47830836387863) (lf 7852171315) (lf 123709622509769) (lf 3162451)) (node (lf 33537051025421) (lf 35738222026797) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 123705863938193) (lf 125358554317000) (lf 7852679267) (lf 15704342563)))) (node (node (node (node (lf 4764852231) (lf 16644423800) (lf 4764852231) (lf 4764852231)) (lf 1482915) (lf 13490512009) (lf 139104664576213)) (node (node (lf 82209907429036952849072140) (lf 16241279077) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11745452199) (lf 133605092909203) (lf 3473695)) (node (lf 7896026205551422750854) (lf 101717107957911) (lf 1654938) (lf 3342691)) (node (lf 18144022454295) (lf 106115557073053) (lf 9150634525732254580904) (lf 10940022812))) (node (node (node (lf 110510650499207) (lf 12482797626) (lf 110510650499207) (lf 110510650499207)) (lf 127005875314855) (lf 6241755211) (lf 136905641238713)) (node (node (lf 1812111379) (lf 138554572243056) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 1098997070630109332) (lf 3473719)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 123709555343520) (lf 3375481)) (node (lf 35736342749213) (lf 1499295) (lf 68727060930637) (lf 11678236702))) (node (node (node (lf 13624254603) (lf 126456722931776) (lf 13624254603) (lf 13624254603)) (lf 12416589993) (lf 1712209) (lf 8389501021)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 66526426882133) (lf 3293509)) (node (lf 10537361555) (lf 12685107379) (lf 1941733) (lf 11678122000)) (node (lf 53330676293657) (lf 869298094524989600) (lf 1657386792527921232) (lf 1425571))) (node (node (node (lf 918828891648401546) (lf 15369683030) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633859947400709554314) (lf 132506252353681) (lf 3350935)) (node (lf 47830836371475) (lf 12148170901) (lf 119311441666201) (lf 3424599)) (node (lf 88521223397525) (lf 35738221977629) (lf 66528037642343) (lf 10939990040)) (node (lf 123708011454617) (lf 5839052807) (lf 134706483716307) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 12483674170) (lf 1138823) (lf 1138823)) (lf 352291) (lf 127008023044231) (lf 134156727894194)) (node (node (lf 2080497675) (lf 136353804124246) (lf 2080497675) (lf 2080497675)) (lf 12684992683) (lf 63227757764691) (lf 3326217)) (node (lf 87421443301511) (lf 12685058197) (lf 136904298930377) (lf 3318163)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 136905372803303) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 1876141) (lf 15638012041) (lf 139104664330421)) (node (node (lf 114908697059465) (lf 16913309820) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 6241820755) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 68725987057741) (lf 3211625)) (node (lf 1288047087694561294) (lf 7084401006900703232156) (lf 130307900334283) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 15906480331) (lf 136904768684216)) (node (lf 5570453523) (lf 7084346957107568115856) (lf 1540279456911474710) (lf 3350935)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 35736342749201) (lf 35737953509409) (lf 139104127639757) (lf 117658348077086))) (node (node (node (lf 13624369291) (lf 138551351017536) (lf 13624369291) (lf 13624369291)) (lf 8560118009301034123400) (lf 7584096337) (lf 139104597409980)) (node (lf 117108525703317) (lf 133603213598867) (lf 66526426882073) (lf 3293515)) (node (lf 10671579275) (lf 12550824107) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 123705863954585) (lf 696397) (lf 132507057856689) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 15033811040) (lf 1335435) (lf 1335435)) (lf 1400995) (lf 1646665) (lf 2007157)) (node (node (lf 96216999387275) (lf 128657893703776) (lf 96216999387275) (lf 96216999387275)) (lf 15906250925) (lf 14430150867) (lf 3178773)) (node (lf 118208171532435) (lf 1499191) (lf 9150593986187843240136) (lf 3473761)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 136904835915945) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 56628540153895) (lf 12175328511995280900106) (lf 9298276040562678857908)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 6241820693) (lf 3309863)) (node (lf 101715094462601) (lf 35737953558553) (lf 1843297) (lf 3375473)) (node (lf 10805829787) (lf 1581239) (lf 129758144512202) (lf 128653330300956))) (node (node (node (lf 900812294652502150) (lf 136351925076026) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288670247) (lf 15906480269) (lf 942187)) (node (lf 14161191059) (lf 32439284441139) (lf 118761685926086) (lf 3473729)) (node (lf 32437673631771) (lf 7084382990303170461848) (lf 1089999767986790562) (lf 3391869)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 139104396091565) (lf 126454441230366))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 62128917192721) (lf 139104597409980)) (node (lf 1237015) (lf 8929061900174174208146) (lf 123709622509781) (lf 3457359)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 127008828350631) (lf 128652524994576)) (node (lf 106113677893785) (lf 1876169) (lf 132506990543024) (lf 15033172003)))) (node (node (node (node (lf 1006706695) (lf 15704899690) (lf 1006706695) (lf 1006706695)) (lf 10773348927599370633250) (lf 14027399367) (lf 139104933028083)) (node (node (lf 783713206178758790) (lf 138553498501216) (lf 783713206178758790) (lf 783713206178758790)) (lf 8707709976289488486540) (lf 14295916691) (lf 3391773)) (node (lf 7896026205551489900690) (lf 1396146124410372118) (lf 14161633435) (lf 3162467)) (node (lf 846763051944411276) (lf 139100906021021) (lf 136904835670185) (lf 136349643374616))) (node (node (node (lf 9740205152083120300038) (lf 136351656640566) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 100617059377319) (lf 128656552321162) (lf 1693419988130136120)) (node (node (lf 7674638256168252850312) (lf 138554169589866) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 16443449557) (lf 3309875)) (node (lf 101715631349897) (lf 101717107974297) (lf 1585320401323032608) (lf 3506545)) (node (lf 1318945) (lf 1532079) (lf 129207784521898) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 123158187999296) (lf 5033385995) (lf 5033385995)) (lf 12416524455) (lf 183623811153934) (lf 2072701)) (node (lf 12013756563) (lf 63225610002451) (lf 118211594469526) (lf 3178821)) (node (lf 87421711769739) (lf 4094124059) (lf 958565) (lf 85771570872336)) (node (lf 53330676293661) (lf 12953526449) (lf 9298226494919463764140) (lf 136350046027806))) (node (node (node (lf 112710479126669) (lf 16912449603) (lf 112710479126669) (lf 112710479126669)) (lf 129204361715851) (lf 132506252353737) (lf 3285391)) (node (lf 47830433718279) (lf 4094107701) (lf 136904298930391) (lf 3277139)) (node (lf 51131384569883) (lf 35738222026781) (lf 127558852591782) (lf 138548129792016)) (node (lf 123708011454621) (lf 1630279) (lf 7852679251) (lf 15704809578)))) (node (node (node (node (lf 4765048839) (lf 16912859260) (lf 4765048839) (lf 4765048839)) (lf 1417385) (lf 14564335817) (lf 139104664576181)) (node (node (lf 82209907429036952849072136) (lf 16242221170) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96218744414351) (lf 16309182611) (lf 3490079)) (node (lf 1253401) (lf 12416639143) (lf 14094516378) (lf 3359079)) (node (lf 18144022454287) (lf 139101174472877) (lf 9150666052578913616040) (lf 11678220316))) (node (node (node (lf 92919001325703) (lf 117660227125306) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 7315497035) (lf 136905574121688)) (node (node (lf 3422724115) (lf 136355683172466) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 1761367) (lf 3506487)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 15101264032) (lf 3424633)) (node (lf 53328528793629) (lf 1433759) (lf 110016824868412175078228012) (lf 100066161770526))) (node (node (node (lf 10403045515) (lf 128655746220096) (lf 10403045515) (lf 10403045515)) (lf 11879653513) (lf 6510223437) (lf 8389369917)) (node (lf 10182981059645284720658) (lf 133603213615283) (lf 53332287348809) (lf 3342661)) (node (lf 102814874558603) (lf 12685107371) (lf 2007269) (lf 100065222246416)) (node (lf 53330676293649) (lf 581699) (lf 1657386792527921200) (lf 12214255651))) (node (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 3020251149) (lf 1080987069898653896) (lf 3449251)) (node (lf 30238650327047) (lf 16443154611) (lf 136903762043033) (lf 3473751)) (node (lf 88521223397517) (lf 68723839311925) (lf 62129454243913) (lf 11678187544)) (node (lf 123708011454609) (lf 98531217821732469624815622) (lf 134706483716275) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2022462c499099d 0x114a463c75d055a 0x107c1fa48c988ce 0x233646385e29197) (w 0x1a62467c7530e3d 0x234636486998ea6 0x15f444a48d38346 0x1d4c36448d5911a)) (q (w 0x1b4e34286d291af 0x1a7c1e886830da1 0x236e3a0873e91b3 0x237e31a88dd8d9a) (w 0x238639f87410e61 0xfd2471c5490ae1 0x1d0438648e589fa 0x23a629c88e78e7e))) (q (q (w 0x72c29c48eb8c6e 0x23be2be863291db 0x1cf2478c6990e11 0x1cfc31b48f38ea6) (w 0x233c39e473f8cfe 0x1b0e3a986c291eb 0x23de3e9846f0eb1 0x167a391c6810e45)) (q (w 0x111446548f984b6 0x23ee3a9872e9197 0x1caa342c6850d41 0xfa42df86d90e76) (w 0x1cae2fe85ae8b7f 0x9d63de82750f81 0x233247ec10d09a9 0x71c3b448cd8afa)))) (q (q (q (w 0xb9c00948ff8396 0xcc418849018422 0x105c20f84d49207 0x1c7e47d871e920b) (w 0x241e0e280f3034d 0x199a484c2f905d1 0x17aa485c2870516 0x12c4465490d8b82)) (q (w 0x147428d853f0a82 0x244627f8646921f 0x69a489c6170c11 0x214248ac3cf11a2) (w 0x20ea48bc8670716 0x245e48b83a1072e 0x1ef248cc5910c7d 0x4f248dc3b30762))) (q (q (w 0x1c4c388491d8676 0x1bba490c6d1123f 0x1c4c37849238e6a 0x19fe33f86ba8de3) (w 0x4a35dc8f10a6d 0x58c3f2815d02c2 0x249e4018012924b 0x4a3f4c7e90025)) (q (w 0x1f9400947f18fe2 0x239627988e48fcb 0x18da35cc7530d71 0x1ae4364492991ba) (w 0x1afa496c3151257 0x1a7c18a892f8d06 0x15742af86649263 0x150428c88cb1267))))) (q (q (q (q (w 0x24de3a086fc926b 0x24ee26489398d36 0x1cf449ec7530df5 0x250633f869a927f) (w 0xfd4316844b0cc9 0x2516068811c9287 0x1bb23f0c7e10025 0xcc44434947926e)) (q (w 0x20da4a4c855104e 0x252e414882709c2 0x1d3a4a6c93d0e11 0x1a0c34f474f8ea2) (w 0x1a7e46b86fa8d07 0x20a442b83311129 0xb6433b86b491af 0x1fb411546778d4e))) (q (q (w 0x1b5c1f446b590fa 0x15742af86668fdb 0x229c401822a929f 0x85c33e86aa9007) (w 0x1aae06a851a8cfb 0x181a453c6170c85 0x181a4a8c5590abe 0x19400949538c2e)) (q (w 0x255e2a485b092ab 0x1c244acc7530dd5 0x2576491869c92b7 0x17342f7495f88b2) (w 0x258e39186fe92c3 0x25963de895f034d 0x20344b3c93b034d 0x9042bb49698f7a)))) (q (q (q (w 0x1f5417187c092d7 0x25b63ec86490c9a 0x25be1bc83770f6d 0x25c63d983771099) (w 0x25ce3cf8385103d 0x4a46cc8d9034d 0x157c30249758fba 0x124c26949778ab2)) (q (w 0x96c2f8497989e6 0x10842ce497b84aa 0x19024bec5ef0bda 0x17c24bfc55b0abe) (w 0x1cca4c0c41f084a 0x16cc2a749838d02 0x138440e454f80ce 0x16242144985901a))) (q (q (w 0xa1c14985b2930f 0x16c03080ae9313 0x134624784d080b7 0x262e10f822506a1) (w 0x10a24c6c48f07e9 0x43c009498f84c6 0x15742eb49918222 0x264e3a486708baf)) (q (w 0x265610b80050d46 0x18da4cbc57b0c69 0x13b431b46138c26 0x12e625c80ec9333) (w 0x19c633986710009 0x1e5a339c1650fe1 0x20224cdc32f0662 0x146a4cec8050662)))))) (q (q (q (q (q (w 0x15142d7499f82d2 0x266619989989343 0x153610985590a99 0x268e03280670b6d) (w 0x17b42f784210901 0x18403185b6934b 0x269e2be863880c3 0x1baa4d4c5c10b61)) (q (w 0x1a0436748fb91f6 0x26ae30786648d03 0xf44340c6810e65 0xdc433447338bc2) (w 0x170433249ad8c1e 0x26c619887c2935f 0xf34495c92b0625 0x26ae2dc89aa9367))) (q (q (w 0x146a4dac60f0cd1 0xc2433249b782d6 0x12cc25049b98cd6 0x26f615f80ae9377) (w 0x2ca2bac23b0ae9 0x17a42ea49bf8566 0x27062dc866a8bd3 0x1b8a37ac7490de9)) (q (w 0x59449346e38e92 0x271631186689387 0x18fa4e3c8c71031 0x24f439749c98af6) (w 0x273619988649397 0x1c82290c4990a41 0xdec3d247218e82 0xbc01984d686f7)))) (q (q (q (w 0x274606884d2939f 0x1baa4e9c41909a5 0x9842ce48f391e6 0xfd22cec5eb0bde) (w 0x13d41fa49d5896e 0xa341d349d789de 0x111420b83f493b3 0xfd24edc53b09aa)) (q (w 0xbec1d349dd8a0e 0x2786273863693bf 0x18fc32182630b35 0x1df63be801293c7) (w 0x1b5a4f2c67f0625 0x264e1f480051326 0x279e16782d31329 0xfd210cc2190025))) (q (q (w 0x15ec32049e988ee 0x150420f853e93d7 0x27be25b866493db 0xfd22a5c5590a95) (w 0x14e2024c2230092 0x1c4c39b49f188de 0x27d624c84d293e7 0x23f24fbc4310a39)) (q (w 0x125428d48fd91ca 0x165c27d863e93f3 0x18fc131864293f7 0x274e4e984d693fb) (w 0x17e433bc677042d 0x24e426342f585ea 0x169c2ea49ff8346 0x199430284470526))))) (q (q (q (q (w 0x3d40d14a018cd2 0x7fc23985409407 0x108420b8576940b 0x28262a48604940f) (w 0x282e33482930cc9 0x146c28c8067086d 0x24a649483cc941b 0x283e29f81f50905)) (q (w 0x28461f883ed0a76 0x18142bd860f0c65 0xb042f64a138ae2 0x9c20e804e942b) (w 0x10762c385f0809f 0x132450bc94d0a71 0x15942c082329433 0x140c1fa45818ad2))) (q (q (w 0x15ec2f84a1b8a12 0xcd41e88639054e 0x277628089dc943b 0x14e24f4c47113d1) (w 0x287e0d288f191e2 0x68a510c08508d2 0x23a431c4a23829e 0x24ea474c57d09da)) (q (w 0x289650180f509c6 0x289e3aa81bb0ef1 0x16ba514c8c707a1 0x27cc3884a2b8b8e) (w 0x15fc23685dc93e7 0x15fe23385e088db 0x206a516c4670a6d 0x114a517c6490932)))) (q (q (q (w 0x1c02518c53912b6 0xc4a497c313125e 0x28ce0d189419282 0x131c51ac939034d) (w 0x23c647881a2946f 0x68a51cc4670bb9 0x28ee081893b9276 0x14e251ec58b0ae5)) (q (w 0x7143bf4a3f88c6 0x290e1cb879e9483 0x1dfa36fc6df07d1 0xe409e4a458282) (w 0x176411f8a3c948f 0xcc2b94a3d8456 0x292e19a88089493 0x15f42b288f50c71))) (q (q (w 0x202247ac8151032 0x179431f4a4d9236 0x3e40ee8a18949f 0x177438f856494a3) (w 0x294e38987008e3f 0x120a52ac2791201 0x7ec2a14a5783f6 0x214081896494b3)) (q (w 0x79c22e875d0f7a 0x14fc29d81b703f6 0x297620684ce94b7 0x1ef252fc64d100d) (w 0x23842ee4a618772 0x205440c857d11de 0x1b0636a86c094c7 0x1dfa532ca1d1011))))))) (q (q (q (q (q (q (w 0xc42694a6794b6 0xda452f4a69899e 0x298a536c81f14d7 0x29b2531c81908ce) (w 0x181430689f90c3a 0x14ca536c5190b4e 0x9ea537c5dd13e6 0x6dc2a04a7186da)) (q (w 0x13642738a6694e7 0x29765348a5c94cf 0x6dc15380b50eb9 0x191a04cc0810132) (w 0x13dc29d4a75867a 0x29c60328a7094ef 0xfd453cc4470a31 0x278a536c81314da))) (q (q (w 0x272c26249e38966 0x272e23383fb0bba 0x1312090c1211489 0x26422c4a4587f6) (w 0x1cbc37685390bc2 0x1bf43a987410e12 0x26623384c50df6 0x160453dc1030345)) (q (w 0x1c4c36a87250d42 0x6fc29b87110e2a 0x1ef43cf80150a56 0x5b40b481630026) (w 0x1abc2a3864d100e 0xfa436e87070e36 0xfec04c84df09b6 0x1f743ed880b08ce)))) (q (q (q (w 0x16e42d085f31022 0x203440a849f090a 0x113c22584390932 0x14740a485c31032) (w 0xfd42e3881f088e 0x203c4098a6d092a 0xfd4225853a8133 0x278a2c0c49109ee)) (q (w 0x1ef2350c3f513ba 0x14740b481491406 0x1d0434d864d100e 0x1dfc1fd84c50dfa) (w 0x14ec0db84d90a16 0x171c225881f0a82 0x203424286a1088e 0x204c53680990b02))) (q (q (w 0x293c29d4581902a 0x170c1fa89dd0966 0x26453688130b02 0x1a860fd877e8b03) (w 0xfa438b87490dad 0x119430a85470daf 0x1c942ee88ef0aca 0x1d4c389872f0e7a)) (q (w 0x15f426286fb0e02 0x151c38f446587f6 0x1d74383846b0e36 0xfa43bf81fb0dba) (w 0x139426e84e70a7a 0x20341fd846509b2 0x171c225881f145e 0x20443ed880b0872))))) (q (q (q (q (w 0x12142dc85a10be6 0x20642be809914da 0x26640a8581103a 0x264232c49507e9) (w 0x119204cca6d1026 0x204c04c853d8b86 0x15f42b2409994da 0x15cc12b86468b03)) (q (w 0x172c11546158b1e 0x1bee259861b07ea 0x1bf62c7823d0ae5 0x1c0630d82db0c0d) (w 0x8fc24f89550a39 0x163c22385730b6e 0x1f7425986fb07ea 0x2642a48a6d1026))) (q (q (w 0x16dc538851c8df7 0x12541fa84470b96 0x1bec30387118a92 0x204c53680990a92) (w 0x1b641f446fb8fba 0x15cc019840a8db3 0x15e238bc5710e27 0x292247cc57111f2)) (q (w 0x19411080130b3e 0x181c2db851d0c5e 0xfd438884470b8e 0x1bec47c8495093e) (w 0x152453688130fba 0x161c31f40998132 0x204c29e80988df7 0x7f43bf409994da)))) (q (q (q (w 0x14f6402899d0666 0x1992388c9730799 0x29043de49558c2e 0x4c4c8810513c7) (w 0x10ac2d947dd8fba 0x28be1b58a5e9323 0xfd4520c4310a31 0xee44034a499026)) (q (w 0x186c16d8608949f 0x29c607a877e94db 0x25342994a7d8992 0x1b741f44a7f8992) (w 0x183c2a286048dbb 0x183417f862e9503 0x73c1e64a838c0a 0x1a041e74a85866a))) (q (q (w 0xa0e14185be950f 0x14d2544c8e70c65 0x7745264a8b837e 0x9442c24a8d838a) (w 0x2022128c5650ad2 0x29ac28d4585879e 0xdb61b68a5e94d7 0x2644aa8a6b103d)) (q (w 0x297e52486190c12 0x23ba547c1030625 0x482479c8c911e6 0x18dc264832901de) (w 0x1d4c39a873d0dfe 0x28c437586ef036e 0x20642ce845d08a6 0x20344c283fb11e6)))))) (q (q (q (q (q (w 0x204c28c842b14ba 0x205452f881d0132 0x292425d84b70c1e 0xcd44b989288243) (w 0x7fc3bf880909ce 0xfc4508848303f6 0x1bae29f81b70a76 0x58c1008a5b1009)) (q (w 0x146c1d683b50772 0x1bac23e864d100e 0x14fc52e880d07f6 0x2074090880f0a76) (w 0x12dc307881514be 0x486524861d103e 0x199440f8a6b0c11 0x2062090c0990242))) (q (q (w 0x1992100c8150b02 0xfec46446eb8c3a 0x207c1b6851a8ddf 0x255c302860d0c3a) (w 0xdb609080990a92 0xdb43a9c43107e9 0x4842a485af1026 0x161c2f541218132)) (q (w 0x292649f84c486db 0x69252dc3351251 0x257c0d24a5f810a 0x2143ae495f810a) (w 0x152e109854a94d7 0x91a177c21105dd 0x8341254247841a 0x18a62af86288497)))) (q (q (q (w 0xbb2316c55f0c59 0x83c13d42ed8422 0x9f6107827c84f7 0xbc2124c20d0491) (w 0x157c31542f18422 0xbae10882ea8c57 0x18ba174c21105d1 0x15742ea462f8abe)) (q (w 0x16662ad85988bab 0x167a2cdc55b0b35 0x15742ec459f8ab6 0x242610889088bb3) (w 0x9aa4e3c3c3138d 0xf7c1ff4207840e 0xffe1f0842e84d7 0xb62217c5530b05))) (q (q (w 0x81411942d98412 0x12361f1848c8467 0x151a11ac2050469 0x4144bc45478416) (w 0x17a62ae85e88b07 0x153a17ac55705e9 0x138c528454f8426 0x250e499894292f3)) (q (w 0x1251ec00b1479 0x19ec00246798cf2 0x1633a80048cf7 0x85a33ac6a3042d) (w 0x1a9c10b46a38d4a 0x85e35482168d4b 0x19521f4c6db07d1 0x1d4434b46558e9a))))) (q (q (q (q (w 0x1a463a086908d2f 0x1a32345c7350d15 0x1b54349468d8daa 0x1a9e3a486e08d27) (w 0x1c62351c74b0d45 0x1cec00246a98e76 0x1b5639d86d8800b 0xfa2352c72d0d49)) (q (w 0x1c1c34443e98e5a 0x1b6638386e68d13 0x1b7233cc7070cf1 0x1b1c34346db8e0e) (w 0x1ac636386b08d0f 0x4a33dc6c70cf5 0x874009420d841a 0x84e1098012843b))) (q (q (w 0x4a107c20f0025 0x86c00942118422 0x1b1e3dd80128437 0x4a36ec7fd0025) (w 0x200400946e18f3a 0x1c1e3fb80128dcf 0x8aa009c75b0025 0x3c115400b8016)) (q (w 0x46008822a801f 0x8ae2a883e50a8d 0xbd22a3c44b0bd1 0x1942a742f58412) (w 0x15460e48a208a9f 0x28f22f4c1c51449 0x258c2b247198aba 0x204c23281208e5b)))) (q (q (q (w 0x1cd652488ee88cb 0x10c42d98a2f0a39 0x16bc2fe8665103e 0x119409080990862) (w 0xc7618e89088e77 0x28321e2c3c50c69 0x204c1fa8741892a 0x2c10847498e76)) (q (w 0xddc1e6474b801e 0x1d4619a83d08e9b 0xf3a3adc3ad100d 0xef4402479d8da6) (w 0x1eee07a80f90f7a 0x1ada3fbc08512d1 0x296c3bf46b78cf2 0x5bc0f581e71012))) (q (q (w 0x19ac1b883630302 0x35c409881d1506 0x6dc302860f0c1a 0x2006325881e8ffb) (w 0x14ec26c87fd0c2e 0x10cc22384450a82 0x152c28d86050a32 0x14723fec3f1102e)) (q (w 0x131a510c44506d2 0x79c3de8103125e 0x14ec29e84d90a26 0xb8c4028a210a82) (w 0x12143a483f1059a 0x24be40e8499101a 0xfec4028a670e69 0x20542388819076a)))))))) (q (q (q (q (q (q (q (w 0x18dc49f84c69443 0x201429e8103144b 0x144c0f387bd076a 0x28842a0853b09b2) (w 0x152c49786070c1e 0x1264406848507e2 0x207439d87490ffa 0x28863298806925f)) (q (w 0x24be39d8817125e 0x6bc517c95f0f79 0x1d7428e814907f6 0x6dc22e8473088a) (w 0x28f640a853f0a76 0x207c404838d0cd1 0x1b04189864b065e 0x201407c84c70e06))) (q (q (w 0x181c524c2cd05c6 0x192c403881f0c2e 0x1364285877f0ca6 0x1264406892f147a) (w 0x152c40b87fd090a 0xc4a3fec7490e76 0x17342ce492f8d82 0x181c259860c947b)) (q (w 0x296e4ae81a494a3 0xa3c2eb4a9188b6 0x17522ebc5eb0be2 0x2a4e33286690526) (w 0x2a564638973079d 0x115a1bcc379150d 0x29ae22e847d14d6 0x11ac543c9830bc1)))) (q (q (q (w 0x2a660fa8540952f 0x237431c4a9b88e6 0x17ac153857b07a2 0x2c4ba4a9d8bde) (w 0x182254fc00f0022 0x15da550c2cd090a 0x296c22b4aa3845a 0x2a96042846b14b7)) (q (w 0xe343354aa78382 0x205c510864b103e 0x40c46c4aa98e76 0x20144ce81bd010a) (w 0x58c1da87bd0f3e 0x231c510880902d2 0x1d7439d88171552 0x147440c8499101a))) (q (q (w 0x111422584710a32 0x2aa640e874908e6 0x2a9c40c83db0bdd 0x14640a4842b088e) (w 0x1dfc28984990a36 0x7ac0fe875d0f7a 0x14ec2a083f1140a 0x20064008816954f)) (q (w 0x19ac2c5828d058d 0x2aae2e685eb0bde 0x11ac22b85a30bc1 0x260c3648959010a) (w 0xed44ce45a38d9e 0x194c40385a307a2 0x20045558819138e 0x79c0fd87bd0eba))))) (q (q (q (q (w 0x1ff439d88170a26 0x15040db881d07e2 0x2aa455388090a76 0x192c40b47fd8e92) (w 0x183c1b88928938f 0x111c40086650cd6 0x12643bf8519066a 0x2a9c40487fd09f2)) (q (w 0x150429d81b709b2 0x2aa440e87490e76 0x1e7c0ac87bc8ffb 0x146a553c1cf0386) (w 0x2aae0a48aa9890a 0xed44034aad898e 0x12642228518955f 0x3d44ff4a7794ee))) (q (q (w 0x1ef40b48a209563 0x6dc0a488171562 0x121426c850b0efe 0x146428e85410a76) (w 0x20044aa84470896 0x1cec3fe8a77101a 0x1b4c388473b8e92 0x1d2607c8a248e23)) (q (w 0x204c1a18349153d 0x200646883cc8ffb 0x28862ee88fb08a5 0x1762512c4b30cd1) (w 0x135253bc5b70516 0x16e42ee4ab381de 0xccc3a44ab58cca 0x3d40e08a368e93)))) (q (q (q (w 0x26b431b4a3789ce 0x1b4c39e8ab7879a 0x147255cc703127a 0x2af63de8abb82d2) (w 0x295e2738a570efd 0x134c53480d112e9 0x146428d8067157f 0xfd4561c48f1583)) (q (w 0x17dc39f4ac59026 0x1cfe5018ab10d36 0x131c3818ab90e21 0x1cfc0a4851b090a) (w 0x20243bf80f5066a 0x7a40ff81fb0f7a 0x204c1fa84831422 0x295c0db873b1036))) (q (q (w 0x14fc29d8ac5101a 0x248c5354711903a 0x1ef404281a50d3a 0x1d7429f81b7035e) (w 0x10ac0a4853b08fa 0x28da52bc5190a36 0x7ac3bf87bd010a 0x193c40b4a6b83fa)) (q (w 0x207c33285c1158b 0x192440d4ac78c92 0x295c2598ac69593 0x1cec40d881307ea) (w 0x194440347118e22 0x207c334838d14af 0x5a452b4ac78c92 0xcd4553873f0f7a)))))) (q (q (q (q (q (w 0x2b1c4044aa78292 0x1dfc26c851b154e 0x12c428184b7101a 0x204c1fa871109de) (w 0x1c4639d881b103a 0x19a42e48301153d 0x188c4fe86430cca 0x188c5494aa79026)) (q (w 0x2b2e0a4851a958f 0x10ac566c1490a39 0x2a9c324881e959f 0x204c1fa87110a02) (w 0x206c562873b1036 0x188c33247118e76 0x2b4e215851895a3 0x1a042f14ad5890a))) (q (q (w 0x1d443bf468187a2 0x7dc0f88809118e 0xc243354751836e 0x2b66184862c95af) (w 0x135a3a8c1f50ea1 0x2b643354adb805a 0x2b762258ad98cca 0xa3454fc813153d)) (q (w 0x2b8600e826a95bf 0x2022571c0891325 0x4242694ae5879a 0x2ba61d0866a95cf) (w 0x6fc0e5879f1012 0x2bb6132814495d7 0x2b62577c2bd153d 0x7741e64af193de)))) (q (q (q (w 0x2bd62c4857095e7 0x100426a4af78802 0x2bde2a48af695f3 0x2bee20d84170bd5) (w 0x2bf62f784210bd9 0x2b8622b8ae108a5 0x2a0a57fc2c50be1 0x6422d4b018a92)) (q (w 0x16ba1fec3fd0992 0x12443024b038a92 0x187c3034b058c3a 0x114a584c2db160f) (w 0x19ea585c441087a 0x116422980550032 0x1324060848c961b 0x75c5264b0f898a))) (q (q (w 0x2c3437c4a4d837e 0x131426480c1091a 0x2642c488e28183 0x2c4e22384369623) (w 0xfd42c58afb11c5 0xc2430e8431153e 0x19944ab8b03050e 0x2c5640985c10cd6)) (q (w 0x58458bc4350a39 0x48420783e89633 0x131458784850dee 0xfa640d880b1022) (w 0x127c37bc40512e9 0x1c142964b1b91c6 0x239455f452d8daa 0x146428d84350862))))) (q (q (q (q (w 0x10c42d747059026 0x2b0a58fc5c3163b 0x17044d78ad9096e 0x2c8e08684d69643) (w 0x1541ff4b25880e 0x2c2593c45908a6 0x4344f14b298892 0xa0a3eec7dd0222)) (q (w 0xa0e2ee85e30886 0x126456049e38afa 0x2cae526879e9583 0x1192596c67d0e51) (w 0x16245818b2f8862 0x14d2588c8e31622 0x482598c3cd1242 0x2cce4098b0107da))) (q (q (w 0x148259ac28704f5 0x17ec2634b3782c2 0x1c24360893d0626 0x2a7422e85390e2a) (w 0x20143de81030396 0xed41dc8809133a 0x192440f85c1075a 0x193c40b8651100e)) (q (w 0x694043867a953b 0x3f41fc86850dbe 0x14e44788a310e2a 0x149429481bf002a) (w 0x5ac3cf87bd12ea 0x10d40a4816302d2 0x204428c851b0856 0x2aba59cc7db1016)))) (q (q (q (w 0x2a8c4814aaf8ca2 0x18dc31c85f90af6 0x2abc551c805133a 0x1c5436083ad1012) (w 0x2ce4299870d11b6 0x20642338651100e 0x2abe3278817153a 0x2abc1fb8ad31191)) (q (w 0x2ce4299870912b2 0x20642338651100e 0x2abe3278817153a 0x247c1dc88ed0f79) (w 0x2c5a59dc74515a7 0x2a8c4044b1782da 0xeb440e83b51547 0x2cf640d8651100e))) (q (q (w 0x2324476842b1579 0x1bfc49b89230e1a 0x1afc59e83f7098a 0x2abc2428b3b15a6) (w 0x261454e881908ce 0xeb4404881d101a 0x2abe40d8651100e 0x236c26285f711dd)) (q (w 0x17de384870d127a 0x1bfc2fa87230401 0x2ce424284c50e6a 0x206423385f70a66) (w 0x2abc40a83fb153a 0x201c4c2880d103a 0x206c32788170ca2 0x17de02282668beb))))))) (q (q (q (q (q (q (w 0x1bda54ecb0d0dd1 0x2c0c2db809904f2 0x1bdc2324aaf8a92 0x201c5578431086a) (w 0x207c599864d093e 0xf3237bcb11162a 0x72c31b86d10cb6 0x26743de8b3b15a6)) (q (w 0xed41d683b91012 0x1762557c64d100e 0x16dc04c828b07d6 0x207a55ec5491606) (w 0x119c4c2881d155e 0x2abe2fa86f71032 0x25d419184050af1 0x35c17f843505d2))) (q (q (w 0x183428d85190c0a 0x181a569c5490242 0x15ec19186330c1e 0x13141fb88e30af2) (w 0x1c24386893d11b6 0xebc3de880911da 0x6d2191c549077a 0x1d7408381590122)) (q (w 0x75c0ef877f0f3e 0x20243de81b7151a 0x15ec4714a8d9236 0x236c1fb8639162b) (w 0x14e455c870d098a 0x246c404899d151a 0x101458a4a8d8646 0x19ac2dc80990bba)))) (q (q (q (w 0x14e40df879f0742 0x1bfc49b89830e1a 0x66c08183c1098e 0x12141918805151a) (w 0x1942db432395a6 0x25d4546c4350a3a 0x1524569849f0646 0x1214509432388ce)) (q (w 0x132426388db07ee 0x23b455c81030e1a 0x20244ce87bd0396 0xed41d688050772) (w 0x2abc23383230a92 0x203440e86f71032 0x15ca191c5f5130a 0x19aa37bc5790836))) (q (q (w 0x28342238a1386c2 0x192c40f851b0a32 0xc8c40b8653100e 0x26740e58ab8955f) (w 0x131c1d68ad39012 0x20141dc87bd0206 0x2614406881d076a 0x194c403864b103e)) (q (w 0x2abc1918485102e 0x187c2ca8aee8647 0x17044d7890d15fa 0x1d7422e84671032) (w 0x20240e585511462 0x2abe1de83af0f7a 0x2064500860f11e5 0x10ac557812091e7))))) (q (q (q (q (w 0xe9c0ac83c09403 0x2bf430f83d5051a 0x23cc2e089af0cd6 0x146c21581211026) (w 0x14640a48a010a32 0x2b7a479c8150a36 0x19ac57e861f0b2a 0x20642e089af121a)) (q (w 0x205a500c45d08ce 0x1934329881f11e6 0x23ce40a83fb100e 0x6fc1da8a3b1009) (w 0x58c0b4879f0f7a 0x20541fd851b0292 0x26142fa832311e6 0x9f2479c81d101a))) (q (q (w 0x23ba557c28b00d2 0x236c06084c50952 0x1c243868959127a 0x2b7e1fd84670a66) (w 0x1e7c3de852b1515 0x2da545c16302d2 0xf341e581b7054e 0x20244ce86370cb6)) (q (w 0x24f439e87030da6 0x17140f9807e8797 0xb1457e80b70166 0x11a43ae803d0796) (w 0x119440c808108ba 0x10c4377845b08a6 0x25d428e83b50856 0x17d424f881d162e)))) (q (q (q (w 0x192c40b86ff1246 0x207c32688071516 0x121426289370e1a 0xc8c40a83fb11e6) (w 0x114a01ec985101a 0x27dc21584651402 0x26ba1e5c3fb0a3a 0x2c9a395c5c10e56)) (q (w 0x2c2c36cc71b0db2 0x8042338adf0456 0xf2c28b872b1032 0x17cc3ed880b102e) (w 0x131437f87231246 0x80640a83fb090a 0xeb41dc8ad30f79 0x21c4c943cb876a))) (q (q (w 0x194c1e58806933b 0xfec24284c50402 0x17d440e803d102a 0x2034191898511e6) (w 0xfdc07784d6807b 0x1ef40df8a3111e2 0x58c0b4842b0f3e 0x80628d85190292)) (q (w 0x1c3436088db1545 0xee43de88ed0e2a 0x20243288807076a 0x19444038407075a) (w 0xe5c59585388647 0x183c39b8669123e 0x2b642dc8a630bba 0x206440a857d08ce)))))) (q (q (q (q (q (w 0x123c4ba8323103a 0x119c40e82010936 0x201c58b8b211032 0x207c32788170ca2) (w 0xc8e01e881b0c92 0x13521e5c40709a9 0x204c2e383f50806 0x25d426c8649103e)) (q (w 0x205c3288807162e 0x43456c881b0c9e 0x1c1424d848f12ea 0x2c5c19184ed0efe) (w 0x193c40f8807102e 0x207440d86490ca2 0x23c43de4323807a 0x20644ba84670222))) (q (q (w 0x243407780d10fba 0x106420f842509ae 0x194c40f88170242 0x17d60a484d90c9a) (w 0x207c34c87091515 0x2064077890d0346 0x107c212846709ae 0x136409082010832)) (q (w 0x1e7c0df81491582 0x146c0b487bd02c6 0xd8c33542018932 0x135c203854b0c1a) (w 0x111c40f8515021a 0x283432583eb07e2 0x5ac4ba8201102e 0x146403385f5100e)))) (q (q (q (w 0xc8c24c8ac10a36 0x133a01ec03d0a5e 0x1aec0d1420195f6 0x107c212890c8647) (w 0x17d61d6880886c7 0x8062e083630401 0x128235dc8df0799 0x2904382c51d01b2)) (q (w 0x15023eec3f10862 0x142453e48df93d2 0x25ec12348f389b2 0x152458886f7080a) (w 0x280624284c4930b 0x2a12531ca951011 0x298a53ec79f12e6 0x1d743cf880903a6))) (q (q (w 0x1a82542c3ad14c7 0x1a864048a6314fa 0x20522ddc5bb102d 0x238c2dd4a6391c6) (w 0x233446388150bc2 0x117423c8421082e 0x1d4435045bb8e76 0xfb440988de8d43)) (q (w 0x1a7c26447518e76 0x1dfc15380f907a2 0x14ec53385091302 0x6dc402873b08ee) (w 0x206c1da881d0a7a 0x1fda34fc03d101e 0x1dfc3ae810309ce 0x7ac0fe81ff0f7a))))) (q (q (q (q (w 0x1d440db869f1012 0x20144c2881507f6 0x203440e8477076a 0x1934403864b102e) (w 0x207c324881b0e76 0x29f234fc03d101e 0x18e43bf87470da6 0x1cea3a8c4d90a12)) (q (w 0x2c6c58047f793da 0x28024c2c3ed1026 0x58c39e851b127a 0x1dfc19a87510c72) (w 0x206a3a8c4d90a12 0x203c40f86490fee 0x109429d4a01807a 0x207c40e89850b76))) (q (q (w 0x11e446645bb8e76 0x15f43a8853b08ba 0x20342dd881507f6 0x2024324881b0e76) (w 0x280435086cf1306 0x2c5c40e869f1032 0x1934403803d101e 0x16ee40f864b102e)) (q (w 0x118623085bd0bb9 0x12141fd8b331029 0x2142358a6b12ca 0x1ef43bf875d01ea) (w 0x16ec0f581fd03fe 0x1a7c40c8a01036e 0x1924325881b102e 0xf4407881d101a)))) (q (q (q (w 0x13bc29f45bb903e 0x11c4388469f91be 0x207a350c53b08ee 0x13d456047519592) (w 0x203c2dd87510e76 0x10ac28e45bb807a 0x112c1f88ad88ea3 0x16ec4f685410e22)) (q (w 0x2b124c2c03d101e 0x206c2dd8ad90b8e 0x173456c4a0187e2 0x203c500871094cf) (w 0xed429e4a01807a 0x1ce43698a7d87a2 0x207440488c70bc2 0x2a560db803d101e))) (q (q (w 0x11e43288807075a 0x1a8429d881908ba 0x2b642dc89851036 0xfb401e880f0b76) (w 0x10dc28e4aa39402 0x2834250800d01b2 0x3d4556873e9593 0x1d742358a948e7f)) (q (w 0x2ae439f87bd03d2 0x16e40db8809066a 0x201c1f685bb15b2 0x2804284877f0ca2) (w 0x2a8c26c803d101e 0xeb440d881d130a 0x170440c8651100e 0x206c2dd8ad91592))))))))) (q (q (q (q (q (q (q (q (w 0x203450083ed07d6 0x206c54a8a568e7f 0x295c328875a94af 0x261440d8ad90b72) (w 0x1a8440c845d07da 0x1cfc27a853b08f2 0xf44078a010b76 0x142453884c68e7f)) (q (w 0x1fdc39f475b89b2 0x8ca3fbc03d101e 0x1ac415580f901ee 0x1c741e884c90ace) (w 0x8ac369893d119e 0x18e447a87470e7a 0x20542be81cf066a 0x162448640f79032))) (q (q (w 0x51c06480ec8467 0x139c07b40c9828a 0x1ac64d683cc81ef 0x23d624286011491) (w 0x1a41b7838d14c9 0x1474369873d086e 0x1d6c0a48703127a 0x23d41dc87bd1562)) (q (w 0x194c4038a0d090a 0xd8c406877f102e 0x1a8426c84f50a12 0xfac2dd881d08ee) (w 0xf4407873f0e76 0x202223bc7f7036e 0x7ac3cf877f01ee 0x233207bc1e303ce)))) (q (q (q (w 0x25643bf872f03fa 0x2144b2845901ea 0x20541fd80f70f7a 0x17cc40e85a111c6) (w 0x11dc40c87f7036e 0x1d7420b842108ba 0x203c39f873b08f2 0x168c53e40f7807a)) (q (w 0x202446383b90f7a 0x194c242880714d6 0x1d7407b8817141a 0xfac40e853b08f2) (w 0xf4407873f0e76 0x11dc40c87f7036e 0x3dc560880c81ef 0x26ac2f040f78e7e))) (q (q (w 0x1b3c46d89830c6e 0x11ac19a83d10d9a 0x7ac3ae8809118e 0x292a2d1c1b703d2) (w 0x1cf43ae863903fe 0x23cc4b4893d010a 0x3d40db857d07f6 0x206426c85a30f7a)) (q (w 0x20742dd87f708ee 0x14243bf84f5101a 0x203c39f873b01ee 0x2ae440448cd807a) (w 0xdbc1da838d0a7a 0x52428e843700d2 0x12143ad8ab111ea 0x13640db83eb141a))))) (q (q (q (q (w 0x14243bf84f5101a 0x194c40388170e76 0x233440a88e3102e 0x10943bf85a30f7a) (w 0x3dc26c85090832 0x16ec40e84771032 0xf4407873f0e76 0x44426a403d8fee)) (q (w 0x10d44c689750806 0x2854153858481ef 0xfd454f859115fa 0x18941b88431050e) (w 0x19ac2d785b10c46 0x11de40985c1135e 0x2c9c29ec6e30fd9 0x137c1fd843d0b0b))) (q (q (w 0x168e25584670dde 0x14744fb849b01ed 0x9ea07bc8130a36 0x10d41438a4d1486) (w 0x170433585af0b62 0x20642c8890c8b77 0x91a39fc45d08ce 0x1d6e2b985710066)) (q (w 0x206c3de8651149d 0x191c18f875a8fef 0x190218fc5730c2a 0x132a40ec3d10652) (w 0xfd2245c48b01fa 0x117c4ce48cd8b22 0x114c22d848708c6 0xfec1fe848b098a)))) (q (q (q (w 0x13ec27883f487fb 0x13c6032827a890f 0x23ce2d785b70b96 0x25d4200849b099d) (w 0x204c218843507ea 0x148c26d853291eb 0x15c420c871692cb 0x261628283f492d3)) (q (w 0x2b2c53d498d8a1a 0x21c571499d890a 0x122c1fe845b09b6 0xff622f846307f6) (w 0x17aa1b5c36b09e1 0x97454f448b8b86 0x1894323828d09e3 0x26bc2c3866b0bda))) (q (q (w 0x1c1428c49ad8b82 0x163401785768e0b 0x23d41fa83cb080e 0x2a7a47ac8130862) (w 0x26243354a018602 0xd3454f49898b92 0x15ec31f86470c4a 0x138c26f877f0506)) (q (w 0x204429b85390956 0xfd2141c6571016 0x29263358a438b8e 0x285438a879d1011) (w 0xa3422e8a9f0a72 0x18945758371054e 0x161c33585ed0bd6 0x1e7626c85c1135e)))))) (q (q (q (q (q (w 0x16da23bc5bb08ed 0xdae28e898906d6 0x146a2ddc34b0c8d 0xff42294a1582ba) (w 0xff61fd8a530de2 0x292e2bd863b1569 0x28aa357c6790d5d 0xe543354a2b8862)) (q (w 0xe443344a4f8b92 0x25d252bc6250723 0x101c58b851d02d6 0xfdc4bc880d11ea) (w 0x1dfc40285771012 0xd3419e82570ffa 0x295c54f858f0c8e 0x26b440c8467149e))) (q (q (w 0xff247ac03d154e 0x11dc2d786d10856 0x1f6c40588110b82 0x1c3c1414477807a) (w 0x1bbc1fe89230e6e 0x119c3ed880b1022 0x1dfc4bc88048507 0x1ff41a6833d1012)) (q (w 0x25d6215870487fb 0x205c40d8aa70506 0x153423b8819101a 0x203447a88151036) (w 0xf44078817149e 0xa0c0e585f48507 0xa0e40f8807101e 0x171c33583650b69)))) (q (q (q (w 0xbb21b2c43113ee 0x16d628d836f0936 0x16ac2da8517157d 0x201c3278817162e) (w 0x207c331881b0ca2 0x16c22dac81b0c92 0xdac2da866b06be 0x19444038649103e)) (q (w 0xcf440d864f102e 0xd941fa85970c8e 0x2a7c1418ac313fa 0xf44098a4f14ae) (w 0x193c40b88f50a9a 0x192440f8651100e 0x2a7a141c80f1036 0xa0c3fb435f87fa))) (q (q (w 0x23c449e8aac8507 0x72c47681030e12 0xeb41da8809100a 0x13643ce881908ce) (w 0x28621b2c80d007a 0x26121b5c1c501ea 0xdac3bf850d1456 0xfec23b881908ce)) (q (w 0x20341b288150a9a 0x136401e881b1026 0x27dc2e38a1286cb 0x204c1b2848707fb) (w 0x201c40b8283007a 0x1924328864f103e 0xa0e40d880f0fee 0x1c4422983ed12e9))))) (q (q (q (q (w 0xd9640687dd07f6 0x3da23bc67b0dd1 0x20c35740f78356 0x115c00f823505ae) (w 0xc54189836508a6 0x3e436486b912b2 0x231c402877f07a2 0x1ff419e834d1012)) (q (w 0x6dc3ed880b0652 0x117435088190a7e 0x295c5278a9f049a 0x1d744068651100e) (w 0x10ac01e853b08f2 0x1f7438883ed0e0a 0x192440f864f102e 0x108432382831036))) (q (q (w 0x193c40b87dd0e22 0xa0c01e881b0a76 0x20e04288d8803f 0x1ff43de8809118e) (w 0x1d7407780f70652 0x108423c89050c8e 0x206400f83fd0e22 0x14fc350853b036e)) (q (w 0x207c4038817149e 0x206c32486510c9e 0x2b1200fc283007a 0x7c4ee84f70fba) (w 0x206c01e88130506 0x3de1d2866a803f 0x1140a241ab8b92 0xfb41f887108507)))) (q (q (q (w 0xde61bc85e286cb 0xd343bf80f91009 0x27a448643fd867a 0x1a8651488088b6b) (w 0x1abe1d183a5153d 0x482245c9e90915 0x152420c8969099a 0x106c267471191c6)) (q (w 0x18543ad479d8242 0x1e7624c879c8fef 0x23d62c68b2f1579 0xc7a4bac49f0c19) (w 0x2644aa431f8a92 0x261607981a292f3 0x26b624c8a79090d 0x1cdc526891f0a71))) (q (q (w 0x1abc2338a4b0f3e 0x13642c3858f1032 0x13ec09089c68d5f 0x284e00f803d0932) (w 0x1bfc39189a10ac9 0x2c0c40a83fb098a 0x26423284850862 0x10944e389a18242)) (q (w 0x203400f84d90af6 0x267c3de4a299426 0x484286877f06d6 0x11b429e499f89b2) (w 0x259421e865d164e 0x260c38686ef0a66 0x131437f89371246 0x1934403899f090a))))))) (q (q (q (q (q (q (w 0x203c405881108ce 0x20541fd85a109b2 0x7c01e8a290e22 0x1dfa29eca13101a) (w 0x1214090850d0f76 0x1eee26c84c50992 0x20723a8c75108a5 0x2a7c3bf861b03ba)) (q (w 0x2bfc161850d1012 0x1d7404c85c5054e 0x117423485eb0be2 0x19344038a8b0ea2) (w 0x24dc36989230e1a 0x20643dd87030dfe 0x1c4440a83fb0a7a 0x7c26c880f007a))) (q (q (w 0x14f65148a13101a 0x271a3ddc9650181 0x25e229ec81f0a7a 0x7c29e803d09f6) (w 0x1724180835e903b 0x20541fd89550cd2 0x109439f86410e22 0x203c40e880d12f2)) (q (w 0x7c29e803d0c2e 0x1c464d6895486bf 0x2014189810314c1 0x1cfe19482cd05c6) (w 0x131a40ec345153d 0x1ae449e83131542 0x20140ee83cd0d92 0xd341fe833d0efe)))) (q (q (q (w 0xc043fe8a9f1012 0xa4c35786410652 0x203c4aa866906e2 0x1c44406861709b2) (w 0x204c01e801f0a7a 0x173446488188d5f 0x15941fa85a512aa 0x1cfc320857b084a)) (q (w 0x248c3918653100e 0x131438186ff0d82 0x181430384850962 0x1abc40a854b07f6) (w 0xd7c40b8711101a 0x204c26c853d0c2e 0xd7e407803d003e 0x14f61fb83fb14c5))) (q (q (w 0x2c9c26284891539 0x16f44ac893d07d2 0x14cc53f8a6f0e12 0x119c40b87db1016) (w 0x77c0e5808a8b4b 0x159c29b86890036 0x8ac467891f0e36 0x118438f872f0e6e)) (q (w 0x116402a85850b7a 0x119c40588110dde 0xfec2d284db09be 0x118436b822a8117) (w 0x2564390872f0aca 0x22c2fa44618dda 0x169426f84db08c2 0x176c47a881507f6))))) (q (q (q (q (w 0x207c2f9880b1022 0x205c3ce880d0af6 0x9c440e86428117 0x138c2d985fd0efe) (w 0x48404c8b1f0862 0x164c2c884651342 0x2663ce880d0af6 0x24f448f85a30f75)) (q (w 0x1774397873712b2 0x22c40a865d07f6 0x26440c88f508ce 0x20442bd879d101a) (w 0x205c2f987db1016 0x207c32688070c96 0x122423b83fe8117 0x131402a801907ce))) (q (q (w 0x24f446484590182 0x14cc53f870912b2 0x1d4057401988ce 0x25cc02381ed0133) (w 0xd3440488c7153e 0x198432382a70696 0x178431f860f0c36 0x1c3c38589830e9e)) (q (w 0x72c5304121903e 0x1194090853688c3 0x20421c85bd08c2 0x119c40884590b0a) (w 0x16ec40484db09be 0x14f400c84e30efe 0x203440587db0be6 0x205c32688071582)))) (q (q (q (w 0x203c045881f0c96 0x48601e801f06be 0x248c38784610a6d 0x1dfc2dd88090242) (w 0x202c233801909c6 0x203429e85f30fb6 0x205c32688071582 0xd7c045881f0c96)) (q (w 0x6600f803d101e 0x114c2e282711321 0x1c241fe8959153e 0x13c2090c53314fe) (w 0xff62f585f10b8a 0xee40a481df145d 0xa3415e836f0eba 0x9c42d885ed0bfe))) (q (q (w 0xd344048a9f0b8a 0x484271877f0b76 0x191c30d83fd08ba 0x14f400c88190c7e) (w 0x192c40b8ac1101a 0x22c40f864d100e 0xf400f880f06be 0x11b455e88148033)) (q (w 0x260c46485850856 0x205c40588111246 0x191a090c4670bb6 0x16ec40483cd0652) (w 0xfa427185310efe 0x17cc09086cf0dfe 0x149c291865d0cbe 0x64560880d0a7a)))))) (q (q (q (q (q (w 0x22c40f864b102e 0x7c01e880f06be 0x1bfc49187508243 0x1b4c572427187d2) (w 0x16143bf86f30b76 0x9c426f84e30a62 0x186c19483fd08ba 0x48440c863f0c8e)) (q (w 0x1e7c40681630a7a 0x14ac29185271582 0x201c04580190cbe 0x207c325864d102e) (w 0x7c2f9880b1022 0x661af880f007a 0x2552045c5cf0ccd 0x2802090c3f50b9a))) (q (q (w 0x190c4aa86690526 0xd7c00c861713fa 0x14ea00cc03d003e 0x1cec28382718842) (w 0xd7e01e8019003e 0xfa639d85071581 0x6439d85070a75 0x2982230c01f007a)) (q (w 0x118423c875d010a 0x203429e895908b2 0x1cec326880707d2 0x192c40b803d0032) (w 0xfa600f835f103e 0x14fc0db81f70d41 0x1b2429d8479150a 0xd7c323832907d2)))) (q (q (q (w 0xf400f873b0a0e 0x6440f864d100e 0xfa622e853a86bf 0x7c39d850706be) (w 0x175a1afc03d0032 0x18fc323861b07fa 0xd7c40c89e90b22 0x141c1f583651026)) (q (w 0xf400c801f0e76 0x185c138863e86bf 0x6439d850706be 0x9ea00cc03d003e) (w 0x12cc1fa401f8516 0x9c656383f4807b 0x2b621afcad107e9 0x143a1b2c3f50b8e))) (q (q (w 0xff62e0836313de 0x372230c93d0989 0x239c29a40dd81c6 0xaa4155867c88cb) (w 0x11de08181a688db 0x1812278c0d70a35 0x161c18f45278c32 0x14c624a8604863f)) (q (w 0x17041b189ef07e9 0x168e17d82e88a7b 0x16962ee89f30a71 0x28522dec4970a35) (w 0x2a2429c45d7893e 0x19761f88a668beb 0x163c330c34d0c8d 0x1a2622583f48cfb))))) (q (q (q (q (w 0x178a350c0cf0321 0xe640c746af8afa 0x1c2e31286428daf 0x17aa387c61f0cd1) (w 0x18ee2e686650c76 0x167a38dc5490c0d 0x128238fc42504c2 0x1cee1fa80eb09fa)) (q (w 0x23e2224c44900f9 0x354106473f8a92 0x13e426a474f805e 0x1d7619a88368ea3) (w 0x20823bfc5490b6d 0xcd4598479d8c9a 0x54c33d479f89da 0x11d44b047bb82a2))) (q (q (w 0x4400787e08fb7 0x18123fec00b105a 0x1efa403c4b70962 0x1524403480f877e) (w 0x204e4a688ec9023 0x205628e80d90a31 0x115a40bc0f512cd 0x20b43fe481992b6)) (q (w 0xa34147866a8ffb 0x207e46d88ee903b 0x239e581854914ed 0x25a447ac42507e9) (w 0x181a4a6c5491022 0x17ba4b0c2df0c36 0xa4403e4965851a 0x1e6a148c1910326)))) (q (q (q (w 0x1d3c26a496783aa 0x11142404969899e 0x24b649683d092e7 0xba24bcc0d30421) (w 0x1834302899185fe 0x103620c840c933f 0x18324d0c4d709a6 0xbfc30649ad8932)) (q (w 0x18324e3c4990c0a 0x271e24c89c705d2 0x91a496c32f1259 0x91e2b8857904b6) (w 0x27ce1bb81d3079d 0x16ba339c1670ce5 0x15da00fc5b7003e 0x43c3be4a01884a))) (q (q (w 0x10041fa4a138f12 0x228e4bf88a29453 0x135c269802d0819 0xac0168578881b) (w 0x28be0ac851c92ff 0x462525c45d0bc1 0xfd208cc007001a 0x161c2b94a4d93f2)) (q (w 0x1ac0368994949f 0x16c42e4874a80d7 0x242417c855b06ce 0x1b632189fd0c7e) (w 0x185c303835d0cd1 0x8a447a864094af 0x295c47ac2e91212 0x181c30280db00da)))))))) (q (q (q (q (q (q (q (w 0x171c332406d8c2e 0x17241ca866694af 0x242417c855b0e96 0xbe632189fd0c7e) (w 0x295c17c880700d9 0x185c303860501b6 0x9742f885d880db 0x1094320834f043e)) (q (w 0x15744c683f51196 0x25841d685b10b6e 0x36c03688f506ce 0xbe640386070c0a) (w 0x23d62d884470b6d 0x2586425864d1179 0xab44af83790fb1 0x2ac43aa437988d6))) (q (q (w 0x29861bc87590ece 0x1f044afc46b12bd 0x19344334a638ec2 0x25845318a6114cb) (w 0x2cc2a08149036e 0x101c02785110a3a 0x90c1df857907ee 0x1214107827b12fe)) (q (w 0xba4112822109b2 0x102a027c0db06ce 0x1c13b8247099a 0x299e326877694c3) (w 0x25845318a6506f2 0x2424027813d036e 0x2cc01883f705fa 0x5244bf8299004e)))) (q (q (q (w 0x83c12185790a3a 0xba4112827b077e 0x9ec1d880db06ce 0x113c2e1859b14c2) (w 0x8841f5844b088e 0x23d41b382e9044a 0x190458e857b01b6 0xbe447a83671212)) (q (w 0x181c30280db00da 0x11ac2f1404f900e 0xde623385a485f3 0x169623388190a71) (w 0x1d8a40cc103098d 0x298642b87c30392 0x2362295c52b0a69 0x17142d84a6381e6))) (q (q (w 0x29be1db801894d7 0x181c30280db1212 0x115a027c04f0c86 0x2c36e4a7188ce) (w 0x1f9253bc89f001e 0x44422800f0016 0x2c00786c694fb 0x29fe3e680110f9a)) (q (w 0x2c00780110fd1 0x119431b4a8590b6 0x2a2637b840a88cb 0x2152545c5490af1) (w 0x15ca54ac85d07f6 0x17242d84aa18a92 0x18aa553c26d1547 0x119c29c462b8cd6))))) (q (q (q (q (w 0x1e603c80b8955b 0x17b255ac3f10901 0x11340cc4abd8b82 0x12744d04abf8a82) (w 0x2b0630b86669343 0x2bc05b844d00fd 0x51425c813c9587 0xfd225cc107007e)) (q (w 0x11fa562c47308f2 0x179622584210bca 0x29fa563c28b14fd 0x29aa564c2b50562) (w 0xfb455a4ad184da 0x177e2be85de956b 0x15cc2b8841712f5 0xb0c53f497b8b2a))) (q (q (w 0x11c09f4ad3857a 0x13144a3845295bf 0xb7c52883f4928f 0x1f443ea87c1163e) (w 0x1f3432586490c9a 0x170456b89ae95c7 0x1f0430f839095af 0x1f4432786530faa)) (q (w 0xe4657187d915ae 0x2592571c5870bd9 0x173c33549658b9e 0x2b941468afc95cb) (w 0x19443ea4aeb8b9e 0x27a4332861d15df 0x173c33583950f82 0x194c3e84aff8f9a)))) (q (q (q (w 0x1f0457f89731312 0x173c575866b072a 0x146c033816e9313 0x2c2e2c18aff8a32) (w 0x138427687c70ef6 0x1f5c2f6857b0bea 0xd7c33284b30c1e 0x11d43e483f503ae)) (q (w 0x1e6c3e1898908fa 0xe541d2828d073e 0x1f3422e8aeb0cd6 0x27a429d49898b9e) (w 0x1894180866895d7 0x2c562e086669623 0xfd2588cb110c85 0x58c28d4b1788f6))) (q (q (w 0x2c761d186689637 0x1f02590c64d0fb1 0x10644714b2b8c9a 0x3400f4b2f884a) (w 0x2cc611e823b05d2 0x183430d8a5514fe 0x15ca599c5490c0a 0x2cc42b94b398b1e)) (q (w 0xa2c52a8a7f0b16 0x152458185b711ce 0x2cee06d84f09663 0x188430e896d05d1) (w 0x10c41fa84950c0a 0x1f3459d86c7080a 0x25b61b380690a92 0x2cf6203849d0d8d)))))) (q (q (q (q (q (w 0x1d4c202849f0d8d 0x1a44b6860d14a2 0x1b1a4b6c5490f9a 0x1ef259fc49f086a) (w 0xbfc2e48a7f0476 0x2cfc302860d1506 0x1f341f684050dee 0x2d062a4896d0b62)) (q (w 0x1c5c10f8a6b0b3d 0x13c436384070e32 0x125430286210c3a 0xfd452885b1086a) (w 0x1f344b688f51682 0x188459844f18a92 0x29442488b050c0a 0x2a0a4b6c54907e2))) (q (q (w 0x101c59e896d1486 0x13c458185490f9a 0x188430e871892db 0x290e1f884950c0a) (w 0x1b9426e84e50da9 0x256449e8b27098a 0x1d6423585dd0e5e 0x2a0c13084850166)) (q (w 0x112c2e387d30b3e 0xfd421c8b1f089e 0x15ec4bf80271486 0x1f343e387170816) (w 0xfdc2d087cb0f8a 0x2c0c14585b90fae 0x13762a484f10b6e 0x1374290806512d9)))) (q (q (q (w 0x13762a484f10b6e 0x16dc272c2770f79 0x147a36ac54909e2 0x147e24f860d01ae) (w 0x1b1a3a4c4e70e91 0x137420286d50a3e 0x29fa26ec54909e2 0x2c0c2db828b0c2a)) (q (w 0x152420c8405167e 0x2b1a278c4dd0c36 0x1c5c47a8b030b1e 0x2cf427883f50ea6) (w 0x186c30c85490f9a 0xcc59944f189ba 0xa2c53f858f0ae6 0x10c426e85491606))) (q (q (w 0x18643e683f511ea 0xce2a484dd0c36 0xcc20289011655 0x1f642a484f10c1a) (w 0x181c16d804e8067 0x1d4a28fc54909e3 0xeec321801f1022 0x181c06d82e90632)) (q (w 0x13a36ac5490c0a 0x101428f86d505c6 0x181430380db0d8e 0x13742a487cd0066) (w 0x172448589568067 0x181c16d86fd14fe 0xb8e2a4861700da 0x9cc28fc4350b6d))))) (q (q (q (q (w 0x152426e82e30066 0x137416d86fd14fe 0xedc3fb46d58a92 0x23d41fa84190b1a) (w 0x186430d82e914aa 0x3400385490f9a 0x1b5426e82e30066 0x13742a486d5009e)) (q (w 0x1c59f85b68dab 0x183426e82e30066 0xcc27285490daa 0xfd2019c4dd05c6) (w 0x239a171c5c30b12 0x187c171859f07d6 0xb6c3038a510c36 0x9cc581824714fe))) (q (q (w 0x1f34003806904ee 0x238c2a4857904b6 0x90c13d42738066 0x181c06d82df0d8e) (w 0x193413a42db8c0a 0x89416d861f0fb2 0x9cc01985490af2 0x9d64c485ee84e7)) (q (w 0x9cc53f826d0f79 0x238c2a4857904b6 0x90c59f42738066 0x29fc30f86050f7a) (w 0x238c2bc825b0b92 0x9cc2d885b70066 0xedc17442db8a92 0x181c3de82250482)))) (q (q (q (w 0x96c2cf83ed0c5e 0x89401988e30af2 0x16c416d88f50bb2 0x14c2120c54904e6) (w 0x9042c683f50c32 0x23d401988e30f9a 0x29fa120c54904e6 0x9042c48a6b0722)) (q (w 0xcc471857904b6 0x2942120c54904e6 0x29ac1718a7f05c2 0x238c2bc825b0f9a) (w 0x152413985b10066 0x186439f42db8482 0x16341fa42df87da 0x29fc2e482df1506))) (q (q (w 0x1f3406d82e10c0a 0xcc471857904b6 0x152413988f50b62 0x18ba120c2db0482) (w 0x176216fca7f0b92 0x163416f82250c3e 0x9043038a5107ea 0x9cc2d888f505b6)) (q (w 0xcc471857904b6 0x1f02019c7cd0a92 0x139c3c142419642 0x139c3c04273909e) (w 0x10842cf42db906e 0x1384273878a85bf 0x1e5c271889485c3 0x13b43c442e185c2))))))) (q (q (q (q (q (w 0x36c177439190f2 0x120a177c2ff0c02 0x221a26ec3ed07e2 0x29721c8c2e10722) (w 0x219220dc4cf0836 0x113c03e44e589c2 0x66433580590a63 0xc944c840598326)) (q (w 0x1244269860501a6 0x1f52192ca51100e 0x6e44c240338066 0x1d640ef87c88dab) (w 0x27042f046fd91fe 0x1ef630f8b1c8ea7 0x20ca3fbc5c70cd5 0x193441c48ff88ce))) (q (q (w 0x1fe02e807e9203 0x20d2485c3b11009 0x112c2d9496d8ca2 0x275c2a14985888a) (w 0x262607281468a87 0x20ca4c8c6271639 0x112c4ea49c1955a 0x275620f866b0cd2)) (q (w 0x2622521c1590329 0x151a52ac98d068a 0x1742244547851e 0x242e1d7890a8893) (w 0x1d2a37ec6fd14c1 0x15642a7474b8022 0xb8e2ae82e28a9f 0xdaa4bbc9771505)))) (q (q (q (w 0x88425c436b89c6 0x29561148a548973 0x45e08b80090235 0x1e7a08dc0090971) (w 0x6fc3db44b983ba 0x211453e479f912e 0x2944317860694c3 0x29ae0148ada8c5f)) (q (w 0x29f6003800902dd 0x1c4e47185490e25 0x17b2541c4690eed 0x22ba563c55b0aba) (w 0x7443d24adb87f6 0x15cc37b859e960b 0x16bc034827a9643 0x2cb42174b2b8b62))) (q (q (w 0x2cc61848640965b 0x2cce2d888f50bb1 0x2cf6455857d117d 0x15e259fc3a70cd1) (w 0x173c13a4a899512 0x2d06068811484eb 0x18ae2e7862b0115 0x2c00780110425)) (q (w 0x441064b438ab2 0x2d1e2358772968b 0x209a352c6a50d89 0x15f431a42db85b6) (w 0x2d2624c86048d8b 0x19ea5a5c49914d1 0x14725a6c14d0296 0x260c51c4b4f82c6))))) (q (q (w 0x108420f864696a3 0x2d5611e8a8896a7 0x3025abc3fb0ad1 0xcf45a140c187f6) (w 0x1a429043398672 0x4445094b5980ca 0x2c3834a13897e 0x1c1e44d8011001e)) (q (w 0x2d6e008800b041d 0x2d7632086630bd9 0x2d7e32389d50be1 0x2d8611182c10b26) (w 0x2d7e31888a316bd 0x188c1fa85cd0cd5 0x228c5af85910cd2 0x5cd8c62)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,174),(15,8670987639222433071242),(25,1058472916629209118),(30,1103507267192979656),(36,954875282531164297),(39,9187577560622870315190),(44,76471494841104117466824848),(45,6494024117452704669832),(48,129207784038539),(53,16616688715103144019930474951534026758),(54,9335174031210683580598),(60,62871706577759590912499848),(63,918845935957803149),(65,19647110820264355939139601),(69,1139544862318100653),(76,53199119357155448965939336),(96,56831271426894235268499945912483201058),(100,534854176828936409132123234440),(110,64383048328715367900954771),(123,139104060022941),(139,963870386419859607),(140,963870386017198219),(141,55616823422433217888854151),(144,76473745663681218561605832),(213,139103992914077),(256,9335137998014275797193),(259,1342130966025822218),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(270,99515601338502),(277,194621209395299),(281,9335137998015349522633),(282,1324114368224616454),(288,138550948642846),(291,8523413684433464967302),(292,1035927981128999046),(293,1035927981531652230),(296,7302553858654636807934968194465862),(309,12027736550504451858438),(312,76473745650166571388731592),(313,9150422813659485626426),(314,9335137965575863779358),(317,837765199746654346),(318,1053937981860438154),(321,65288783422205408773849233),(328,61661120465599488792330378),(364,11289920815357093109778),(365,9150548930945954291766),(367,1117024664621293736),(368,1117015863091470423),(369,8892398125847945208020),(372,837769598330101906),(373,1089973376620331187),(374,1089971177462849682),(375,134704335896755),(376,1089973376620322962),(378,4316799350066922192914),(380,1657386792259026961),(398,837771247530205330),(399,75264598474127207284015278),(401,29319845686869884500394006),(402,1094498968695120058),(412,1121521114201645228),(431,9335174027361922941128),(433,1139543212648243401),(434,76473708765686172980248776),(437,3579060207452397232153),(438,1121528814205984976),(444,4169450606599229603872),(445,7084252354570109820987),(456,1117015867252736089),(482,113643491678315715876069425),(485,1040450275608019079),(500,15101263953),(510,76473708761182573084483798),(511,1486246156249423882),(518,1035946125889290383),(525,1049465171511795922),(526,1121528813870252208),(535,13282196222757367775272),(548,111611974123661),(560,1860035030454779974),(562,36574286124867380446691360),(566,123616834470152191827386402),(571,10551929453568162258958),(579,1121521666105204940),(581,72846451646456524242059469),(582,1522279351851835410),(604,4464548965583463874585),(616,972895731307823254),(622,131955691233424),(626,9150449805020680085568),(632,9187577560622870315189),(655,129207784259723),(656,133605092835482),(659,1121529913046376658),(661,12987070831177165439005),(662,307039356319737415769300418588),(664,1067447679351627914),(670,9335137998015148269772),(673,8412728725739174199456),(675,130307833077937),(677,15705358563),(678,16242229475),(679,1090000867430719627),(680,436897544447148049),(698,8560329705973257461929),(703,1657386792527863856),(704,13208413754460270772294),(705,118211795427475),(706,6774587281134231325916529580097602),(716,1117024664621465800),(717,1080992019110232232),(718,74962293209726508034818248),(719,1117024664621220008),(721,851282596369686674),(722,4169401058205691543566),(730,76473450479742294387597524),(733,1121523865061171353),(734,14295449747),(735,2515288693821595292415957181939756),(742,9335174030108017492144),(746,1080994218401956012),(747,16308740243),(748,1135039063399170220),(751,13577348635934797389872),(754,130307766091985),(756,3579060201952221806617),(762,36574286156395326617550880),(763,70124486732194071539032209),(777,13872496542212319518776),(778,1121523315976634537),(788,1135043461982863572),(789,76473708765689468830515373),(790,1117027414004367540),(791,9298276039463032750258),(797,9335174030109963845837),(810,1837536825339363386),(814,1139547061408899277),(816,1121523865060974745),(824,14351864145614343323654),(825,1008893738108371040),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,15089733908562725388294),(830,1121523315305160857),(831,3449143),(832,34155991687204313848217632),(833,3514655),(834,3547423),(835,3350793),(836,1067478470241165512),(837,3481873),(838,3547409),(840,3449113),(841,3547417),(843,3416349),(844,3383583),(847,1085492869623111840),(848,7785246661367808811148),(849,14499591230488700059682),(850,11695686131284848214050),(851,3187015),(852,3252579),(853,10336002195),(855,13577348635934461657136),(856,11807055682205630529568),(858,963869287847886934),(859,11326598117525976858630),(860,3383607),(861,36574286156377732552261664),(864,3547447),(865,3383611),(866,13872496542763753201720),(867,711649014735487006),(873,3547457),(874,10551785325185745502233),(875,58337349238422802915295372),(876,13098692552888808996934),(877,14942313105852063088706),(878,1089951383434608754),(879,15052993570294320398402),(880,702641815480746012),(881,3187019),(883,1116972981198831736),(885,139104530301141),(887,12322934004627232448586),(888,3514703),(890,3187027),(891,127008761258150),(893,1121530463808970968),(894,1008911880251637793),(896,1121529913046130869),(898,133055269994698),(899,1053941280395296874),(901,1139547609419415733),(903,139104529907893),(904,9335174031210213744855),(905,8966176093294126874824),(907,1044962122311319752),(908,623993417178057513059625566343),(909,1099011915513651378),(911,1117024664621359281),(912,3449191),(913,3481959),(917,9335147008513407606986),(918,1544791853705740358),(921,34156139261156903524630560),(922,299616552525258930575983132742),(925,4908907690333666459953158031581330),(927,614091710584585833374241325254),(928,133606367994060),(932,4464634531228745654297),(933,1026919683100868776),(934,11806208973589243494429),(935,116009685147786),(936,1013428126947156118),(937,13577943152317631692848),(941,8560329705972183711912),(942,9150404751430072582169),(958,684627416971264024),(959,1094503917571096746),(974,102266796220470),(975,9298167905236373741599),(989,123615100291544634567647238),(990,139104529850525),(1005,1139543210634641553),(1006,133056679297229),(1008,819735405792378934),(1010,837749804301860922),(1012,864771402066083904),(1014,14315123807345938333762),(1016,1008886590141939808),(1019,139103993176252),(1022,819754099772031030),(1024,1292568831210225696),(1025,1135006073687965820),(1027,133605831155925),(1031,100067302621214),(1032,1094503917571219669),(1033,12654903332112488210463),(1034,1654931),(1035,26599578080260235488075790),(1036,12617969311018801094687),(1038,16979992749),(1039,15532703509397612847192),(1105,15369437304),(1107,1139547611231617208),(1122,133605160050886),(1123,864786795631353905),(1124,1504264404458881094),(1125,1026940026280878283),(1126,9187564044325960188108),(1127,3383655),(1128,2629919),(1129,1445673074652561430),(1130,9150621011627119288416),(1131,9150593972441799458873),(1132,19647110820264355939139598),(1133,3449209),(1134,3088705),(1135,1085492869623087264),(1136,3088753),(1137,1094503917638443206),(1138,1026940026482163865),(1139,76171292834334579537576138),(1140,299615645461932312132019552281),(1141,36574286124865180886564896),(1142,12986944725439260139551),(1143,13872496542763753201752),(1144,29319698112917294823981078),(1145,71032730754029767500349595),(1146,129207784546474),(1147,8855148803293056737310),(1148,74962256293719262832951494),(1149,3023183),(1150,8412683683694915035271),(1151,1080963972637270070),(1152,138550679396406),(1153,11437526296992653131814),(1154,118211527385238),(1155,10551974489564368805902),(1156,837771247731761298),(1157,1581110),(1158,1139543212648366288),(1159,125359426371738),(1160,1121523864993988761),(1161,1139547611231568050),(1162,19647258394216945615552526),(1163,851266649557827642),(1164,1121530463808848073),(1165,1581086),(1166,55314591967526261657600136),(1167,3514721),(1168,2892097),(1169,3481935),(1170,86322065752122),(1171,1134987379708313724),(1172,36574286084320138514333728),(1173,1445686270402904086),(1174,19647073926779507122053142),(1175,1950089428668399638),(1176,1292563883072208918),(1177,2072805),(1178,9335065930524431892640),(1179,3449175),(1180,2810143),(1181,26599578080260235488083990),(1182,3383639),(1183,3088727),(1184,1292563883072307222),(1185,76473708765673527321362612),(1186,7896026205551691227270),(1187,3247018815225808371782),(1188,9150548936445525671993),(1189,9150593984536427307062),(1190,73450914551760238665187532),(1191,16980418748),(1192,16309330098),(1193,1139547611231699122),(1194,139104933011692),(1195,1094504467595583658),(1196,3383631),(1197,2892111),(1198,2744607),(1199,4169279430226541232145),(1200,138554572750960),(1201,2941271),(1202,1139543210836074669),(1203,5829873742162616893457),(1204,972895730300936330),(1205,1044962120432017583),(1206,133053121257526),(1207,1134992872366907451),(1208,8929061886975671803965),(1209,1008921229120831632),(1210,133605830836371),(1211,9298276039463033012434),(1212,98416425255046),(1213,1085494518957547689),(1214,74962293209726508034556072),(1215,127008760782983),(1216,132505715417264),(1217,3481969),(1218,129206643695786),(1219,72846304000435343800713352),(1220,65288783476248604570755208),(1221,1116998273120780461),(1222,1121521666105114777),(1223,65289669010057027776749704),(1224,139102516584605),(1225,2028448957264014187361744988487686),(1226,2028404384168011861222355525255174),(1227,1693481561117065272),(1228,13872496542762679066649),(1229,1116976274834137143),(1230,10551929468962868559903),(1231,8966135548799832473746),(1232,8966153565944704819334),(1233,129207784136843),(1234,8892393616199057277072),(1235,13872496541113814548536),(1236,1139543212648317098),(1237,16979501165),(1238,133605831139506),(1239,139104597450987),(1240,7084261359569871495198),(1241,19647258430258388293386262),(1242,16980082805),(1243,14094393491),(1244,16980476085),(1245,1103514963975757970),(1246,58336906516558436010918024),(1247,62870599741574576577020040),(1248,106394327382951212360319008),(1249,9297875170711779197052),(1250,139104932765884),(1251,8966135551548611543186),(1252,136905573990505),(1253,279807093713012228540345278546),(1254,9150449786876590481433),(1255,118211594215559),(1256,972895731106144403),(1257,118211594494102),(1258,1139536064614637756),(1259,1026944424662982860),(1260,7084401006900703273116),(1261,68917073725762763497234582),(1262,1121521666642092236),(1263,7084401006900636123292),(1264,13872496542762007986201),(1265,4103505916690493054526937070523963172245274690),(1266,1896046233139953686),(1267,16616688732438838669006218255830958086),(1268,1085492869623087313),(1269,136905573728361),(1270,15101141152),(1271,139104060383445),(1272,12987016787981636993041),(1273,11806208973588706598929),(1274,133605160050838),(1275,15772262554),(1276,16309199002),(1277,1121530462063894697),(1278,136905573990569),(1279,26599578134303431016529942),(1280,1040450824424702118),(1281,10551929440923711389721),(1282,123708817023121),(1283,127007620407462),(1284,1099011915513651410),(1285,16980541613),(1286,15705194700),(1287,72543851184603351949574301),(1288,1080987620124303517),(1289,7932816107608877383704),(1290,14094147731),(1291,1544788004408262688),(1292,29319698144468883111936022),(1293,1026944424662892697),(1294,7626978365443625745080110658355225),(1295,29319698112917294823981070),(1296,4169450606598088638534),(1297,10551803340134145040406),(1298,139102516830396),(1299,5756068777307792465944),(1300,8523422700980582056135),(1301,139103993348301),(1302,1585329197751697440),(1303,13557293213),(1304,3579064711052293357600),(1305,16926990841650492131721238),(1306,1544752266454679566),(1307,36573216146123571549315086),(1308,1657386792527921249),(1309,26599578080272879938953242),(1310,626472622171585122908373622984),(1311,1585320401054539808),(1312,15772303565),(1313,846764701547470988),(1314,1540287703315832914),(1315,55616491349509745386070151),(1316,9335110972568019468476),(1317,1657439569421631536),(1318,1094500067468443802),(1319,1121528813870399654),(1320,133605831123122),(1321,3514711),(1322,75263159357832243644145800),(1323,139104597401805),(1324,1013428677374058641),(1325,2951812335760220307470),(1326,1035946675981140168),(1327,1288047087694594065),(1328,837768498281513018),(1329,160949132097932079029763121166),(1330,138551350526011),(1331,138548129259536),(1332,118761685926023),(1333,118211594018951),(1334,1121529911972389045),(1335,187),(1336,1504264404458881038),(1337,15101198369),(1338,1121523865061089449),(1339,8929034874177625145458),(1340,15906521293),(1341,10551929453568162258970),(1342,837756402579759239),(1343,810742502202261534),(1344,133604756594787),(1345,1134986279256858705),(1346,864790096045736000),(1347,1914091971287842864),(1348,1040455773099180166),(1349,1094503917571063974),(1350,15772434571),(1351,11437373169657520209951),(1352,2730433392477196206094),(1353,1139544862251368652),(1354,1035945574924869696),(1355,1914091971287580689),(1356,123709018054801),(1357,123708816728209),(1358,827043987806001474250431717394),(1359,98967724851368),(1360,1094503917638443174),(1361,1139539913509019818),(1362,4169297444625050714129),(1363,1139539913509036205),(1364,1261651),(1365,679963),(1366,1585329197751664672),(1367,1067481768171782315),(1368,26599578134303431016529945),(1369,118761685827607),(1370,123159598211216),(1371,931027632942772622292937015328),(1372,103674723629439686550159392),(1373,13557522591),(1374,1139543212648366256),(1375,8301958174457740894356),(1376,1139547611231781052),(1377,435806883542358030672054009992),(1378,1026944424327389329),(1379,16175112368),(1380,8892141388779454971934),(1381,1720347),(1382,1654811),(1383,614427),(1384,1085496717980590253),(1385,8892141388778314014750),(1386,680011),(1387,139104396075189),(1388,1139547061408858324),(1389,1135033558256771143),(1390,9335169527059756753101),(1391,65289410570967669760229521),(1392,100957333674372041076719688),(1393,1121528814205984944),(1394,139104395690157),(1395,972895731106177177),(1396,139104060186781),(1397,1085492869623120084),(1398,70427898814747242860322966),(1399,133051510644766),(1400,1139547061408858329),(1401,11806353092076122865689),(1402,1085494518957547718),(1403,8966203116541158547657),(1404,1040450275608436886),(1405,132506990485703),(1406,132506990485680),(1407,945858186933665938),(1408,623996742166823858302160109778),(1409,1094504467595583690),(1410,7084252339176946802713),(1411,1139544311555596466),(1412,1139544311555612853),(1413,64987622063119905343111321),(1414,1012735900393173226457181380626),(1415,103375628089503363965288518),(1416,1139547611298726069),(1417,130307833028746),(1418,1139544862318485692),(1419,8892357580805304320145),(1420,15771869323),(1421,14094393501),(1422,139104596959389),(1423,132506923581645),(1424,9150666051479267508390),(1425,968389381894381703),(1426,1040449725516685447),(1427,12323911287394498347078),(1428,62871706699349633019265160),(1429,8707921672960638042284),(1430,2434149150677748454006948261855266),(1431,1094503917571219657),(1432,1121523863249158325),(1433,9298240006267967209642),(1434,851282595832750218),(1435,1094492920508293259),(1436,1121523315976249510),(1437,1466515),(1438,9150675058121249792105),(1439,76473560966526660678877340),(1440,6715326496793754263686),(1441,124806650757288),(1442,68915413320611904489603206),(1443,1089950282312196177),(1444,134156727894231),(1445,133605160050823),(1446,123615100178952994481725446),(1447,13557522589),(1448,1914091971288039521),(1449,136903225057464),(1450,8523413693229625057414),(1451,1612345298024849446),(1452,133605092581515),(1453,8412526040113959207050),(1454,76473745654669068887064752),(1456,76473745654647628343214249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173433385e70c81 0x199e2c3875a8bcf 0x83c4d4864f0e0d 0x44007800b14ee) (w 0x157c30b86251686 0x173415d8b610bce 0x179e1d88a9e8b9b 0x29dc1c6865114c1)) (q (w 0x445a1874b12a6 0xe6c1cf86311146 0x185c32048a38b9a 0xb042c98b5c953f) (w 0x2982160c5cd1146 0x173c3838653075a 0xb041a483430b82 0xd241a185e68b9b))) (q (q (w 0x18f404545e78582 0xe7c15d82c10bda 0x2122045c5cd0bce 0x1e2215dc6510c9e) (w 0x1fc2160c10301e6 0x173600780110016 0x1e0c3e080f5107d 0x1e0407a88268bcf)) (q (w 0x7143b4463d8582 0x3c00948a38382 0x173644585cc96bb 0x146a445c01114ed) (w 0x107c4624a778932 0x40c18a4b5f882e 0xcbc0e183cc96c3 0x108c053804c96c7)))) (q (q (q (w 0x157c2ad863e814f 0x2d9e12e82c896cb 0x11625b4c4b70a25 0x1b4c5794b6b87f6) (w 0x2bce19a8af296db 0x1d0a5b7c9e30a6d 0x13ac51f474396a2 0x15c420b8716947f)) (q (w 0x2dc624f89b696a3 0x19c22dfc4430b7d 0x161c3204b7382a6 0x2dde285864296eb) (w 0x152459cc23b1671 0x2dee23e85ee96f3 0x2df62e184310b65 0x2a6c5bfca1b0a7d))) (q (q (w 0x2e0e3b387a91703 0x190c2bd84d906f1 0x2e1e326883e970b 0x71c0de8b8310f1) (w 0x1e2443e81b70396 0x8b418b4b838386 0xcbc4958b629713 0x24ae41387890c7a)) (q (w 0xa925c5c0ff0ce1 0x9a6040822d04d2 0x2e361d183a50d69 0xab454f85931105) (w 0xf341e783291292 0x162c55e4b8f90aa 0x13ac221852c9723 0x14dc4f885e10956))))) (q (q (q (q (w 0x260c48f846f110e 0x1b3c3688883153e 0xf3c15a826104ba 0x21ec4348371171a) (w 0x27c615381711112 0xad45c9c70f0d69 0x260c3a94b958562 0x185c33447538d9e)) (q (w 0x1d4c1e88949172f 0x27c45ca888308de 0x21545c38889054e 0x265e30789969733) (w 0x19942f688871292 0x194c4404b9b92aa 0x2e7e33585c1173b 0x3842bb80310239))) (q (q (w 0x136443f8145028e 0x2e8631a89290afa 0x11ac2f085b90cc9 0x236c4c18ba10c1e) (w 0x25245c786cd0d9e 0x220c54f8767110e 0x974159825504be 0xdc45c682b504c2)) (q (w 0x222212fc2a710aa 0x1d9a5c7cb87172a 0xf4415986cf152e 0x16e414789490d6a) (w 0x19a433586170c3e 0x2a5e4418855054e 0x2e1c444825f171e 0x15f438d887e971f)))) (q (q (q (w 0x260c44084670bba 0x25241e686cf0ca6 0x2dfa38dc855110e 0x2e5632988810b8e) (w 0x21fc11d85490ded 0x15f43a186349743 0x21f42e383f51742 0x2e723a1c8790b72)) (q (w 0x297c3b34ba195ae 0x119c5b7887e9747 0x22044c1891f12ae 0x13ac27486cf0da2) (w 0x24a41e682870ca6 0x198c4438949074e 0x21a430786170c3e 0xddc5c3888910f6))) (q (q (w 0x21e442a883f0f52 0x1b2434c8a5e90f7 0x1d0c2e486b496df 0x221c4a486531102) (w 0x183c30b861d0c3e 0x2e525d2c6690cd6 0x27c43b34b9590fa 0x21e44448b8d0566)) (q (w 0x2e9e34c86d493e3 0x26643a38355125d 0x209c3078617110e 0x68a497c8790f12) (w 0x24ac4ccc69906b2 0x1a6c1aa89e49257 0xd5c5d4c1a313cb 0x21e45cc87669757)))))) (q (q (q (q (q (w 0x1d9e5c781f103da 0x4f25c7c5a71739 0x6040c2804b04ae 0x147424a83f5054a) (w 0x194c44085c70b52 0x68c0d280ef0102 0x1b2434c8b8f159a 0x2e341b8887d079a)) (q (w 0x2b3630486070cca 0x8ec2b985491739 0x220c2bd857d10fe 0x1b3446d8b9b0c6a) (w 0x185c3318887079a 0x1f1c42a8acd0c1e 0x152a43fcb8d06e2 0x25542c7898d0b8e))) (q (q (w 0x185c4a98a9f0c86 0x21f443f83291292 0x2e7c441487d971a 0x1d0c35a487f974a) (w 0x22042e081ab1106 0x7c45ca47438ca6 0x187c44389490e86 0x19ac30786170c3a)) (q (w 0x20fc3b3887d0cd2 0x2e4a3a1cb871112 0x2e3c3324767971a 0x24ac364487d8c0e) (w 0xcbc31e8bab16c6 0x20fc3e388270f12 0x220a3a1c8550e86 0x194c4408ad70afe)))) (q (q (q (w 0x26e436785b91306 0x21e443f83a7079e 0x21541bb8b871112 0x2e522bfc83f0f52) (w 0x26e45d082cb03f6 0x207441f83a70442 0x14ec4c18a4a8597 0xad426c86cf1106)) (q (w 0x252435a89290792 0x183c30b861f110e 0xb2c33586690b72 0x2224153881d0afe) (w 0x1d0c3d48377170e 0x2e72165c855107e 0x2e1454f43c9935e 0xc041e488830e36))) (q (q (w 0x19942dc8293074e 0x21541bb887f10f2 0x20fc5c388890f52 0xf3446e8b9a8793) (w 0x21ec33189491106 0xddc43f83c90c2e 0x2e1c44487a910aa 0x29f412443c9907e)) (q (w 0x15242d4851d054a 0x69432980811102 0x20fc3e387a9029e 0xf34364887d0d32) (w 0x20fc3d483771292 0xe9c110860710aa 0x19a43a186650526 0xc045bb8b871112))))) (q (q (q (q (w 0x19a43328293074e 0xb2c1e48b871112 0x7ec5d1457f8e86 0x1364364853f0d32) (w 0x221c4a48929079a 0xf242bf860f0c2e 0xddc5c388890596 0x1d0c3d4814f10aa)) (q (w 0x1502165c83f0f8e 0x2e9a1e4c53f13aa 0x1b245b1457f829e 0x1ea43c483770afe) (w 0x1d0c16588550f8e 0x2212165c827107e 0x1ad641f857f8ca2 0x1c6e41f82cb0afd))) (q (q (w 0x215444489f110fd 0x97c5cf8a96903b 0x22242bf881d03e2 0x5e425780de84bf) (w 0x81c10a827f02f6 0x19c433c868f0d66 0x69407d80ff00a6 0x53c1ad86531446)) (q (w 0x1b0c34b825f0f52 0xf3c36486cb0d32 0x215441387eb10d2 0x14e153811f0f8e) (w 0x37e17d82ff0cd1 0xba2029c2cd00a5 0x6ac3b382210bae 0x222441f86531102)))) (q (q (q (w 0x47e38d86b5170e 0x694481826906b5 0x1b2434c86b90d86 0x209c4438949079a) (w 0x277a0bdc14f10aa 0x185c4aa86690526 0x47c3d4857f02f6 0x14c16687c71112)) (q (w 0x14e41f8b870e36 0x65c33781ed0a61 0x33411282ff0326 0xbc4175800d01ae) (w 0x5ee14a8530823f 0x3340c9819703da 0xbbc4cf800d01ae 0x47c334866b0bfe))) (q (q (w 0x14c1b883770f52 0x2e1c444883f0e36 0xb2c442405390aa 0x209c41f82cd05aa) (w 0x1f1c31e89b2823f 0x8564138789065e 0x65c49781f502f5 0x3406b80cd0326)) (q (w 0x19ac2ff82ef133e 0x18f444487430cd2 0x209c3c4832f0f8e 0x8541bb87a906e2) (w 0x2e1c08f805310aa 0x90c1524053907e 0x20fc029857e819b 0x14e42a87c71706))))))) (q (q (q (q (q (q (w 0x2b1208fc60f135d 0x5ee29f85410a06 0x14a10acad7074d 0x2dca029c3b1077e) (w 0x3ec5c5425f82a2 0x14e029880c84d3 0x19a213fc54900d9 0x17042f742cb8c3a)) (q (w 0xbae23e854085ab 0x1f1a298c47d1531 0x9a433a468f8c7a 0x181424f82e88e37) (w 0xa1414785b28e87 0x17c42e888cc8ecf 0x11d458b45d18bde 0x20322e8c5d108eb))) (q (q (w 0xd7a3d4c0530776 0x152458447eb963e 0x209e143866a903b 0x20fa2b3c22d0acd) (w 0x191a43cc8810ca6 0x21ee19f858d0a1a 0x25d22cac59507e9 0x2d4c29d42e585ca)) (q (w 0x15f41e285de90fb 0x21fe4ee853e878b 0x26220bdc1fb02f5 0xcc43d04337866e) (w 0xb6635b82d89103 0x22ea35bc3f70aed 0x1a540aa4887945a 0xf8c2654155800a)))) (q (q (q (w 0x30c16c469587be 0x250453d40c38412 0x1a941c342d98206 0x1a962e585b2870f) (w 0x222632586491165 0x2336043808902a9 0x13a495c93d1031 0x2862027c6010c06)) (q (w 0xfe61fc84df08c6 0x1dc2026c4270099 0x15da231c46908ce 0x3e44d946038b1e) (w 0xb0c2f8492f865e 0x266c3ae87809283 0x266c4e687848ebb 0x18f407c877a9293))) (q (q (w 0x3c5ad4975897e 0x27361a681429337 0x277e15e82c30e95 0x1d7a445c89f1115) (w 0x9f24f8c7750662 0x2a1c34e427d8b56 0x1a42d58b12950f 0x2b3621a85b2952f)) (q (w 0x1b7a584c46710c1 0xbd2292c5290a4a 0x154c31940c7818e 0x161c32342f58aae) (w 0x197c32c89288aaf 0x197e03a81948cb3 0x2d72589c045015d 0x1d2a58bc00b0022))))) (q (q (q (q (w 0xe9432f4b5b85fe 0x3941d181928cbf 0xa0e19d828296bb 0x2b062e483a51581) (w 0x2dce1ef83e11521 0x4f25c2c4d90979 0x77c3ab4b87808a 0x186c3214b8b83ae)) (q (w 0x24f40604b8d868a 0x22043da4b8f92b2 0x2c00886e09103 0xfec4234b93801e) (w 0xe941d18a60972b 0x2e6e1a881449733 0x1e925cec61b0c81 0x194441d4b9f837e))) (q (q (w 0x2e8e326883a9743 0x1e8a5d2c2851335 0x194c3834ba7837e 0x194c459470794c2) (w 0x18aa15dc2bb109a 0x193c45b48b3873e 0x212c362884e9757 0xe6c3834bad908e)) (q (w 0x194c45a4baf873e 0x194c3e048b5909e 0x7243ab4bb18fa2 0x19344244bb3837e) (w 0x194c32588509093 0x1e7e3cf87d8976b 0x20c641086531061 0x2ede3e8864b0fb1)))) (q (q (q (w 0x259e5d989670eb1 0x2ece530864d1005 0x2ee6328864d1181 0x2ee442886491099) (w 0x2ef60dd87aa9777 0x2efe0e581c50f09 0x2f060e581dd0ef5 0x2f0e0e281bf0ef1)) (q (w 0x2f0c3bd81d10f35 0x2f161fd88a89787 0x2c5a276c4ed109d 0xa2c5814b178ed6) (w 0x13b43c14b038efe 0x7240ed877a89db 0x1d640e28754978f 0x15dc4234bc7978e))) (q (q (w 0x7cc15c83dc9793 0x2f361cc888a9797 0x254a424cbb51091 0x165c2884bcf8e96) (w 0x201e54f88a7100e 0x22c645886531095 0x2caa459c2251165 0x2eac4604bd18b82)) (q (w 0x212445b48899112 0xe745e548b7976a 0x15be2b784d69183 0x118a28ac3f10a29) (w 0x7cc1ee4463815e 0x2c5a24bab8716 0x7cc0c94b45801e 0x2f2e23387d283e7)))))) (q (q (q (q (q (w 0x1e0c32981ab0f21 0x2f56324880297a7 0xf725c9c7ad1725 0x29da5ebc38b03de) (w 0x840534bd982ce 0x212632b8848814f 0x25d2509c1091425 0xe5c5cc4975861e)) (q (w 0x2ebe1c68bae9733 0x122a459c08b1165 0x2b1c4be448b87e6 0x154e2a98b2c92fb) (w 0x16fa315c2250c55 0x7b45c045558aaa 0x279e10489e68b7f 0x2a4a2e8c2270ba1))) (q (q (w 0xaf42e84ac78c3a 0x2cb623484568ba3 0x1d825c0c28b1335 0x1e0a5edc7730ca2) (w 0x2f7e3ca8bdd8ca2 0x2f863c886530f05 0x1dea5f1c1c10ead 0x6e43db4a27944e)) (q (w 0x6e43d84be58fb2 0xe641ee4be78fa6 0x289c0dc8be297d3 0x14fc28188de97c7) (w 0x250e4a1854097d7 0x211a5f6caf10a7d 0x11ac5b54bef8ae2 0x2fce34a886897e3)))) (q (q (q (w 0x177e2ef88e111dd 0x20fe41f84e11081 0x207a470c085102d 0x2ef43e4481f89c2) (w 0x1e4a4b3c9670ed2 0x6e43d54bbd97ce 0x29044eb8a5c97cf 0x126428c4bf58932)) (q (w 0x1e540dc87b297ef 0x11cc4eb853e97f3 0x2fee0a7895e88e7 0x289c3cd81cd0eb1) (w 0x2bbc3e04a2797c6 0x2984328888a95df 0x2ff6328884697c7 0x2ffe42086511125))) (q (q (w 0x22e4600c6511095 0x3016328884e9807 0x15fc41f4c07917e 0x15fe5ff8c0709c2) (w 0x223a41fc83f109d 0x302e4208c098ca6 0x1462606c2bf07b9 0x83c5994c0f886a)) (q (w 0x2efc5e087c29667 0x76e0ed87629823 0x62e05b818b0165 0x304e41d81dd0f05) (w 0x6260ac49f0a35 0x2e8c4334c178776 0x306e32888629833 0x217a0edc1db0f09))))) (q (q (q (q (w 0x7b409e4c1d8ca6 0x1f0a610c0e1183f 0x169c3354b9f973e 0x147e13b851e9847) (w 0x1e6a612c4910c11 0x2e7c613c1d70396 0x21740e587ce973f 0x1fa40e586c69853)) (q (w 0x30b602280b29857 0x2c251eca3d07e9 0xa1c3154c2f8102 0x18ba618cbd11352) (w 0x83c10e82111352 0xa1c5e84c338426 0x30b43ca4c359352 0x19345ca4c2d8ee6))) (q (q (w 0x24f42628adb95b6 0xefc00c4b958e12 0x30e62428a0c986f 0x30ee06b80d90c19) (w 0x30f60ef81dd0ea9 0x20ea370c1d70dc1 0x7543b14c1b9836 0x2cfa0eacb8b0f4a)) (q (w 0x18746124b3f9416 0x309621985189717 0x16f261fc4b5027d 0x15742f545bd82ca) (w 0x5b428e455b8ab6 0x126c4db4c418866 0x30966128a0c936f 0x1a3a607cc0f1419)))) (q (q (q (w 0x74c3aa468f92ea 0x275c24c8a4092eb 0x310e277893306ca 0x1d5a3a0c3f10e81) (w 0x1de2622c1cf03b2 0x86c599497592ea 0x28a44624b338426 0x311e27c853e9453)) (q (w 0x3aa624c1e70a7d 0xc0c0764c4b819e 0x25d2626c13f028a 0x73c3d14975988a) (w 0x25244114c458f06 0xb401484d4989f 0x71c0de875698a3 0x3cc19780828eaf))) (q (q (w 0x20ec3c18761055a 0x6dc0fb81f103ea 0x1e2c45187c88107 0x72c42f48a3978e) (w 0x1f463e8888f911e 0x1e943c281b90f85 0x314e0e18778978f 0x31565b180f311a5)) (q (w 0x1da262bc61b0df5 0x30f661e878b03b2 0xc7262cc3b10031 0x6f462940d381a6) (w 0x296623c8a58863b 0x1f2247ec40311f9 0x2e7c42b87ab037a 0x24c649881a298a7)))))))) (q (q (q (q (q (q (q (w 0x316e0708105027d 0x215a62ec5c115f9 0x26220edcc3d03b6 0xf4262fc2e91212) (w 0x73c3cd4c618eba 0xc765e3831d0ef6 0x219a5e3c46b0d01 0x2982631c7b7037a)) (q (w 0x180a15ec2bd0586 0x90c2bc46038476 0xd1c5eb4c65880e 0x319e096818e97af) (w 0x236604282ad11b1 0x314a634c3b71009 0x74c3ac4c6b8772 0x72c3eb4c6d8f36))) (q (q (w 0x72c3df4c6f912a 0x17043354c719052 0x2f3e5a18bce98e7 0x200263ac57b06f1) (w 0x1d5c6364801866a 0x20411682a48eaf 0xf440d38315054e 0x31b636986850d82)) (q (w 0x1f5231dc63b13b9 0x24cc0904c778766 0x18f434787be8243 0x1a3e39684c48c7b) (w 0x116a18cc3191211 0x482396c6ff1246 0x132a48cc6171232 0x842144c799272)))) (q (q (q (w 0xebc0294c7b805a 0x31fe04281a698fb 0x320604282ad1229 0x218a1a7c305069d) (w 0x248429c4c838766 0x27cc46881a4990b 0x111c1fa48d1829e 0x321e213864693e7)) (q (w 0x191c32185910079 0xc9c1da82ee807b 0x257453842ef8c86 0x1d4e3a983d0864f) (w 0x264a538c2b70ee5 0x17da257c4af017a 0x8f611e858b0676 0xa3e1b6828f0839))) (q (q (w 0x68a129c2530aa5 0x2f60788127017a 0x1f54078c3bf1035 0x26f4445433b8396) (w 0x154e1ce8399030e 0x222a2fbc33b1905 0x39405788c1057e 0x222a095c12b025a)) (q (w 0x4ac0cc412d8682 0x15dc2ef88aa9327 0x12dc3148af10b72 0x58c178830d0c1e) (w 0x51c45f84d90e3e 0x22e4445834114aa 0x154c15382c5057e 0x1ecc0c1807700ea))))) (q (q (q (q (w 0x4b61a3812c85e3 0x264c03a82f107ba 0xbc01180310aa6 0x58436e80290216) (w 0x1dcc3ca886301a2 0xe845dd42f18f66 0x4b45d5830d87ba 0x7ca314c0750aa7)) (q (w 0xafc44580e50732 0x7ce3d980750c52 0xe6444582bf1625 0x7cc095818f073a) (w 0x39436b412b8f66 0x154c05182bf1116 0xe7463388c08147 0xbc409580a300ea))) (q (q (w 0x6fc3ca87730f66 0x17dc3ea81c50392 0x28e19d8863036e 0x4ae03a839d0329) (w 0x222c15f8bd70619 0x7ce095812d01ca 0x4f40c780451799 0x7ce095812d03e6)) (q (w 0x3940c68c0d1115 0x2fa444542f1825a 0xbc409e80450156 0x1ecc095812d03e6) (w 0x1f540e481bf0ee6 0xcec43181b70766 0x2ac09e412b8146 0x7ce0c3818307ba)))) (q (q (q (w 0x17c36e80931035 0x66409880e1015e 0xae403a839d1182 0x6145c3888a85e3) (w 0x662186c12d0732 0xf7415f888b01ca 0xbc409681f3061a 0x7240df87730f66)) (q (w 0x28c19d8863036e 0xcec4318c770256 0x1e540e28c768147 0x28e19d88630146) (w 0x2752095cb1b1775 0x2b14258812b0742 0x28c44981b70a7e 0x224c0db8541113e))) (q (q (w 0x70463b412d8146 0x4b63ca812d0ee6 0x4b60968bf918ed 0xbc60518a731125) (w 0xbc44f485030a7d 0x28c44981b7113e 0xeb45dd42f1825a 0x142c56e8a1a861b)) (q (w 0x5ec2a0853f09ba 0x224c0db830d05e2 0x4b6096889f0146 0x2e2178c7dd1111) (w 0x5ea099c1910266 0xc360518893113e 0x3941dc89431775 0x71c3ea844d0322)))))) (q (q (q (q (q (w 0xc343b981d30f66 0x140c44f8a1b13da 0x224c0db853f0a16 0x150409688630146) (w 0x5640518893036e 0x71c3ea81d30f66 0x4b4431830d0ee6 0x12c40ac851a861b)) (q (w 0x1ecc29f8541158a 0x7640e787d50ee6 0x218c18687950386 0x6dc0518893025a) (w 0x200443140a3913e 0x22141b883a11406 0x13bc3348795117e 0x4b625b85030a02))) (q (q (w 0x28c50184d71109 0x90c455430d81de 0xe444280350dde 0x2564186879511ca) (w 0x1c2407783f70d0a 0x14e44788a310e2a 0x169423380810032 0x2a943b9812d1126)) (q (w 0x1b743ea89af1172 0x10ac0a481590576 0x146428d8b1b02ba 0xfc426c80a3113e) (w 0x4b6258812b096e 0x1f2186cb3d06f1 0xcee0cb819303c2 0x154e44f80cf0e75)))) (q (q (q (w 0x22fc57984671909 0x275c24387951126 0x17de26c889f11ca 0x25ac41a899d1031) (w 0xfec342893d1156 0x14e451887150e12 0x109445c84670032 0x10c41fa853d0832)) (q (w 0x1364051889f0576 0x9f433546298856 0xdbc0cb83b70512 0x58c25080db019e) (w 0x4b431483971636 0x224c44280f10faa 0x2eec1db881a81b7 0x69a06dc0db04fb))) (q (q (w 0x233451a42898d0a 0x1e5407a8ab1098e 0x12142508a1b0176 0x227c0958bb905e2) (w 0x5c405187fb10e6 0x3c43ea812d09b2 0x22fa095c0db110a 0x2d1c45c8a1d0c76)) (q (w 0x236c49186c908ae 0x31fc34d869d0d32 0x1dcc26c889f010a 0x1ac44f042f181ea) (w 0x1a6c34c88db0d92 0xbc43ca4629866a 0x7d40fb81f110c6 0x221406d812b0a82))))) (q (q (q (q (w 0x10ac07887d50146 0x36e096889f1196 0x275c27b844715e1 0x3194186412b913e) (w 0x169c00c86dd1172 0x10dc28d849b0a7a 0x136405181a30292 0x111c2dc812b1126)) (q (w 0x1b2455b42f1913e 0xc3634d869911b6 0x18ee41a83bb1035 0xcd418682f101e6) (w 0x3c43ea84d90146 0x111c4728795117e 0xbc606d889f15e2 0x4a400b8051095d))) (q (q (w 0x1a4c48381a3024e 0x11943a384410d0a 0xccc079863711d6 0xebc33488350c1e) (w 0x1e5417888630742 0x111c1fa88e5081e 0x227444f88bf15e2 0x136405187fb10e6)) (q (w 0x224c07887d5025a 0xaea078c0db0256 0x111c33583970862 0x36c44f80f1090e) (w 0x2d3c5dd40db84fa 0x4ae06d8b4e81e3 0x23aa13ec3b11035 0x17dc2338371136a)))) (q (q (q (w 0x1e5444988bf066a 0x23944eb84871172 0xbc626c889f0a7a 0xe8c445860306c9) (w 0xfac515854d0fee 0x218c0d5881b05e2 0x146438284cd04fa 0x36c078812b0576)) (q (w 0x3c6051889f025a 0x65c1b782fd0aa5 0x2d3c258805d00d2 0x57c1cb8c411636) (w 0x3c458c88890576 0x119c29d889280d3 0x256c22c40f188ba 0x1e12095c4670a72))) (q (q (w 0x23ec22b412d8382 0x12be63c81a885e3 0x11c4245858b1479 0x16d22a9c3eb07e2) (w 0x2b54265458b8b2a 0x1afc4918a5308a6 0x257453d45958d7a 0x146c215814908a6)) (q (w 0xd144cd45b58a32 0x1d7462745f7869a 0x1af60c083a68d63 0x14fa36bc1f50a7d) (w 0x52452d471f83c6 0x1cee28c851b0856 0x248c2658ad508b5 0x40c34d869d126e))))))) (q (q (q (q (q (q (w 0x524548475d88ee 0x1f7628c851b0856 0x3da3f5c5c10fd5 0x16f41fa40f78b9e) (w 0x87424b84bc8b7b 0x70c62a4307860e 0x22260e18a029003 0x1bc40d484c308b5)) (q (w 0x1ea41dc87c68987 0xeb463e48fb9706 0x247247dc8fb10aa 0x4fa483c03f0216) (w 0x2e405b81830052 0x3840c8491d8072 0x256e1808b309287 0x191a1a1c3431739))) (q (q (w 0x92a1a7c63f069e 0x5a4487495d8056 0x25ae259851a82d3 0x29624c9c163121d) (w 0x16e41e2499d8a12 0x7c45f543c58c1e 0x26f61ca8ae4936b 0xda630083690a35)) (q (w 0x203250ec431169d 0x2172029c053076e 0x137c36f480d8b02 0x269c4174a3589b6) (w 0x2a7459349a7906e 0x2e3c26283e70912 0x1c243298959127a 0x662244c3fb0a72)))) (q (q (q (w 0x13d462140ab8156 0x234e46983cc947b 0x217e3d781bd10bd 0x295642783311075) (w 0xb2610d82190591 0x20d43ea80a308ed 0x2a765df885694b3 0x25f610f85cf12f9)) (q (w 0x1232474c8e90f29 0x2a9626484cb094a 0x14624b5c96b135d 0xcac5474ab7899a) (w 0x22412f89e70cea 0x21cc52c8a7b010e 0x1f5405187fb113a 0x29c212fc835186e))) (q (q (w 0x15ec0a48abd14be 0x183c25986350a36 0x30dc3ea80a3135e 0x1b3446d86c90d32) (w 0x2b8c2a687ea8fab 0x1fae62e85c1113e 0xf2252cc1030995 0x21f2538c3a103ee)) (q (w 0xf664f6850707b2 0x206c15889b91115 0x243416a82610b82 0x206a43ec2bb1776) (w 0xa1c39d8081054a 0x2b5c56c888b0966 0x2e442b6866b135e 0x170405187eb0bda))))) (q (q (q (q (w 0x2b5c5f14abd88ba 0x2ee440d82b50562 0x266a56ac2bb109a 0x26a46188ad115ae) (w 0x2b543f58b91157a 0x2bbc4268bb9113e 0x21f643e82bb186e 0x20d419887d50799)) (q (w 0x19ac1fa83bb06e2 0x1fac62e88bf1862 0x9f443180a3113e 0x21f42a68a2b0b82) (w 0x1f564268bb90576 0x1f54142829917a1 0x2ee443e854d1352 0x68a142c2bb109a))) (q (q (w 0xcb438dc0870e36 0x115c1ab837506e6 0x1a144ac83cf07a2 0x178439c872f0da6) (w 0x22fc1868a228fab 0x2774079832f0f66 0x3c43ca81f509b2 0x2d1c449817b0a82)) (q (w 0x1f5422e830d88ce 0x16c441a842b0b72 0x206c14c83bb0b6e 0x227443987fb054e) (w 0x30dc57780a3113e 0xa1445c827d10c6 0x21345dc82bb1456 0x28c44f830c8fd7)))) (q (q (q (w 0x13ec559430d9772 0xd7c1fb8885062a 0x2cf422983fb0ac6 0x15cc35c89591156) (w 0x1a041e8857b0d92 0x2f8a2b1c0a3113e 0xd7c38586470b2e 0xcc43ca88bf131a)) (q (w 0xa742b18329065e 0x1f542dc85b104da 0x227c44e88730ff6 0xaec51582851172) (w 0x206c1dd88351772 0x30dc577827d10c6 0x6922b1c84d0146 0xdd41b9832d0e36))) (q (q (w 0x1a141e783d106ae 0x16e42f087390da6 0xc342b1842b0b5e 0x1fec40d83bb106a) (w 0x2bbc051889d10e6 0x22e413e8863186e 0x2ee415d8a2b050a 0x12cc50a432d909a)) (q (w 0x62c01d80490432 0x26e433283a717c6 0x9f42d882a10cd6 0x2a9c28f87eb1456) (w 0x15ce4268bb90576 0xec059817f016d 0x147440a816f0dba 0x22aa0bfc7eb186e)))))) (q (q (q (q (q (w 0xfd447e833111d2 0x189c4dd88bf1642 0x1b5c58e88930c4a 0x20540b786dd00d2) (w 0x5fc445851d0a32 0x227c2d5829d0542 0x9f443180a3186e 0x147c51582851172)) (q (w 0xaec55383bb106a 0x5fe2b9884d1772 0x24c41ac83571365 0xfd22b9c0f3065e) (w 0x964023888b1322 0x15cc3ca81ed016e 0x28c44f82a5045a 0x9661dd88351772))) (q (q (w 0x146c12f849b1109 0x1bcc0ae86850d82 0x20404984570dba 0x1c5a12cc3bb04b2) (w 0x9241fa859f0b06 0x11c445870b041a 0x30b409c8137004a 0x20415280b50166)) (q (w 0x53c400879514b6 0x227c3d9897100fe 0x2a9c28f87eb0146 0xc340bf85b70856) (w 0x2ee451583bb106a 0x1dcc4268c3715de 0xcb440d82bb055a 0x9f443182851172)))) (q (q (q (w 0x5fc2db842b04b2 0x147c41a830d154e 0xaac3b9881b0776 0x2bbc19682ad0552) (w 0x22e413e8863186e 0x2ee415d8a2b050a 0x146a012c7eb109a 0x296c36e81490d42)) (q (w 0x20405280a90126 0x97a023c45d0146 0x40c2ca86f30d0a 0x25a444283fb0dde) (w 0x15c44558047054a 0x224c23f85e5082e 0x117445c80db0dae 0xc5a023c42b061e))) (q (q (w 0x22141fd81030b2a 0x107c2b889691156 0x11fc2f2822d082e 0x2240bd82a513ce) (w 0x296c3ca8081010e 0x1ecc4b8814f1002 0x227c44e8873008e 0x2ee45158aef0146)) (q (w 0xaa428f87eb109a 0x158c15687730556 0x22e4012845d0856 0xaec2d88863050a) (w 0x30dc13e830f0782 0x3cc4cc89b2808f 0x17dc1e687950d92 0x108c56c82670652))))) (q (q (q (q (w 0x1b5c23f83ed0842 0xdc45f183a701b6 0x16ac14e866b1372 0x158c1568773008e) (w 0x2bbc051889f0856 0x28ac14288b910c6 0x147c012845d0fd6 0x9f418783c1154e)) (q (w 0x21345dc82bb186e 0xcbc4f28800808f 0x23f407787950346 0x105c2118705006a) (w 0x524051889f07da 0x283c23f407f8a3a 0x5bc36e806900fe 0x2bbc426851d102a))) (q (q (w 0xa1413e8863186e 0x11c2db829d0542 0x30dc18783c10a3e 0x2ee415d8a2b04fa) (w 0x9631d8025109a 0x19e41ad86b3040d 0x21c04480fb13ce 0x1a6436181a50346)) (q (w 0x15b413682a4808f 0x1c2c33e86471116 0xca419884d9117e 0x1b2438483cd0a72) (w 0x5ec4498467008e 0x21cc3fd88010f2a 0x1534051889f113a 0xaac15482a71036)))) (q (q (q (w 0x1b72023c2ad0ee6 0x2c640ae85a9019a 0x11c1b889710cd6 0xaec5dc86530292) (w 0xeec41a80250a9a 0x218c14288b91036 0x213461b8aef04fa 0x169c28e407f854e)) (q (w 0x21345dc83710cd6 0x2f8a052c0250576 0x169c15289b90476 0x1ecc0d5851d0b5a) (w 0x1fc0528047029e 0x153415d8bb90ca6 0x206c1dd8835004a 0x9f443182851172))) (q (q (w 0xa9c4268c3715de 0x1d742c686b6808f 0x125c44283f515b2 0x147428d85a70936) (w 0x27dc2a680a3113e 0xeec41a82bb1772 0x24c10982a30102 0xab43b98047011e)) (q (w 0x218c14288b91036 0x213461b8aef04fa 0x1044292407f804a 0x119c29b853908b2) (w 0x5ec195889308da 0x1b243848795079a 0x1a7434c88011246 0x5740d287b312e2))))))))) (q (q (q (q (q (q (q (q (w 0x24c109807f0292 0x1dcc0238081011e 0x227443987fb055a 0xeec41a8025113e) (w 0x218c14288b91036 0x28c61b8aef04fa 0x134c52088e4808f 0x1e5434c8a7b110a)) (q (w 0x25c41e788010d92 0x227c0ae80d101b2 0x206c1dd88350576 0x30dc577827d10c6) (w 0x1fe0a480470146 0x12ac22184150dbd 0x14dc2f085e311da 0x19ec0bd889308ce))) (q (q (w 0x21c04480fb0ee6 0x247c0d281a314be 0x1b443ca86991306 0xf3c40086c90d9e) (w 0x227c44e88730ff6 0x3bc0d140a98146 0x26ec39c83cb0d0a 0x1b7407885190bc2)) (q (w 0x58403485b90b4e 0xdc44b886690cd6 0x2ee40a4807f0152 0x20d4012854d0576) (w 0xa1445c881b0776 0x30dc577827d10c6 0x1fe023884d0146 0xfdc5f1823b0aed)))) (q (q (q (w 0x178c22989b90af6 0x1474078842b0b4e 0x260c3d981ab00d2 0x1b24367814f12b2) (w 0x1fc05283cf0152 0x206c1dd8835008e 0xa1445c80250a9a 0x2bbc15d827d10c6)) (q (w 0x213461b80a31772 0x11e17885e0804b 0x1aaa034c4451651 0x285c263407f81a2) (w 0xaec4d78a10814b 0x2a62598669072e 0x2b7a059c0410285 0x18a444440b583da))) (q (q (w 0x284423f40cd8386 0xb54130890c81b7 0x13b419a88ea81e3 0x3a45c2413797be) (w 0x20ec5f188ed0c4e 0x2f6c00c83b10566 0x11c39b8085123e 0x146421584670bc2)) (q (w 0x212c2e485b9054e 0x2894023c2bb0b82 0x1f2074c15915de 0x12d40cb8193015a) (w 0xaec2e480e90a36 0x19ac1f880250ca2 0x170406d853a815b 0x2ffc334866b096e))))) (q (q (q (q (w 0x2b615d83f1015a 0xa92074c8451491 0x6409cc0930472 0x2bbc2bf855117b6) (w 0x5642d58bff14d2 0x2f8c5088149124a 0x189c25b851b0a32 0x17042e484b30c46)) (q (w 0x2b433586690576 0x9432882bb01d2 0xfec47c8846815b 0x2ffc233894707ee) (w 0x169c4fe86b50afe 0x12c424780a90856 0x211428d851d090a 0x2a615d85c11096))) (q (q (w 0x11fc5ed803b0171 0xfc429780470aa2 0x2f7a023c2bb0b82 0x286c35a8c07019a) (w 0x11c5ff89d713ba 0x211428b84bd09b2 0x2bbc492814907e2 0x4fa023c0a902b2)) (q (w 0x27fc5ef80ef007e 0x15fc5ff81cb1562 0x123c29f89fd0d6a 0x11c28c84850962) (w 0x6140c0818715de 0x2a40a4892502b2 0x2e6432b89170cc6 0x2a62598664808f)))) (q (q (q (w 0xca419a814717bd 0x33625e860f1252 0x212c23f8c2f0b49 0x2f6c01d80cd0a7a) (w 0xaec1f888450aa2 0x15fa01dc1cb0a5e 0x14bc01d84d914d2 0xee28c842b180e)) (q (w 0x2a401d8bed17fd 0x6140c0818715de 0xdc40a4892502b2 0xd7c5cc8657122e) (w 0xee1f88845008e 0x11c01d80a90a35 0xee0128651015a 0x994131810d0279))) (q (q (w 0x2004203857717be 0x8e451588210a9a 0x16cc577827b0776 0x5640c281810e0a) (w 0x27dc2188149124a 0x2e6401d83f50b8e 0x2b41b883a5122e 0x194442282bb0cae)) (q (w 0x145c2d9403b804a 0x44c1dd84d704f6 0x100c5ef88011042 0xfac42282bb11fa) (w 0x317423140478292 0xfec14c82a10b6a 0x153442388210b62 0x2b6400c86030776)))))) (q (q (q (q (q (w 0x72c02183ed0576 0x2a657789ed17fe 0x17a4056c13f17bd 0x2a41fb80310832) (w 0xfb402386b50942 0x2ffc57780430292 0x20045ef404393da 0x61c02140479042)) (q (w 0x5640ae81850302 0xaec01d81ab124a 0x2e6432b891706e2 0x2082021c0250ca2) (w 0xeec02340a99002 0x211400484a111fa 0x2b2023c3ed07d6 0x62c410841f1002))) (q (q (w 0x119c52d80810776 0x1241598c5d1096 0x86406a80cf0522 0xfb41f58019008e) (w 0x10ac28d8b9906e2 0x72c15d80430a3a 0x245c01d89ed17fe 0x12601286510cae)) (q (w 0xbba054c3bb0151 0x208426c8237067a 0x2b624288011562 0x2f7c025898d1399) (w 0x126c06a86b5015a 0x2b6400c80470432 0x211402481b70312 0xdc401d83ed07d6)))) (q (q (q (w 0x146c5cc8657122e 0x11e01286510086 0x128406a80cf0285 0x12c4c6834d1222) (w 0x1262cb83ed07d6 0x1a6416b88cd034d 0x3cc19786c91366 0x12e0e1865116c6)) (q (w 0x212c05d88cd0b49 0x13ec1b18bff0942 0x208453a84d90a0e 0x1245ef81c30096) (w 0x211415d8ad90b2e 0xfb432887e3107a 0x2bcc49088ec815b 0x3366038bdf09da))) (q (q (w 0x21143f288fd0941 0x11a067c3ed07d6 0xdc401d8171015a 0x146c5cc8657122e) (w 0x1944021851d0856 0x30dc5774043804a 0xcea021c043008f 0x119c09b40ad82b2)) (q (w 0x65c0c9807d03da 0x2b457781cb180e 0x3a609b8c0681ab 0x307a021c0430cd5) (w 0x15444788bdb01de 0x15fc08681428227 0x104089413789b2 0x2494020813708ce))))) (q (q (q (q (w 0x14bc0e580d50292 0x3561f580ad15de 0x2f22089c1f113d9 0xc401785df084a) (w 0x24940f981371312 0x1640cc82a70156 0x20ec0f783dd0326 0x6ac0898bff01aa)) (q (w 0xaec2e0884b0b72 0x198c30780250ca2 0xc2c1828c070086 0x2ae01d83ed0c5a) (w 0x316441d846701d1 0x17044258bdf038a 0x2bbc30780250ca2 0x198c316830b015a))) (q (q (w 0xaec1f681ab0086 0x356055803b07d6 0xcd41e8814916dd 0x1f441d82ad032e) (w 0x7d40db81f717b6 0x2f7c06a8bff13da 0xc2c0568aef0156 0x6ac1f58c070c5a)) (q (w 0x1704425803b07da 0x198c01286510576 0x20c410407d8086 0x27740f18a7515de) (w 0x165c1f5884513da 0x19fc16883128157 0x68c400869b070e 0x1f9206ac0f30ca2)))) (q (q (q (w 0x147424d85ab0272 0x6406a81490a36 0x20ec10187530552 0x191c194834904ba) (w 0x1f8c421865702e2 0x66c12685c11096 0x194453a8821038a 0xfec30a884681d3)) (q (w 0x1ad4382836b0b4e 0x2f7c2cb80e9026f 0x2f8c0558bff08ce 0x1f41f681ab0c4a) (w 0x1704425803b0cc6 0x9432882bb0086 0x169c1fd8bee81d3 0x106435a870506d6))) (q (q (w 0x119c074817f89f6 0x2f8c0558bff0b2e 0x1f41f681ab0c4a 0xaec02185c11096) (w 0x2f7c01286510076 0x64c24d80ea81d3 0xaa406a81490a36 0xca41a4883b0ea6)) (q (w 0x210c32b81710c8e 0x20840e2824d0fc6 0x2f8c09b865114ea 0x170442584670356) (w 0x5fc5ef86510576 0x2ffc233859701d2 0x6ac3128be30156 0xec331807d07da))))))) (q (q (q (q (q (q (w 0xaec02185c11096 0x2ae5ef80250ca2 0x5640568c4b0a35 0x6ac1f580ab15de) (w 0x198c15d803b07da 0x2ae03e86250086 0x165c055898d0cc1 0x211403e862517c6)) (q (w 0xaec01d81ab07d6 0x19a403ec0250ca2 0x2b61f588fc8157 0xaa4198832b04a5) (w 0x1bbc51c83cf079a 0x1a644c189230d92 0x1c1453d842b0d3a 0x241c41080ad0d6a))) (q (q (w 0x52449281850302 0x103c1f687e3108a 0x2ffc0e58b9906e2 0x35632b89170226) (w 0x15f41fb8575108d 0x119c1bc8a310af6 0x15fc24d80ce81d3 0x169c603801901d2)) (q (w 0x146c28e80490856 0x44c5ff81cb01aa 0x195c05589171732 0x212c2dc803b108a) (w 0x194415d80430b82 0x11042964049804a 0x13b425c80cd0c26 0x236c328883d1086)))) (q (q (q (w 0x301c19a83cd0d9a 0x292a055cbdf0386 0x13d45ed853b055a 0x2ac5ff89ed03ea) (w 0xcd41e686cf1306 0x103c0b889fb180e 0x2082055cbdf0386 0x1a641dd8a030096)) (q (w 0x20f41e786c90032 0x12e32881c30fc6 0x1f8c41e88cd0151 0x136453a88208153) (w 0x301c2638b630b2e 0x1a6431489370d92 0x121405481a70d36 0x86449280bb0a36))) (q (q (w 0x12c15380190272 0x179c2d58c8117b6 0x70c05586b50e0a 0x5c41b889171732) (w 0x16e401d83ed0cae 0xaec02185c11096 0x66c03e80250ca2 0x1f4334804917be)) (q (w 0xcbc531403b808e 0x11e0ad818e8087 0x1262fc85fb0e91 0x11da025c1f90171) (w 0x320203ec10318f2 0x70c54e40a9838e 0x2ae608878b0f92 0x1e64066c6490f29))))) (q (q (q (q (w 0x2a6c0fa887e819f 0x6dc05786fc81ab 0x211c32688ae81d3 0x5c62358458826f) (w 0x13220bfc0850ebd 0x626271818181f2 0x1e120c5c0d7041d 0x1b241e6886513c2)) (q (w 0x65e34d869911b6 0x1f0c3c28ab110a9 0xcfc4c680b283e7 0x80e27088ee8167) (w 0x50a103c2430ded 0x29bc15d420d990e 0x9662708534846f 0x14e212fc2b70be1))) (q (q (w 0x123c28d426189c2 0x2a3c2fd881884fb 0xa461fd875c850b 0x297a14ec5930be1) (w 0x2aba150c2ad150e 0x2e02151c36f076e 0x2143ba42bb8aba 0xb5e60e883a85a3)) (q (w 0x1ea42708c09107d 0x15bc2a542f18c62 0x552185c9ad0932 0x5c0b987e3107a) (w 0x4a4093835700a2 0x1a4c1e681a7017a 0x131c38186d30d0a 0x5e07a81c313fe)))) (q (q (q (w 0x182205ecc250425 0x14ea0aac61d092a 0x21020b9c4210a12 0xb5c44781cb0ca6) (w 0x1d84329876e861b 0xcb6567845a862f 0x1bfc3428923034a 0x29219dc4c50e06)) (q (w 0x29643c8c0b05e2 0x40c38186850351 0xc5c02980851032 0x24d45628bf7090a) (w 0x136441882371196 0x24cc48781490a7e 0x55411b435b916e 0x46c10c4387916e))) (q (q (w 0xcc416b8baf0237 0x2ec21e5c8b70652 0xe1c1ad840f986e 0x260448c435b982e) (w 0x112c2a385d507ea 0x25540aa89331416 0x55645b82370c2e 0xb5c208c3b31761)) (q (w 0xc5c0ef81c90887 0x2a4c231c47508af 0x125e22588b71266 0x262c0ee80c917c1) (w 0x6dc52183b305ae 0x1cf4242892a8943 0xf741948637141a 0xa542508bb1061a)))))) (q (q (q (q (q (w 0x187c33184630baa 0x14c27084970c1e 0xfd420f842316be 0x6dc11b844b0a8e) (w 0x24cc45a8c0b1062 0xd1c0644463916e 0x7145d783a117c2 0x302c45b81b7061a)) (q (w 0x107c211840f092f 0x19ac4dc893307ea 0x2ebc1a8440f916e 0x3bc09f8141008a) (w 0x18dc39e893d098e 0x28bc0b380ed0796 0x20c43a48be1116e 0x1145d743cb916a))) (q (q (w 0xf2c5d8830d092e 0x302c27088b7036e 0x22d4418874917c2 0xd1c0b3811a8797) (w 0xb5c5d88baf0742 0xf2c18b81df0392 0x143c242874917c2 0x146440a851d00a6)) (q (w 0x103c1f5844517ee 0x26e433586650c1e 0x22dc0db823708c6 0xe1c45a8c0b1062) (w 0x6dc1ad8c1702aa 0x1e8c32987ae8237 0xb5c0df841082ab 0xd1c1ee438783ae)))) (q (q (q (w 0x4c40cc43cb857e 0xae414a88c10096 0x19a430f83cb0e0e 0x22dc11b83a10cd6) (w 0x1dc03784368097 0x24404682c88263 0x2e405882b30586 0x2d7438380450262)) (q (w 0x2ec40ac8a2f0cbe 0x14bc0db804b061a 0xe1c0aa82370bae 0x110a025c457116e) (w 0x12c5f081dd038a 0x4c42a08c0a8263 0x147208dc1b70236 0xe5c0b1866b0546))) (q (q (w 0xa561c68c6a8263 0xa8e1dc83ad18a5 0x46c0db85410262 0x1f0c0dd87628593) (w 0x5ec186c7570f4a 0xa544998169063a 0x5a609881b7071a 0x19a4335861d0d11)) (q (w 0x5a44a782a313da 0xb240db82370262 0xeb408d41698236 0x219c0e58896852b) (w 0x122a151c88f0c96 0x7e41e542c987e2 0xe1e1f88ac683f3 0x4e211ec2c30479))))) (q (q (q (q (w 0x70c02141398566 0xb0e2ad859c8087 0x154a1c6c2230b15 0x6f446843cb87e6) (w 0x103e0f6891c87e7 0x36a183c309060d 0x11ac15040db87da 0x2b61f780ac8543)) (q (w 0x28f2184c1c711b1 0xfc406d43ef89ee 0x2ce08580b281b7 0x243a150c1c70541) (w 0xa8c0db823712a2 0xa5408d83b9176e 0x192c42f42a382d2 0x2edc151816318c6))) (q (q (w 0x46c0b482950772 0x135c203854a8237 0x14c0778499135a 0x305c11b8a7b0346) (w 0x29bc45b41698236 0x131c0638636852b 0xd1c1a0800a818f 0xfec042807c8547)) (q (w 0x85c41e86da8823 0xbcc22084ad0826 0x18e4102824f06aa 0xc4c29a82f50c6e) (w 0x1b04384873d062a 0x2942638703127a 0xa04270852f097e 0x22643298842814b)))) (q (q (q (w 0xf3405283d0842f 0xcc426387030da6 0x194c41e40a589c2 0x2ae4263435590de) (w 0xd6e1ad85408827 0x22c200bc4e7002d 0x104c26c8aeb0612 0x5c5f081fb062e)) (q (w 0x294605835b1266 0x46c11b8485092a 0x30dc5d88103052a 0xb5c60b88310662) (w 0x111450640a598b2 0x136417885190a76 0x26521adc4bf014a 0x14400e820505e6))) (q (q (w 0x1324140824f018a 0x11dc18a83131032 0x1b0449e83d114f6 0x1d1c39e86d30d0a) (w 0x183c1ad89290c6e 0x8dc19880a50c12 0xb5c1aa82170236 0x30dc5d8810318b2)) (q (w 0x22c200ecc171062 0x2ddc5ba8c0b155a 0xf345b1832917c2 0x1b4c384866906e2) (w 0x40c2638703127a 0x1c1a052c2370c2e 0x19a44aa83010526 0x29426c88a713fa)))))))) (q (q (q (q (q (q (w 0x185c304854b090a 0xb5c00e88b512a6 0x305c11b88311762 0x316461b82950236) (w 0x5f4076401d94de 0x3161f58a0c814b 0x1efa0d3c327034d 0x248412c42819362)) (q (w 0x14400d80c2864f 0x29ec5b08a8f06fa 0x1a1436083cd08ee 0x1264304401b8da6) (w 0x30e31b80518c1e 0x305c00e80530e7a 0x152c4d6435b846e 0x1ab418882350ac2))) (q (q (w 0x14c2f986a30cee 0xc4611b8c17003a 0xa9430f82bb0cd5 0x6424c830b0c12) (w 0x3fc0408311049a 0x68c0d280ef01f6 0xa9c1ad86990d72 0xf441b8837d0702)) (q (w 0x14c14a811b079a 0x3ee11b8c17003a 0x3ec36688db0185 0x8dc60b801d00a6) (w 0x5b40b582128187 0x26b407dc16914ee 0x210c17a87470d0a 0x305c00e80530186)))) (q (q (q (w 0x14449440c3846e 0x74029811b06ee 0x84a028c237182e 0x5b40b580ff880e) (w 0x68c0778a7709ae 0x183c31b87470d0a 0x12644d686090a96 0x46c02880c31042)) (q (w 0x8dc60b801d00a6 0x10cc06882128187 0x152c514851b0a32 0x12644d68b4b09a6) (w 0x14c4a882951716 0x93611b8c17003a 0x84a061c0c309b2 0x26b40b6816b02d2))) (q (q (w 0x1afc3f18a770d06 0x1f7c3fa89030ca6 0x14c0618209040a 0x30e11b8c17003a) (w 0x31044db8b250425 0x26b4126854b11ca 0x1ac419888310932 0x305c00e805312a2)) (q (w 0x8261e18631046e 0x135c0b684070d8d 0x8d20b6c49914ee 0x19dc35180030d5a) (w 0x1b0418a8313049e 0x5b2001c7cb0f72 0xc0778a7702d6 0x15842f983b90f7e))))) (q (q (q (q (w 0x135c0b280fe8007 0x3fe24c8bd914ee 0x93c09380bf0ced 0x42418a831317c2) (w 0x2ec43f180ff01de 0xf440018831042e 0xe0436986930d82 0x18dc494874706fa)) (q (w 0x152c26c860f00a2 0x12644d6824d0c12 0x74029811b0be6 0x8240618237182e) (w 0x84c0b3851a8007 0x152c07f8111021e 0x740298499135a 0x2f2028c237182e))) (q (q (w 0x2ec40aa81690bae 0x14c4d684991062 0x2f611b8c17003a 0x4c43cd80fb0f41) (w 0x18dc3a38685017a 0x93430484d90c1e 0x14c14a8499135a 0x82411b8c17003a)) (q (w 0x50a001c00300a2 0xd8428d405182fa 0x3144f9866a817b 0x12644a88b8b17ee) (w 0x8dc60b801d00a6 0x126405ec0bd052a 0x8dc60b801d00a6 0x2fc62c82d6817f)))) (q (q (q (w 0x2f445a40038006 0x14c14a84991226 0xc11b8c17003a 0x7402984991596) (w 0x2832001c237182e 0x237c23884b10a7a 0x1c3a00ec5411266 0x21453f40bd8736)) (q (w 0x193442040bf962e 0x138c51840c3912e 0x3ee6098840818b 0x3fe5e18be70f15) (w 0x4263c18335109d 0x1f5a087cc6f10c9 0x2954410411b8502 0x218419888ba824f))) (q (q (w 0xa4c4aa41319066 0xab43ac4169972e 0x414610416d8fa6 0x8264728c5a82fb) (w 0x214210bc2ad0ea5 0x8d64b787a3070a 0x16da126c3311365 0x1fa2127c5af0576)) (q (w 0x1f3a140c16702ca 0xe9a14ac82f0206 0xaee1808be30692 0x2f8a17ac96d1041) (w 0xc2e1148223044e 0x194143803b074d 0x27dc2d9866b1372 0x2eec11b84310b8e)))))) (q (q (q (q (q (w 0xa141df8aee8623 0x1c24360893d0032 0x3ec556832f0e2a 0x1ad45ff884b17be) (w 0x121c4ee853d131a 0x2eec11b883b0622 0x9432884d90616 0xea142cc1705ea)) (q (w 0xee5dd82371632 0x171c3358b350b65 0x316414243358862 0x1941d88334850b) (w 0x171c2d989f70622 0xc4611b84311776 0x2eec31282851621 0x172415d8642866b))) (q (q (w 0xfd41af8623138a 0xa141858bbb046e 0x2f8a1adc03b0622 0x15345dd82371546) (w 0x165c5f185c9104e 0x2eec11b835b0b1a 0x1724413435b866a 0x2eec11b833517c6)) (q (w 0x2ffc0bb8a2c86c3 0x2f6c364817b079a 0xc2449886b90e2a 0x1ad40818b6118da) (w 0xc2c2bb822d12d2 0x5ec5ff439b837a 0xc243798bdb1192 0x100435a810318da)))) (q (q (q (w 0x20ec0de839b07ee 0xefc1d88aef069e 0x9432887a30032 0xd6c601803b050a) (w 0x10ac185831106be 0x17241b085b3086a 0x8dc5dd833517c6 0x15342d8434f85ea)) (q (w 0x2f8c2e4834f06c2 0xca45dd8237066a 0xd6c1428647182e 0x85e2378216869f) (w 0x1940b783bf04f5 0x9ee2d588150a3a 0x86440a842b034d 0x2bbc040808f01e6))) (q (q (w 0x641df82a50272 0x23e5dd821717b6 0x11745ed82ad0e65 0x23c5ff853b08f2) (w 0x28c3288c44811f 0x9ec04740a38076 0x300c11b866b0b72 0xd6c1428a7505ea)) (q (w 0x2f7c12e82570652 0x87c15d89c507ea 0xc2c1888bbb0076 0xd341a48c1b0146) (w 0xa141ad8647069e 0x2bf44ec866a811f 0x23c04585c106be 0xc2c188803b066a))))) (w 0x45c2371776 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,460550267830307604527801688089),(12,174),(13,589388002770738417019819339684221330645021),(14,1139543211977154720),(15,8670987639222433071242),(18,16241868914),(25,1058472916629209118),(29,16241868957),(30,75264524628593670587252920),(33,2398324453952106733582),(35,56826413324833400558870668),(36,4464630027627306311705),(37,8634013077483413053473),(38,1049431081818857606),(39,9187573052623585460403),(40,534845713499545293796850974856),(41,14362787926),(44,76471494841104117466824848),(45,6494024117452704669832),(48,129207784038539),(52,7564079388915934544008),(53,16616688715103144019930474951534026758),(54,9335174031210683580598),(60,62871706577759590912499848),(62,26297162157928485549760526),(63,1237139),(65,557129238669591922963502260255),(69,16712089786),(76,53199119357155448965939336),(82,7822230223706865705106),(83,114910240563337),(84,4169256927621567135761),(85,1008911880251703329),(86,118210990121095),(89,616563055863014316976903454855),(90,65289410557456870878118033),(94,139104529948853),(95,6641602578040927420431),(96,56831271426894235268499945912483201058),(97,138553499009120),(98,29319661219452239766355993),(99,511841506800300719987525046715560516452374),(100,534854176828936409132123234440),(102,133051108532248),(103,138554706690072),(105,102266997989527),(106,1121521666641600657),(109,1080982672120619165),(110,64383048328715367900954771),(111,16980025523),(116,554655172533157426116802183201),(120,1139543212648169641),(123,139104395567261),(125,8265006138415116664865),(127,8264852999535111446559),(132,9150422813657874776121),(135,9150593972440189042721),(137,123708548292761),(139,963870386419859607),(140,963870386017198219),(141,9150449851754554531870),(143,139104396075125),(144,9335174031211086119112),(147,9150449853955188408377),(149,4169401058205423108110),(150,7084234306634415071249),(152,9150666030035837517881),(153,4401797920247394928487996469682316),(155,138553901662310),(170,128655343976476),(180,139104933011629),(182,8855148803290908991518),(184,1504264402646474766),(185,128108205777049),(189,125359426314385),(190,64986551913254707258335368),(191,819734300642762767),(192,12617969311017995788313),(196,12618009843414642122777),(197,806238351946498182),(203,5821665632541562634455208732065824),(213,139103992914077),(234,864776900026572833),(237,1008911879848984609),(249,4340911071914721138088384624066586),(252,869298093518168209),(256,9335137998014275797193),(257,113643491678320666228826199),(259,1040455772226838663),(260,564565645203929936007949082760),(262,75263602169775199091867796),(263,94018043199622),(264,98416089710726),(265,124804368777350),(266,626470506329868710195009781916),(268,92918531571846),(269,95117554827398),(270,99515601338502),(277,194621209395299),(281,9335137998015349522633),(282,1135009371148263485),(283,1982698),(286,8892371075658583056529),(288,138550948642846),(291,8523413684433464967302),(292,1035927981128999046),(293,1035927981531652230),(294,36572404390318332344270870),(295,1058470170803470504),(296,7302553858654636807934968194465862),(297,297137347494716231541116469282),(300,12987052816778924843040),(303,1085495067505189009),(304,12987052816778589241376),(308,117570471175457090184601610),(309,12027736550504451858438),(312,76473745650166571388731592),(313,9150422813659485626426),(314,9335137965575863779358),(318,14430150810),(319,9335174031210683621558),(320,864778550032515136),(321,65288746528717261354746001),(324,1950076232918024206),(327,1121528813870252205),(328,3800421122590466367502),(330,8486322015906839584791),(334,1121528812326486185),(336,4169450585154323169297),(337,8412584594056007590023),(350,8892168412026620747834),(352,963853886832238615),(353,9150670557827942711496),(356,1085496718383653069),(357,139104530112700),(360,1116971880478400527),(362,1139543212648169648),(363,128655746875456),(364,26296202859679909463449626),(365,9150548930945954291766),(367,1117024664621293736),(368,1117015863091470423),(369,8892398125847945208020),(370,133605830877331),(372,837769598330101906),(373,132506251952273),(374,1089971177462849682),(375,75263602214811197378969750),(376,8634085150472828559449),(378,133053390700598),(380,1657386792259026961),(387,7969952810479152873606),(388,4169256925422543880209),(390,864778000343892001),(392,16242024634),(395,128655343878160),(396,102266997989522),(398,864778000343957537),(399,75264598474127207284015278),(401,29319845686869884500394006),(402,1094498968695120058),(403,11843354684208932642848),(406,183623139680270),(411,65288746582760457151651976),(412,1121521114201645228),(413,26599578134324321804607502),(417,1121529913448865973),(426,15704997955),(433,1139543212648243401),(434,76473708765686172980248776),(436,134706483388595),(437,3579060207452397232153),(438,1121528814205984976),(444,4169450606599229603872),(445,7084252354570109820987),(451,1139544312495554773),(454,76473450479738445022986409),(456,1117015867252736089),(482,7627097208897392872371151748735037),(484,1139536065151336608),(485,76473708761182573151494313),(492,136904298799297),(500,15101263953),(503,1139539913442271447),(505,19647221500728248306376718),(508,436896997509955606),(510,76473708761182573084483798),(511,1486246156249423882),(518,1035946125889290383),(519,534852967607865303783185719431),(520,31133049957870934872547345),(521,5131749237812957813606754799583254),(525,1049465171511795922),(526,1121528813870252208),(535,13282196222757367775272),(548,111611974123661),(560,1860035030454779974),(562,36574286124867380446691360),(566,123616834470152191827386402),(569,8412728725739240947857),(570,1085492868750647441),(571,10551929453568162258958),(579,1121521666105204940),(580,155185875094005305429377068496044394020887),(582,1522279351851835410),(599,26297162157915291007500302),(609,1062238995113066030127984623630),(616,972895731307823254),(622,131955691233424),(626,9150449805020680085568),(632,9187577560622870315189),(650,9150593986187239162008),(655,129207784300683),(656,133605092835482),(658,123314123386407213708361757),(659,1121529913046376658),(661,12987070831177165439005),(664,132506251927697),(670,9335137998015148269772),(673,8412728725739174199456),(677,15705358563),(678,16242229475),(679,1090000867430719627),(682,307042076882487431396084695084),(683,1121528813870317752),(691,1612380482799722566),(704,13208413754460270772294),(706,6774587281134231325916529580097602),(716,1117024664621465800),(717,1080992019110232232),(718,74962293209726508034818248),(719,1117024664621220008),(721,851282596369686674),(733,1121523865061171353),(734,1026932878649581715),(735,1026944420635943057),(742,1008905284121591904),(744,1121528812594897041),(747,16308740243),(748,1135039063399170220),(756,3579060201952221806617),(762,36574286156395326617550880),(763,9187505471138766872729),(788,86749762154834328348262425),(789,9335169527061702738093),(790,1117027414004367540),(791,9298276039463032750258),(798,963870386419859479),(810,1837536825339363386),(812,37783396393906147640672288),(814,1139547061408899277),(819,75264524642109965081100456),(824,14351864145614343323654),(825,1008893738108371040),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(829,15089733908562725388294),(831,3449143),(833,3514655),(834,3547423),(835,3350793),(837,3481873),(838,3547409),(839,31435871780660690543067206),(840,3449113),(841,3547417),(842,188022327369750),(843,3416349),(844,3383583),(847,1085492869623111840),(849,14499591230488700059682),(850,1058458625931321514),(851,3187015),(852,3252579),(855,13577348635934461657136),(856,1116998272919207993),(860,3383607),(861,36574286156377732552261664),(862,58035413048530560877863067),(864,3547447),(866,13872496542763753201720),(867,711649014735487006),(873,3547457),(874,10551785325185745502233),(875,123709554925713),(876,13098692552888808996934),(879,15052993570294320398402),(880,47153494035810483368894497),(881,3187019),(883,1116972981198831736),(885,139104530301141),(887,12322934004627232448586),(888,3514703),(890,3187027),(891,127008761258150),(893,1121530463808970968),(894,1008911880251637793),(896,1121529913046130869),(904,9335174031210213744855),(905,8966176093294126874824),(908,623993417178057513059625566343),(911,123709554942109),(912,3449191),(913,3481959),(917,9335147008513407606986),(918,188571210792974),(922,299616552525258930575983132742),(925,945799904360652814),(927,614091710584585833374241325254),(928,16309371093),(929,73753441132027985081565363),(933,1026919683100868776),(934,11806208973589243494429),(935,116009685147786),(936,1013428126947156118),(941,8560329705972183711912),(947,129206173704365),(958,684627416971264024),(959,1094503917571096746),(974,102266796220470),(975,9298167906338033598497),(980,14362820694),(989,123615100291544634567647238),(990,139104529850525),(1000,8634085138376321482785),(1005,1139543210634641553),(1006,945794406802513934),(1008,819735405792378934),(1010,837749804301860922),(1012,864771402066083904),(1014,14315123807345938333762),(1016,1008886590141939808),(1019,139103993176252),(1022,819754099772031030),(1024,2398346975798534291481),(1025,1135006073687965820),(1027,5132066197314019215469570044534936),(1030,886434588447054839993682411584),(1031,100067302621214),(1032,1094503917571219669),(1033,12654903332112488210463),(1034,1654931),(1035,26599578080260235488075790),(1038,9335147005214604058805),(1039,127243907148985244444270679),(1048,128655344189494),(1055,9150593984536695742522),(1060,15704998013),(1085,1121523314298642585),(1088,9150404801458388541468),(1091,106394622792077815088644128),(1105,1008893188151312417),(1107,1139547611231617208),(1112,131957100331120),(1113,1139543762806513837),(1114,136355146842232),(1115,16913350842),(1120,869295894763380881),(1122,133605160050886),(1123,864786795631353905),(1124,1504264404458881094),(1125,1026940026280878283),(1127,3383655),(1129,19647258430245742634549270),(1130,9150621011627119288416),(1131,9150593972441799458873),(1133,3449209),(1134,3088705),(1135,1085492869623087264),(1136,26599578080260235488075793),(1137,1094503917638443206),(1138,1026940026482163865),(1139,76171292834334579537576138),(1144,29319698112917294823981078),(1145,71032730754029767500349595),(1146,129207784546474),(1147,8855148803293056737310),(1149,14362001441),(1151,1080963972637270070),(1152,138550679396406),(1154,118211527385238),(1156,837771247731761298),(1157,1581110),(1158,1139543212648366288),(1159,125359426371738),(1162,19647258394216945615552526),(1165,1581086),(1167,3514721),(1169,3481935),(1171,1134987379708313724),(1172,36574286084320138514333728),(1174,19647073926779507122053142),(1175,26296534923593984359268377),(1176,16926990787607296603275286),(1177,2072805),(1178,9335065930524431892640),(1179,3449175),(1180,2810143),(1181,26599578080260235488083990),(1182,3383639),(1183,3088727),(1184,1085495067505139857),(1185,5903665253401217884300),(1186,7896026205551691227270),(1187,3247018815225808371782),(1188,1116998270905163831),(1189,9150593984536427307062),(1190,73450914551760238665187532),(1192,16309330098),(1194,139104933011692),(1195,1094504467595583658),(1196,3383631),(1197,136904768463029),(1198,1035927981531652239),(1199,4169279430226541232145),(1200,138554572750960),(1201,2941271),(1202,1139543210836074669),(1203,1008893188419747873),(1205,1139543212648210586),(1209,1008921229120831632),(1210,702645114417717281),(1211,9298276039463033012434),(1212,98416425255046),(1213,1085494518957547689),(1214,9335169526511208628397),(1215,127008760782983),(1217,3481969),(1218,129206643695786),(1219,72846304000435343800713352),(1221,1116998273120780461),(1222,1121521666105114777),(1223,65289669010057027776749704),(1225,1026944422649266333),(1227,1693488165703065656),(1228,15237276345301798739990),(1230,123708548259985),(1231,8966135548799832473746),(1232,8966153565944704819334),(1233,129207784136843),(1234,8892393616199057277072),(1235,931005871429744064899861381174),(1237,16979501165),(1238,133605831139506),(1239,139104597450987),(1241,19647258430258388293386262),(1242,1085492869622636697),(1246,139104395681965),(1247,62870599741574576577020040),(1248,106394327382951212360319008),(1249,9297875170711779197052),(1251,8966135551548611543186),(1252,136905573990505),(1253,279807093713012228540345278546),(1255,118211594215559),(1256,972895731106144403),(1257,118211594494102),(1258,1139536064614637756),(1259,1026944424662982860),(1260,7084401006900703273116),(1261,68917073725762763497234582),(1262,1121521666642092236),(1263,8892357563211104788625),(1265,4103505916690493054526937070523963172245274690),(1268,1085492869623087313),(1269,136905573728361),(1270,15101141152),(1271,139104060383445),(1272,9150404794861318774800),(1274,133605160050838),(1275,15772262554),(1276,16309199002),(1278,136905573990569),(1279,26599578134303431016529942),(1280,1040450824424702118),(1281,10551929440923711389721),(1282,123708817023121),(1283,127007620407462),(1284,1099011915513651410),(1285,16980541613),(1286,15705194700),(1289,968361341193633816),(1290,14094147731),(1291,1544788004408262688),(1292,29319698144468883111936022),(1293,1026944424662892697),(1294,129206375112861),(1295,29319698112917294823981070),(1296,4169450606598088638534),(1297,10551803340134145040406),(1299,711654513233231905),(1301,139103993348301),(1302,1585329197751697440),(1303,13557293213),(1304,3579064711052293357600),(1305,16926990841650492131721238),(1306,123314123386405015691821122),(1307,36573216146123571549315086),(1308,1657386792527921249),(1309,26599578080272879938953242),(1311,1585333595798052896),(1312,15772303565),(1314,1540287703315832914),(1315,55616491349509745386070151),(1318,1094500067468443802),(1319,1121528813870399654),(1320,133605831123122),(1321,3514711),(1323,139104597401805),(1324,12617964804669589348383),(1325,2951812335760220307470),(1326,1035946675981140168),(1328,837768498281513018),(1330,138551350526011),(1331,138548129259536),(1332,118761685926023),(1333,118211594018951),(1334,1121529911972389045),(1335,187),(1336,1139536065151377565),(1337,15101198369),(1339,16309215386),(1340,15906521293),(1341,10551929453568162258970),(1342,837756402579759239),(1343,810742502202261534),(1344,133604756594787),(1345,1134986279256858705),(1346,864790096045736000),(1348,1040455773099180166),(1349,1094503917571063974),(1350,15772434571),(1352,2730433392477196206094),(1354,1035945574924869696),(1355,15906463915),(1356,123709018054801),(1357,123708816728209),(1359,1139547611231748280),(1360,1094503917638443174),(1362,103375628089502813068115986),(1364,1261651),(1365,679963),(1366,1585329197751664672),(1370,123159598211216),(1371,119311441674439),(1373,13557522591),(1375,8301958174457740894356),(1376,9335174031210683146397),(1377,435806883542358030672054009992),(1378,1026944424327389329),(1380,8892141388779454971934),(1382,129758144053387),(1384,1085496717980590253),(1385,8892141388778314014750),(1387,139104396075189),(1388,1139547061408858324),(1389,1135033562417520711),(1392,100957333674372041076719688),(1393,1121528814205984944),(1395,972895731106177177),(1396,139104060186781),(1397,1085492869623120084),(1398,70427898814747242860322966),(1399,133053390503966),(1402,1085494518957547718),(1403,8966203116541158547657),(1404,1040450275608436886),(1405,132506990485703),(1406,132506990485680),(1407,945858186933665938),(1408,623996742166823858302160109778),(1409,1094503917571096749),(1410,7084252339176946802713),(1411,1139544311555596466),(1412,1080969470195408960),(1413,64987622063119905343111321),(1414,1012735900393173226457181380626),(1415,103375628089503363965288518),(1418,1139544862318485692),(1420,15771869323),(1421,14094393501),(1423,132506923581645),(1424,9150666051479267508390),(1425,968389381894381703),(1427,12323911287394498347078),(1429,8707921672960638042284),(1430,1504255606821888014),(1431,1094503917571219657),(1433,9298240006262598221958),(1435,1094492920508293259),(1436,1121523315976298665),(1437,1466515),(1439,9335151485171711508636),(1440,6715326496793754263686),(1441,124806650757288),(1442,1026919682631073959),(1444,134156727894231),(1445,133605160050823),(1446,123615100178952994481725446),(1447,13557522589),(1448,1044962122311319761),(1449,136903225057464),(1450,8523413693229625057414),(1451,1612345298024849446),(1452,133605092581515),(1453,1103507265045233832),(1455,133605092892873),(1456,11437373169657520111647),(1458,16711983320),(1459,8855301948225745174700),(1460,9150688561780017922200),(1461,1504258906229702670),(1462,15975317252734481530905),(1464,16308986003),(1465,301758769300455438),(1468,9187573052624927580329),(1469,1085497267669303441),(1470,132506923409578),(1471,1026944423790117017),(1476,1396207697397170198),(1477,1139544310817661106),(1478,1121529912375025817),(1479,8376917447770183825685918350065698),(1480,9335137998015349260457),(1481,810742502202245148),(1482,106697001775934349064724562),(1483,139104933011644),(1485,41210449345230768672792641907717226632),(1487,864778000343506977),(1488,105565599457344),(1489,105565599539264),(1490,1026919682966642856),(1491,6862891410292029530143),(1492,151046518514938761147261861910),(1494,931005871798895159290219675704),(1496,128655343992862),(1497,1135009372759752872),(1498,16912957547),(1501,16913416378),(1502,8855148809893817745441),(1504,711652310518341665),(1505,711654513232846881),(1506,1080990361923018823),(1507,34155991619645371098333201),(1509,1080950778497736734),(1511,76473745663674068514472104),(1513,9334890265946017169432),(1514,1135006073687965811),(1516,133605092483211),(1518,102264782872600),(1519,133053390454808),(1520,128655343943704),(1522,9297870667660967288857),(1525,1085492869622661273),(1528,12322934004626560786446),(1529,188030850195478),(1530,73450914547256639574696136),(1531,16309215434),(1533,34154737214013565804191761),(1534,126456320385126),(1535,133055940870240),(1536,131953878524016),(1538,136351925076083),(1541,128657894359136),(1543,14094532747),(1546,16308715667),(1547,183),(1548,138551351525440),(1553,1139539913576374460),(1555,711654509541597217),(1556,8486367051903113371681),(1557,58034269170230913495998497),(1560,626472622208528154501192302766),(1561,74962367019223544285446278),(1562,76473450479738993235148974),(1563,159),(1564,15705145427),(1565,133605830647955),(1566,1008889889078911009),(1567,65289853522512868277403784),(1570,6862891440529069260833),(1571,123709487841433),(1572,123709554942105),(1574,534854175943384603354314457224),(1576,118761685377159),(1577,1008911880251736097),(1579,9187573055923462799541),(1580,193),(1582,1139543212648112304),(1583,4381461043096104420541146531512456),(1584,96723215973969593341706272),(1588,12550848566),(1590,8782716688776668839248514517295126),(1592,8264961087019841667105),(1593,139104396075196),(1594,8596691704486682099744),(1596,1292580927314640918),(1597,8560262142083443318919),(1599,1288047087694561297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x902047c79d1071 0x214051c019077e 0x11ec4a08bb28273 0x69e2c883ed0ba2) (w 0x85e09b8adb0d1d 0x256c2cd881d04fd 0x152c3a1427b8442 0x1da2142c08b0006)) (q (w 0x7543d5885703a6 0xaee08187a883ab 0x1e0a185c425114d 0x90219ac7990c9a) (w 0x1934421434f877a 0x159409b435b914a 0xd7e45b85450a92 0xcd407d81dd14c9))) (q (q (w 0x1ea427d88c481f7 0x22c1fb88e315b6 0x10d459b4361916e 0x100623389608737) (w 0x273c2b48adb0f51 0x902219c137045a 0xd2c19a44378766 0xcd40e284368887)) (q (w 0x72c05144378696 0x10de061843710ce 0x1ea222bc33f0669 0x118e1fb8adb118a) (w 0x72c0e284431075 0x69c30d863e8887 0x2eca237c08b0b22 0x11c61148223044e)))) (q (q (q (w 0x27fc22181cb14c9 0xd2c19f808f0206 0x1e7c460877688f3 0x23043b0447b90ce) (w 0x11ec326883b0f46 0x30c0df81cb0392 0x2e5429c447b8336 0x1ec039816e8917)) (q (w 0x11ec245845d08a2 0x2c0c061819b08f2 0x121440a85cb0116 0x10c428e81490a32) (w 0x1ea426c80a3116e 0x11c44c6850b09fe 0x2e7c233848a80e7 0x59c5be83b112c2))) (q (q (w 0x12143d48b1904ee 0x2de4218851d0a32 0x11465d988b70116 0x11e61d882b30df9) (w 0x8ac10b857b04ce 0x14e437286a9077e 0x24f44918709164e 0x2ed456d8a450dfe)) (q (w 0xfc11c81370186 0x12141a684390be6 0x22c5bc84310a32 0xad414e447b916e) (w 0x11742338961053b 0x1ea4228821908f6 0x10c440a8bb30186 0x27ac10b4451916e))))) (q (q (q (q (w 0x1cc228801888f7 0x263428584ff09b2 0xd7c58f407388e2 0x190445b857b0b36) (w 0x2b6c52286ff0e46 0x22c30d8221026e 0x22dc2188519090a 0x181c380804e88a3)) (q (w 0x186c28684510a92 0x1cc1a285190116 0x10c426c84ff0f52 0x13e45b8471131a) (w 0xc72039c61b09e1 0x90451d81b7157e 0x23c00c83bf08a3 0x256c1a183390606))) (q (q (w 0x85c56d857b0c82 0x121403985450a92 0x144428e8a410292 0x13641f583f10862) (w 0x13c25f82250c36 0x1ca2245c08b116e 0x11a401b82510d0e 0x2ab429c812907f2)) (q (w 0x19041a1832901f6 0x15a42bd822f0462 0x1a4c391870906be 0x62438186ff127a) (w 0x13641ad863101f2 0x2b6c09b861b066a 0x30c02784bf129a 0x1514238848b13ba)))) (q (q (q (w 0xde04588b700e6 0x29b419c848508f5 0x1cc2a28037011e 0x122c4a6861b09b2) (w 0x11c404588b7044a 0x9b400c4037897e 0x22dc21886a500e7 0x1142128c47113ba)) (q (w 0x641d883bf0752 0x27dc06c80eb0292 0x13644ee8a410a02 0xdc45b8471009e) (w 0x36460b808e81b3 0x93a06ccadb04a2 0x3642a488f31672 0x22c4ee89f70862))) (q (q (w 0x36601b8471116e 0x146c06b83bb05d1 0x12dc24a8609006e 0x13c25f80d90a22) (w 0x1d8206cc0190116 0xdac12040eb94ce 0xcd423383bf049f 0x10941b085070186)) (q (w 0x13e00c80d9009e 0xa742f882b11765 0x107c00c804f12c2 0xde01b80d9084a) (w 0x1ea45fb8431090d 0x11c445b808b006e 0x344109860c806f 0x10d4269851b12f2)))))) (q (q (q (q (q (w 0x13e5fb849914d2 0x23c12086fd0521 0xc840d883d70272 0x2bf4575864701d6) (w 0x1ea42388591034e 0x22c45b8037009e 0x30c326844281b3 0x45c53d8113086e)) (q (w 0x6c4047824115fe 0x13c3d486470642 0x52404588b7006e 0x114c37986850a36) (w 0x118c215842908ba 0x84c0118031006e 0x11c421883f5086a 0x22c2a486090c32))) (q (q (w 0x1bc43774023916e 0xd7c29d87250186 0x8c08bc57b0842 0x13c3d480d912c2) (w 0x4dc2d3851b0856 0x186c01b854908c6 0x22c304861907ea 0x8e23888b70862)) (q (w 0x10ac02781170f51 0xdc2a48463026e 0x10c4045861907ea 0x1bf206cc471116e) (w 0x9045d98a7b055e 0xec41df82a5069a 0x1ea40c48019066a 0x22c45b8037009e)))) (q (q (q (w 0x93c19a41178186 0x45c047833f077a 0x1a1449b87210866 0x119c37786f30dda) (w 0x1ea429d8c7b0186 0x146c0a4842b009e 0xfd430d8463026e 0x11c445b84310c32)) (q (w 0x62601b808b0c8e 0x40c07a8457011d 0x2040d982410352 0x1a143908433006a) (w 0x105c22986f30dda 0x191c0c4845d0846 0x524215804f0f52 0xfd401b84630a36))) (q (q (w 0x22dc218808b0c32 0x2940a2418988e2 0x3640c440a58082 0x10d410985ad0a8a) (w 0x22dc04586090a92 0xac400c40238046 0x2bf4323825d1766 0xfd401189610b22)) (q (w 0x11c430486190c36 0xdc45b85a70862 0x3ec06240238116 0xc6432140c5866a) (w 0xdc04580230bfe 0x30c23784008047 0x117409c853b01d6 0x10ac01b845308b6))))) (q (q (q (q (w 0x30c21580c481b3 0x42c19f80a4818b 0x11bc4b040a58166 0x314234846701d6) (w 0xdc02787a90186 0x902059c8b70116 0xc6c5018035035a 0x105c5a981b701a6)) (q (w 0x2cc29d853f0846 0x1ea406c86f30d0a 0x22c45b8037009e 0x2ce19a83af0292) (w 0x1ea456d858d06c1 0x22c45b8037009e 0x84405280b3018b 0x18344cf83f50c36))) (q (q (w 0x11c401185270c0a 0x10d4218808b006e 0x3aa011c51b116e 0x30c042853b158a) (w 0xcd418e85e91522 0x10ac02787a908e2 0x59412085d70292 0x118c06b86090c32)) (q (w 0x146c0118c3b0a92 0x2960458037116e 0xebc052833f0419 0xfd406580d1006e) (w 0x8c06b86090c32 0x22dc218808b0a36 0x45c0a040b388e2 0x6dc040822d0a7e)))) (q (q (q (w 0x1c8453d81a90ad2 0x1bcc3768685126e 0x32c068814901b2 0x4dc30d85ad0a8a) (w 0xfd461d854908c6 0x10c406b86090c32 0x2cc047810308e2 0x146c01181650482)) (q (w 0x22dc01b804f0f52 0xf643d540cb8116 0x29434286d50bd2 0x36406586f3066a) (w 0x118c1fa80b3011e 0x182412085490c32 0x175c06b81651876 0x11c428d81490046))) (q (q (w 0x22c01b804f0f52 0x23a011c8b70862 0x132c07c80f5069e 0x1ea406c86ed126e) (w 0x3142428037009e 0x22c011849507ea 0xcd445b84710862 0x4dc2bd8566814b)) (q (w 0xcfc43d864705de 0x40c05140b3806e 0x132c07780b3011e 0x36437689370e42) (w 0x12541fa80c5014a 0x1ea42388023090a 0x10c40458037009e 0x3ec5564023916e))))))) (q (q (q (q (q (q (w 0xd7c58f89611236 0x1bfc49e87230e12 0x12542f484c507ea 0x147428c8149090a) (w 0x30c271802308e2 0x22dc01b804f0f52 0x28e2bd83350116 0x8ac21f89230db1)) (q (w 0x85c4e589470dfe 0x119c28c8485098a 0x16342c8813712c2 0x2ed42f9857b0146) (w 0x1ea406184e30046 0x22c45b8037009e 0x19343db40a3866a 0x11bc45e40a58f46))) (q (q (w 0x14e401b8aad1506 0x1c2405281d10a56 0x1314120893d02b2 0x14640a484850bd2) (w 0x1ea427180230a3a 0x22c45b8037009e 0x170c30c83f48167 0x119c4b085eb0c7e)) (q (w 0x11c445b808b08ba 0x74450b40c5806e 0x56424280a5098a 0xdac120851d0a32) (w 0x28c05980c509c6 0xdc02787a90186 0xcd4011808b116e 0x131409184ca8147)))) (q (q (q (w 0x1a3449b88c7013e 0x1bcc37683bf03d6 0x4e44af81710482 0x2bac562896101d6) (w 0x6dc0a48485092a 0x14fc28e851908ba 0x1ea423880a30a76 0x22c45b8037009e)) (q (w 0x83a04fc3350046 0x268c47985790486 0x238c2c3877f11ce 0x205423180a38a92) (w 0xfdc01180b38a3a 0x22c45b8037013e 0xdc1fb80b2813f 0x2ce011808b116e))) (q (q (w 0x181a062c21d1765 0x50c5d9861b05fa 0x17dc59c80270062 0x28c4d1801f041e) (w 0x22c2a48b030efe 0x27c01b8471116e 0xc601188150a3a 0xa2c2fb803d0bb1)) (q (w 0x10241f585af007b 0x22dc01b804f08e2 0x22c0118519013e 0x186c32240a38062) (w 0xdc0458bb30b36 0x41c04a80348197 0x2144df80ea806b 0x1440a240d98102))))) (q (q (q (q (w 0x5bc06c84af01de 0x8e401f80350482 0x112c58f844f0196 0xa2c01e85f707d6) (w 0x11c405185af003e 0x22dc01b804f0f52 0x2054059809f0116 0x1464242851d0292)) (q (w 0x190a01ac0310046 0x8c28c85fd006e 0x1cc2fb403d8116 0x22dc2388035007a) (w 0x79409f4035813e 0xf842c240518072 0x14dc039c453087a 0x75426f84db08d2))) (q (q (w 0x1440758c490186 0x40c120815901da 0x247c26284cb01de 0xd6c5da86f114a6) (w 0x22dc01b804f0f52 0x121440a851d0166 0x22c0118519092a 0xcfc047834b068a)) (q (w 0x27241af40a3813e 0xdc01e80a30e4a 0x8c28c85fd0166 0x22dc01a85b70116) (w 0x86c06240358046 0x8c40a80350432 0xdc5c6808a806b 0x16dc45b40a3813e)))) (q (q (q (w 0x8c28e803500ca 0x643b382a48167 0x2cc01e833f0492 0x22dc23880a3001e) (w 0x1940038031013e 0x8c28e803500be 0x16dc2fe89fc8063 0x146401a80650062)) (q (w 0x22c45b80370a3a 0x12c63a40238046 0x302c2258a9f1162 0x142c4c6834d0242) (w 0x25542dc850d0a0a 0x37c3a589fd09b2 0x185c49981690006 0x1502018c08b0046))) (q (q (w 0x201c1d7851d0d7a 0x152c14284470896 0x10942c9858f04e2 0x1c445cb8955153e) (w 0xc06f874b13fa 0x8c30b893302d2 0xe9a018c0310116 0xd2419e89090bae)) (q (w 0xc06f874b0062 0x24cc0458b9702d2 0x2db43e440318046 0x27fc0f987030ef6) (w 0x18f40a48485098e 0x28bc28e85190156 0xcf41d3806d0b4e 0xdc40b483290692)))))) (q (q (q (q (q (w 0x263426c8221172e 0x27f424387a913ba 0x185c4aa80310b8e 0xd601189330116) (w 0x169c1fa84b10a31 0xd454f8807084a 0x27f44c6848713ba 0xc42e386171266)) (q (w 0xd6045802312aa 0xc044ad830b04f5 0xc42e08035179e 0x5a44aa8b971266) (w 0xa52011c08b0046 0xc626384c507f6 0xd630f80df0c11 0xd43a58b430c19))) (q (q (w 0x11a01ac5c90aba 0x11f406d403781c2 0x2a6c2a189d7158a 0x21743578864807b) (w 0xc0c09f404790c2 0x185c4fe404b828a 0x22e34184c280cb 0x27e2e086eb0719)) (q (w 0x1d7a051c7210b01 0x2e42059c823038e 0x6f43d840c5856a 0xb244eb40cb8fa6) (w 0x36e00489a081b3 0x1bf2076ca1b1891 0x2f3a07dc1b711be 0x229c0328b650602)))) (q (q (q (w 0x152461d4107972e 0x1e2c0eb87848217 0x73c3d541178ef2 0x48e32e853c8243) (w 0x4de16a80f1058d 0x6209cc5fd135d 0x18c28e4095812a 0x18c60a87e880c7)) (q (w 0xa020b8c09500c7 0x215204ac171012a 0x287c5b584d9118a 0x5c60d2869d1246) (w 0x620c4c49914d5 0x5c423487630126 0x217404a87c30102 0x24e015802d1516))) (q (q (w 0x28d41ff872d1489 0x8c27241718dd2 0x2dac3768937148a 0x1eec0a9817108be) (w 0x1f441183b51076 0x2aa43f3885310b2 0x168404080930292 0x215404a87c3002a)) (q (w 0x2a2c0c48a9510ba 0x1f72049c02b005a 0x20419d8153890a 0x5c60c488550f86) (w 0x2a543e1808102a5 0xb454580950312 0x2043ee41538056 0x11742a041a78f86))))) (q (q (q (q (w 0x1e145b58a7d03e2 0x10ac07a89230a3a 0x69454884af0d3a 0x28c43241ad8f86) (w 0x8ac22d80230dda 0x1eec28e871d0856 0x2bac43081ad0292 0x543f3885310b6)) (q (w 0x20ec42a87c310ba 0x208c1da81a7092a 0x5c426c815300fa 0x20454a809310ae) (w 0x2543e185a10be6 0xb4545818910aa 0xcb40d4407d8056 0x1c0c37f86851246))) (q (q (w 0x295c53240938992 0x218424287350c1e 0x237c52088651076 0x140c50d850b076a) (w 0x3d408187851046 0x2a5429f84d90126 0x217442a87c310b6 0x219a051c1b71516)) (q (w 0x19340118b0907fa 0x215437f892316d6 0x16020a9c83b10ae 0x14f443082031502) (w 0x1d14392886510ce 0x10c4045898d0c9a 0x291424285190856 0x208c1da883b02a6)))) (q (q (q (w 0x13640498103033a 0x215c42e885510b6 0xd4335408b952a 0x208c28d8283030a) (w 0x24c5228103090a 0x41a01ac1b709c2 0xd601a88651582 0x2c6c411848514b1)) (q (w 0x2e8c0c48855076a 0x217442a803510ce 0x4fc54a8c5310ae 0x6dc3e186fd0116) (w 0x2a2c0c480a30156 0xa40158021005a 0x8603e80950102 0x14643958b4f1831))) (q (q (w 0x2dac22d8b090856 0x215401086ff1246 0x2a54629885710ba 0x2a2c0c4807d0146) (w 0x204015802d012a 0x17c0ae87e88043 0x1fa2014c0210a36 0x84014849f1632)) (q (w 0xae01080628053 0xd6548842b1029 0x314c18e8a4116fd 0x20454a8035036e) (w 0x158425f87c310b6 0x17c3f4849f0fd2 0x84014802b0292 0x17245324029812a)))))))) (q (q (q (q (q (q (q (w 0x8ec41d8957150a 0x25c17f82e7053e 0x127c504860d1512 0x21742a480610fd2) (w 0x25401084bf0052 0x1fa40858a768053 0x2154010854900c2 0x344206402b8052)) (q (w 0x1264010805f0fd2 0x29dc015802910aa 0x199a010c02910aa 0xa65278ae304aa) (w 0x1f4a015c2650099 0xd64308771038e 0x4b2026c0b30f7d 0x18642d8763136a))) (q (q (w 0x71c3aa876b1369 0xfd2030c0610386 0x1462031c811165e 0x1f65af849912e6) (w 0x1f5a045c4b1027d 0x22a049c7970386 0x6f43d6408b896a 0x13e40db853e812b)) (q (w 0x216c04a87cc812f 0x109c132859e812b 0x55c04681b48147 0x2d145a18a4e811b) (w 0x2360f0808c8167 0x92083c1f50079 0x13842954025876e 0x26e04d8128825b)))) (q (q (q (w 0x1322094c1ed0265 0x18aa099c3fb09c2 0x206a09bc13712ca 0x139c0c04025804a) (w 0xa3c2c38b5082a7 0x2b8400083fe82af 0x161435386e304d6 0x13a429489e30fda)) (q (w 0x247c29c8537147e 0x1b3c36889591306 0x2a92000c4670d92 0xeec40441718df2) (w 0x70463f4181875e 0x1e3427a8bf4834f 0x1e341b280ce835b 0x13dc27784f5035a))) (q (q (w 0x6b62a48b1e819f 0xed41ed8c610f09 0x1b4c5ee81b7054e 0x1e6430886330e8e) (w 0x1a7c0d6802506ca 0x13dc3cb84f509b2 0x170c2f782c90af6 0x1e3427789e913ae)) (q (w 0x133458041ad819e 0x1e3432b80cd0e7e 0x33c27784f509ee 0xfbc3cc40cd835a) (w 0xda433440cd819a 0x193c012800306ba 0x1e62067c0cd0f22 0x3343c880cf0c96))))) (q (q (q (q (w 0x92066c0cd17c2 0xf1c2f140cf809e 0x13c5f041ad8c6a 0x3365378bdf019a) (w 0x17041b189ef0a25 0x152458f894c83a3 0x796545802483c3 0x92046c1190119)) (q (w 0x4e4595406d80da 0x2f4c5f085c10a36 0x5641df803b066a 0x1d3c54541199782) (w 0xfdc1fd81b50f1e 0x12143be89470122 0x146c17085d70856 0xec5f08023145e))) (q (q (w 0xee408c879308ce 0xef43c4808d02b2 0x1e2c5e083c3022e 0x1df2046c1b7187a) (w 0x146c0da849b0122 0x2c645f041199426 0x56404683b90232 0xf0c61e8bc1022e)) (q (w 0xcd2046c78b036e 0x169c5748117875a 0xebc2eb89c70a96 0x4661d68bdf075a) (w 0x9209ccbf717bd 0x46409c41ed935a 0x18c0274119875a 0x1e443fb8bdf009f)))) (q (q (q (w 0x46408b83a10ca6 0xecc3c1877b01fe 0x2343c2878d075a 0x37c59d82e8822f) (w 0x7429f41198006 0x4e607980cc803b 0xf220f9c55f16b5 0xeb459542038742)) (q (w 0x4e609c82c0841b 0x264a107c08517e1 0x36c01241f783ee 0xc3404a817a81b7) (w 0x8466298095863a 0x28c2cf8263028d 0x23604687848147 0x85e3ac81c30ea9))) (q (q (w 0x85c0ec81c70ef5 0x8ae4068860842f 0x8e658086211411 0x9211dc9570049) (w 0x187c01242438932 0x93e30380248493 0x92128c6090049 0x152401242558c16)) (q (w 0x9962f9862c84c7 0xbb2135c5fd0049 0x1874012426d8be6 0x9ee248802484e3) (w 0x92140c4950049 0x12740124283893e 0xa2e3008024850b 0x92147c5f30a9d)))))) (q (q (q (q (q (w 0x17cc2a642958a42 0xa7e4fc8024853b 0x92157c9770049 0x1bac01242c192aa) (w 0xb261c38024858f 0x92170c5f315b1 0x238c01242e795ee 0xbbe528802485db)) (q (w 0xd9217ec31f0049 0x17cc32e42ff8be6 0xc0e39f80248603 0x92185c8110049) (w 0x271c012431b8bae 0xc864738024863f 0x92194ca4d0049 0x1c4c012432d8c5e))) (q (q (w 0xcee5a580248673 0x18aa19ecb490049 0xc94012433f8be6 0xd0e5838024864b) (w 0x921a2c99f0049 0x29dc012434996b2 0xd3e5af8024869b 0x9213fc27f0049)) (q (w 0x2824012435b96e2 0xd7e2f98bba86bb 0x22ca1b0cbf50049 0x2f6401243638be6) (w 0xdae2f98bfe86cb 0x92172c2e50049 0x17cc61843879716 0xea66198024871b)))) (q (q (q (w 0x921e1c5f315dd 0x1d0401243c79876 0xf5e5fb80248793 0x921eccc570049) (w 0xda401243db9542 0x8de2f9823686d3 0xc421fec9510049 0x5a401243118be6)) (q (w 0x27e04f802482d3 0x9205ec0bd0049 0x17cc17a44018f7a 0x196032802485eb) (w 0x9201dc5f30075 0xb2c012439b8736 0x42e08580248597 0x92031c0630049))) (q (q (w 0x17cc09b40218042 0x10264fa8024826f 0x48a03ec07d0049 0x62401241238be6) (w 0x7860f080248313 0x92027c04f0049 0x27c43b140258472 0x1efc1d988228473)) (q (w 0x107e1f58514881b 0x1d7a211ca6f05e9 0x79c358442582f6 0x56448741eb83d6) (w 0x14f423f442783c6 0x28341fa80cf09de 0xf5c1a78243088a 0x7140ee840c869f))))) (q (q (q (q (w 0x73c0dc840c8853 0x109441444338f42 0x31c44858822884b 0x201221bc82d02f6) (w 0x1e0221bc437077e 0x20a2219c4370866 0xecc41181dd084e 0x10cc21b8781105a)) (q (w 0x20a41018822887f 0x10fc3df81c50386 0x20b421b87810866 0x242c0264203836e) (w 0x10fe1d984338406 0x1c7c28188cb145d 0x76441487810a82 0x10cc21f882303be))) (q (q (w 0x80c3af81b7105a 0x6ec0e9840c83b3 0x80c3af81d90f42 0x80e55d808e83b3) (w 0x6fc0dd84250f01 0x20b41d987bf0372 0x5ec3c041b98f42 0x20a40e9875f039e)) (q (w 0x1e840dc882303ae 0x11d45b341b9905a 0x23a0e7c0af0162 0x80a0e9c3ad03b2) (w 0x31242a085031196 0x208c02681df1052 0x7640db882d03a6 0x1efa026c4370ebe)))) (q (q (q (w 0x1e0441181c3084e 0x74e0dc882d009a 0x20b40e981f7011d 0x1e020dcc1b903b2) (w 0x6e4414804d0852 0x2b142588b1a809b 0x269a0dcc82d0dae 0x208c35883cd11ba)) (q (w 0xb241b883a10616 0x20cc0dc808f0596 0xb6c026847d158a 0x108c08380d50b7e) (w 0x7d42a0882d0dae 0x13440b87be81ab 0x203c40241b980a6 0x290403141d3810a))) (q (q (w 0x28dc1fd8485105e 0x136441680530372 0xf5a0dcc7bf0846 0x6e44eb81d98862) (w 0x20c20dcc423105a 0x77e21182431636 0x144c51b83eb1871 0x6e41e481df00a6)) (q (w 0x1efc21188370f02 0x3543af882d084e 0x6e606a875f03a6 0x20c20e9c82d084d) (w 0x199439d826b1456 0x6e450d845d0896 0x134416853f0a82 0x20e406a817f0846))))))) (q (q (q (q (q (q (w 0x8c0e987bf0f3a 0x18f43148c7e83bf 0x12fc0ef81f10f02 0x3543af8837009a) (w 0x29c441181d30f7e 0x20b4011879d1072 0x6e41a7853a81ab 0x8c3ce88390846)) (q (w 0x6e606a8053105a 0x14c0dc81f1188d 0x25f206acc6901aa 0x173c33581b9851a) (w 0x302c17885f483a7 0x15ec0ea83d7116a 0x117423a89e912e6 0x8ec57e89650bda))) (q (q (w 0xa34143860f03a6 0x3dc4de8a0b073e 0x173c16382270cd6 0x26f4011416982d2) (w 0x74c0dc833e83a7 0xefc62941b982d2 0x5a20efc1b7003a 0x1ac40cb41f7846e)) (q (w 0x251402984770286 0x9d404080a714fa 0xefc152851b099e 0xc3c112835103be) (w 0xe541b88363043e 0x15ac0918965074a 0x17b414385b10ada 0xfd425984bb0c1e)))) (q (q (q (w 0x173c4d78afd0602 0xa3411381f70372 0x29e0b481d3067e 0x74c19f83950781) (w 0x5a41b1830f014e 0x2e844948c04814f 0x6c400e81410722 0xd44053851b035e)) (q (w 0xd8c10f830f044a 0x183c091839506e2 0xc041fa84b30976 0x7dc2e789af15fa) (w 0x74c19f828d044e 0x194409340a782d2 0x311441d4141861e 0x84c0d8865100a2))) (q (q (w 0x75462985bd0a36 0x50405381b7003a 0xfd425d84b3099e 0x48c21a856b135e) (w 0x17b40fb85b30b62 0xa3414381b915fa 0xc0419f8395074a 0x89c0b4836303a6)) (q (w 0x75c42040a78b9e 0x2bd20a0c83b0f46 0xcc435d414395f6 0x1fc40e4801282d3) (w 0x65e20c8a008027 0x215a090c1dd0241 0x2360468121160a 0xdaa090cbc30f91))))) (q (q (q (q (w 0x1e8a0d7c3ad037e 0x6be1d681af0ca2 0x119c5c784a91489 0xf1c1a641b1927a) (w 0xda419e41b9863e 0x28320e9c1b903da 0x167441941d784c6 0x121c518845d08ce)) (q (w 0xd8421885a71052 0xfdc20184070a96 0x90c416804d09ae 0x13641eb842b03a6) (w 0x14f404741dd8676 0x20b42188aad1066 0x20a419d84d907ae 0x1c240048aff01aa))) (q (q (w 0x4443df81a30d32 0x774077804d18d2 0x77e121851b0292 0x29e420f836d1381) (w 0x11740ef854b03ae 0x1a64414870911e2 0x1efc57f81a301aa 0x774077810d0222)) (q (w 0x2419d84d918d2 0x146c0a481d3009a 0x10c441841d38486 0x94420c84b707ea) (w 0x34406b84d70812 0x19c0e987e106b6 0x90c41683d70a36 0x1e845fd875e80cf)))) (q (q (q (w 0x20b402680d502f6 0x75e011894a83a7 0x13441287df0912 0x14bc410806700a6) (w 0x252c23041dd88ce 0x1234516806d0e12 0x10e41f3843d0642 0x15437486f907fe)) (q (w 0x232422c8b0d0856 0x14c02688250fbe 0x176c29785a100ce 0x2ab202ac26308ce) (w 0x1544ac870903ae 0x19c02681dd105e 0x95c3fe40558a5e 0xf6452781570aae))) (q (q (w 0x2c3c49c81a480db 0x1eec33d86f5010e 0x3f408086df0fda 0xfd411988388203) (w 0x117408084a30a46 0x96451f85390882 0x13441287df1056 0x2c7c0338053105a)) (q (w 0x50c1fa410184c6 0x98c58f85c1058e 0x15ec1f6833882af 0x183c0ab8633055e) (w 0x236c262848506ba 0x404384870d127a 0x78403688371296 0x19c029882d04c6)))))) (q (q (q (q (q (w 0x129c522406d8a5e 0x6962e082c08203 0xb543af82b71009 0x252c244845d08d2) (w 0x1b4417808f034a 0x1f7c29780551066 0x3f4410804d104a 0x85202ac06700a6)) (q (w 0x19ac0ab81a512fa 0xfcc15389010b82 0x7f43af817f1046 0x18f44168beb02f6) (w 0x3543d080670336 0x74c419406d9042 0x208402a882900da 0x156033819b0c7a))) (q (q (w 0x93c14185a30cdd 0x17d42dc860f06ba 0x5cc414846706f2 0x23c13f88370606) (w 0x18f4416804d1066 0x15ec13184c10336 0x14c1fd882f05da 0x13602a83f700ce)) (q (w 0x7cc0048ad1048d 0xa04177835d068a 0x13458f858907ea 0x98c0f282ed04b6) (w 0x1541fb83fb105e 0x1360338053105a 0x4f202ac6e10fd1 0xc14059403f807e)))) (q (q (q (w 0xad415885570df6 0x2ce19883cc80db 0x3f60b281670fc9 0x5ce11a837b10cd) (w 0x17720bfc3270165 0xd9c2d841a588ba 0xff444d855d0ab2 0x200c5ea84710c96)) (q (w 0x89c11482231266 0x75e1d8820c83a7 0x1fc20bdc1d302f5 0x24fc31c41dd9856) (w 0x8d441d41df898e 0x204c263417382e6 0x6460f7819083e7 0xba2009c0130d8d))) (q (q (w 0x37e00188b701be 0x7bc14a805d0329 0x7be1d6803a80bb 0x1c08a811d00ba) (w 0x2c64001405d875e 0x1741d7838b0b46 0x41e0e9810680bb 0x63a02ec16100b9)) (q (w 0x43410d411582c2 0x7de0e983f4823b 0x23920fec1d31195 0x74c487420383a6) (w 0x8560e989d6841b 0x27a2111c1d313b5 0x74c008422783a6 0x3e0e9800e8023))))) (q (q (q (q (w 0x14f2005c1d30015 0x74c34f422983a6 0x8d60e982fe8467 0xca2128c1d30e95) (w 0x74c562425783a6 0x9d60e98aea84b7 0x16fa13fc1d313a9 0x74c239428783a6)) (q (w 0xa960e989de852b 0x26d2157c1d308e9 0x74c5d242b183a6 0xa8e0e982a28583) (w 0x3ea076c1d301d9 0x74c4c940fb83a6 0x3660e980d88593 0x18a01ec1d30079))) (q (q (w 0x74c091406383a6 0x13e0e9804e8247 0x782012c1d30049 0x74c21341e183a6) (w 0xb6e0e9834e8597 0x29c20e7c1d3039d 0x74c10442ed83a6 0x55e0e981568413)) (q (w 0xb52036c1d300d9 0x117447b8ad71592 0x138409685390fb2 0x21a40818bf2825b) (w 0xbbe1db835483a7 0xee43e242f18b42 0xbc6178801885ff 0x20f2181c15d0325)))) (q (q (q (w 0x1a145118305876e 0xc2e08186950e06 0x10c19784d90135 0x11741d888530a76) (w 0x1a74348892308aa 0x2140e081a70d36 0x1e1c09c85310eca 0x10e1f083df0562)) (q (w 0xedc41e814f16e5 0x9f204dc0850376 0xc2c40088690292 0x21dc4298787070a) (w 0x6dc0ff81fb05c6 0x15045bd85f105aa 0x26c3b2847d056e 0xbc443780430f4e))) (q (q (w 0x183c308835c8087 0xb8c43b8169091e 0x17bc16a88750af6 0xbc4437841d0be2) (w 0xabc2478b0a834f 0xddc4008787034e 0x6fc0cd83b110a6 0xedc41e814f056e)) (q (w 0x1d94021886b0f4e 0xc2c43487a70136 0x10c43587a7037e 0x69e1d888528137) (w 0x7ee1db864d1079 0x1b44c281970901 0xdb415b82990536 0x31ca036c5c115c6))))))))) (q (q (q (q (q (q (q (q (w 0x5a20cbc0b306e2 0x31cc2bd8371023e 0x8ea08fc5c10bda 0x21d408f82990076) (w 0x17041d8885300da 0x21bc1db81fb10ee 0x1b604d804305e2 0x21ac03681cb034d)) (q (w 0x2c7c02740438086 0x10c405404f84c6 0x7da036c2ff0087 0x98c1738325163e) (w 0x26e03682f110de 0x7dc17480d7053d 0x8940538b1f065a 0xc3c0a180291656))) (q (q (w 0x21bc1df806d04c6 0xa602187c505e2 0x944123897b0815 0x1704131832d0e32) (w 0xb8a036c5c50b86 0x884012875b0502 0x170c03182fd00da 0xc3c1df80290b82)) (q (w 0x21bc13180430f8a 0x96328809b05e2 0x1f1401283b91079 0x97c3b240258086) (w 0x21422e857b0053 0x1c8c22d84530aca 0x40c5f986ff1246 0x21a41f283e107be)))) (q (q (q (w 0x1f12021c02510da 0x3ea021c043077e 0x65c163890d055e 0x193443a88770b82) (w 0x20f442986cf0046 0x21422e802880db 0x1b4491845b08a6 0xefc3e283e107be)) (q (w 0x15ec014c3b70762 0x26e011887480db 0x233c26c873d0c72 0x90c01485650836) (w 0xf7c02183b700da 0x1944012886d07ca 0x202a012c80b060a 0xcc404d4029876e))) (q (q (w 0x202c0148025034e 0x21aa012c80b05de 0x13843e287871892 0x13140e9815309b2) (w 0xa643483e307be 0x8c43a858112c6 0x9443883e507be 0x290410a80ce8087)) (q (w 0x1bc4464886b00db 0x160402187250486 0x19441aa802310ea 0xf941f083df107a) (w 0xedc012887110da 0x194418240439016 0xfa4435409b9016 0xf841ef88c908a6))))) (q (q (q (q (w 0xa403186ff1246 0x21d443b81b91456 0xedc41e80230c9a 0x94438830f04c6) (w 0x10c04d82ef1016 0xedc0dc40259016 0xeec412402984c6 0xce2012c80b004a)) (q (w 0x10e2ec821f0b3e 0x17ba04dc67b02e1 0x12dc33640fb855e 0x54e537835e8287) (w 0x5ba0b4c49b0a35 0x96a0b8c51d102a 0xfbc29d8aff091e 0x124c06e41a7801a))) (q (q (w 0x1d8c0e087c281bb 0xcb20e9c2170f0a 0x281410a41fb84c6 0x225c083877683ff) (w 0x1f645f281c50382 0x1b6121806c8383 0x98c1ed8997049d 0xc54166822d0006)) (q (w 0x85e33f88db0626 0x8860fb806315f1 0x8b6203824309ad 0x18c110827b09a5) (w 0xd340c581ec8443 0x8b411088f50692 0x2d5c3f9418b84c6 0xbd2102c2050416)))) (q (q (q (w 0x101c0f2420b8776 0x3002017c22d005e 0x42c001422182d6 0x8ee06880da845b) (w 0x2f1404380890135 0x40c53d869b126e 0x1fe405d823b1106 0x20cc0b287d30292)) (q (w 0x26e0128221182e 0x26c14880db1105 0x22a40b287d301a2 0x26e1108c171066) (w 0x6ec448817b0ee1 0x1ec43e98bbd037e 0x8b40ae81650136 0x146c0b58c0101ae))) (q (q (w 0x29bc600409b8506 0x94002409b8136 0x34601286de800b 0x1eea06bc0250ce1) (w 0x9403540db804a 0x5ae0128b4c80d7 0x9a2060c0250181 0x942aa41bb804a)) (q (w 0x8b601285248443 0x122211dc025171d 0x9400d4247804a 0x601280008037) (w 0x3fa012c0250361 0x3402e40ff8336 0x3fe07f812080bb 0x18637e80610619)))))) (q (q (q (q (q (w 0x4860818c7914f5 0x3ac12081c90185 0x13e40ae879e8363 0x17c53584d3124e) (w 0x17c4e181c10f32 0x17e0c48243069a 0x249c127c03900d1 0x7240ae877707ae)) (q (w 0x80c27c88970f3e 0x6dc02f834d0812 0x54c0e087990fb2 0x2244143879280bf) (w 0x32c01a81cb0386 0x131a01ac8610fa6 0x32e364893d1552 0x1f020e0c2630689))) (q (q (w 0x219a128c83b0396 0x177212fc7d90396 0x9dc56642698e5e 0xbdc20a825284ef) (w 0x1c241e783d1155a 0x3cc51942538d92 0x88451c42838666 0x88615582a9085e)) (q (w 0x12e08680390095 0x1f0214dc0e703ed 0x7bc5e142e7974e 0xf5c2d381b883df) (w 0x7bc33583ad1762 0x9020f7c3af038a 0x7be0e281ef075a 0x7bc1c583a10481)))) (q (q (q (w 0x7161d981c51786 0x45a0f7c3530075 0x302a08bc52f038a 0x6e20e2c117075a) (w 0x30c1d083d71846 0x7be1d7835303de 0x7140f783ad1081 0x14fa08bc107022e)) (q (w 0x45c07f81b703fe 0x54c1eb40ff8766 0x150410a844505da 0x3fc51388a30a7e) (w 0x311c07fc1b70766 0x17410c4117836e 0x111428e41c5821a 0x5140c681290406))) (q (q (w 0x5f40e2813d030a 0xafc0fc8045068e 0x200a094c1b701fe 0x314209ec399073a) (w 0x1d410d8199026a 0x2d0c01d81b8826b 0x19240dc417d875e 0xe641ce813d1686)) (q (w 0x4f609483af0742 0xf741a0812902f9 0x61607f81b7027a 0x86c01c81350131) (w 0x4d40b08194826b 0xf7407f818500ea 0xc0a09ac1b7027a 0x3fc09e813501c2))))) (q (q (q (q (w 0x291a09ac3ad036e 0x394181413d821a 0x8740378114830b 0xd04072813d030a) (w 0x6dc07f83ad02fa 0x45609a82b90252 0xe2c1d083991765 0x4a409a82b9022a)) (q (w 0x29fc0df85cc822b 0x30fc26941299726 0x9fc03c4135989a 0x134c03cc2030276) (w 0x193444b81af050a 0x6dc15c83dd020a 0x6fc1d6884101fe 0x105c2e981f68277))) (q (q (w 0x1c402d80b9052e 0x134c267821b025e 0x1e4121805b94d2 0xc6407f81af070e) (w 0x6dc15c83dd075a 0x2e6326879e80e3 0xeb4420813b00e2 0x4540fc8129037e)) (q (w 0x1e8a038c0ff022e 0x1c408a83ad0c9a 0x34c1c3805a825f 0x6bc12184d3020a) (w 0xf7409787b700f2 0x4a40db83ad0572 0x45408b80ff03f2 0x41457f405b80e2)))) (q (q (q (w 0x1e432882430812 0xae41ee864d0f3e 0x4a40db83ad05ce 0x1f2408a80ff03f2) (w 0xf4c02dc11700b6 0xe7c1c4824080e3 0x13fc032407980b6 0xe1c07185a280cb)) (q (w 0x2ec2064c0c9028e 0xebc064820303b2 0x29fc1d683ab008a 0x1e402d8115036e) (w 0xb9a038c0ff00e2 0x45c1d687c90ca2 0x6bc038c071022a 0x2b0a03cc117022a))) (q (q (w 0x99c4ae824b000e 0x98c0eb40d38b32 0x34c60580e38b8e 0x32403284fd0406) (w 0xebc09483ab008a 0x3fc08a80790762 0x45c1ea83d3036e 0xe7c05c412f80b6)) (q (w 0x45c08a8841025e 0xe7c05240b980b6 0x38c0aa412f837e 0x19427e820301a6) (w 0x1141a383b10192 0x4bc09483ab057e 0xebc0db80b9037e 0x16c08b811501fe))))))) (q (q (q (q (q (q (w 0x1961d6807900e2 0xc94267856b14b9 0x17bc15784f304f6 0x16c14985ed15fa) (w 0x1941d682c500f2 0x80c064407181fe 0xeac02283470fb6 0xb141d680710252)) (q (w 0x6dc02d807900ca 0x45c08a80ff075e 0x30c0df824080b7 0x6bc05e4065814a) (w 0x45c08a806500b6 0x1c41e180bc80e3 0x16c08b811500ca 0x2f4061405b875a))) (q (q (w 0x16c1d689670076 0x7241204065822e 0xeb4032805901d6 0x259c1cc80e5044a) (w 0x6dc07f811700b6 0xa8c01f800a80b3 0x174009403f821a 0x16c4b380ff020a)) (q (w 0x5740094065822e 0x1472038c96702c2 0xfc03881910892 0x259c07f81b7073a) (w 0x1e602c811700b6 0x10401384d103ed 0xfc03d8203027e 0x64c0cc8071021a)))) (q (q (q (w 0x259c07f81b700f2 0xfe02c811700b6 0x3e005800f0025 0x16c1d686570361) (w 0x7243ec4013822e 0x2bb2020c8970eee 0x13fc2dd834b038a 0x1354013802a80e3)) (q (w 0x17408e4027828a 0x16ec038800f004e 0x1640db84ff0696 0x259c07f803f01c2) (w 0x192007c11700b6 0x1022013c0ff021a 0x99400187f70406 0x9c00780e70cd2))) (q (q (w 0x3841d783ad05d2 0x259c1d08059007e 0x45c02d80130082 0xd32007c3b301fe) (w 0x1d440ea80138076 0x24401681b30772 0x752013c111001e 0x9c0da800f02b2)) (q (w 0x3122015c1b70222 0x8c4c5402d89f2 0x4d40458183039e 0x3c5738051028a) (w 0xac01c81b50012 0xef41dc83bf005a 0x260db8111004e 0xfe05b844d015d))))) (q (q (q (q (w 0x80c034831107ad 0xac01c83b90012 0x260db8027005a 0x6dc0a983ef0a7d) (w 0x24411b800f03b6 0xa542a040278012 0x1d8c0e687a48057 0x76c066815912ea)) (q (w 0x9c0da8009001e 0x232016c1b70222 0xb4015c02b02b2 0x3c0db8027036a) (w 0x6d2013c0090222 0x3c0db80910056 0xf5a015c0090222 0x8cc4828483088a))) (q (q (w 0x240ed80270222 0x150401581b7001e 0x6dc004802b03b6 0x93c1014009801e) (w 0xf5c53980ab0dfa 0xcec004800f036e 0x58c01d80278312 0x3c0048a7318a6)) (q (w 0x1f44325805e8057 0x314c0038a1d072e 0x3c00480ab021a 0x1dc01581950076) (w 0x314c01381b70406 0x2453980ab0dfa 0x100c4c74027801e 0x1dc03a81f70016)))) (q (q (q (w 0xac62880b08057 0x12c09f814501ce 0x1bf40868039004e 0x6dc53980ab18a6) (w 0x2232013c009001e 0x944420402b9852 0x10608381d2805b 0x1bf2028c31d0156)) (q (w 0x3c0db81d3188e 0x41c18e40598012 0x3c02c80390156 0x10418e40598012) (w 0x6dc6238009001e 0x192c2d987d08083 0x1a4003866b00be 0x2c14682c10896))) (q (q (w 0xfc025814504ba 0x39c62880ad03ee 0x2ac02c810d027e 0x3c37e802718a6) (w 0x1e0048041036e 0x1c27981fd156d 0x2401380410156 0x2c8c055400b801e)) (q (w 0xfe00780090082 0x1c10183110485 0x3c00480410156 0x314c5a7800b007e) (w 0x2ac00384f303fa 0x3c00480270082 0x314c24d8a14800f 0x97c44b4009801e)))))) (q (q (q (q (q (w 0x9e0b281688017 0x3f410986510371 0x1c28d8167077a 0x194407e403f804e) (w 0x83401f8243000e 0x154339403f836e 0x274c0fb404182b2 0x1e8c0de87c08097)) (q (w 0xf60db803c80ab 0x14202cc09310c9 0x16e01f8051801e 0x16c04681590025) (w 0x102009c00f00a2 0x3c013834d06ca 0x19440a04027800e 0xfc00780270076))) (q (q (w 0x4e04b8012804f 0xec32880551741 0x1f441cd81dc807f 0x4c01686530012) (w 0x3c013803f0422 0x58c1a64009800e 0x4e004800f18a6 0x9e072838f031d)) (q (w 0xb61da826d06dd 0xdc0ee815f04de 0x6dc11280750726 0x314c0558009000e) (w 0xde009800f0dfa 0x6dc00480270059 0x9c1cb8152804f 0x314c0af800d0026)))) (q (q (q (w 0x36004800f0156 0x240068279046d 0x56c4a1400d8026 0x1c0db800d03ba) (w 0x3c62980ab0012 0x4416e80dc801b 0x38405a804503ee 0x80c104815b020a)) (q (w 0x34037807703ba 0x2ac62986fd006e 0x24003800f036e 0x3c108803d000f) (w 0x34164830c801b 0x3c0db8009000e 0xffa003c0090772 0xf3a002c0050dca))) (q (q (w 0x85c386400986ea 0x1b044cc8312801b 0x3e55687150e12 0x2c52008c70d04b1) (w 0x3ea009c2490746 0x40c0264027856e 0xf341568238805b 0x13a40684037879e)) (q (w 0x1d8434c8c7e807b 0x62c3d440418d92 0x2a12022c0ef0206 0x94c2f1405181ee) (w 0x96c2a0405588ce 0x1bdc14d80a280b7 0x176031826307b6 0xc0462e896b03ed))))) (q (q (q (q (w 0x4dc55a82e080bf 0x2982032c35f0b82 0x19406280a715ae 0x194460b882106be) (w 0xaf45c88a6080cb 0xd7c034c0a715ae 0x19440328c171042 0x448f826080cb)) (q (w 0xa22000c4670da2 0x6ec06b87150112 0x5dc0a6814b145a 0x23c4275822c80df) (w 0x13ac01e40718646 0x21c52d8a1f085a 0x19d403780710376 0xe041be82ab08da))) (q (q (w 0x1e8c00080b307a2 0x305c41081270076 0x1f8c42185a10cae 0x2104000c467109e) (w 0xf61af80651096 0xf202ac72f00a9 0x85c008403d8ca2 0x2084093802d0cb2)) (q (w 0x1ea441f8851182e 0x213c01e804f02ae 0x3413040119082 0x208409387a9008a) (w 0x119c00c83bb0052 0x213c42080111096 0x1934461400d807a 0x2cc1ab8a7a8023)))) (q (q (q (w 0x85c014c6cd0d36 0x4404780658662 0x13c3d48c17005a 0x13e006803d02ae) (w 0x1ed4103831b0dcd 0x1be0a4814f04ae 0x26364800900a9 0xdcc167832b1365)) (q (w 0xaa415587270d46 0x136c4c180090442 0x23c4191869d0d32 0x6428f806f14f6) (w 0x4423386571456 0x22843ff88371176 0xfe413185a10ac2 0x70424284128013))) (q (q (w 0x1ea4270809b0262 0x23c202ac2630372 0x15423381f31556 0x6e43d4800909c2) (w 0xcc4007405584c6 0x138402a808f12c2 0x6e43d4802d0012 0xf4131804f182e)) (q (w 0xa43d44009801a 0x235c0dc8045042e 0x2444a8c171052 0x2601e8263001a) (w 0x7b44bc89a30699 0x36131818b005e 0x2992007c0091741 0x20ec007802982ae)))))))) (q (q (q (q (q (q (w 0x240c0402f8012 0x1b045c481e4807b 0x23c438a83f706b2 0x1ea427082611432) (w 0xf441181b9008a 0xbc584800f04c6 0x2442b88651076 0x2df414c85ee8013)) (q (w 0x89c06c821505c6 0xac40b7400f84ea 0x134c607807f1682 0x13bc247851b14d2) (w 0x3e1e0800f07e2 0xd7c0cb80690081 0x30143d488210206 0x240cd8c17001e))) (q (q (w 0x1d3c503400f8ca2 0x146c1118235086a 0xfbc29d827d0a3a 0x16e41508760805f) (w 0x66c4d1828f034e 0x145c4e8403d8292 0xbc01e817102de 0x66c1f7853f0106)) (q (w 0x24425882106be 0xbe3288c17001e 0x104c0248aab0505 0x40c0bd82730f06) (w 0x40c184876106be 0x19444258821024e 0x3c602802f0f52 0x29f2007c009182e)))) (q (q (q (w 0x95c2418b550dae 0x14ec5a8842105be 0x341318a2b00c6 0x10c10f8b2a805f) (w 0x10c412286f71642 0xb94006801f1666 0x2a34006c3bb04c6 0x42c0e0401f805e)) (q (w 0x9d201ec29f0502 0xf413181b903c2 0x14ec2108b508083 0x98c515806303ee) (w 0x2cc10b86cc8087 0x11454c8172808b 0x49c184876104b6 0x126427884b1042))) (q (q (w 0x5cc04783310089 0x19406a40458022 0x10c0248011008a 0x1ea4016803d0082) (w 0x3c60b82630372 0x1065d0800f8012 0x7c014c0291075 0x98c007819b0012)) (q (w 0x10c532401f8082 0x7c0dc8045807a 0x20ec004804104c6 0x66c01f4009801e) (w 0xec629400f8012 0x26200fc0090336 0xcdc0fd85cd054a 0x98c4bf8039047a))))) (q (q (q (q (w 0xabc20289868083 0x2c7c020803d03ee 0xe4131815703c2 0x914515805c8083) (w 0x2e6a024c263001a 0x317c3a7823f0686 0x98c515806300ba 0x30c024c0490382)) (q (w 0xc6c3f880390082 0x314c05581b71632 0x1c0e5819b0dfa 0x18200fc01f0012) (w 0x1060db819b05d6 0x252027c1c701d5 0x66c004801f0076 0x36017800c80ab))) (q (q (w 0x1c01e8043009d 0x25458c8041001a 0x1540cd8009003e 0x6dc006803d00b6) (w 0x7c04a80411632 0x7e02a819b0012 0x2992014c00f0052 0x30ac01c80290092)) (q (w 0x20ec0db8b190636 0x66c37e80ab0422 0x3c00f800910ae 0x20ec00680448053) (w 0x3c0208b19000e 0x2400f82110052 0x96444340098336 0x3e1a687a8801b)))) (q (q (q (w 0x22dc0048c170231 0x46445b401f8012 0xa74105838c8053 0xe9a017c237003e) (w 0x26941578a7d060e 0x170416a805f18e6 0x214596403d8246 0xec01e82b70ec2)) (q (w 0x21040cb86c912b2 0x29c515819b109e 0x10ac1c68277005e 0x7c14e85c10b5e) (w 0x212a017c2370ca2 0xdac328802f0002 0x692000c35f046e 0x25f41d3402f8b72))) (q (q (w 0xf656b8c7313b2 0x5c409c8a9718d9 0x641dd851f05ea 0xa740848bad0e8e) (w 0x66c11b803b0ca2 0xd7c334860f0cd6 0x5d4346809c8087 0xbe415080850e72)) (q (w 0x5ec3b0846b055a 0xdc433585b90086 0x19441af803b0f46 0x10e5fe8c010afa) (w 0x1364332802f0a75 0x260c36286390c1e 0xf3436686cf11b6 0x305c093402f8afa)))))) (q (q (q (w 0xf46008043005e 0x194401d8bfd06be 0x400f8c05046e 0xee15a8a848003) (w 0x27a000c0011741 0xf1433440438796 0x16a022c3710cd6 0x65c2a5404983ea)) (q (w 0xd32027c0670372 0x68450c40558292 0x16e27084670256 0xdc4334828b0a35) (w 0x32c0cb80b30006 0x9d202ec10309c2 0x46414089f70452 0x213c02e88410a36))) (q (q (w 0x77a02ec8210f52 0x17e08184e11552 0x1e0c4ce84110ec1 0x12144fb801704ae) (w 0x17c420851b0232 0x49c02e884b0afa 0x1543d48c171042 0x7c4278851108e)) (w 0x95a02ac1490002 0x2ec9f718ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150449853950691901471),(1,1917106),(2,32039338462675541940060166),(3,1761313),(4,9150643533478849101855),(5,9298167925029865488417),(6,106394622792065170369339424),(7,102264917082198),(8,138555109081147),(9,9335137998011993661554),(11,460550267830307604527801688089),(12,174),(13,71946777681974601931646337049015083037),(14,139104395993248),(15,1117019714067316767),(16,1058451475145834560),(17,2039994),(18,8376924878735887951176224853385250),(19,1085497266796880017),(20,15704998070),(21,8486511185786645037089),(22,71031254910872694150127639),(23,5132006739315726509792049848844320),(24,103371643899066700337438802),(25,1058472916629209118),(26,1080969474289303585),(27,6490985149463174689204974150713376),(29,72844864992250963695075392),(30,626472622171607642004948205724),(31,864793393640661025),(32,1085491218139586591),(33,76473708761182573151199346),(34,931042140052608011589479047229),(35,911198831170329078187952701488),(36,123709286490257),(37,968390482211733654),(38,71031254910872691935535127),(39,435603471382798163082349740312084213145632),(40,76473450286058919081254976),(41,14362787926),(42,5030513006900325548540879939297307),(44,9150449838560012861473),(45,299615645240526341752062468123),(46,9335137998011658092658),(51,118209714733110),(53,2028369718219765427300904573444102),(54,129207717519474),(57,826975986466621506997858140230),(62,1008924528057909362),(71,138550948839478),(84,4169256927621567135761),(85,1008911880251703329),(89,11806461178467179749408),(95,6641602578040927420431),(96,6937411062853300203674309803769890),(97,138553499009120),(99,511841506800300719987525046715560516452374),(103,129207113539698),(106,123707273224246),(109,15089702383366206349318),(111,128655344189586),(116,554655172533157426116802183201),(117,138550948528144),(118,123708749635737),(120,1139543212648169641),(123,139104395567261),(125,1085497266796888209),(128,12618036868312149450837),(135,9150593972440189042721),(137,123708548292761),(140,139103925911734),(141,9150449851754554531870),(143,626470506329796615209455378464),(144,26297162157928485549760538),(147,9150449853955188408377),(150,479156622246870451677448556043445234548765),(153,12618117938603604238358),(161,1139540462661181628),(181,15089589791726120427526),(182,8855148803290908991518),(185,1135012671697158205),(189,15100747921),(191,299610809352780439751368302624),(203,792358098593123057195991621664),(213,139103992914077),(214,7627097171416228316218063256559649),(220,1017931725769457778),(232,76473708761182572614697112),(236,129207046348914),(238,67706930159792552986853409),(245,9150598470542459920441),(251,14228750536),(256,9335137998014275797193),(257,119311441690777),(258,196828017123363),(262,15100805274),(263,12322934004626560901137),(264,105563720744993),(277,886437612163876186140134916160),(281,132506252402848),(285,1022572930636008767783925579810),(288,138550948642846),(289,14430134386),(291,18943588268311194510422001581677608983),(294,36572404390318332344270870),(298,1099002567986659442),(304,12987052816778589241376),(308,1855545176132223056),(309,134705409843314),(312,139104664330354),(313,9150422813659485626426),(320,14295916658),(323,123705595469969),(328,3800421122590466367502),(343,132505379938449),(344,132506251927705),(349,963872578529910807),(353,9150670557827942711496),(355,139104060350578),(357,15100797085),(360,1116971880478400527),(363,128655746875456),(364,26296202859679909463449626),(365,139102651031666),(395,128655343878160),(397,10537295986),(410,138550948593688),(413,118761685311602),(422,14429667442),(461,1058464120469282930),(468,74962293205176722878677106),(481,102265185525790),(508,436896997509955606),(512,139100368904306),(516,118761685434482),(519,534852967607865303783185719431),(562,36574286124867380446691360),(566,123616834470152191827386402),(572,8264938578374533824545),(622,131955691233424),(677,15705358563),(742,1008905284121591904),(788,86749762154834328348262425),(810,1837536825339363386),(812,37783396393906147640672288),(827,2312442300355490579888528234397714),(834,3547423),(837,3481873),(843,3416349),(844,3383583),(860,3383607),(873,3547457),(887,12322934004627232448586),(894,1008911880251637793),(911,123709554942109),(912,3449191),(922,299616552525258930575983132742),(925,945799904360652814),(934,11806208973589243494429),(980,14362820694),(1012,864771402066083904),(1039,127243907148985244444270679),(1048,128655344189494),(1055,9150593984536695742522),(1060,15704998013),(1088,9150404801458388541468),(1114,136355146842232),(1127,3383655),(1129,19647258430245742634549270),(1130,9150621011627119288416),(1131,9150593972441799458873),(1133,3449209),(1136,26599578080260235488075793),(1144,29319698112917294823981078),(1149,14362001441),(1151,1080963972637270070),(1162,19647258394216945615552526),(1167,3514721),(1169,3481935),(1174,19647073926779507122053142),(1175,26296534923593984359268377),(1176,16926990787607296603275286),(1178,9335065930524431892640),(1179,3449175),(1181,26599578080260235488083990),(1182,3383639),(1188,1116998270905163831),(1196,3383631),(1199,4169279430226541232145),(1217,3481969),(1237,16979501165),(1239,139104597450987),(1241,19647258430258388293386262),(1257,118211594494102),(1270,15101141152),(1272,9150404794861318774800),(1275,15772262554),(1296,4169450606598088638534),(1301,139103993348301),(1305,16926990841650492131721238),(1309,26599578080272879938953242),(1312,15772303565),(1323,139104597401805),(1330,138551350526011),(1335,187),(1341,10551929453568162258970),(1346,864790096045736000),(1354,1035945574924869696),(1362,103375628089502813068115986),(1364,1261651),(1366,1585329197751664672),(1380,8892141388779454971934),(1385,8892141388778314014750),(1387,139104396075189),(1389,1135033562417520711),(1412,1080969470195408960),(1420,15771869323),(1439,9335151485171711508636),(1456,11437373169657520111647),(1460,9150688561780017922200),(1461,1504258906229702670),(1492,151046518514938761147261861910),(1494,931005871798895159290219675704),(1507,34155991619645371098333201),(1509,1080950778497736734),(1538,136351925076083),(1541,128657894359136),(1547,183),(1555,711654509541597217),(1562,76473450479738993235148974),(1563,159),(1580,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x26bc335826b1869 0x40c007405f8b82 0x22043d0800f9366 0xadc05f891480c3) (w 0x17c01682a7056a 0xc6c3d480df00ba 0x146c200834d01ee 0xcc400740638336)) (q (w 0x1bba007c8c3011e 0x5ec37f88951246 0x2a41fd87750996 0x20dc49781030f2e) (w 0x19621588ad1176 0x1c2405988ff04c1 0xc4381893d0da6 0x354414403189c2))) (q (q (w 0xc406f802d049a 0xc6c24287a900ca 0x146c031851d069a 0xd5c60b8061001e) (w 0x52402a814f06b2 0x3e000801f0336 0x22343c7817b0ed9 0x15615b811e8063)) (q (w 0xb0a030cba911a5 0x1cea031c5c10402 0x12a032c06308ba 0xdc421885a70286) (w 0x1024059854b0a32 0x12e12180670372 0x1ea2032c24300c9 0x22b400080650522)))) (q (q (q (w 0x305c41b88b5003e 0xb44013801880cb 0x22d42e082c700ca 0x35401e40658002) (w 0xb441781331052 0x1ea434d8937032e 0x434c86c9009e 0x18a027c119003e)) (q (w 0x90c036806980fa 0xb402687a900aa 0xaea026c001003e 0x1342a588310372) (w 0x19402781a30032 0x305c0078001003e 0x90c16d8062809b 0x13c01687a8809f))) (q (q (w 0x2ab426c80ce809f 0x1e5c520820280c7 0x68c07780f30812 0x225403187150d0a) (w 0x19603682431176 0x18442080631095 0x1b24384804b01de 0x12e033833100da)) (q (w 0x10c42d382c703ed 0x68c07789d30a32 0x6e4032804b0d32 0x1ca025c24300ce) (w 0x225400683f908ce 0x25244f884a502f6 0x18410781211476 0x213c45d883707f6))))) (q (q (q (q (w 0x305c00f88a1115a 0x1c2434e8923009a 0x3600781a30d32 0x13840998aad1151) (w 0x20a446b806080cb 0x5ec01b40679082 0x20bc4198781008a 0x1954179846c806f)) (q (w 0xb641e888431096 0xdc19880b300c2 0x3403280670c52 0x260c3648709040a) (w 0x1a6446d89370e42 0xb40d1869b0d3a 0x3c00f804b0f52 0x16840268001182e))) (q (q (w 0xcc416c87a8801b 0xc41881b9059a 0x80a001c54b116a 0x1e64204803783b2) (w 0x3bc08180f30f52 0x230c41c833100c2 0x305c001800d10a2 0xe000801f001e)) (q (w 0x116c21d80570009 0x41a6400596d6 0x196c0bf400d8292 0x210441f865908ca) (w 0xcd2007c7a9109e 0xa0400b81f70226 0x5e4fb851b090a 0x8c4552816b0df1)))) (q (q (q (w 0x1c0c35c8b6115b6 0x2cc0a5801b0d92 0x212400b81730f46 0x343d48103001e) (w 0x400186570292 0x7c423884f0fc6 0x3660b81271042 0x2ec26c833b0751)) (q (w 0xe6c33b8637175a 0xe0c32d822f11b6 0x28cc34d817306fe 0x195c0d188d31262) (w 0x213c3f188430006 0x340938821108e 0x305c00081b90a96 0xdc3c14017803e))) (q (q (w 0x5c07780f30812 0x400f81b90a96 0x9ca00bcc171042 0x24dc0638bad0562) (w 0xe0c32d822f11b6 0x234c498869b02e6 0x3c0818a7b05b2 0x49c00680170f52)) (q (w 0x195c42788471042 0x193400f8c170006 0x90c03440038006 0x17c07b803a801b) (w 0x1e94009805d0a36 0x3e41d8149029e 0x1ea400680270781 0x68c34d89370266)))))) (q (q (q (q (q (w 0xb1c0078c17009e 0x66c32688670b82 0x7c42e88651076 0x3e00188570002) (w 0xd343d48a9500b5 0xfdc11540178292 0x3bc0dc84d70a8a 0x233c00c81a30776)) (q (w 0x18c38a87090d0a 0x218400080170486 0x6e0018865003e 0x9e270824711e1) (w 0x5c013801b0f51 0x400788611612 0x2174432883b0fce 0x3e0018857003e))) (q (q (w 0x10c56b80510079 0xc00f883b14ca 0x238200bc00f0002 0x7d43c2876309ce) (w 0x53c10687a503e2 0x139c49d401b8292 0x1d8c0bd878501ea 0x1ea454a801b12be)) (q (w 0x2194000883b00da 0x5c430800f003e 0x600182d70006 0x170407882c7055d) (w 0x1bb449b8aa48007 0x54406d80050df2 0x23ec1fd819d033e 0xacc00c4005800e)))) (q (q (q (w 0x1364242851b081e 0x1bf405584c90996 0x23ec0cd802b07f6 0x11e405b400f800e) (w 0x1a140d480810032 0xe40db800f0e06 0x3e0cd86fd0156 0x1c47d8c170059)) (q (w 0x199430781ac802f 0x25642dc88db0e5e 0x6e2298a210dda 0x1cf42ee89ab0359) (w 0x132c37f893d1306 0x6c2158519090a 0x1400b800f08ba 0xac00388fb07f6))) (q (q (w 0x210432987ef021e 0xc6c58c81dd002a 0x1734001889111aa 0x1bf410884010356) (w 0x66c01f80c31816 0x1600f80010396 0x3e52b826b1455 0x14fc26e81f7126a)) (q (w 0xc5c075854113da 0x6a00ac03f036e 0x15f41fd85190856 0xd422e80590502) (w 0x6dc2a0817b0092 0x5e108800711f6 0xcd2008c011109d 0x10400a8017050e))))) (q (q (q (q (w 0x14018803f0422 0x71c0e181cb0336 0x2a12002c01f0002 0xe07b84010006) (w 0x1cbc3988025103d 0x2aa439a401589c2 0x1994335860f030e 0x16e4074800711f6)) (q (w 0x5402385dd054e 0xc4308b090afa 0xc6c58c87e90072 0xb5c32680210016) (w 0x20ec3f38a95007e 0x2ac00f885d0422 0x215c270819b0dfa 0x1c47d800510ca))) (q (q (w 0x3c52040038002 0x8ec2dc82688017 0x2c0fb84a3058e 0x27b429f845d09b2) (w 0xb5c32688670a82 0x104430857d007e 0x1f9c00388fb036e 0x7c42e88651076)) (q (w 0xc0cd8001000a 0x952001c0230003 0x2b2400c40058b4e 0x560968018801f) (w 0x23ea00cc0550031 0x4040604007800e 0x247c5568533000e 0x1cf43a28959127a)))) (q (q (q (w 0x1f1a003c57d0c72 0x1c26c84e1019e 0x1ee43e983c31796 0x46c3e787d70f92) (w 0x1e1878c590002 0x6e62c80010785 0x3e009800f023d 0x1bf40098ad301f5)) (q (w 0x17043e187c9184e 0x3400a80528027 0x1b4448f87c90032 0x4c007879b032e) (w 0x1c00d85c1058e 0x43eb87c3061e 0x3164000824118b2 0x5b45e34007986e))) (q (q (w 0x1e6c13880490eb2 0xbc1b883770cd2 0xf2006c7d30afa 0x9041e1800d001e) (w 0x1f0c3e787c1000e 0xc3c62c80010236 0x5c0058482801b 0x90400e854113da)) (q (w 0x1c00681b7007e 0x316400087c30f9e 0x8cc15881d0801b 0x32007c71f03c6) (w 0x3c01e400d986e 0x146417d8004801f 0x12c41638669167e 0x2c07681f716d2))))))) (q (q (q (w 0x3164165853f13da 0x132409280a0800b 0x1ac0bc83fb08d6 0x1a5c3458231045e) (w 0xb3c1ac892d127a 0x1b2436586cf05a6 0x1d3407c892f055a 0x1ed43cb877506ee)) (q (w 0x6dc0f381e903d6 0x1b400282cb00a6 0xc3c45d8c050022 0x1f5c432884f000e) (w 0x22843ff8c590002 0x42002c00d115a 0x343eb8005001e 0x662c8001000e))) (q (q (w 0x2002cc370f81 0x2400240018046 0x16000865118b2 0x31640048c370065) (w 0x601180050002 0x6000830f0051 0x462c80030f7d 0x5378c37182e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h23 h39 h55 h59 h61 h95 h97 h109 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4014,(R u1 Z8 1),(R u1 Z8 1)⟩,Z824,Z1780,Z2948⟩,⟨⟨Z300,Z4119,Z300,Z300⟩,(R u18 Z1087 18),(R Z2059 u103 103),Z3335⟩,⟨Z530,(R u82 Z1325 82),Z2261,Z3722⟩,⟨Z700,Z1514,Z2654,Z3923⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z907 82),(R u98 Z1837 98),Z3001⟩,⟨⟨Z379,Z4149,Z379,Z379⟩,(R u95 Z1169 95),(R Z2114 u97 97),Z3467⟩,⟨Z571,(R u95 Z1373 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3787⟩,⟨Z735,Z1542,Z2700,Z3944⟩⟩,⟨⟨⟨Z176,Z4056,Z176,Z176⟩,Z961,(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1226,Z2179,Z3579⟩,⟨Z614,Z1432,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3861⟩,⟨Z782,(R u95 Z1600 95),Z2781,Z3965⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4075,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1009 82),(R u39 Z2014 39),(R Z3203 u64 64)⟩,⟨Z486,Z1271,Z2229,Z3642⟩,⟨(R u109 Z653 109),(R u95 Z1476 95),Z2594,Z3902⟩,⟨Z805,(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u55 55) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1793 u97 97) u103 103),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u39 Z318 39),Z4123,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1108 82),Z2068,Z3388⟩,⟨Z545,(R u82 Z1332 82),Z2267,Z3758⟩,⟨Z709,Z1528,Z2679,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z914 82),Z1850,Z3012⟩,⟨⟨Z388,Z4154,Z388,Z388⟩,Z1197,(R u34 Z2125 34),Z3495⟩,⟨Z590,Z1394,Z2344,Z3800⟩,⟨(R (R Z750 u31 31) u47 47),Z1548,Z2733,Z3950⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,Z967,(R u98 Z1938 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u65 Z434 65),Z1230,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z618,Z1438,Z2525,Z3866⟩,⟨Z786,(R Z1627 u31 31),Z2788,Z3972⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,(R u39 Z2020 39),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z504,Z1282,Z2235,Z3670⟩,⟨(R u109 Z660 109),(R u95 Z1485 95),(R (R Z2620 u55 55) u59 59),Z3909⟩,⟨Z812,(R u34 (R Z1729 u2 2) 34),Z2901,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4026 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2966⟩,⟨⟨Z331,Z4137,Z331,Z331⟩,(R u82 Z1119 82),Z2093,Z3434⟩,⟨Z556,(R (R Z1363 u31 31) u59 59),Z2271,Z3762⟩,⟨(R Z719 u110 110),Z1533,Z2690,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,Z937,(R u109 Z1886 109),Z3071⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,Z1212,(R u98 Z2145 98),Z3506⟩,⟨Z605,Z1401,Z2448,Z3828⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1588 95) 127),(R (R Z2748 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4064,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z974 18),(R Z1955 u110 110),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u65 Z443 65),Z1239,(R Z2218 u111 111),Z3618⟩,⟨Z630,Z1442,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),Z2795,Z3976⟩⟩,⟨⟨⟨Z276,Z4095,Z276,Z276⟩,Z1058,Z2051,Z3317⟩,⟨Z513,Z1287,Z2252,Z3686⟩,⟨Z671,Z1500,(R (R Z2641 u119 119) u123 123),Z3914⟩,⟨Z816,(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4030 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z901 82),(R u98 Z1827 98),Z2994⟩,⟨⟨Z361,Z4143,Z361,Z361⟩,(R u95 Z1157 95),(R u109 Z2102 109),Z3460⟩,⟨Z562,(R u95 Z1368 95),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3769⟩,⟨(R Z723 u110 110),Z1538,Z2694,Z3939⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,Z949,Z1905,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,Z1222,(R u98 Z2158 98),Z3572⟩,⟨Z609,Z1424,(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨Z778,(R u127 (R u95 Z1595 95) 127),Z2753,Z3961⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4071,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z999 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u61 Z3183 61)⟩,⟨(R u65 Z450 65),Z1260,Z2223,Z3635⟩,⟨(R u109 Z648 109),(R u61 Z1466 61),(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨Z794,(R u95 Z1638 95),Z2805,Z3980⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,Z1069,Z2055,Z3325⟩,⟨Z522,(R u82 Z1316 82),Z2256,Z3706⟩,⟨Z692,Z1504,(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨Z820,(R u39 Z1751 39),(R u61 Z2919 61),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,Z828,Z1781,Z2958⟩,⟨⟨(R u39 Z304 39),Z4120,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1089 18),(R Z2060 u103 103),Z3337⟩,⟨Z531,(R u82 Z1328 82),Z2262,Z3724⟩,⟨Z702,Z1515,Z2671,Z3924⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z909 82),(R u98 Z1838 98),Z3003⟩,⟨⟨Z382,Z4150,Z382,Z382⟩,(R u95 Z1172 95),Z2117,Z3488⟩,⟨Z574,(R u95 Z1378 95),Z2341,Z3789⟩,⟨(R (R Z747 u31 31) u47 47),Z1545,(R u61 Z2708 61),Z3945⟩⟩,⟨⟨⟨Z177,Z4057,Z177,Z177⟩,Z962,(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4167,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2185,Z3589⟩,⟨Z615,Z1433,(R (R Z2486 u111 111) u128 128),Z3862⟩,⟨Z783,Z1606,Z2782,Z3966⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),(R u39 Z2016 39),Z3221⟩,⟨Z489,Z1274,Z2230,Z3661⟩,⟨(R u109 Z654 109),Z1479,Z2604,Z3903⟩,⟨Z807,(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1794 u97 97) u103 103),(R Z2963 u125 125)⟩,⟨⟨(R Z321 u23 23),Z4134,(R Z321 u23 23),(R Z321 u23 23)⟩,(R u82 Z1109 82),Z2080,Z3395⟩,⟨Z546,(R u82 Z1334 82),Z2268,Z3759⟩,⟨Z711,Z1529,Z2680,Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R Z916 u66 66) 82),Z1852,Z3013⟩,⟨⟨Z391,Z4155,Z391,Z391⟩,Z1200,(R u34 Z2128 34),Z3496⟩,⟨Z593,Z1395,Z2345,Z3813⟩,⟨Z751,Z1551,Z2736,Z3952⟩⟩,⟨⟨⟨Z187,Z4061,Z187,Z187⟩,Z969,(R u98 Z1943 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u65 Z437 65),Z1234,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z619,Z1439,(R Z2537 u97 97),Z3868⟩,⟨Z787,(R (R Z1628 u31 31) u64 64),Z2789,Z3973⟩⟩,⟨⟨⟨Z249,Z4085,Z249,Z249⟩,(R Z1046 u23 23),(R u39 Z2021 39),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1283,Z2240,Z3680⟩,⟨(R u109 Z663 109),(R u95 Z1487 95),Z2623,Z3911⟩,⟨Z813,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4027 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2968⟩,⟨⟨Z332,Z4138,Z332,Z332⟩,(R u82 Z1120 82),Z2094,Z3439⟩,⟨Z558,(R (R Z1364 u31 31) u59 59),Z2273,Z3763⟩,⟨(R Z720 u110 110),Z1534,Z2691,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z938 u23 23),(R u109 Z1887 109),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1214,(R u98 Z2151 98),Z3524⟩,⟨Z606,Z1404,(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1589 95) 127),(R (R Z2750 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4065,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z985 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u65 Z446 65),Z1247,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z632,Z1447,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z791,(R u95 Z1633 95),Z2799,Z3977⟩⟩,⟨⟨⟨Z283,Z4097,Z283,Z283⟩,Z1059,Z2052,Z3318⟩,⟨Z518,(R u18 Z1293 18),Z2253,Z3688⟩,⟨Z677,Z1501,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨Z817,(R u98 Z1740 98),Z2912,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4031 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z902 82),(R u98 Z1828 98),Z2995⟩,⟨⟨Z372,Z4144,Z372,Z372⟩,(R u95 Z1160 95),(R u109 Z2103 109),Z3463⟩,⟨Z563,Z1369,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3773⟩,⟨Z724,Z1539,Z2696,Z3940⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,Z950,(R u34 Z1906 34),Z3111⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1223,(R u98 Z2163 98),Z3575⟩,⟨Z611,Z1428,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3854⟩,⟨Z779,(R u127 (R u95 Z1597 95) 127),Z2755,Z3962⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4072,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u61 Z3184 61)⟩,⟨(R u65 Z452 65),Z1265,Z2224,Z3637⟩,⟨Z650,(R Z1468 u31 31),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z795,(R u95 Z1640 95),Z2859,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,Z1070,Z2056,Z3327⟩,⟨Z524,(R u82 Z1319 82),Z2257,Z3716⟩,⟨Z695,Z1510,Z2647,Z3919⟩,⟨Z821,(R u39 Z1763 39),(R u61 Z2931 61),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4017 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),Z1782,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u39 Z309 39),Z4121,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1103 82),Z2064,Z3339⟩,⟨Z542,(R u82 Z1329 82),Z2265,Z3745⟩,⟨Z703,Z1516,Z2673,Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z910 82),(R u98 Z1839 98),Z3004⟩,⟨⟨Z383,Z4151,Z383,Z383⟩,(R Z1178 u119 119),(R u34 Z2119 34),Z3489⟩,⟨Z580,(R u95 Z1379 95),Z2342,Z3791⟩,⟨(R (R Z748 u31 31) u47 47),Z1546,(R u61 Z2717 61),Z3946⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z963,(R u98 Z1932 98),(R Z3121 u123 123)⟩,⟨(R u1 Z424 1),Z1228,(R (R Z2191 u47 47) u59 59),Z3602⟩,⟨Z616,Z1436,Z2488,Z3863⟩,⟨Z784,Z1617,Z2783,Z3967⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4077,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1012 82),(R u39 Z2017 39),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z497,Z1277,Z2231,Z3665⟩,⟨(R u109 Z657 109),Z1481,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z808,(R u34 (R u1 Z1669 1) 34),Z2897,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4023 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1795 u97 97) u103 103),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z328,Z4135,Z328,Z328⟩,(R u82 Z1113 82),(R Z2089 u45 45),Z3399⟩,⟨Z547,Z1337,Z2269,Z3760⟩,⟨Z714,Z1530,Z2681,Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,Z917,(R u39 Z1856 39),Z3015⟩,⟨⟨Z393,Z4156,Z393,Z393⟩,Z1202,(R u34 Z2134 34),Z3500⟩,⟨Z594,Z1399,(R Z2354 u45 45),Z3823⟩,⟨Z752,(R u127 (R u95 Z1583 95) 127),Z2745,Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,Z970,(R u98 Z1944 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u65 Z440 65),Z1235,Z2198,Z3616⟩,⟨Z620,Z1440,(R Z2538 u97 97),Z3872⟩,⟨Z788,(R (R Z1629 u31 31) u64 64),Z2793,Z3974⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1053,Z2028,(R (R Z3228 u110 110) u125 125)⟩,⟨(R Z510 u66 66),Z1285,Z2242,Z3683⟩,⟨(R u109 Z664 109),Z1490,Z2624,Z3912⟩,⟨Z814,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4028 u23 23),Z88,Z88⟩,(R u18 Z894 18),(R u34 Z1813 34),Z2977⟩,⟨⟨Z343,Z4139,Z343,Z343⟩,(R u82 Z1121 82),(R u109 Z2096 109),Z3445⟩,⟨Z559,(R (R Z1366 u31 31) u59 59),Z2275,Z3764⟩,⟨(R Z721 u110 110),Z1535,Z2692,Z3937⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R Z940 u23 23),(R u109 Z1898 109),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1215,(R u98 Z2152 98),Z3559⟩,⟨Z607,Z1413,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),(R Z2751 u125 125),Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z997 82),(R (R u39 Z1980 39) u47 47),(R u61 (R Z3149 u45 45) 61)⟩,⟨(R u65 Z447 65),Z1248,(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨(R Z643 u45 45),(R u61 Z1454 61),(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨Z792,(R u95 Z1634 95),Z2802,Z3978⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,Z1064,Z2053,Z3321⟩,⟨Z519,(R u18 Z1297 18),Z2254,Z3697⟩,⟨Z679,Z1502,(R Z2643 u119 119),Z3916⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2917 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4032 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z903 82),(R u98 Z1829 98),Z2997⟩,⟨⟨Z377,Z4147,Z377,Z377⟩,(R u95 Z1166 95),Z2106,Z3464⟩,⟨Z564,Z1370,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3774⟩,⟨Z725,Z1540,Z2697,Z3942⟩⟩,⟨⟨⟨Z174,Z4051,Z174,Z174⟩,Z952,(R u34 Z1910 34),Z3112⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,(R Z2166 u110 110),Z3577⟩,⟨Z612,Z1429,(R (R Z2483 u110 110) u111 111),Z3858⟩,⟨Z780,(R u127 (R u95 Z1598 95) 127),Z2767,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4073,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1007 82),Z2011,(R u61 Z3185 61)⟩,⟨Z455,Z1267,Z2226,Z3639⟩,⟨(R u109 Z651 109),(R u95 Z1474 95),(R u98 (R u82 Z2586 82) 98),(R Z3900 u23 23)⟩,⟨Z796,(R Z1658 u128 128),(R (R Z2880 u55 55) u64 64),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4117,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1072,Z2057,Z3328⟩,⟨Z525,(R u82 Z1322 82),Z2258,Z3719⟩,⟨Z698,Z1512,Z2652,Z3921⟩,⟨Z822,(R u39 Z1764 39),Z2946,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4018 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z836 1) 18),Z1792,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u39 Z315 39),Z4122,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1107 82),Z2067,Z3359⟩,⟨Z543,(R u82 Z1331 82),Z2266,Z3756⟩,⟨Z705,Z1525,Z2678,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z912 82),(R u98 Z1841 98),Z3010⟩,⟨⟨Z386,Z4152,Z386,Z386⟩,Z1182,(R u34 Z2122 34),Z3493⟩,⟨Z588,(R Z1391 u123 123),Z2343,Z3794⟩,⟨(R (R Z749 u31 31) u47 47),Z1547,Z2732,Z3947⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,Z964,(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1229,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z617,Z1437,Z2513,Z3864⟩,⟨Z785,Z1623,Z2787,Z3970⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4078,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1021,(R u39 Z2019 39),(R (R Z3225 u125 125) u128 128)⟩,⟨Z498,Z1280,Z2233,Z3668⟩,⟨(R u109 Z659 109),(R u95 Z1484 95),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z810,(R u34 Z1723 34),Z2898,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4025 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z862 65) 82),Z1799,Z2965⟩,⟨⟨Z329,Z4136,Z329,Z329⟩,(R u82 Z1115 82),(R u109 Z2091 109),Z3412⟩,⟨Z551,Z1341,Z2270,Z3761⟩,⟨Z718,Z1532,Z2682,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,(R Z1877 u45 45),Z3017⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,Z1211,(R u34 Z2135 34),Z3505⟩,⟨Z599,Z1400,Z2435,Z3826⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1586 95) 127),(R (R Z2747 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4063,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z971 18),(R u98 Z1950 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u65 Z441 65),Z1236,(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨Z621,Z1441,(R Z2539 u97 97),Z3874⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),Z2794,Z3975⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,Z1057,Z2031,(R (R Z3229 u110 110) u128 128)⟩,⟨Z512,Z1286,Z2250,Z3684⟩,⟨Z665,(R Z1498 u125 125),Z2636,Z3913⟩,⟨Z815,(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4029 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2992⟩,⟨⟨(R Z352 u103 103),Z4140,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1126,(R u109 Z2097 109),Z3452⟩,⟨Z561,(R (R Z1367 u31 31) u59 59),(R u109 Z2320 109),Z3765⟩,⟨(R Z722 u110 110),Z1536,Z2693,Z3938⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4048,(R Z164 u2 2),(R Z164 u2 2)⟩,Z948,(R (R Z1901 u97 97) u103 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,Z1218,(R u98 Z2157 98),Z3560⟩,⟨Z608,Z1423,(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R (R Z2752 u119 119) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4070,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z998 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3177⟩,⟨(R u65 Z449 65),Z1251,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z646,(R u61 Z1457 61),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨Z793,(R u95 Z1637 95),Z2804,Z3979⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,Z1065,Z2054,Z3324⟩,⟨Z521,(R u18 Z1299 18),Z2255,Z3703⟩,⟨Z681,Z1503,(R (R Z2645 u119 119) u123 123),Z3917⟩,⟨Z819,Z1746,(R u61 Z2918 61),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4033 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z906 82),(R u98 Z1836 98),Z2998⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,Z1167,(R u109 Z2109 109),Z3465⟩,⟨Z565,(R u95 Z1372 95),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3784⟩,⟨Z726,Z1541,Z2699,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z175,Z4054,Z175,Z175⟩,Z953,(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z2170,Z3578⟩,⟨Z613,Z1430,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3860⟩,⟨Z781,(R u127 (R u95 Z1599 95) 127),Z2778,Z3964⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1008 82),(R u39 Z2013 39),(R u61 Z3187 61)⟩,⟨(R Z483 u2 2),Z1268,Z2228,Z3641⟩,⟨Z652,(R u95 Z1475 95),(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1082 18),(R Z2058 u103 103),Z3333⟩,⟨Z529,(R u82 Z1323 82),Z2259,Z3721⟩,⟨Z699,Z1513,Z2653,(R Z3922 u23 23)⟩,⟨Z823,Z1770,Z2947,Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
