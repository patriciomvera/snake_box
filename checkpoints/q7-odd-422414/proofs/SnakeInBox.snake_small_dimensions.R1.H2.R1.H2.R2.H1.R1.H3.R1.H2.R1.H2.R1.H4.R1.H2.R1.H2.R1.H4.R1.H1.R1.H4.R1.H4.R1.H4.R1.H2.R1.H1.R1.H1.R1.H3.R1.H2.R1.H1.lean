import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2575931 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131951999451166) (lf 155659) (lf 155659)) (lf 106113677893785) (lf 118210990497927) (lf 16040943847)) (node (node (lf 43433863553039) (lf 12483264570) (lf 43433863553039) (lf 43433863553039)) (lf 102816082665643) (lf 133605092925651) (lf 1711436585663037532)) (node (node (lf 30238650343447) (lf 133055940280416) (lf 30238650343447) (lf 30238650343447)) (lf 30240126951443) (lf 123709622493337) (lf 3178821)) (node (lf 711654513434574986) (lf 136901614297241) (lf 1908965) (lf 100065222246416))) (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 13490512009) (lf 132506990739632)) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (lf 1417387) (lf 16443449557) (lf 3383707)) (node (node (lf 100615582834823) (lf 131957099724906) (lf 100615582834823) (lf 100615582834823)) (lf 3825639445) (lf 12765561280206010400794) (lf 3424599)) (node (lf 1288047087694594062) (lf 12953542837) (lf 1071984270166999206) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 123156980039726) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 13758980237) (lf 112434676543674628493180980)) (node (node (lf 6493974569610265067656) (lf 117661569302606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1071953480082866342) (lf 122609976631495) (lf 3178789)) (node (lf 1253401) (lf 1396146674501828630) (lf 123160135106716) (lf 3342691)) (node (lf 1318945) (lf 12953526433) (lf 9150666052579048063144) (lf 10201563160))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 8486322021408760414342) (lf 1071978770998018190) (lf 136905574121656)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 66526963769429) (lf 3277107)) (node (lf 17044376608787) (lf 35737953558553) (lf 123709958095064) (lf 3375481)) (node (lf 53330676293661) (lf 1745097) (lf 1941613) (lf 128653330300956)))) (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 123708011454621) (lf 8486466157489772093634) (lf 16040911023)) (node (node (lf 43432789794823) (lf 117660629778496) (lf 43432789794823) (lf 43432789794823)) (lf 102816082649227) (lf 1089987672217763986) (lf 3187075)) (node (node (lf 30238650327059) (lf 15705350250) (lf 30238650327059) (lf 30238650327059)) (lf 133603213615283) (lf 136904298930329) (lf 3342661)) (node (lf 10478164982626875818004) (lf 106115288604825) (lf 57731273252903) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 368681) (lf 1044953874296258696) (lf 134706483716307)) (node (node (lf 113811198697607) (lf 1597530) (lf 113811198697607) (lf 113811198697607)) (lf 1417357) (lf 16443416725) (lf 3490073)) (node (node (lf 118208171532435) (lf 133057014022256) (lf 118208171532435) (lf 118208171532435)) (lf 1482931) (lf 68725987057755) (lf 3277145)) (node (lf 122606352326811) (lf 12550774941) (lf 1908841) (lf 105563317338136))) (node (node (node (lf 110512261177481) (lf 11677958190) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 1062970472097464460) (lf 1103514964915290292)) (node (node (lf 792721505079378056) (lf 15369617486) (lf 792721505079378056) (lf 792721505079378056)) (lf 1450033) (lf 999917878962176198) (lf 3326245)) (node (lf 101715631349911) (lf 101717107957911) (lf 15101321423) (lf 3539303)) (node (lf 53328528793629) (lf 680003) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 6510206993) (lf 1024115)) (node (node (lf 14161207443) (lf 827482) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 66526963769369) (lf 3424567)) (node (lf 50031738724379) (lf 35737953542169) (lf 123709823844512) (lf 3187075)) (node (lf 53330676293649) (lf 1876181) (lf 110016382146554406048989228) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (lf 123708011454609) (lf 598087) (lf 7584194609)) (node (node (lf 113809185431691) (lf 15369502784) (lf 113809185431691) (lf 113809185431691)) (lf 6862972516324592599178) (lf 5704933397) (lf 3285391)) (node (node (lf 47832447049751) (lf 16242221170) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 9150562459341049888920) (lf 3440975)) (node (lf 121506572230805) (lf 7084382990303170461848) (lf 1612345298024710182) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 16643981347) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 927853687049044106) (lf 134156727894226)) (node (node (lf 7600842271574581174410) (lf 15705071722) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 26941189316623) (lf 1540279456911376406) (lf 3391773)) (node (node (lf 118209782210711) (lf 16241361010) (lf 118209782210711) (lf 118209782210711)) (lf 12416622741) (lf 53332555767837) (lf 3375457)) (node (lf 122606218076311) (lf 102266662387868) (lf 132506789404873) (lf 10201284632))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 1504245711217672206) (lf 1693419988130267224)) (node (node (lf 3422724115) (lf 133054732320846) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 999917878962077846) (lf 3326251)) (node (lf 119309428072601) (lf 101167352135830) (lf 14966972575) (lf 3309933)) (node (lf 35736342749201) (lf 1728707) (lf 130307900137643) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 12482986042) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 6510157841) (lf 942187)) (node (node (lf 86321931657363) (lf 16107044954) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 119311441764505) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 106115288719541) (lf 8634112179769926238370) (lf 3416479)) (node (lf 123705863954589) (lf 56630687899719) (lf 132507057627309) (lf 13087522846)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 319523) (lf 860233) (lf 132507124990184)) (node (node (lf 96217938927759) (lf 133053792796736) (lf 96217938927759) (lf 96217938927759)) (lf 3288703019) (lf 14832804051) (lf 3449251)) (node (node (lf 118207768879251) (lf 1876092) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 6241869851) (lf 3244369)) (node (lf 121506572181645) (lf 12550824107) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 100067235512366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482925) (lf 893005) (lf 2007157)) (node (node (lf 3288473615) (lf 16643981379) (lf 3288473615) (lf 3288473615)) (lf 1360112928808026126) (lf 119311441748119) (lf 3440927)) (node (lf 7896026205551489900690) (lf 16443154581) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 999887088878043286) (lf 175926222979104) (lf 136905372803273) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 12214640694) (lf 2885902347) (lf 2885902347)) (lf 127005338427527) (lf 1071978770998051014) (lf 136905641238745)) (node (node (lf 3422773267) (lf 123159664394326) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 53332287348809) (lf 3457327)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 1585320401323098144) (lf 3539313)) (node (lf 35736342732825) (lf 1646787) (lf 1071986469458690218) (lf 123155772080156))) (node (node (node (lf 17043571204107) (lf 128655343566906) (lf 17043571204107) (lf 17043571204107)) (lf 15637749897) (lf 50033618231379) (lf 876603)) (node (node (lf 954862087519248530) (lf 15369764960) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084346957107568115856) (lf 136903762043081) (lf 3473729)) (node (lf 102814874558611) (lf 106115288719513) (lf 860261) (lf 86871082516496)) (node (lf 106113677910161) (lf 118211393167559) (lf 16175194347) (lf 123155906297886))))) (node (node (node (node (node (lf 286731) (lf 136350046027806) (lf 286731) (lf 286731)) (lf 123705863938201) (lf 118211393151111) (lf 16040943823)) (node (node (lf 25840603750411) (lf 12885450816) (lf 25840603750411) (lf 25840603750411)) (lf 96218878664843) (lf 133604958691475) (lf 1958111)) (node (node (lf 47830836387863) (lf 136354475212896) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3195205)) (node (lf 837755303000948874) (lf 106115288703129) (lf 1941733) (lf 102264245534736))) (node (node (node (lf 4764852231) (lf 1876131) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 15638143177) (lf 1990771)) (node (node (lf 113811198697611) (lf 14362001475) (lf 113811198697611) (lf 113811198697611)) (lf 15906218155) (lf 14564368533) (lf 3211529)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 7852204085) (lf 1810525) (lf 3473751)) (node (lf 1288047087694561294) (lf 12953542829) (lf 1044962122311188646) (lf 10939990040))) (node (node (node (lf 110512261111943) (lf 15369355310) (lf 110512261111943) (lf 110512261111943)) (lf 30239724199943) (lf 15906611405) (lf 136905641320661)) (node (node (lf 720655664502898824) (lf 13825163342) (lf 720655664502898824) (lf 720655664502898824)) (lf 1071953480082866318) (lf 122609976631447) (lf 3227941)) (node (lf 84628054144109948558278664) (lf 1396146674501730326) (lf 123160135041180) (lf 3359079)) (node (lf 18144022470681) (lf 12953460897) (lf 8855486620552901755048) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 6510207053) (lf 136905573990584)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 53332287332377) (lf 3309875)) (node (lf 17044376608779) (lf 66524816023607) (lf 1013431976714764448) (lf 3424633)) (node (lf 35736342700049) (lf 1876169) (lf 68727060930667) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 7896134315035445444742) (lf 16040714415)) (node (node (lf 43433863667727) (lf 12885639232) (lf 43433863667727) (lf 43433863667727)) (lf 129205167055019) (lf 1744981) (lf 3195139)) (node (node (lf 47830836371475) (lf 16107044965) (lf 47830836371475) (lf 47830836371475)) (lf 133602810945683) (lf 136903761928345) (lf 3211591)) (node (lf 10478164982626875817996) (lf 136902151184553) (lf 1612345848116297798) (lf 113259361976336))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 1663051) (lf 134706483716275)) (node (node (lf 6420178585566483398790) (lf 15033983072) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1941677) (lf 1761367) (lf 3522841)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (lf 12148170901) (lf 53332555816989) (lf 3391835)) (node (lf 88521357582479) (lf 12953493661) (lf 66528037642343) (lf 13087473688))) (node (node (node (lf 756688309946753158) (lf 105565330604086) (lf 756688309946753158) (lf 756688309946753158)) (lf 96218610196615) (lf 1695823) (lf 1117027413064843444)) (node (node (lf 792721505079361672) (lf 126457662455886) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622125) (lf 8191327264458147414166) (lf 3309863)) (node (lf 119307817394327) (lf 101717107859607) (lf 15101321375) (lf 3309929)) (node (lf 18144022437905) (lf 811075) (lf 7181459499) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 7583948817) (lf 1024107)) (node (node (lf 12013756563) (lf 1876058) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 103972048137830297449857048) (lf 3473719)) (node (lf 50029859659795) (lf 66524816023605) (lf 1859683) (lf 3219847)) (node (lf 88521357631641) (lf 1026937276964864194) (lf 132507057873101) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 1597603) (lf 1335435) (lf 1335435)) (lf 8264866511433774596240) (lf 5973286983) (lf 7584161841)) (node (node (lf 87420906365063) (lf 126456722931776) (lf 87420906365063) (lf 87420906365063)) (lf 8633859947400709554314) (lf 7852499029) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 16643981413) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213598867) (lf 9150593986187708924056) (lf 3457359)) (node (lf 10537361549) (lf 9150449853405433594024) (lf 128108608643271) (lf 9664503824))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 1053954476615417994) (lf 134156727894194)) (node (node (lf 7600842271574581174406) (lf 16107724912) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360113478899417126) (lf 1540278906820018198) (lf 3522845)) (node (node (lf 118209782145159) (lf 16644014200) (lf 118209782145159) (lf 118209782145159)) (lf 16443187381) (lf 68725987057741) (lf 3440993)) (node (lf 122606218076303) (lf 105565197271196) (lf 132506789404841) (lf 123155503644696))) (node (node (node (lf 1006739467) (lf 117659958689846) (lf 1006739467) (lf 1006739467)) (lf 127004935774343) (lf 122609439695047) (lf 1693419988130267192)) (node (node (lf 1812127763) (lf 136353267253326) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 999917328870719638) (lf 3359023)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 1008928926440472734) (lf 3285391)) (node (lf 53328528793617) (lf 1859779) (lf 131407411962027) (lf 113260167282716))) (node (node (node (lf 112710479126669) (lf 123157785346106) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 7584096273) (lf 942171)) (node (node (lf 99516339658901) (lf 16241279066) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 123709622509769) (lf 3375425)) (node (lf 87421711769747) (lf 101717107974297) (lf 8929260084949279064226) (lf 3383707)) (node (lf 88521357598865) (lf 56630687948871) (lf 1080994218402152620) (lf 113260301500446)))) (node (node (node (node (lf 873787397950750854) (lf 14362632278) (lf 873787397950750854) (lf 873787397950750854)) (lf 352291) (lf 598025) (lf 1085498367919587504)) (node (node (lf 113810124972175) (lf 136352327729216) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 16443416787) (lf 3482023)) (node (node (lf 87421443301511) (lf 131956831289446) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 6107586635) (lf 3162451)) (node (lf 8117288054694580748428) (lf 12550758555) (lf 131407143526567) (lf 136349106503696))) (node (node (node (lf 9740205152083120300038) (lf 105564793733166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876141) (lf 630797) (lf 68727597867123)) (node (node (lf 88520417992841) (lf 16644595832) (lf 88520417992841) (lf 88520417992841)) (lf 97318524510375) (lf 122610110881991) (lf 3473695)) (node (lf 7896026202252887867526) (lf 1499191) (lf 123709890928797) (lf 3162467)) (node (lf 999887088878043278) (lf 175926222913568) (lf 136905372803241) (lf 131951596797976))) (node (node (node (lf 5033385995) (lf 15369420854) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 999912930287337614) (lf 136905641238713)) (node (node (lf 5570256915) (lf 14362124374) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 66526963769431) (lf 3506479)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 123710025212121) (lf 3309941)) (node (lf 53328528777241) (lf 1679555) (lf 1071986469458493610) (lf 10469810204))) (node (node (node (lf 17043571204103) (lf 131953878499386) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 63228026216531) (lf 745531)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 8855301943827497320616) (lf 119311441666201) (lf 3506497)) (node (lf 102814874558603) (lf 136902151184567) (lf 893029) (lf 9663963152)) (node (lf 123705863954577) (lf 127007486189767) (lf 16175194343) (lf 15369224222))))) (node (node (node (node (node (lf 286739) (lf 10604216350) (lf 286739) (lf 286739)) (lf 106113677893777) (lf 127007486173319) (lf 16040943791)) (node (node (lf 43432789794827) (lf 13087801408) (lf 43432789794827) (lf 43432789794827)) (lf 129204361732267) (lf 133605092909203) (lf 1949918)) (node (node (lf 30238247673863) (lf 15033401440) (lf 30238247673863) (lf 30238247673863)) (lf 102816619602099) (lf 136904298930377) (lf 3227973)) (node (lf 837756402512576650) (lf 136902151184565) (lf 2007269) (lf 105562780467216))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 14564270217) (lf 7852679251)) (node (node (lf 96217938911367) (lf 14362894422) (lf 96217938911367) (lf 96217938911367)) (lf 1450157) (lf 16443482325) (lf 3211543)) (node (node (lf 118209782161559) (lf 136355146301546) (lf 118209782161559) (lf 118209782161559)) (lf 7852171285) (lf 53332555817045) (lf 3490135)) (node (lf 1288046537603203086) (lf 12953542813) (lf 1071984270166769830) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 131953073193006) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 14832738445) (lf 136905641320629)) (node (node (lf 792713258540826760) (lf 123159127523406) (lf 792713258540826760) (lf 792713258540826760)) (lf 1071953480082833550) (lf 118211661586583) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 1396146124410372118) (lf 121510263619740) (lf 3424615)) (node (lf 18144022470673) (lf 106115221553312) (lf 9150634525732254580904) (lf 10469269532))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 6510207049) (lf 136904768684216)) (node (node (lf 10403111059) (lf 14362312790) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 66526963769417) (lf 3326259)) (node (lf 32437673631771) (lf 31339772715033) (lf 123709958095008) (lf 3449251)) (node (lf 53328528744465) (lf 1745101) (lf 68727060930637) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 8486430125394151096454) (lf 8855513644349823500462)) (node (node (lf 87420906365067) (lf 123158187999296) (lf 87420906365067) (lf 87420906365067)) (lf 129204361715851) (lf 5973385299) (lf 3227907)) (node (node (lf 30238650327047) (lf 16108003440) (lf 30238650327047) (lf 30238650327047)) (lf 102816619585683) (lf 9150593986187843240136) (lf 3342663)) (node (lf 10805813403) (lf 136902151184537) (lf 1612345848116297766) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 16241279011) (lf 10134610055) (lf 10134610055)) (lf 1384611) (lf 129206509478091) (lf 134706483585203)) (node (node (lf 7600770206283894702214) (lf 1876163) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906218125) (lf 1540279456911474758) (lf 3244315)) (node (node (lf 100615985488007) (lf 16107143280) (lf 100615985488007) (lf 100615985488007)) (lf 16443154611) (lf 68725718605853) (lf 3244381)) (node (lf 122606352326807) (lf 12953428125) (lf 108807751488355205353373736) (lf 113259898847256))) (node (node (node (lf 900812294115631238) (lf 12214362166) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 5302214727) (lf 2039929)) (node (node (lf 1204243) (lf 128656685744206) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 999917878962176150) (lf 3244331)) (node (lf 101715094462601) (lf 100617327796375) (lf 14967038159) (lf 3342697)) (node (lf 35736342749209) (lf 1630403) (lf 130307900334283) (lf 105563585773596))) (node (node (node (lf 86321394720907) (lf 113262180548666) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 7584096333) (lf 1024091)) (node (node (lf 14161240211) (lf 15435874394) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 123709622509781) (lf 3506487)) (node (lf 50029859659787) (lf 66524816023593) (lf 106994141370980030466244642) (lf 3375485)) (node (lf 88521357631633) (lf 1630279) (lf 132507057873069) (lf 102265185058846)))) (node (node (node (node (lf 1597579) (lf 13825064995) (lf 1597579) (lf 1597579)) (lf 8265006124671624773784) (lf 7047028807) (lf 1657386792527921200)) (node (node (lf 96216999387271) (lf 128655746220096) (lf 96216999387271) (lf 96216999387271)) (lf 8633913990596238000266) (lf 7852433429) (lf 3326211)) (node (node (lf 87421443301523) (lf 16644874360) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 6241869907) (lf 3490127)) (node (lf 14832345243) (lf 9150449853405299277976) (lf 128108608643239) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 1015843) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 1679437) (lf 134156727763122)) (node (node (lf 7600842271574514024582) (lf 16241279043) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360113478899417102) (lf 122610110882003) (lf 3359007)) (node (lf 6715326495144419672198) (lf 1482901) (lf 53332555702301) (lf 3490145)) (node (lf 122606218043535) (lf 1581121) (lf 136904835915977) (lf 15369175064))) (node (node (node (lf 1812062219) (lf 12214550582) (lf 1812062219) (lf 1812062219)) (lf 100617059360903) (lf 122609439694991) (lf 1693419988130136120)) (node (node (lf 3422740499) (lf 13825441870) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 1777753) (lf 3408175)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 1843297) (lf 3457393)) (node (lf 53330676293663) (lf 696393) (lf 129207851638955) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 15369453626) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524425) (lf 12396716463577138528272) (lf 942139)) (node (node (lf 117108525703317) (lf 16643981402) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 136904298930391) (lf 3408193)) (node (lf 87421711769739) (lf 136901614297269) (lf 8929278099347788546210) (lf 83572547584016)) (node (lf 106113677910169) (lf 56630687883271) (lf 1067481769849749676) (lf 117658348077086)))) (node (node (node (node (lf 1105927) (lf 737315) (lf 1105927) (lf 1105927)) (lf 417827) (lf 14564270279) (lf 132507124990128)) (node (node (lf 113811198713999) (lf 12885917760) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 14295916693) (lf 3514795)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 3825639475) (lf 6107586587) (lf 3342675)) (node (lf 1302559) (lf 102816351084699) (lf 127008828350631) (lf 9664692240))) (node (node (node (lf 84122371432583) (lf 13087653934) (lf 84122371432583) (lf 84122371432583)) (lf 1876149) (lf 14832738507) (lf 68727597867061)) (node (node (lf 97316511015049) (lf 1015875) (lf 97316511015049) (lf 97316511015049)) (lf 96218744414351) (lf 122610110881943) (lf 3490079)) (node (lf 7896026205551489900678) (lf 11437233557518980268054) (lf 123709890863261) (lf 3260771)) (node (lf 999887088878010510) (lf 1441187618644951072) (lf 132506789159081) (lf 133051108442136))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 6715398561535624495238) (lf 1071970524325265550) (lf 136905641107641)) (node (node (lf 5570453523) (lf 126458199326806) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 53332287348761) (lf 3522863)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 123710025179297) (lf 3342709)) (node (lf 35736342732817) (lf 1745091) (lf 1062978719843958954) (lf 15369207836))) (node (node (node (lf 25840603766799) (lf 133053390143546) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 50033618214931) (lf 8389566573)) (node (node (lf 17044108140563) (lf 128657893703776) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 136903762043033) (lf 3522881)) (node (lf 102815008776339) (lf 101717107875993) (lf 958565) (lf 10939924496)) (node (lf 123708011454623) (lf 113812943986823) (lf 16175194319) (lf 126454441230366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678277678) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938193) (lf 127008023044231) (lf 16040911055)) (node (node (lf 25840603750407) (lf 113262583201856) (lf 25840603750407) (lf 25840603750407)) (lf 129205167038635) (lf 963886882651390098) (lf 3162371)) (node (node (lf 47832447000599) (lf 15704342629) (lf 47832447000599) (lf 47832447000599)) (lf 133602945179827) (lf 123709622395033) (lf 3293509)) (node (lf 1286173) (lf 136901614280857) (lf 1892455) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 15704809578) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 15638012041) (lf 7718330419)) (node (node (lf 113810124955783) (lf 737347) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 14832803989) (lf 3424537)) (node (node (lf 100615985488019) (lf 15704490090) (lf 100615985488019) (lf 100615985488019)) (lf 12416622771) (lf 53332555817037) (lf 3539287)) (node (lf 88521357615255) (lf 12550840477) (lf 1071983720075411622) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 136351119769646) (lf 110511187435657) (lf 110511187435657)) (lf 88859811120682653817520134) (lf 15906480269) (lf 134706483601589)) (node (node (lf 792721505079378060) (lf 13825253454) (lf 792721505079378060) (lf 792721505079378060)) (lf 1071952929991475342) (lf 122609976533143) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 101717107957927) (lf 15101321431) (lf 3457383)) (node (lf 35736342749213) (lf 581699) (lf 9150666052578913616040) (lf 10940022812))) (node (node (node (lf 11476885643) (lf 12214829110) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 7584096335) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 15033172058) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 53332287234073) (lf 3359031)) (node (lf 50029859676187) (lf 66524279136281) (lf 123709958062240) (lf 3539321)) (node (lf 53330676293657) (lf 1876173) (lf 68727060930605) (lf 10469998620)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 123708011454617) (lf 8486466154191170060422) (lf 1974385)) (node (node (lf 96216999387275) (lf 12885729344) (lf 96216999387275) (lf 96216999387275)) (lf 129205167022219) (lf 6241820755) (lf 3260675)) (node (node (lf 47830836371463) (lf 16241279077) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 8265118743802991411352) (lf 3359055)) (node (lf 10537361557) (lf 136901614182553) (lf 1612345848116068390) (lf 9664413712))) (node (node (node (lf 11208351879) (lf 16241680498) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 129206509461643) (lf 133605898215603)) (node (node (lf 7600842263877932630150) (lf 15436636262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 1540279456911474710) (lf 3326235)) (node (node (lf 118208171532423) (lf 136355683172466) (lf 118208171532423) (lf 118208171532423)) (lf 1515701) (lf 68725987057749) (lf 3318163)) (node (lf 122606352326799) (lf 105565599989932) (lf 136905372803303) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 13087719478) (lf 900812294652502150) (lf 900812294652502150)) (lf 100616656707719) (lf 5302181903) (lf 66527500640313)) (node (node (lf 1812111379) (lf 131955220676686) (lf 1812111379) (lf 1812111379)) (lf 35737416622097) (lf 972895731106496662) (lf 3309867)) (node (lf 119307817394313) (lf 101167352135846) (lf 14967038111) (lf 3244397)) (node (lf 53328528793625) (lf 1663171) (lf 130307900334251) (lf 10469531676))) (node (node (node (lf 95117487743115) (lf 117660227125306) (lf 95117487743115) (lf 95117487743115)) (lf 12416589993) (lf 6510190609) (lf 1024059)) (node (node (lf 14161436819) (lf 15704342618) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 136903762043093) (lf 3522871)) (node (lf 50031738740763) (lf 66524816023577) (lf 133606435250403) (lf 3391869)) (node (lf 106113677910173) (lf 56630151028807) (lf 130307900154029) (lf 105563719991326)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 8265006124671624773776) (lf 729161) (lf 132507057856689)) (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 14564368595) (lf 3350935)) (node (node (lf 100615582834835) (lf 1015909) (lf 100615582834835) (lf 100615582834835)) (lf 8929043885775664726162) (lf 51133398278171) (lf 3539279)) (node (lf 14832378013) (lf 1531963) (lf 131407277777063) (lf 128652524994576))) (node (node (node (lf 13356032135) (lf 1335420) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 761933) (lf 133605831098546)) (node (node (lf 1187857) (lf 16241942642) (lf 1187857) (lf 1187857)) (lf 1360113478899384334) (lf 119311441748167) (lf 3408159)) (node (lf 7895918115861830975622) (lf 2007221) (lf 68725987057693) (lf 3514795)) (node (lf 720663361889681550) (lf 175926222979120) (lf 136904835915945) (lf 126454038577176))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 122609439662223) (lf 1693419987324829752)) (node (node (lf 5570224147) (lf 14362034262) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 53332287348821) (lf 3440943)) (node (lf 7969822190145161576596) (lf 1515577) (lf 6510321753) (lf 3482023)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 1071986469458690250) (lf 10469720092))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 1728595) (lf 876635)) (node (node (lf 954862087250813074) (lf 1015898) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607889) (lf 123709622509721) (lf 3440961)) (node (lf 102815008792731) (lf 106115288719529) (lf 827491) (lf 85771570872336)) (node (lf 123705863954585) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 10603937822)))) (node (node (node (node (lf 1006706695) (lf 1335386) (lf 1006706695) (lf 1006706695)) (lf 811043) (lf 15638012103) (lf 132507124957360)) (node (node (lf 96217938911371) (lf 13825065027) (lf 96217938911371) (lf 96217938911371)) (lf 11879686315) (lf 14832836821) (lf 3547567)) (node (node (lf 118208171548823) (lf 15436054630) (lf 118208171548823) (lf 118208171548823)) (lf 7852171315) (lf 6107521051) (lf 3359063)) (node (lf 1288047087694594070) (lf 102816283967642) (lf 1071984270166999238) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 11677679662) (lf 92919001325703) (lf 92919001325703)) (lf 1026919682631073954) (lf 15906480331) (lf 112434528969722038816768052)) (node (node (lf 97317584773257) (lf 1597564) (lf 97317584773257) (lf 97317584773257)) (lf 792729753094504590) (lf 119311441649815) (lf 3522847)) (node (lf 7896026205551422750854) (lf 1396146674501828646) (lf 123160135106764) (lf 3309923)) (node (lf 999886538786652302) (lf 12953526449) (lf 136904835670185) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 128655075131446) (lf 13624254603) (lf 13624254603)) (lf 8486285992611741450374) (lf 1071978770998050958) (lf 136905574121688)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 66526426882073) (lf 3227955)) (node (lf 1269787) (lf 35737953558569) (lf 123709890961569) (lf 3252619)) (node (lf 53328528777233) (lf 1679561) (lf 1071985919098699946) (lf 126454307012636))) (node (node (node (lf 43432789811215) (lf 136351925076026) (lf 43432789811215) (lf 43432789811215)) (lf 90068884532266470469812234) (lf 102158438020455122562727954) (lf 8389566557)) (node (node (lf 30238247673875) (lf 131956428636256) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 136904298930389) (lf 3547567)) (node (lf 102815008776331) (lf 136901614297257) (lf 1876195) (lf 95667175669776)) (node (lf 88521223381137) (lf 127008023060679) (lf 16175194287) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21063c882d31081 0x24d616982d71075 0x24d43bf82d10f09 0x24d623388d28eff) (w 0x1ad23a1c7730e85 0x24e637989378ee6 0x1d9436b493b833e 0x117a49fc745127b)) (q (w 0x1dcc379494180c6 0x251649c83ba9287 0x13a43dd4947833e 0x1bf24a4c92b11fe) (w 0x252e1de86fd8d3e 0x25363a287650d71 0x1af41de869d0df5 0x1d8e3b28762929f))) (q (q (w 0x254e32989518dee 0x167a4aac02d08c1 0x13ec1f549578ade 0x256e3b986d292b3) (w 0x68c4aec9370ec1 0x25862d5865092bf 0x1d824b1c9370e61 0x1d0c3b049658ee6)) (q (w 0x246c239879492cf 0x1c1c39786c692d3 0x1d1a4b5c3d70456 0x9a41a847478d36) (w 0x250c369496d86aa 0x250e4b286e68da7 0x117a4b2c26d0b8d 0x1a7c35f496f885a)))) (q (q (q (w 0x25ce04b846092e3 0xaca4bac28b058d 0x9541a94977848a 0xb441de49798242) (w 0x1b643ab86ba92f7 0x25fe09184d092fb 0x19e633b867910e1 0x26060ea81d10f21)) (q (w 0x260e11283130035 0xcfa4c2c131037d 0xccc325498786c6 0x262e4be81a09313) (w 0x1a844c6c6f30771 0x26461938314931f 0x264e2a581fd0379 0x68a4cac4fd0cc9))) (q (q (w 0x26661dd89979272 0x6f24cdc5090acd 0x206c00d499d823e 0x1cdc39a499f914a) (w 0x1c4a4d0c6fb0e6b 0x142433347138eae 0x16042c28915071a 0x1d5e17983c48ccf)) (q (w 0x1ba238ac7370e29 0x19b444046998d32 0x19b445449a390e2 0x207c00d49a5917e) (w 0x5e40bd881f9152 0x22fc00d49a790e2 0x204400d49a9906e 0x22ac00d4811910a))))) (q (q (q (q (w 0x203400d48219042 0x13c44ac480d90d6 0x1b6634d86d890d7 0x20ea4acc6f9056e) (w 0x6a41dc8870c16 0x1dcc37348239046 0x26b64a886549357 0xd0c4d7c9ab0de5)) (q (w 0x26ce34e86ec9363 0x1c824dac6bd0686 0x26de35c87218eca 0x1dcc38f49b98962) (w 0x1ae24dec7611377 0x26cc1a249bf8d32 0x202c00d49c18d7a 0x1a7c36e480b909e))) (q (q (w 0x214c1b188e28d3f 0x136c43246dd9112 0x1dba427c85710a6 0x1a7435e476f8ee2) (w 0x1af6136823e8d3b 0x270e0bf80a10375 0x1b824e2c17f0035 0x1a4636283030d22)) (q (w 0x8fa362c70107ad 0x1b2241bc919106e 0x6e234bc22b0d2e 0x271e0be86c9822a) (w 0x27124e4c5470d09 0x1af240dc81b114a 0x198c33285850c8a 0x161431946bd8442)))) (q (q (q (w 0xe7a4e2c57f114b 0x5fc0dd89cb80c6 0x273e4d083ba939b 0xd524e8c0a11021) (w 0x207a4e9c221044a 0xb024eac17f02fa 0x274444349d78516 0xf341e884d293a3)) (q (w 0x276e14585da93b3 0x17624eec60b0d09 0x25641dd49df8ade 0x278e2a4868493c3) (w 0x1caa387c7730e1d 0x16bc496472b8ee2 0x1c4c35d49e5923e 0x9342d985a493cf))) (q (q (w 0x1ba649e86e893d3 0x199419b8273047d 0xd3a49ec2a50cc6 0x199c49e8221044a) (w 0x83c1e2864d0a12 0x194055466786f2 0x103a055c46108b2 0x10f41f5493d879a)) (q (w 0x27ae2b28459079e 0x68a4f6c329069d 0x19ec47749ef9372 0x169a33cc67910f2) (w 0x68a43cc3cd07a6 0x20f400d494f929e 0x274c00d4807900e 0x64407c483d93b2)))))) (q (q (q (q (q (w 0x6a0c8c0e1094e 0x3e2253c8a1102e 0x59c47348178656 0x161431848a18fb2) (w 0xa2416149d38afe 0x25f40d149f18146 0x88412f49f3856e 0x92416f82c484bf)) (q (w 0x16042c2866093eb 0x45c186835093ef 0x27ee211861e93f3 0x239a4fec69b0ea9) (w 0x14b63ec89050a5a 0x27fe15082ab0bb5 0x187a500c40508c1 0xb3c1de4a038b52))) (q (q (w 0x47c0f581b8940b 0x282613782f8940f 0x132e1e683d10995 0x23b2505c4730f1d) (w 0x10a2506c855048a 0x11cc4704a0f84ee 0x17d62c185f491c3 0x1a1a508c03508c1)) (q (w 0x1c3608a138ed2 0x24c3c74a158456 0x10940264a1793aa 0xad436983ba9433) (w 0x1a2434380069437 0x1a8437383408d0f 0xd0c4a186568d13 0xd841b187be8d43)))) (q (q (q (w 0x8cc11a83b08dcf 0x287612282b89287 0x164250fc3670ca9 0x15fc2b94a21848a) (w 0x29c0de4573844e 0x19c03485de9447 0x18c03285de944b 0xef44d78986944f)) (q (w 0x28ae1b183bc9453 0x1be2516c473119d 0x1a6e1de87550d36 0x1e323aac4731001) (w 0x26bc1a048e191c2 0xa941614a2f8772 0x99c1614a318542 0x28d6122833e9467))) (q (q (w 0x1c6a51bc2c90c3d 0x1094065471b8ed2 0x211416787989473 0x28ee15782d1108b) (w 0x226a422c77f1089 0xfec2cf4a3d86ce 0x29061fc84d0947f 0xfaa3a2c7650e89)) (q (w 0x29c4e84a43893e 0x11ac3c249d1910e 0x187413985c4948b 0x13cc1f54a478c32) (w 0x7c42b24a4989da 0x141628283ea9497 0xfaa526c2330729 0x137c32a4a4f8932))))) (q (q (q (q (w 0x198c13b85c294a3 0x9cc3324a538cbe 0x295e14682c694ab 0xd4452cc26904bd) (w 0x3ac52ec35514b7 0x6a52fc1270372 0xf123d1c7ab0f46 0x13c0614a61865e)) (q (w 0x298e04680c705e2 0xf5c0038a130e01 0x182430285709427 0x8b6116801a94cb) (w 0x18ca533c08d0375 0xc3c1aa4a698ad6 0x29b6187839e94d7 0x6ea537c2a50789))) (q (q (w 0x15c2538c08d03f6 0x1241f545718afe 0x10742054049846e 0x273e4e7855894e7) (w 0x15062a083e50a85 0x18c22a1c86b12fd 0x7dc4e3497f894a 0x9dc3314a758a96)) (q (w 0x1f43c04a778cbe 0x1a4411548399072 0x29e633d88f08d23 0x12ba4efc60113bd) (w 0x156253dc19f136e 0x29fe0cf8a7d92c6 0x18da540c103033d 0x8442b24a83861e)))) (q (q (q (w 0x2a1e2b78630950b 0x2a261a089bf0345 0x187a4d6c9ad0771 0x2a363418a8b8b5e) (w 0x1406283850107d5 0x1e7a282c4ff0a09 0x13a0e2c775038a 0x2a3e06580c7004e)) (q (w 0x182c519ca33058d 0x2a4e0f981bc9523 0x192a54ac30f0c65 0x2a5e3188637065a) (w 0x2a6641f866d1091 0x2a6e04681f3036d 0xd044d9c9b30e49 0x1ad64c786b4953b))) (q (q (w 0x26fc1a0498f833e 0x67c28e84ae953f 0x1bfc3b986bf0e3e 0x44435fc7390e62) (w 0x12bc4db81a28e3f 0x1534207845c8ee7 0x4444dc819e9543 0x2a8e1478a6c9373)) (q (w 0xf12552c5b30b41 0x99c12f4aa785e2 0x1176341845c9553 0xd4a555c3571359) (w 0x1562556c24f06fa 0x1c241eb471f8e3e 0x2abe01e81528e13 0x8fc2fb82531549))))))) (q (q (q (q (q (q (w 0x2ac601b85a0954b 0x302559c6030d09 0x1dc0d1414d829a 0x1c9639b8724956b) (w 0x67a55bc28f1305 0x1bf41dc496392c6 0x1bba55dc7391573 0xd426646ef8dfe)) (q (w 0xc422c4abd8992 0x9dc1e24abf88be 0x2b0e37783449583 0x2af655e840d0991) (w 0x103e22c8abf081d 0x1582550c6831541 0xcc12f4abf89ea 0x2b1e1a78351158b))) (q (q (w 0xd3c1a882351589 0x2b26088819e958b 0xf5c39d87690e01 0x1c1c397875a8e03) (w 0x162a565c3d70c82 0x2b3e2b58acd8b56 0x12ba568c26f06a5 0xd3a569c7330e42)) (q (w 0x3a41a84ad586ee 0x2b66300868495af 0x16dc2d082690cc9 0x1914183863295b7) (w 0x1c1638283d695bb 0x167c2d080370815 0x2b8620285a695bf 0x25962cf89650b4d)))) (q (q (q (w 0x176a571c5af0cbd 0x19741a849419282 0x180c216840e95cb 0x2b9e13685c2881f) (w 0x2ba632283070c69 0x132426981250a25 0x1c1e38383d695d7 0x2af2576c1fd0acd)) (q (w 0x17e43424aef89ea 0x176c14f861c95e3 0x291e2fc8a4695e7 0x1562276c4ed1579) (w 0x1ac2184af59576 0x250257bc5d90bae 0x127c2b34941885e 0xa841484af98aca))) (q (q (w 0x15242b04afb8732 0x2bfe0af839e95fb 0xef2580c36f1359 0xcc1a74b0386c2) (w 0xdec3314b0586a2 0x15ce1e98572960f 0x15c2071c0e3102d 0x89418c4571844e)) (q (w 0x976110825c8633 0x1922243c3d1090d 0x89c2ba46498b0a 0x10261e684088aeb) (w 0xc5a205c3cd0815 0xf442444317844a 0xa4611182908913 0xa4a14ac2230529))))) (q (q (q (q (w 0xf3c21842938446 0x98611082608863 0xc52206c3cd0819 0x16144c44315844a) (w 0x192e2c2864a902f 0x1702219c3cf0865 0x16042e145c18b02 0x171e2c085c68b87)) (q (w 0x17ca2fbc5830bed 0x16042e245f38b06 0x262611289908b8b 0x2992422c3b51089) (w 0xf345394991844e 0x29ce2a58aec94cb 0x2bea55fc547157d 0x15f43204aed844a))) (q (q (w 0xfde1e383f68c83 0x16b213fc21b04fd 0x15f431f45ad8af2 0xc0e10e83028c7f) (w 0x11fa2f4c57b0bd1 0x864123447f8792 0x15b610f856c848f 0x29c24f8c60b13e1)) (q (w 0x4845564a718a96 0x2bee2a48566955b 0x2a924f5c3df13d5 0x1a4c0034aa5801a) (w 0x1a5634a80068d27 0x1a345c68b000d 0x1a3c003468d8d1a 0x1a3e360822a800f)))) (q (q (q (w 0x8aa360c6c30455 0x1c0c1eb422b8d8e 0x1ac63b886b087af 0x1aa2353c7650d4d) (w 0x1bfc35546a98e6e 0x1ace37f86b28d57 0x1a2a361c7690e75 0x1dac1eb468b8ed6)) (q (w 0x1b1e3af86de87af 0x1b02346c75f0d19 0x1d7c38246c18ebe 0x1bfe3a9873c8dbf) (w 0x1a4a003c753000d 0x1cbc38346938e5e 0x1abe37886ae8e07 0x1b92368c6f10da1))) (q (q (w 0x1bc434a46e58de2 0x886110801a8d2b 0x6a118c2310035 0x88c00d4227844e) (w 0x896112801a8447 0x6a117c22f0035 0x209400d46f18fd2 0x1c1e417801a8e0b)) (q (w 0x6a397c82b0035 0x20cc00d47378f8e 0x1cf6413801a8e77 0x8fa00dc77d0035) (w 0x4c11f400d801a 0x5e00b823e8027 0x15b211fc813047d 0x208a1e5c5770796)))))) (q (q (q (q (q (w 0xf4c2b8456d915a 0x15d62bf85748ae3 0x89a2bbc57f1321 0x22b411f422787a6) (w 0x1bc63f886f0847f 0x1c1a382c8af0e09 0x22cc3974707916e 0x1cde3e887368e5f)) (q (w 0x1cf239dc8bb0e75 0x1e2400d473d9162 0x1d4e1f389ea8037 0x121a3afc5831549) (w 0x1d960778225080e 0xd523b4c02b04bd 0x34112476b805e 0x110c30e47718026))) (q (q (w 0x2c0748a5c8efb 0x1fa615082928f8f 0x1a4c3714813873e 0x208e3b186568dc7) (w 0x25fa412c1671591 0x126c31b48278932 0x42c34a449b8c66 0x2b8a415c1a3021e)) (q (w 0x49c113482f8c86 0x3a42434833825a 0x22de0778486915b 0x22ee29e82070ac9) (w 0x195a4bfc0630525 0x1c724c8c3bd12a2 0x17ec34249eb8d2a 0x5c0068806954b)))) (q (q (q (w 0x59c54048078026 0x29a617f8a689613 0x2c2e188812706a1 0xd3a586c111129d) (w 0x1fa45364b0f84ce 0x20be27f882e8fd3 0x17da588c5ed0c39 0x2c562ef8b138546)) (q (w 0x88258bc107095d 0x2ae43934b19805e 0x17a438187509637 0x2c762a385608ea3) (w 0x267258fc0930379 0x17944b54b2183ee 0xa9417e45e58bce 0x152455942fd878a))) (q (q (w 0x2c8e0af819e8bcf 0x1f1a592c15f1591 0x210c40347c781de 0x210e152861c900f) (w 0x134426480e90911 0x17a63a785e8964f 0x255a3a7c3ff0b3d 0x15bc54b49578c02)) (q (w 0x2cae2b785d69653 0xc8c3204b2d8c02 0x1342191c6510cae 0x35c23f4b2f824a) (w 0x14e206bc4ad0962 0x132229cc6df0e5a 0x26842ac472d87fe 0x169c20f85a09343))))) (q (q (q (q (w 0x2cce0888a2e9663 0x2b12569cad30ab1 0x2bda562c64b102e 0x2bde2b78b2b087a) (w 0x17da59ac3670681 0x2cde2ef85d7050e 0xd3a59cc5470acd 0x37c07c4b3b861e)) (q (w 0x2c4a59ec15b02ba 0x2c4e2eb85df0886 0x97259fc40109a1 0x2d062d0859f006e) (w 0x18625a1c4d50cc5 0x17ac2eb4b458bd6 0x2d262dc83ea968f 0x2d2e27c84ef07d5))) (q (q (w 0x1d3a5a6c5b50b3d 0x140c1f5474f8b6a 0xe341e245038a16 0x2d465278abc969f) (w 0x9725a9c38d0cc9 0x168c01982690696 0x265c1dc434b89a2 0x2d56137861e932f)) (q (w 0x198a5abc30d06a9 0xdfc3324b5986ea 0x2d7621e8abe96b7 0x18ca25dc4bb0b3d) (w 0x19145ac4ae595ca 0x2d7e56d8b4096b3 0x18d25b0c101033d 0xf2a5b1c6450612)))) (q (q (q (w 0x22dc31947018e02 0xc3c56348b78c62 0x1166216845896cb 0x2d9e04d81ed0375) (w 0xa425b4c42d07d5 0x25542684b6b8546 0x16bc12f49558806 0xbbc30e4b6d8b76)) (q (w 0x2c5a5b8c5ed16df 0xe045af4b1789ba 0x58c4154b5f8cca 0x10b45a34b738342) (w 0x14c50a4b478c06 0x4440d1429b8536 0x1c0c3ad863e96eb 0x290e21e8a4296ef))) (q (q (w 0x117a5bcc5a90b49 0x4ac2664b7b885e 0x12142664b7d890a 0x103e1ef840e96ff) (w 0x18724a5c94b0e71 0x2e0e1768b818556 0xe7a51fc5b1147d 0x10f45274b858626)) (q (w 0x15bc2d78b5e949f 0x1c0c3ad4b5f8d06 0x2f605e804c8eb7 0x16925c3c25b15c1) (w 0x19925c4c25b080a 0x2d325c5c5b7071e 0x12ba5a6c60707f6 0x18ec4d6447b88f6)))))))) (q (q (q (q (q (q (q (w 0x2e3e09381b8971b 0x68a5c8c1070685 0x4045444b938206 0x2e5e2508648972b) (w 0x4740de4b998cc2 0x2e762b789649737 0x2e7e01980e90441 0x217a5d0c66d10a9)) (q (w 0x14dc57a4ba38cee 0x2e9e29b89ce974b 0xe7a5d4c36f10c9 0x15bc2ef4bab8516) (w 0x2ebe147839e975b 0x2ec6274836f15e9 0x1a3a5d9c66b10bd 0x1a4a347c2cb059a))) (q (q (w 0xfaa5dac16b02da 0x8aa5dbc53d0a76 0xe7a5dcc2cb059a 0x4c4054bbb8652) (w 0x2ef6006885b002e 0x2efe25084970c61 0x2efa5e0c0950589 0xb741614bc38ade)) (q (w 0x2f1e24b8486978b 0x2f265488261058d 0x27ba5e5c54d0d09 0x2d1428249ef8206) (w 0x2f3612685a0968b 0x152c0bb81f10375 0x22b624b88ac979f 0x177c2ec843f0861)))) (q (q (q (w 0xc8e3ad832297a3 0xf123adc85b1779 0x2ef6178885b8712 0x21545e9c66d10cd) (w 0xb442d5899097ab 0x195c4b3858e9323 0x9e42138a8e92cf 0x9b41304bd78196)) (q (w 0x2cac2b78b1497b3 0x2cae0fc83c4962b 0x6825edc24d0581 0xc3c4804bdd82ce) (w 0x2f7e337866910e6 0x25ca5f0c1df0f85 0x90415b49738806 0x2f963a2858c97c7))) (q (q (w 0x1d563bc87550ff1 0x2f9e2648b9f09a1 0x169c2d482410d41 0xb7430e4be98b3e) (w 0xa9419483b297d7 0x2fbe1a6839e97db 0x8924d8c9b10779 0xcb418a4bf181ce)) (q (w 0x10325f9c6370c62 0x134e26984cd083a 0xd4a5fac46b0f21 0x8841634bf784ae) (w 0xd844d84bf98446 0x169c136825c9363 0x79c3d8425d8b3e 0x2ff62d588f497f7))))) (q (q (q (q (w 0xada500c6071401 0x2dac2eb4bff848a 0x4a40dc4b6b8bbe 0x1ebc09487a29803) (w 0x30161f685909807 0x24525bdc60316f5 0xb444d84c0793ee 0x2c0e1688b029813)) (q (w 0x1342369c6d30565 0x17da605c423083e 0xc42d34c0d8556 0x4409d4c0f805e) (w 0x91447d413b8012 0x304e2d785a09823 0x6ea49ec41d1279 0x16e430c4c1582ea))) (q (q (w 0x176421f85de982f 0x30662358782887f 0x119c4434c1b90da 0x22c3bc4c1d911a) (w 0x1f43c54c1f8102 0x239a60fcc1f0fe6 0x308e4828c218cda 0x19b44614c2588ce)) (q (w 0x119c3c54c2791aa 0x19b44784c2988e6 0x309c6128c2b925a 0x30b6336888a984b) (w 0x119c608cc1110ad 0x30c61f989ee985f 0x26c2619c111095d 0x1cc0654c35848a)))) (q (q (q (w 0x307660e8896986f 0x22343f781d30f09 0x1fcc23387f89873 0x28d651a8a989877) (w 0x30aa61ec1770371 0x19b446a4c3f88ce 0x12d45598c249883 0x2efc31888b709ea)) (q (w 0x311633789049887 0x14dc2ac4c4790e6 0x312e25a88b69893 0x2bc2626c101129d) (w 0x18c45df8c431896 0x17e42f685d89887 0x313e616889c9897 0x30e261dcc3b1001))) (q (q (w 0x31460e080cb1302 0x30a644b8c291119 0x31446148845129d 0x314633687f69853) (w 0x307c6148c53900a 0x315615585d89853 0x1dc44c48c57850e 0x160453b8663064e)) (q (w 0xf440778c430cbe 0x2a6262cc6330c62 0x31455f811f1852 0xe8c03285450722) (w 0xaac2ee84310752 0xf7c301860506ae 0x302c07d842707c2 0xa1c625860114a6)))))) (q (q (q (q (q (w 0x198c19387711312 0x18c41e880ef14ee 0x310c32f85810c66 0x10c2605cc590d06) (w 0x302c15685dd00be 0x294c1ef8603054a 0xa1c6258c590c02 0x198c19387711312)) (q (w 0x18c41e880ef14ee 0x310c32f85810c66 0x200423387f280bf 0xf8402f88b69817) (w 0x312c62c860114a6 0xc9c2c08771050e 0x198c53b865f1312 0x18c407783d11886))) (q (q (w 0x30342ec405f8c66 0x22c3f74989887e 0x181452b4c0d910e 0x4c006870694af) (w 0xb640064c299222 0xb643b84c4385be 0xa8414a4c5985be 0x4c006880c98b7)) (q (w 0x18241304c5d90ea 0xb0262fc2c3057e 0x4c00682230442 0x119c3974c61847e) (w 0x119c4864c63894e 0xb040308b1898cb 0x5c62e4c678586 0x288e2a88a2298bb)))) (q (q (q (w 0x3182634c23f0445 0x4c3784c61802e 0x1fec00b87fb001a 0x4c00b88108ff7) (w 0xd52635c891001a 0x2faa636c2550242 0x126c40b4beb8bfe 0x2944084c6f8c66)) (q (w 0x31ce2ff82c098e3 0x31d608a817d037d 0x88a638c09f18e1 0x17fc1628283014a) (w 0x221a63bc2dd18e6 0x31e63c2888d08d2 0x31ee0be817f1021 0xe7a63ec4690f09))) (q (q (w 0xd1c1c94c7f8542 0x102a640c269064e 0x15bc2d34c839662 0x224c1f98888990b) (w 0x32262b785a0990f 0x322e13782690581 0x121a646c1f3163d 0x1040aa4c8f8932)) (q (w 0x28b62348a2c8083 0x3246294852b0fcd 0x21cc0bf817d1041 0x152c0fb81bc9927) (w 0x325e2bb8632992b 0x230c64cc46711e1 0x23d427487b09937 0x327e60d887a993b))))) (q (q (q (q (w 0x3002650c5fd0c3d 0x29242b34ca382e6 0x153c0be8c00994b 0x26404f801a9803) (w 0x119c3cc4ca7814a 0x32ae23989209953 0x32b61c2838b0019 0x20f2657c60517a1)) (q (w 0x4c42a7808d0126 0x32ce234878e9963 0x174c2b84cb59186 0x1f5c29b88f6996f) (w 0x11a44614cb99922 0x17e42fd85709977 0x32fe23487ac997b 0x330604e80450191))) (q (q (w 0x32ba661c27102a5 0x18144ba4caf8516 0x331614585de92eb 0x2314663cbf511fd) (w 0x332e23588c29993 0x1e2a666c78f11e2 0x3324516ca2d1952 0x3182667c5511953)) (q (w 0x33461d183a11916 0x1512669c6351131 0x14b266ac3df07c2 0x33542b2452d9972) (w 0x33661458c8a99af 0x31ba66dc38b0789 0x4400c800b1306 0x337e2a3848699bb)))) (q (q (q (w 0xb125e0c24b1781 0x1a0c670c02d0066 0xd4c1a78bf119c7 0x339e1428c4a99cb) (w 0x1984331842315cd 0xf84573866499d3 0x192667486490942 0xb02675c1c10acd)) (q (w 0x33b634182a3054e 0xb44677c5ab0c29 0x33ce315857299e3 0x186a67ac2110acd) (w 0x171267bc5af0bf6 0x33e630e86210bf6 0x187a4a5c94b0ab1 0xb8c30f4cfb8b76))) (q (q (w 0x33fe25e835299fb 0x34063f6867b0fed 0x1032577c54715dd 0x2c9e2448b270016) (w 0x1564681c5290fed 0x108c20e89569a0b 0x34262db85a09a0f 0x342e205800b090d)) (q (w 0xfaa686c3530629 0xfaa687c5eb0b62 0x117422d4d118b6a 0x1176155884288b7) (w 0x1e9a421c37b069d 0x1e92689c87f09be 0x159a68ac86509be 0xdec3324d178a96))))))) (q (q (q (q (q (q (w 0x136c26f87b29a33 0x1efc26e89029a37 0x13a43d74d1d9a36 0xddc1e24d1f91b2) (w 0x238a691c2df1a43 0x230268ecd1d1a3e 0xd3a692c7ad09ba 0x20f44cf4d27865a)) (q (w 0x34a603182c0907b 0xd4c1a780e70631 0x34b630286849a57 0x159a694cd290589) (w 0x9b41624d2f8a02 0x5f441e4d3184e6 0x34ce098898502fe 0x1e5a5b0c1c316c1))) (q (q (w 0x9346304cab9956 0x197a69ac57f0ae2 0x16141f485810a1e 0x18243424d3787c6) (w 0x1de40f487f89a73 0x14f469749819302 0x34f604588509a77 0x15d269fc1fb0ac9)) (q (w 0xf4c2bb457587a6 0x2e7e1e88b9e8aef 0x2b9a456c4b91159 0x18144ed4ae78b02) (w 0x26162a7898493b7 0x2ef24c0c9811871 0x346c68f4c398416 0x290e1e78a429a37)))) (q (q (q (w 0x2c82527c3d1149d 0x17ec4f44b218a9e 0x1166301845893d3 0x25ca5b3c55116cd) (w 0x5c3b849738a9a 0x2f6e3048bda8ee3 0x1d92646c11b1919 0x15344aa476587a2)) (q (w 0x2c260e18b0892ab 0x1d4a687c5831a1d 0x3c2a1475387ca 0x2a5e4e98a968a87) (w 0x2d125bbc57d16ed 0x2d7c5784b458bf2 0x2f263058bc896bf 0x2e9a674c9f719d1))) (q (q (w 0x245314ba783c2 0x17962bd85e494c7 0x2c605880090165 0x2ce09c800b0279) (w 0x175c2ec806b0861 0x4f611f87708273 0x2c523a9c5490ea5 0x17e458847718c02)) (q (w 0x347e2a78d32962b 0x2bda531c1f914c5 0x79c5d84af78c02 0x2e763008b9c9763) (w 0x3172699c3a10c95 0x192c319487590ea 0x316c15f4c5d8936 0x15bc558840a98b7))))) (q (q (q (q (w 0x34c46304ab192ae 0xdc2cc8bd89a83 0x3516234879c9a87 0xfcc2c74d4791aa) (w 0x1dc12082c49a93 0x35362c181389a97 0x35462bf8d4f87ce 0x201e1bb8371100d)) (q (w 0xc6618c800b04bd 0x354e2c085830c35 0x355646a83f3123d 0x355e093831106a9) (w 0x171a6acc1db0f99 0x234a6adc5a11662 0x8443bc4d5d88d2 0x290c2b24d5f8ff2))) (q (q (w 0x247c2d589329ac3 0x359641388b69ac7 0x17642eb806b0521 0x35a62ba859e9acf) (w 0x19826b5c59b0c65 0x10fc2fb4d6d866e 0x5c5fc4d6f8bb2 0x8fc62180131ae3)) (q (w 0x1cea6b9c2d905be 0x24540068013002e 0x320e64185a69aeb 0x13a6bbc0e50301) (w 0x111c03a4d79884e 0xe8c1d08c6080eb 0x35ee0928350888f 0x31ba6bec5f90c39)))) (q (q (q (w 0x9442b84d7f861e 0xc3c59d8d8198ba 0x36162de861e9b07 0x2cea6c3c53d1491) (w 0x23526c4cb6504ce 0x5c1134d8b88d6 0x36362bf800d0026 0x8826c7c3050279)) (q (w 0x8fc0098d91802e 0x36566c5879c9b27 0x198a68acd1510a5 0xf6c59b4d97866e) (w 0x116a59bc3d3079e 0x58434a4d998b3a 0x25e43784d9b82c6 0xba41614d9d93f2))) (q (q (w 0x36861d48d8e9b3f 0x2541634da3873e 0x2cec01983509b4b 0x363c1a84da7861e) (w 0xd4a6d4c033049e 0x116a6d5c02f005a 0x142409b43fd87fa 0xa946944dad89ea)) (q (w 0x36c607283509b5f 0x289a6d9c6050bbd 0x17626dac9750c0a 0x1de26dbcd6f054e) (w 0x34c46c74db985a6 0x36ee12a8dab069e 0x363a6dec12b06a1 0x36fe1a8835304a2)))))) (q (q (q (q (q (w 0x16326e0c4b91505 0x2e6468c4dc38b56 0x187a6e2c5bb1733 0xb7c5ed4dc78b66) (w 0x372e1f987f29b93 0x37226e6c6030ffd 0x83c1e24dc98516 0x36326e8c3891b9f)) (q (w 0x36326e9c32f1916 0x2a526eac37506fe 0xe443314dd7866e 0x376e0f885669bb3) (w 0x300e255812f1805 0x1e8a6eec959076d 0x343da8013002e 0x3439e47b58f6a))) (q (q (w 0x1cf648480170026 0x24261be824906a5 0x377e00b800d0445 0xd441978269047e) (w 0x363462e4de186aa 0x37961bd83771bc7 0x129a6f3c54d1185 0x232400b8013001a)) (q (w 0x232c12288509193 0x37ae49f82b69bd3 0x2d020b2c1650fad 0x5bc0b24ded8b5e) (w 0x44408087ae82cb 0x5c00688208f5f 0x76c3ba4def8026 0x5bc3e14df183be)))) (q (q (q (w 0x40c437416982d2 0x214a0b7c7a70fda 0x1ebe3d787a50206 0x1fb60e581cf0f21) (w 0x30a247cc8f91bdd 0x9144f94def802e 0x2194122891c9be7 0x37d60458450923b)) (q (w 0x33c26fbc1110685 0x29a234dc2d10d36 0x194c4c3858d0c72 0x29a63b186990e8a) (w 0xaca678c9391591 0x33c41dd4df984fa 0x37ee16883ba99e3 0xee26fec1071361))) (q (q (w 0x23126ffc361039a 0x22c4f94e018116 0x241433489009c07 0x38163778df69203) (w 0x381e167807d129d 0x345a372c6e50eb9 0x38260fb8d178a12 0x382e2c285810cbd)) (q (w 0x1dfe51d877f112d 0xc5251dc26f05f5 0x9c417d4e0d8022 0x1ff2707c0c70186) (w 0x2a5a708c7b7039a 0x384e1e983d107ba 0xa4a70ac30f0c69 0x367a149c5770ba6))))) (q (q (q (q (w 0x8e45264d9f8132 0x385e12582c4949b 0x3866052811b036d 0x1c0a70dc46f0e05) (w 0x25441db4e1d8a5e 0x11b438049518cae 0x387e23687028e03 0x1c22710c05704fd)) (q (w 0xada711c5330a5e 0x3872710c2b31c42 0x9645704e1d8a66 0xad4010824695c3) (w 0x5dc5b342478566 0x1b260b986c896cf 0xb0a712c2450b19 0x2b5c31b4e27851a))) (q (q (w 0x5d45334e298622 0x38ae2d7866082eb 0x1872716c61d0b85 0x14243314e2f8bd6) (w 0x15bc1268d089c63 0x1b042f44d098c0a 0x343e687861c8bd3 0x38ce2f5842d0bb5)) (q (w 0x34ba71acbd90c3d 0x5cc0db4e379176 0x126c24341b7822a 0x11a446c4e398c6e) (w 0x38ee03b82c491b3 0x38f632283850cc5 0x1a1a2d8c5b10c3d 0x23643c64687821a)))) (q (q (q (w 0x109c30f48d99182 0x38fe2808568884f 0x2862720c4e10e11 0xcd40ab81530056) (w 0xbc5ec4a19865e 0x390e49b81a097b3 0x187a6c2cd8507d5 0x7d442d4e458b72)) (q (w 0x164420a85ac90b7 0x110c1f544158b1a 0x1882723c61d13f6 0x2f5e221844517ae) (w 0x1a1a724c2f71941 0xf2c2c646878212 0x1d341e584149c97 0xd123a6c6970e82))) (q (q (w 0x184c2c74e4d848a 0x14f428285669c9f 0x20c3494e518aca 0x1ebc3fa4e53810e) (w 0x391e24f8e469cab 0xad272bc1f11ca1 0x15bc6414e5992fa 0xa7c15385da9cb7)) (q (w 0x187c2f88b489cbb 0x2f8c1a945f18c3a 0x266437980fb12b6 0xc1c5634b498776) (w 0x397e03880c697c7 0xd3c6948ce117e1 0x19225f8c25717ee 0x33925fbcce9065a))))))))) (q (q (q (q (q (q (q (q (w 0xd5c55d4ce19a52 0xca4197834e99cb 0x398e13b861a9cc3 0x1592732c2491a55) (w 0xb9c5634e67841a 0xad2734c37b0b5e 0x227446a82cf0102 0x1f5c1678ba69cd7)) (q (w 0x2a64735866d1116 0x249433589329cd7 0x39be33588ee9cdb 0xd8c1dc4e718cda) (w 0x39d644e88671ce7 0xee416b836310c1 0x156439c86fd139e 0x39b47388e7485af))) (q (q (w 0x1ce437e82c30516 0xb3c4e74e778ab2 0x39dc54c8c4f1cf3 0x39d41dd8c2c9cef) (w 0xca41cf828b1cda 0x156439c86fd0766 0x2fb41cf4e7b9462 0xb2473d8e6b04fa)) (q (w 0x156439c869f1cee 0x136c6ae4e6b8aa2 0x14b42a88e6b1abb 0x39de33488f29cd7) (w 0x19cc4984e7b8cda 0x39ec73fc8f71cfb 0x3a0e33688f49d03 0xc3c7404e859266)))) (q (q (q (w 0x39ac744c3511d0f 0x85c0d781a9035a 0x350430f4e8b8382 0xa041d382d71aa6) (w 0x1b8c18142d78586 0x1540b5807b0dc7 0x2dd41ae834508f6 0x212c6fb81111592)) (q (w 0x203c44187ef1116 0x26ec39c86ef12e2 0x9041cb82d70e62 0xb5e7428559058a) (w 0x1bcc5ba80b90779 0x37dc37689ab0d3a 0x222c42a87f706c6 0x2b2428b8c3286bb))) (q (q (w 0x37dc376869d0e4a 0x2274433880506c6 0x23d21aec35d0a52 0xd7449988838a52) (w 0xb5e162824105ae 0xb5a1aec67f1359 0x24926a0c1eb0382 0x2496161828b0cd6)) (q (w 0x136c7364e8d9266 0x3a2c161828b1a82 0x1bf47398ba09a83 0x212a736c5590e72) (w 0x25c473687ef16ea 0x39b603b85590e72 0x39ce1b186b516e9 0x14a444588550fee))))) (q (q (q (q (w 0x2012736c0771cda 0x39b444e88671ce6 0x220c2ac4e6d80ee 0x200c5ba89370e62) (w 0x29f2441c93310ca 0x220a747cb750a52 0x8aa736c0771cda 0xeec1ac835f05aa)) (q (w 0x136c7424e918772 0x7046a08e6d1d27 0x34126a0ce8b03d6 0x1bec49b873516ea) (w 0xb3c5154d058de6 0x1fbc747888a9457 0x2e84747cd051456 0x28aa74ac7eb00fa))) (q (q (w 0x1fdc3f785291342 0x268674a8e8f00fa 0xb3c1b1807d1619 0x268444e8867100a) (w 0x200c03e88829343 0x4444cc48839342 0x200c4d0c2cf00fa 0x220c26d884f1136)) (q (w 0x7042558d411532 0x5c2427ce8b03d6 0x2b2461986af01b6 0x229c3fb870900f2) (w 0x124c299852908e2 0x195c32a85590af2 0x24dc4dd87630e6a 0x1bcc37b86fb1a0a)))) (q (q (q (w 0x2e846168363077a 0x1e61648187072e 0x30cc2ac851711ed 0x24dc4dd87351592) (w 0xd8c1de86f30df6 0x124e44e8867100a 0x124a586c5291cf1 0x273a03cc2c900f2)) (q (w 0x226c49988f50a52 0x3a4c03cc2c900f2 0x3a2c0f581c1109e 0x368c1408d8e909f) (w 0xd4c48482550ada 0x68c0af80fb06a2 0x36ea2b6c9f90342 0x187430f825519da))) (q (q (w 0x14a447888eb103e 0x24dc398855908e6 0x15b64fc89f10ada 0x1942676c6fd0775) (w 0x23c430f85a90cfe 0x1d9c2ac84730a52 0x2a641678ced0e72 0x27c46ce4d058ada)) (q (w 0x954336881e9a83 0x1f454c89f1058a 0x154c6288d0500ee 0x341661689f90956) (w 0x2a646cec2cf19d9 0x95439d456d8ada 0x1f442389f1058a 0x156439c856d00ee)))))) (q (q (q (q (q (w 0x27e42a988f50a52 0x12ac682889b1006 0x3c12a8ce08adb 0x34a41248da2908f) (w 0x211c4d4828902f6 0x19cc19148479232 0x187c2d488f70a4a 0x11cc4968471086e)) (q (w 0x33b439c87670ab2 0x24cc4238a99059e 0x15b445e8917113a 0xaec6d1432393f2) (w 0x363c636834f134e 0x23c447582dd05c6 0xe5c2ac84730a52 0x3ec55a82c68adb))) (q (q (w 0x204413389090512 0xa941dd8c6b0fde 0x1ce437e8971074e 0x25e416489f90ada) (w 0x3ec03b89988adb 0x368c1338909058e 0x2464402828902f6 0x25e42b689a9113a)) (q (w 0x39da2b6c2c913f2 0x251441548479b4e 0x388c423881f00a2 0x27e447488a7103a) (w 0x368a028c5290592 0x142415c2f9053e 0x33b439c855908e2 0x314454c82c900fa)))) (q (q (q (w 0x39f2028c3230ada 0x3ec23d48479b4e 0x99c59d83531262 0x211c4d4817b1056) (w 0x2464676872711ee 0x15b416489f900a2 0x19a444c40518646 0x1460288c4e8647)) (q (w 0x14223dc4db1d05 0x7ac427856d9d26 0x2632423c1c11d16 0x352c6fb484f9356) (w 0x14b457a498d96ea 0x34160e081eb156b 0x2e344d6863d0605 0x8406c80070dc2))) (q (q (w 0x2b246fb834100aa 0x34143bc811116ea 0x1e041b186b5109e 0x1dec3c381c1072e) (w 0x1dee26d87850f3a 0x1e1e3ce866d0f1d 0x26fc6fb4847908e 0xb5e73682d69a0b)) (q (w 0x1e603c88831532 0x9bc6a5c32f0725 0x1e623d80789b47 0x368c44182d71091) (w 0x85c03c893309b6 0x39aa03cc8470382 0x1e40d781eb0352 0x1dec3cd40798382))))) (q (q (q (q (w 0x2a4634407980f2 0x2d5c16082c50502 0x337448842d793e2 0x2e3411f8d8d17f2) (w 0xea415e847b9bc2 0xb5c1a38255073e 0x232216bc35713e2 0xb04140877b88d2)) (q (w 0xaf4144847a9107 0xd1c12a839f0752 0xaf61ab82d71106 0x29ac61482dd1251) (w 0x269c1cf42d796ae 0xb5c1a382550576 0x1564239863b0a52 0x1bec3b187350caa))) (q (q (w 0xe5c16483bd0dee 0x63415e42d786ae 0x156215ec1c105ae 0x1d8c39a86550cfe) (w 0xb3c1de86f70df6 0xd5c0e082bd1532 0xea463042bd842e 0x4c110835485af)) (q (w 0x363c11f8017001a 0x18ee239892c88f7 0xb5e48c82d705ba 0x16a4496882b0c3d) (w 0x68432b847302be 0x1bcc37b89370ec6 0x2a64167807d077a 0x2464402847b05ae)))) (q (q (q (w 0xd5c0e084db057a 0xea46ba42bd842e 0x31aa15ec217057a 0xaf610b82bd0752) (w 0x313a16bcd5d0ab1 0xb5c39c86fd140a 0x14b43bd8a311532 0xaf40d7855103d6)) (q (w 0xdf40a483570382 0x1e1c423807906e6 0x52611983b280f3 0xb0c04ec09d0aa5) (w 0x2eca15ec2db0502 0xb5e184839f0516 0x62c087810b0535 0xb5c0af81a1033e))) (q (q (w 0x25c4359866910c6 0x14dc5d385590e72 0x202442687c90fd6 0x136c1b1836d10b2) (w 0x2e34431429b8636 0x19ac3f042d785ae 0xb241208ba712ea 0x2dd44c68df700ee)) (q (w 0x136c42786b505ae 0x2e943e187c9164a 0xaf41d9829b0d6a 0xeca14dc4db0956) (w 0x24b215ec39f0542 0x16a430982c90c3e 0x1d8c3798657077a 0xb5e0cf86b9126e))))))) (q (q (q (q (q (q (w 0xb5c1b6c16711ed 0x1f9c40283630222 0x136c14d82d790ce 0x2dd403b8e8c8537) (w 0x1564164873912e2 0x24cc29b8865174e 0x1dee41288f48d67 0x12ac49281f30139)) (q (w 0x11b45bb47e19266 0x17943b786810cd2 0xba41dd892b0dea 0xba641888b90592) (w 0x7cc0ff829b0fc1 0x25aa3f0c1c100f2 0xba43f048098876 0x14dc432835f06b2))) (q (q (w 0x1acc26b84d91266 0x7fc14d87e51006 0xba60e0807903e6 0xee437989370ef5) (w 0x1f94432880305d2 0x7cc0ff81c10536 0x2094445429b80f2 0x14dc2ac873912e2)) (q (w 0x226c3e6884b09b6 0x312174c7ef113a 0x1d604b861d00ea 0x1ace34686ad02e1) (w 0x20c3f0c0d90cda 0x67c3e787c50486 0x2e946fb83410346 0xd8c08886b5109e)))) (q (q (q (w 0x2e92121c4db1742 0x90c3f587c306c6 0xe5c26d82d709b6 0x2b240b08e528487) (w 0x1ce45dc897116ea 0x2e9c5d2855906b2 0x19a431f42d78a6e 0x1c0c3ae84390d02)) (q (w 0xd7c1ac8bb90d2e 0xeec1dc863f8596 0x1adc49b876f0de6 0xb5c26c84d70ef6) (w 0x1f9443288030a6e 0x22e448988311266 0xba414d8a990486 0x1e40f981ff0382))) (q (q (w 0xba633687d68537 0x1d7659d8d290e0d 0x30a4383808f1461 0x1c1a415c2bd061e) (w 0xa2419b8571152a 0x20ac182839f0516 0xd441ce82c29057 0x67c0d080fb00ee)) (q (w 0x35042a9484782be 0x92412b882b108e 0x1ce44b886690eba 0x14dc5d385590592) (w 0x1d764bc89f905d2 0xb0c164852d139d 0x1d744d48289011e 0x25e44fc84ab09b6))))) (q (q (q (q (w 0x20ae07d8b228ebb 0x1bcc1a8839f126e 0xb2416d83bb1b1e 0x23c16382c30492) (w 0x2454401873b0512 0x1d764fc89790eba 0x211e0d1897d0571 0x90407d884d84fa)) (q (w 0x21661a78351073e 0x18d4416890f1429 0x21c0b084770792 0x68c0cf84af0106) (w 0xd4415e80fb066e 0x5245888d8e9107 0xc1448889291246 0xa3c3ff4149861e))) (q (q (w 0xe7c44181210de2 0x5264fc814906a2 0x22d43ffc6931771 0xd44187882d121e) (w 0x20c04380fb0216 0x57c62881a1033e 0x26ec334866b0292 0xdac39c873112e2)) (q (w 0xb2416882cd0596 0x14dc5d38ba50ab2 0x136c3ae8a9905d2 0xdae23b8e148293) (w 0xaf407d8337095e 0x1ffa416c30f06a2 0x273c041808702c2 0x3ec18d81a3033e)))) (q (q (q (w 0x154a3ffc351057a 0x220e1d989ff085e 0x96c143857318a9 0x48455683531b1e) (w 0x19c449388831352 0x20b449887ff060a 0x1ce439889711376 0x2a644fc84ab0ab2)) (q (w 0x20d448c8917117a 0x1d7429688050fce 0x39fa2b9c14909b6 0x3ec1a8875d861e) (w 0x156439c8971033e 0x20142b9815f0a5a 0x24ba0a4c4db0292 0x52474245738cd2))) (q (q (w 0x1ffe0f981ff0382 0x12bc334847719a5 0xd4415e80fb066e 0xc3c191482d913a) (w 0xd44415882c8647 0x26ec39c89710646 0x14dc26d85590e62 0x1fbc44d889d0f9a)) (q (w 0x7fc0e0829b0ffe 0x156214dc07903e6 0x30b426d8ce50a5a 0xc8c55a889c8647) (w 0x2192191c35709b6 0x14c509477b8ef6 0x62c087810b0876 0xaf40af819f0342)))))) (q (q (q (q (q (w 0x1dec1b98573061e 0x136426b89370d62 0x14dc5d286f30dea 0x24cc3f288030772) (w 0x22e448988311136 0x7cc14d83570646 0x14e0e0807903fe 0x27ca03cc66b11f9)) (q (w 0x43e167810b80fa 0x308a14dc9390341 0x1abc38e405380a6 0xc8e06d847f02e2) (w 0x1abc001800502e1 0x14cc70e87090456 0x12ca001c5290a5e 0xd121e4c3c70792))) (q (q (w 0x15ce10e843b8432 0x2a62357c0d90d65 0x217c73c877b8516 0xc0c21d47ff8f02) (w 0x5c435686c70d1a 0x12c402a80db0046 0x2dd45648c330792 0xee43ff811106b2)) (q (w 0x1cc437e86ef1376 0x5c61cb85590e72 0x90415882c51531 0x1b8a158c2c900ee) (w 0x1cf221dc21d01b2 0x2a644ba868d9a62 0x1b7c38c847500fa 0x15ec2f2844f0872)))) (q (q (q (w 0xeec37a876f0d02 0xd1412082190562 0xe5c1af83590876 0x113e011805500ee) (w 0x37dc1a082190d5d 0xf242598023089e 0xc8c08889ab1376 0x1e62011c39700aa)) (q (w 0x2e430885e10c3a 0x1db41dd86810592 0x2dd456480230de6 0x198c33286391742) (w 0x5c426a84d909ae 0x8e334866d0cd6 0x2a6441c82cf1435 0x9f43c0885f0516))) (q (q (w 0xeec05c878e82e3 0x2e661987270dfa 0x1a32227c07d0f1d 0x19942278a990516) (w 0x15419180b909aa 0x14bc5ba8ac900ee 0x19a433683970046 0x2a62011c66b02e2)) (q (w 0x241c3c9828b059e 0x11d63bd87968173 0x11fc0028e911772 0x104470e86c50e36) (w 0x30cc25885330a5e 0xd6408883c90ab2 0x161dd80b90772 0xa7430884390ea1))))) (q (q (q (q (w 0xb5423a429d8d02 0x15cc34b42d58596 0x18e414e8e2305aa 0x135426c84d70cc6) (w 0x9941ac80b9000a 0x1cc41e483bb0772 0x1dbc34c87210de6 0x8c35b86b9126e)) (q (w 0x19b433481710222 0xe7c1d383a90cd6 0x33ec42240b9830e 0x19b433580050582) (w 0x161dd82c90cd2 0x2114160828b1955 0x1426a86650b76 0xd141dd82410592))) (q (q (w 0x1a6439086f30e62 0x44433586b9126e 0x113c5198a98800b 0x140118b7500ee) (w 0x19b417f89f7027a 0x2e45d081870752 0x8e18488f2800b 0x113c54c828b11dd)) (q (w 0x19a4011800482e3 0x7fc0e080b90cda 0x7ac628818d00a6 0x44454f8ac8800b) (w 0x1bcc08886888047 0x2e61d483b90eb6 0x8456480550fc1 0x26ec5ba8df70792)))) (q (q (q (w 0x1bcc08889371356 0x2e41dc875b043a 0x61c0e083970752 0xd5c1c3838f18a2) (w 0x160f58053000a 0x386a010c51514f5 0x12c474884790822 0x24dc39086f31866)) (q (w 0x156205cc1110d72 0x26ec39a8c330a2e 0x2ed474886f30df6 0x2e45ba8ac900f6) (w 0x19942dd863a80f7 0xea441b807b09aa 0x22f40e088f7074e 0x7fc3ce8835122e))) (q (q (w 0x1443381eb100a 0xea441b407b80a6 0x1403d8387071e 0xc3c73b400580a6) (w 0x19b44d3407b8cda 0xe5c03d83510242 0x9b46d0407b8702 0x198c330814b06a6)) (q (w 0x3205cc38113ee 0x19b422742d58752 0xb0454c88451332 0x9cc2dd835301f6) (w 0xea41cc8d8f04da 0xc1405c8b970cca 0x27dc0ff81c1061e 0x4c63444118702)))))))) (q (q (q (q (q (q (q (w 0x52c090866504da 0xd441a783a70752 0x27dc03d8411073e 0x14029838113f2) (w 0x1046136866480f7 0x1ee0f5807b18a1 0x2a6421cc07d1331 0xd4c160884501f6)) (q (w 0x363c13682730b76 0x2e5c33283a90732 0x70418783050172 0x7fc3ce838113ee) (w 0x20da05cc1eb100a 0xe9c1d4814b0822 0x1ec05c8351069e 0x1602980050702))) (q (q (w 0x60203dc5ef0bb5 0x393454c40b981d6 0x1ae45e488ed0d32 0x23bc0888ac9175a) (w 0x704335866d10aa 0xc1618b800905fe 0x38ac2c98db70be5 0x2a8422d8449018a)) (q (w 0x1984285814f0a06 0xc1411c832d0cc6 0x184034805d0aa6 0x3ac05c8009002a) (w 0x85c0af84ab073a 0x14c4fb81a9000a 0xfac02380c48173 0x23bc2ed842d08aa)))) (q (q (q (w 0x18d4321866b0cda 0x18a4331404793ee 0x38e400a8047178e 0x53e73d84ab0302) (w 0x53c00c80ed008d 0xa9425585531cf6 0x11e1d982a90556 0xb5c02284d502b1)) (q (w 0xa2c1438a99002e 0x23a440e88a711de 0x19ac33687d710aa 0x27dc0c080e501c2) (w 0x119c490414f80ce 0xc5e1f98a20860b 0x11a1cec2f519f5 0x3b45e34047829e))) (q (q (w 0xcdc3318e7b16c6 0x135c31f414f8956 0x2e40a780468823 0x1410b80530382) (w 0x99440440478352 0xee40c582970642 0x2e61d981890776 0x245c45e815f0c8a)) (q (w 0x39f433187e7106a 0x156426a84d909ae 0x1adc358852d11ee 0x2b2449b87310de6) (w 0x24b20a7c15f10ce 0x319c2f88a9905a2 0x6261d983bb054a 0x14c0e08047029d))))) (q (q (q (q (w 0x1ad45644047800a 0x62e0af8ba1029f 0xd5c0c5814f10cd 0x11e0af81c1008e) (w 0x53e2ed82ab0765 0x11e0d4804718a5 0x19b4474829d0775 0x135c33186390cd6)) (q (w 0xf242ac84d509b2 0x1dbc39086f30e62 0x2b2435b86b9126e 0x2b4a0c5c52d0222) (w 0x2d8c331847709aa 0xa5c1d942658c8a 0xd7c1ac86930456 0x58440f8a2f003a))) (q (q (w 0x2074453888302c6 0x19b447787d711d2 0xaf417f83130cd6 0x4440ce84ab04ca) (w 0x7673d818b0a5a 0x720c5c28b1b49 0x14c00280470382 0x18b4317805e8457)) (q (w 0x8ae1158ba0852f 0xaf45d082ff1665 0x7041158357070e 0x8ae023800500a6) (w 0xa7610b85511969 0x19b414e81f30fed 0x1f5a115c22b000a 0x33da14ecc910a6e)))) (q (q (q (w 0x351a190c2ab054a 0xd7e402855103e6 0x2e2011c36d0045 0x9942ac84d909ae) (w 0x24c435886f30e62 0x209433986b7126e 0x20d448b88bd02ce 0x2dd21b6c1110fce)) (q (w 0xdb447b444994fa 0xbfc011436d8a5a 0xdb41ab8387057a 0x8ac43387e70382) (w 0xd7c0298005008e 0x52c5ac40238456 0xe0418782bd06a2 0x53c07d8264808f))) (q (q (w 0x19c034830f06a2 0x14b40c088ef11e6 0xe044fc81c10352 0x19e334866d0cd6) (w 0x19a4033804711e5 0x136405c40678cda 0x62429685590916 0x5435886f30e62)) (q (w 0x26a435b8937066e 0x4841cd819f0cc6 0x7041a880fb0296 0x22f41c089f913ee) (w 0x57c3f38835122e 0x1d7403381a9100a 0xa1c03d40b980ce 0x2e40238e7e80f7)))))) (q (q (q (q (q (w 0x14c002802300ce 0x8e1c38264800b 0x10e2002c005189d 0x146114047859e) (w 0x14e1e182c2800b 0x23d422784db0891 0x136c53e882480cf 0x53e1798cfa8173)) (q (w 0x1f9c43380b911ed 0xf2c71240b99266 0x2d7c39f85a911da 0x135c478870316a6) (w 0x11cc237847109aa 0x24dc3a287310ab2 0x2a642278b750d72 0x229c474878f11de))) (q (q (w 0x3284478418991e6 0x3184160826d08e6 0x9940c4828b0786 0x21543c788f30222) (w 0x19ac336866911de 0x1934603820b0382 0x24b20c4c38d0746 0x9942398837029e)) (q (w 0x23dc08886731262 0x154c0c488670f3a 0x7d41d184ab0a5a 0xe340e082010416) (w 0x2b240b88afe8313 0x624629417196ea 0x27c458c418983ea 0xa2c62c82c100a6)))) (q (q (q (w 0x2a6470983090626 0x2154475806711e6 0x19ac336866911de 0x136c53e40538382) (w 0x14c47a885502e2 0x154c05c866b0cda 0x314c0e084ab0a5a 0x7d410582010312)) (q (w 0x5c619b801280a7 0x6260028e8700a5 0x5c44d486690e0d 0x2d4c58386bd04da) (w 0xd3c1d1814b0242 0x27e44fb818906a2 0x626002805306f2 0x8845518d831b19))) (q (q (w 0x8ae1a78e131c72 0x2a8c2ac815f12c5 0x23d440f88ef09b6 0x14b4740866b0cda) (w 0xd7e743835101f6 0x136c1cdc16714fd 0xd7c3f3893311ee 0xd4407d81210a5a)) (q (w 0x8040e081891d0e 0x14029837913f2 0x308c00281f518a6 0x14e1588b74800b) (w 0x23d20c4c46f1425 0x15021afc55909b6 0x32ea002c005032e 0xb3c4e784398a52))))) (q (q (q (q (w 0x28ba224ca99185a 0x1562227c361020e 0x108c28744398872 0x249c33b88f688df) (w 0xbd430f44759ce2 0xa0416d82c28917 0x14ce23388d48a2f 0x34f43f54537925a)) (q (w 0x1b9c5d487a48ae7 0x1b9c51e87a88af7 0x1ebc08387a08b27 0x19b43e045e58956) (w 0x19b43d845f38f62 0x36e06d86b28c23 0x32ca317c6690f79 0x22c0d1463b8cda))) (q (q (w 0xb12346c1030d13 0x377a349c2e10492 0x218a356c23f0026 0x19c447946af8ce6) (w 0x4c0c046b191de 0x19dc49146c7802e 0xf3c5b446df8ce6 0x19cc49446e38bae)) (q (w 0x1ac636f86b08dcf 0x239236fc6830009 0x1c1e46b86f58cda 0x1a1c36247198a9a) (w 0x1c6636f87188ea3 0x176a3aec6df0e0d 0x14c1de476d885e 0x14e34186fd12e2)))) (q (q (q (w 0x12c432b83ed16f1 0x23b402987270ece 0x213c6fb8241048a 0x222c08884db06c6) (w 0x1a0c3fb88f510aa 0xdf41b9847a80a7 0x1a0c147876c8ef7 0x1dee3bd83508edb)) (q (w 0x23f21cdc52b0735 0x13940c4452b8cee 0x6842ac816d09c2 0x43408489370e6a) (w 0x28ac70386f30df6 0xbd430d418980fa 0x37ba3c9c6830b76 0x19dc46647979222))) (q (q (w 0x20450d47bd9186 0x19cc46847e1859e 0x1e6c1b187808fff 0x20ae110834e9013) (w 0x230a416c00d0026 0x22c42c47ff8ffe 0x20e66208de69063 0x1e3a42fc52b11cd)) (q (w 0x2362431c79d0a52 0xea4432c2170a9e 0x38a441c6df0e32 0x2dbc61f48b58952) (w 0x154c61186831072 0x1c6444182ab03e6 0x22e668188049107 0x314a466c46910c5))))))) (q (q (q (q (q (q (w 0xee2468c9370342 0x18ec6a3429b8536 0x1c64483c5531072 0x1c644328c2303d6) (w 0x103426748658dbe 0x2c08c80ed121f 0x4f415e49138302 0x5c44898337122b)) (q (w 0x30fc2dd85b90b5e 0x13f470589950cc6 0xe3c363891482e3 0x382c41c8171070e) (w 0x308c0b8c55309fa 0x220c43281ff03e6 0xd8c0c448658e32 0x231c3c585290313))) (q (q (w 0x221c469889f102a 0x379c46a87f310a2 0x6243ce48838a9e 0x20d449988f710ce) (w 0x314c31d88bd122e 0x153c4418c7d119a 0x6260e088d91846 0x58c08684631425)) (q (w 0x24dc0d081a302c2 0x2e9437984e109ca 0x1f5404584e58772 0x23943fa88e30dba) (w 0x206444488c110a6 0x139231dc8a311b6 0x207445387d706c6 0x22c33688f511d2)))) (q (q (q (w 0x1bcc73a44e59742 0x23dc3f38bdd126e 0x314c04584e51266 0x308c31d8839189e) (w 0x21940c481ff03e6 0x2a6436f87190382 0x139647485388313 0xe7a29cc6e711e1)) (q (w 0x390231dc6ad0d8e 0x11942ac8d9b08c6 0x1bec49b87350342 0x14c438446c78de6) (w 0x25745ee45318a6a 0x15f42bc88e90ca6 0xae437489868a6b 0x1b1210cc21b0432))) (q (q (w 0x1a1c2ac846309c2 0x1f143eb816d0a32 0x1a1e23287cf0fb6 0x229c34a85310d8d) (w 0x14d45ee8163103a 0x1194069810d0d0e 0x24dc39a81a10346 0xd8c1dc86f30df6)) (q (w 0x166424484ce8a6b 0xd5c7438d7a8913 0x1a1e5358e808b33 0x4942cc8ddd0482) (w 0xae22ccc54f183e 0x19b43ce46c78482 0x166416787868dbb 0x1c643ae81891532))))) (q (q (q (q (w 0x390a2ccc71918f2 0xee415e86f302be 0xc3c6bd835706e6 0x20e4629808b1d02) (w 0x363c3bd46df8a9e 0x1c640e086de8dcf 0x7fc0c4875d1532 0xb2458846e98b32)) (q (w 0x119c15b8895112e 0x1b643bd82410cee 0x226435d830f14d6 0x3034445867317ba) (w 0x223444387cd0fde 0x16640ff86e91122 0x2a643ae854f024a 0x70434187190312))) (q (q (w 0x19ec33788f68313 0x21ca374c9a30b33 0x62437447198cde 0x1d7633d878e8313) (w 0x23522c7cdeb0b1d 0x154462947c58cde 0x1e3c1b18e068f9f 0x19ec44547db91ea)) (q (w 0x1bec1dd481990d2 0x219626d8b0c90a7 0x35a17cc27305f1 0x2ee438d8703078e) (w 0x15e432840d78d1e 0x7544a245798afa 0x44442a457d859e 0x4445e9488391ae)))) (q (q (q (w 0x68c44186f51123 0x1e1c03e81d50afa 0x7545a4457d9532 0xe0437ac07d059e) (w 0x15f654c857d0f0e 0x75442a88830fb5 0x24cc26d84928fb7 0x19b416781d5033a)) (q (w 0x1f6c36e866d11ca 0x14433f8aaa8927 0x23d41af88f709b6 0x367439c819d0d06) (w 0x1a0c2b6405183aa 0x20da2b6c1d5033a 0xdcc1d48d7510ca 0x754028856d06fa))) (q (q (w 0x1e1c3838a990926 0x220c4cc40518afa 0x220c023449383aa 0x1a745ee404783aa) (w 0x7543e4856d90a6 0xb3c03e80471342 0x1e1c02881d51532 0xb3c03e856c808f)) (q (w 0x11c3c688d70faa 0x11e02881d51532 0x15f61c086f51531 0x1b7646b856d0fa9) (w 0x11c4298894516e5 0x207445387d706be 0x1f416781d511d2 0x21943f3435f9532)))))) (q (q (q (q (q (w 0x15b454c81d50fca 0x367439c82cf06be 0x1b740ea8a9900fa 0x2a64167807d0afa) (w 0x144023878703aa 0x140c1978664808f 0x17b42f583d3106e 0x249c1ce8ded0c32)) (q (w 0x246449689e5123e 0xf342cf40518d06 0x33b43a4435f87a6 0x11c639f83cb0b1a) (w 0x135c26c82d11c3e 0x25ec4d78df68a63 0x14c44e7456d83aa 0x15b41ab86650b52))) (q (q (w 0x75416886690cd6 0x5440f4531848a 0x33421a83eb001e 0x23a44758e530e06) (w 0x1d22066c8a7103a 0x2ee42c683591c0a 0x33439f84710796 0x75473d86690c86)) (q (w 0x1364122881d11d2 0x36c61940cd89ae 0x1cc44b889bb1592 0x33206dc5590e72) (w 0x199433185a90b72 0x213c6fb40cd91e2 0x14c433580cd06ae 0x229c47481d5048a)))) (q (q (q (w 0x1cc2f78e0e819b 0x2d3432183eb0dc6 0x1a0c59b856f00be 0x14c673d8e6f086b) (w 0x23b447b88eb0c1e 0xbbc1c38d8c8afb 0x37b42d78a8d0cca 0x23b45c5857d11e2)) (q (w 0x36c03b8683019a 0x215454c80870106 0xe5c0c3881d114e 0x36c26a88f703aa) (w 0x75454c80870106 0x229c40e8187072e 0x18fc47b457d90aa 0x207447489f31bee))) (q (q (w 0x1a6435b876f114e 0x156426b84d90d72 0x7545ba89370e62 0x18fe16889988bdf) (w 0xd5c4a746dd83aa 0x16bc54686650592 0x91447686dd11e2 0x1cc42ac84d50bde)) (q (w 0x2a642be8b75126e 0x220c42a864d03aa 0xb440ea8cec8afb 0x19a41918cf08bdf) (w 0x123c1f8843709ca 0x1c9c2ab8c330962 0x229c0ea82d10bde 0x256c1148e208647))))) (q (q (q (q (w 0xeec23886f30b5a 0xc0451742298e96 0x1a541148bb906b2 0x19ac7118e1d0da2) (w 0x8a647b82450cd2 0x23a4326839709b2 0xc0642a88a7103a 0x1acc06c8ac30e4d)) (q (w 0x8a206cc9b90962 0xc8c18080d907e2 0xe5c0ea80870106 0x207447481870c9a) (w 0x36642a8245114e 0x1b0c31385cb0795 0xd642d4868f0b1a 0x37dc1a282b91942))) (q (q (w 0x1a643a286d911e2 0x1ae435d82c905a2 0x91406c8b7513e6 0x215440e88e903aa) (w 0x23ac29888f681b3 0x266430788ed00ee 0x2a6406c81d505a2 0xc061d38d8c8453)) (q (w 0xe746f68a8d05de 0x364476822911e2 0x2a6434188830afa 0x1d24380858c81b3) (w 0x19942d482450bde 0x156426a84d909ae 0x245c45e85ef0e72 0xd5c33686770ce6)))) (q (q (q (w 0x2f4c0ea82450ada 0x14642ab8a7a8453 0x224411481d50a2a 0xc8e1778e5e8453) (w 0xe741918023106d 0x19b4341892d1d02 0x191441b402383aa 0xd5c1ce83230cc6)) (q (w 0x1a646fb892d1d02 0x2b2453d86b909aa 0x8c29485190a2a 0x1dc0ea8683048a) (w 0x99613286ae8047 0xe1c132852910cd 0x21841ce83230eb6 0x75434180770046))) (q (q (w 0x245c3a640238452 0xb2c166821d063a 0x9144f983451bee 0x1ae43a286990c9a) (w 0x19dc33988670346 0x8a40ea80230cda 0x10d449340239122 0x8a648c891f1d02)) (q (w 0x1c7c010c5190041 0x19b433b822884cb 0x183c03b8a990046 0x19b433b80508453) (w 0x3641148a990046 0x2a6436e80508453 0x8c11486770cda 0x3644488a9901b2)))))))))) (q (q (q (q (w 0x75467840238e0e 0x7447b40d985a2 0x760ea868306ae 0xbfc21d831b0579) (w 0x25ec37989ab0682 0xe5c0ea8623003a 0x57c0888083010e 0x3647408a99114e)) (q (w 0x1354066401d9532 0x75465c88f705ae 0x1f5c453881d11d2 0x13545af88ee819b) (w 0x33416b866b11da 0x7447888f71d02 0x23a440e88a70fae 0x1f9a00ec1d51532))) (q (q (w 0x7544a2866d104a 0x3660ea836c819b 0x19b434c8df706ae 0x8a60ea8ac90d72) (w 0x8a40b3866d0fcd 0x8a415880cc8453 0x765ea8683003a 0x15641dc84d90821)) (q (w 0x1dbc65c849311ee 0x24dc39886f30d6e 0x207447481d516ea 0x1c841e4864d1532) (w 0x7540888b750d72 0x754088863e819b 0xd5c1228df68453 0x8a454c80d900a2)))) (w 0x1a64066866d0cee 0x7454c8b750d72 0x11c0c4802303aa 0xec70717aa)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1393932703973708212999927379366507891405324315),(2,71939351412820989820739671),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,22747117217991844435635266573502847097724650135583),(16,28110883009826141562462230),(32,65289410570967669760229511),(35,304930057332454448473386121682421847433247),(36,7822338328240803946633),(41,41210591322097993422509076234375651360),(47,9187577560622870315190),(51,41208988776503494136579753749348876319),(58,40047821099066635115381167250486657159),(60,128657893859424),(61,8781708637711678005421),(78,67708074110142646372671631),(85,589326561720673477681269047430),(88,927837191354318991),(89,963870386419859607),(92,5030488239032596337959546611040287),(94,7379494858986439647366),(107,255925197017516183474325656392508998290675364243300386),(109,72592421954469943005174923240525698369972088825004038),(113,116560246309013),(133,14508844000472858901004305),(135,19646778733835032893505553),(156,8781713157805590560972),(157,963870386017198219),(158,1026919683100868776),(164,102033235528901841420667761047414259881164683280431873500174098464),(166,458091013175300982749267083404),(167,1121528814339891369),(178,85765866643483),(180,711654509138894875),(183,7896044219949998620695),(184,338958460360624118199809695305000018976865),(186,8191075032089131884683),(196,8265145753303577272473),(197,71939757079054428111249543),(200,121508115734677),(219,5903674262249740066958),(226,5756068777307792465944),(268,36572404367797585227046926),(272,873790146729820294),(273,873792345753075846),(274,873796743799586950),(275,124804368777350),(277,2765623194639086575196547383369849788999811206),(278,873791246241448070),(279,873793445264703622),(280,873797843311214726),(287,107214464712872),(289,323979887704924673695251464023717745909792),(291,747804643539490373091471999016),(302,71939609680754869359984774),(303,1035923583082487942),(304,1035927981128999046),(306,240187873930778806523334483990),(319,10994736881380184383498),(328,837765199746654346),(329,1076485117055426698),(330,1053944578930204810),(331,9187573052623585460403),(333,2398328948755641090062),(334,85770296369245),(350,7084391996402779259034),(362,8412557569709195894919),(372,10470006812),(380,8597047526795563597968),(382,72542670448848202592682128),(384,1022419931294400669),(385,11289920815357093109778),(386,1080992560543703119),(394,837769598330101906),(395,108202661326189092844003375),(396,599232499111751435999570624679),(400,136905372786861),(421,4706091024657837519533771406647470),(430,37783396393906147640672288),(431,130857454854339),(437,1099011912292032595),(461,29319808829410534100279318),(462,1121528814339694737),(485,194621209395299),(491,14499591248083033849922),(507,12027736550504451858438),(510,932356187030143111),(516,1035945575865450695),(517,963883583378350214),(518,1035941177416278150),(519,71032878404550149321367746),(522,891425031574052344718489354278),(531,1085498365570318473),(536,113263389532298),(537,128656552321162),(540,106393072747649021350510609),(541,282270278373146871828672757766),(543,1071985919098724522),(547,71939498851665591682850984),(548,510089331044948116395390140433),(551,3210026233041166532633),(556,1058467972115964102),(557,113813011087502),(558,16175186093),(567,8597191663976556691608),(570,234),(573,68915671624575129729958038),(575,12470512453668838203410),(579,117661972979858),(580,4908920073965447274378494494294162),(581,1085498367650635921),(589,133605831123122),(595,927821796849270862),(605,71939646596776410830545111),(613,999917878962053270),(617,69521425950599287017750662),(630,4665511348960878666577369881968834),(640,8412728726838417309849),(641,9187505488733100589209),(642,9187505493132019597506),(651,8781492448434943303822),(661,128657893621851),(662,15033663581),(665,113258020085857),(666,3164355508978533652144914881044494),(667,131955220775009),(668,16242311280),(672,15034196124),(673,68916963040788673358667911),(696,15705358563),(697,7600878300365559554063),(698,16242262243),(699,16040878255),(700,206716307021912),(701,1116992773347090489),(711,31435871654537908059422734),(713,1116998270905163831),(716,59),(728,1085498367583789232),(736,1117024664621465768),(737,1080992019110232232),(738,1117020816129196200),(739,1117024664621220008),(754,6715326495140123959319),(755,15772426447),(756,2271899778577775211286597128749090),(760,616566986126428274669580058797),(761,1245208),(762,130307833036972),(763,131957301805228),(776,10201571352),(791,133051108532248),(797,564557181837829991106304262300),(800,13724936101522781667380),(804,616567288431679170616388649127),(805,136355885252788),(819,1121520015226888345),(828,1917114),(835,102816619479190),(836,10551893420373096783894),(837,14499438098204019736582),(838,86441406191725022686732313),(839,117269494144196338226946082),(840,2312442300355490579888528234397714),(841,8781474434036165386382),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,299615645646426766220542205984),(846,3514655),(847,3547439),(848,36573843362457421347078166),(851,3449113),(852,3514649),(853,3547417),(854,1026919682631098536),(856,1982698),(857,1825580289944514897476308764278790),(858,157784281120800),(862,9187573042176412975271),(863,106691061284777037918363670),(864,14647165183078376472610),(865,3187043),(866,14315123807345938333762),(867,1360178899841269774),(868,8191075032089131950227),(873,1445681871819456550),(876,3481903),(879,303567598474515632874778410963127792689184),(882,3055923),(883,68915671624570731414888598),(884,186),(887,3547447),(888,711649014735487006),(894,3547457),(895,3285347),(898,1035908187906162790),(899,1753174),(900,15052993570294320398402),(903,3383631),(905,3481935),(906,3514703),(908,123157785583712),(909,3187027),(912,3449175),(914,3514711),(917,3416411),(918,8523395679932775022793),(919,1080944184179867760),(922,3514721),(923,702641815480746012),(925,1116972981198831736),(926,1053941280395296874),(929,3383655),(930,3449191),(931,3481959),(935,9187550532427432255689),(936,16617053857906804222961999335368351754),(937,8781663602815117344928),(938,1080987066475610142),(939,1085473625417785504),(942,9664159760),(943,589331096078066865362450088071),(945,3449209),(946,8523350641186648252554),(948,1035923583082487945),(949,824256598411174023),(950,8707921671312779993227),(951,3416445),(952,8966198612941531087050),(953,26599578134303431016497166),(957,68915671624574030218207382),(958,1085498366912733360),(959,8855301942176215605295),(963,1179664),(969,9187564045974891733137),(971,1089970077414260850),(977,684627416971264024),(983,963870386016215063),(986,810742502202212376),(990,15705161806),(994,13825065019),(995,1035943925054292115),(999,14966972446),(1008,2914878323463230324753),(1012,73450877460088965743984778),(1014,1008885483583037465),(1021,810742502202261534),(1023,16242032718),(1027,7121276478999942758446),(1028,9150404794861318774800),(1029,819735405792378934),(1030,837749804301860922),(1032,864771402066083904),(1033,8633918497494601515146),(1035,136355885252793),(1036,12886425664),(1037,64684431147823790921138262),(1039,80273610948698),(1040,1008886590141939808),(1041,1896081970556502072),(1042,86441553801710807428620317),(1043,133605831188693),(1045,58639691477385238230941830),(1046,4624869765985163605556354891448466),(1047,9187573055923462873301),(1048,3793266213132243371076600690114591),(1049,1022417731398590602),(1051,98967590600828),(1052,122609976590414),(1053,1076465869292830766),(1054,67102135172563114608607318),(1056,8264925050529462878257),(1057,1121502422369714342),(1058,1080959577744744497),(1059,14206428078128464511811598),(1062,51683312953622706023219214),(1068,3793266213132243371059007497429006),(1069,869291496448450713),(1071,15705309280),(1073,79171347521552),(1077,8412692696941886718105),(1082,837768498281513018),(1084,130857387450534),(1089,963870381855465495),(1104,1008892084880662555),(1106,133606032556210),(1110,14564352151),(1114,134702188167317),(1115,1099011914909532372),(1116,86867928915998),(1117,1013431975707648145),(1124,927840490828922958),(1128,1860073509670305806),(1136,1080981567977562198),(1148,1008905284121591904),(1152,16242180192),(1155,8265145760999084785761),(1156,824254950418882710),(1159,569517707998579937309006938246),(1166,9150620988537844391975),(1178,1117005965339533409),(1179,3383583),(1180,2629919),(1181,1445673074652561430),(1182,1035947225669755014),(1183,2941231),(1184,8781713157805322133643),(1185,12483633308),(1187,2398292919958622126102),(1188,9150666047626010296409),(1189,29319845722916825139118112),(1190,2941215),(1191,19647110820264355939139598),(1192,4464580488581832179760),(1193,1445722008624889912),(1194,1071975473000079495),(1195,1094503917638443206),(1196,1445681871819423758),(1197,3383599),(1199,1697874653785276430),(1200,13872496542763753201752),(1202,614090803816416130059610947782),(1203,36573843430029008950460454),(1204,1080990364070625377),(1206,100617260703894),(1207,8781708647057862533262),(1208,3547423),(1209,1071974922706886791),(1210,1058448728514674830),(1211,11142297321521979711530),(1213,11806425149669892284448),(1215,1053937981860438159),(1216,1008911880251637793),(1217,8965991420966902775942),(1218,968374535870169230),(1220,1080994768225058986),(1221,1364608281359892494),(1223,2398328948755641090070),(1224,299615645461891771489036132384),(1225,1013416029701980302),(1226,1121523864993988761),(1227,2398328948755641057294),(1228,2398292919958622093326),(1229,1121520017172856985),(1230,8191322730618527359118),(1231,963850593868234838),(1233,1523770),(1234,195),(1235,707150362641645626),(1236,80273610948732),(1237,3383607),(1238,4464634531777360625696),(1239,2629943),(1240,19647073926779507122053142),(1241,2810167),(1242,1292563883072208918),(1243,2810143),(1244,26599578080272879938953242),(1245,3383639),(1246,3088727),(1247,2547999),(1248,1292563332980850710),(1249,8191286716664982528139),(1250,16309330098),(1251,8191196629828960985235),(1252,15973753047),(1253,842270997189091467),(1254,8191196639724632793227),(1255,3579082729848245190688),(1256,7084265876919165763648),(1257,16309330130),(1258,842260551895662682),(1259,8781708627814328426662),(1260,122060220686486),(1261,1062978718233223343),(1262,14899863727),(1263,1094504467595583658),(1264,2398292928205429145614),(1265,15973753039),(1267,2744607),(1268,1085494517078286505),(1269,12507189738243388162054),(1270,101167352160422),(1271,26599578080260235488075790),(1273,14508844000472858901004302),(1274,8781519474430888452238),(1275,16711983288),(1276,842274297670213779),(1277,1085498366644265136),(1278,3481969),(1279,130857655943341),(1280,1040453573605965959),(1281,132507124498537),(1283,8191322730068637335705),(1284,7084382987553988771984),(1285,79172421296218),(1286,1035927975893524519),(1287,7969898772231695442056),(1288,8781650092012610896007),(1291,6899798441129872670736),(1292,54710092195759845534777488),(1293,2398292928205697581070),(1294,11142297321521912561678),(1295,13872496542762075086873),(1297,932333094467453063),(1298,1071985919098314891),(1299,1071985919098216587),(1300,299601136617913825975664427040),(1301,96718529974000387191210001),(1302,131955220938849),(1303,2398328961401299927062),(1304,130853629173902),(1305,1071952929991499918),(1306,11437765008663691845682),(1307,132507124957233),(1308,8006792248282808721548),(1309,8855301948225745174700),(1311,8892402627248079364297),(1312,8191327264457946112150),(1313,1026942225639629000),(1314,864770300876283968),(1315,74962293209729256948269256),(1316,8412728726839155589314),(1317,1013431976714297501),(1318,1116998273120706712),(1319,1026942225236975816),(1320,13872496542762007986201),(1321,75264635363109006095352008),(1322,1121515066820534441),(1323,1058442130840731787),(1324,1035929630799093894),(1325,69519986937908557633470598),(1326,8486326530506415587462),(1327,569519520206555583657253429382),(1328,106115020226720),(1329,60453412140099823989784715),(1330,977398780709625990),(1331,8191075032088930558091),(1332,8539496118570289373311757392994342),(1333,1094477526070509718),(1334,1094477526070542490),(1335,106115221528736),(1336,1013397337668722827),(1337,123709555220639),(1338,1013412731167121555),(1339,136905573990569),(1340,16107044923),(1344,10551929440923711389721),(1345,1094498968359362743),(1346,1013431976714576017),(1347,1099011915513651410),(1348,16926990841650492131688462),(1349,1121528814340202672),(1351,60452784991338113027678348),(1352,932341341543014542),(1353,8191070525190499868814),(1354,1099011914909311159),(1355,1117026313418997970),(1356,1425454),(1357,5866758253904959512715),(1358,1544765462205054998),(1360,569519823323580325634753282182),(1361,8966176068551893532811),(1362,16175128798),(1363,869295894494970001),(1364,1035925232752582790),(1366,100616656593031),(1367,55616491349509745386070151),(1368,601710798849976560801864597704),(1369,15772401871),(1371,73450914385104509913620614),(1372,238048629948448),(1373,194068164837408),(1374,569519521424225367597751271618),(1375,136904298954967),(1376,1049444827861950624),(1378,74962440756647601322213550),(1379,8486331036855090659496),(1380,10551929453568162258970),(1381,2515308503280075497729613917339700),(1382,13208413754460270772294),(1383,13208891140419489685574),(1384,824256049930616982),(1386,869295345343209638),(1387,950360688727310483),(1388,15772475614),(1389,9187550532427432263849),(1390,1121529913046130869),(1391,589329584920792352575284904130),(1392,8781690634858376061063),(1393,1121530463808970968),(1394,75264598406563314047271062),(1395,1080992019110232231),(1396,1121529911972389045),(1397,5030592245946530158944270576828599),(1398,98417969029258),(1399,616563661100750440629039333570),(1400,16175161566),(1401,8892402629997462372525),(1402,3579082729848245256224),(1403,73450951463264434129584322),(1404,123709958037664),(1405,123709555335328),(1406,123709823844559),(1408,4464634531777360429081),(1409,96718234826095207838384153),(1410,101167352135815),(1412,10551947485558790660121),(1413,1094475876803010707),(1415,828762948696940713),(1416,1085498367852019885),(1417,8855509141299683631306),(1418,132506923172013),(1419,12618009843415447429145),(1421,188570606698528),(1422,123709823844567),(1423,8191075032088662122631),(1424,1013428124329910414),(1425,1288114707726852118),(1427,4908912643605128467963932409708744),(1428,74962366992199753001500882),(1429,869295894964723857),(1430,1094504467595583690),(1431,8191327264457341984921),(1432,1071983720075436198),(1434,11437526291494759243798),(1435,1080994768224805051),(1436,123709555400864),(1437,1094477526137757862),(1438,534854176828936409132123234440),(1439,8191327264457543041159),(1440,71939646596776408078729384),(1441,136905573728345),(1442,616566986015765833424005963970),(1443,1085496717980852429),(1445,9187505488733838868674),(1447,1121502421899804825),(1448,38219929817918142491045490299267252418),(1449,1121523865061171353),(1450,1085498367650767017),(1451,842273746773524627),(1452,1121529912375042229),(1453,1121523865061089449),(1454,1121520016703463627),(1455,616567590700050082070653157529),(1456,10551785325185745502233),(1457,1121529911972421813),(1458,73450729886136926427529384),(1459,932347937874485393),(1461,71939757254709658328088714),(1462,9187564044322335940742),(1464,1085498367851995281),(1466,10551929453568162258958),(1469,1058467972115447947),(1470,8966117537701804040339),(1471,8966117537701803770003),(1472,132507124498605),(1473,132507124637869),(1474,1094477525197996179),(1475,8781690634858376126599),(1476,8781695141206782566535),(1479,8191178615430451511443),(1480,11437373169657520111641),(1481,10551929440923711381518),(1482,16926990841650492131713038),(1484,75264561540083570320007348),(1485,8191178615430451503246),(1486,614091710584585833374241325254),(1487,116009685147786),(1489,128655075008566),(1490,37782510927659966457446429),(1491,4612122915974116933661),(1493,1058448728716075162),(1494,8966189605742276329642),(1495,1058448728715903115),(1496,544988887400325145),(1498,122407096840658888262115334),(1499,8412728729037172129949),(1501,102816485294234),(1502,869287647553724561),(1503,133605831155925),(1504,8781442908838773792903),(1505,1094503917571219669),(1506,8892402596458196713614),(1507,119311374639250),(1508,69520872399639044158505094),(1509,15973671119),(1510,8781695141208057569449),(1511,1013412731167154318),(1512,8781708649256818393226),(1513,12214558774),(1514,1490998),(1515,72845935015996678770720913),(1516,1049465169229701263),(1517,1040428282691272873),(1518,10551947455322220896270),(1519,1008906933858443360),(1520,5829873742162616893457),(1521,73450729872625577655386280),(1522,1896072624640639014),(1523,67103352950434546278785162),(1524,4827785482278861670450123736801302),(1525,132506990272685),(1526,105565130203292),(1527,6899906535768877908119),(1528,71939609536631984769859759),(1529,8966135548799832473746),(1530,1008885488952279119),(1531,616567288431679170616388640935),(1532,71938244391981243870298246),(1533,684600475714592801),(1534,1116954837042126938),(1535,11142297321521979711502),(1536,968376734960574611),(1537,7932816107608877383704),(1538,1612398074918617126),(1539,15369437304),(1540,279794095952418218034696757270),(1541,1080977170870575134),(1542,7600923336362504347663),(1543,1071983720074961031),(1544,8486511180284925698087),(1545,9187564047074940698790),(1546,8191075032089131860107),(1547,1121528814340243657),(1548,837748703112060986),(1549,927843787484307514),(1550,1080987069697228864),(1551,927828394320977935),(1552,15033409632),(1553,1835104),(1554,16107962574),(1555,1687630),(1556,8929034874177625145458),(1557,1966192),(1558,12885925952),(1559,69521499588903459315114023),(1560,255042247670909129261354000398),(1561,12617969311018801094687),(1562,255035295166715121084143968278),(1563,7563957791726800871560),(1564,106114214731921),(1565,1080987069696950302),(1566,8191196629828961018006),(1567,16106922063),(1569,8412584591307564245127),(1570,15033172027),(1571,15033909344),(1572,12987070831177165439005),(1573,1085496717980573866),(1574,160949132097932079029763121166),(1575,1572928),(1577,1294366),(1578,1071985919098462378),(1579,1071985919098577069),(1580,564559297937638673671957897362),(1581,70729023428980979499384970),(1582,1117026313418735794),(1583,55012618834602977764950150),(1585,8855364977177434046561),(1586,131956764057679),(1589,864790096045736000),(1590,824256600088977543),(1591,1117026313418776754),(1592,7084337941660231131200),(1593,1085464278964977830),(1594,8191196629278802469006),(1595,72844938756707060769087634),(1596,1008919579114733632),(1597,7084391984856363483200),(1599,102816283992218),(1600,1116998273120755879),(1601,71939609680763667063554182),(1602,8966189605742276296870),(1603,8486466149785069477952),(1604,8966189605742343676070),(1605,1071958427885191337),(1606,999886538719502471),(1607,121510397894802),(1608,85768417288283),(1609,8264857502583775559738),(1610,1013397337601654926),(1611,9003105614084372316335),(1612,131947905630287),(1613,131955220553818),(1614,1116976276981891161),(1615,1080977172750008378),(1616,132506722099376),(1617,8191322730618527391891),(1618,68917073752784360724512928),(1619,788217355763310608),(1620,131956429406352),(1622,9187505475537685807239),(1623,8670987641421523443850),(1624,7932924197847889485967),(1627,131407076417707),(1628,10469777501),(1630,16175194339),(1631,927825092631789585),(1632,62568405207193859814269073),(1633,55617118610871343442477204),(1634,8781708649256550097071),(1635,1080987065535692879),(1636,1080987069696835680),(1637,113257281699857),(1638,131955220938842),(1639,1080987070837809296),(1640,589328374592844532013784752298),(1642,14832705692),(1643,1013431975439237276),(1644,8781708627814932406441),(1645,1121502421899878560),(1647,1013432525933666450),(1648,589326863472449989976341733542),(1649,1004399485672153223),(1651,1085496717980590253),(1652,9187577558973266985127),(1653,123709958062113),(1655,13577348635934797389872),(1657,134705611301043),(1658,1013431976446140561),(1660,9150670557825929183400),(1661,1121528814339752105),(1662,1085498367650685097),(1663,8228225256203448934566),(1664,12483543070),(1666,10588822942266880737311),(1667,1094503917571219657),(1668,9187573052624927580329),(1669,7896161342680993431751),(1670,56221839824645732097507474),(1671,596759038692839543301761155248),(1672,75264229494205887253414082),(1673,9150422813659485626426),(1674,9150548930945954291766),(1675,1121520013012099225),(1676,1121523865061171383),(1677,1008923974476701785),(1678,1117015867252736089),(1679,64986662710816038026526806),(1680,869295345208991904),(1681,869295345141883040),(1682,7896134288640320413774),(1683,1103483076057931942),(1684,1071953480082833547),(1685,8929061902373466046630),(1686,15772401839),(1687,68917073752778312739192985),(1688,1071984816164249742),(1689,1117027411990945979),(1690,589330189235921020824535269543),(1691,1121522216330772632),(1692,15503966383),(1693,564568668182836499153134264473),(1695,1013431976714297489),(1697,128106460790951),(1698,79173159493711),(1699,113259362353249),(1700,13208337187767973437478),(1701,1116998273120780456),(1702,8781708650907428307148),(1703,1071985919300223182),(1704,130857656164558),(1705,132507124932784),(1706,1035941172315086919),(1707,1094475325906346131),(1708,7084252339176946802713),(1709,74962256325246109491724454),(1711,7121168378859754864656),(1712,68917073752785460169080992),(1713,1117019159747502185),(1714,1099011914909589718),(1715,71939794188743396533059756),(1716,8929296117045168758982),(1717,9003105614086855344295),(1718,136904768422069),(1719,8855509141299683229866),(1720,39549157744366023161490262293113553030),(1721,71939498851661743459262606),(1723,711654513434615946),(1724,1049431082355728518),(1725,968375087236792473),(1726,132506990764208),(1727,9150679559526753444023),(1728,614091710362990689268201234599),(1729,614091710363008705866069606569),(1730,596759038434490535833037570217),(1731,68917073748281861346967709),(1732,73450729886136926427553966),(1733,113258020085777),(1734,124806650757288),(1735,8412557571359201657000),(1736,564559297457987292910505246854),(1737,8412526040113757872262),(1738,113259362353265),(1739,136903694680245),(1740,8523418192982236782734),(1743,8892402596457995296913),(1747,1094477526137757831),(1748,68915671629080378624761991),(1749,101167351849095),(1750,75263934283211826116313222),(1751,1071952930192801931),(1752,828762948696760467),(1753,1058470170803429546),(1754,8670987630975357599883),(1756,5829819707764255350814),(1758,968375087236792467),(1759,69823878640316744065187990),(1760,73450582447309368270971031),(1761,13208413754460270772262),(1762,616567288468406001388272124073),(1763,1085498367583584425),(1764,8671010152272834715817),(1765,7600770183740147687454),(1766,1076474120999092254),(1767,1013416031379914905),(1768,1013416030842986649),(1769,8781672597917730701482),(1770,1121521114201645228),(1771,1094498966815826101),(1772,616567892008974100318041473176),(1773,1013431976445862045),(1776,68915524028100143802925194),(1777,9150679534237381918888),(1778,73449364818067722708861100),(1779,122609975640142),(1780,8486430115490425069607),(1781,1616818657659502606),(1784,684626314707345437),(1785,255032272593907155633241767950),(1786,12322780866295170981919),(1787,11437373169657520111647),(1788,1360181098931675174),(1789,1441214007527989280),(1790,26296534901072137126412313),(1791,1441187618577702937),(1792,8265069139324829949967),(1793,23878056036510077672480790),(1795,19647110815760756311769105),(1796,136904298455193),(1797,16711983320),(1798,837769598330101899),(1800,8486213926217247629345),(1801,16644989123),(1802,1099011913835569335),(1803,8781442908838773768327),(1804,6457081089160232771719),(1809,123315045737123898500644930),(1811,8781708621766947094667),(1812,1094498966614499475),(1813,1121530463808970936),(1814,71939794179738397241114792),(1815,1085498367852257456),(1816,1121530462734844057),(1817,8892402629445827535018),(1818,72846562317888475188486278),(1819,564568668182714883271296229521),(1820,1094498968627724434),(1821,1071953480082833423),(1822,1121529912375124149),(1823,68917073743771113484451993),(1826,1121528814339956912),(1827,72846562308902719162171568),(1828,1085495067438227601),(1829,108211921663782136115421222),(1831,13208377720163478675494),(1832,75264044999740252650471581),(1834,7896026205551489368087),(1835,75264044999740252650463389),(1836,1292559484488859662),(1837,601710798849972047855851192454),(1838,1071985917487882413),(1840,12282405030),(1841,8892402629994106716329),(1842,73146875104243433854066857),(1843,1013431976714248337),(1844,616566985941803192001534238888),(1848,1917053),(1849,36573216069575572493426702),(1853,1982589),(1856,242),(1858,2031736),(1859,12550856883),(1860,102816686727318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575931,get4 s2575931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c06d835d11ed 0x207445388f509b6 0x8e0c3839703aa 0x136c028c66d1265) (w 0x21c041802304ca 0x8e08881d51532 0x189421b831f01ad 0x253c32a8419091e)) (q (w 0x195c61985591512 0x207447a84db06c6 0x1c843b1811111d2 0x2dd449b87310d72) (w 0x14542ac40cd83aa 0x19b449984db1866 0x24dc3908731019a 0x2a640118b750d72))) (q (q (w 0x842ac402383aa 0x8c5ea40218d7e 0x142011c707003a 0x2a6402986830486) (w 0x8c38381d5033a 0x760ce8553003a 0x26946d382211675 0x38e2011c17b1d02)) (q (w 0xc3c6d38051844e 0x11413380c080a7 0xe9c1d48d8d00da 0xc3c59d8e3900a6) (w 0xe0403b8e8113f2 0xe044fc8022819b 0x75474388588047 0x2a6406680230702)))) (q (q (q (w 0xd4407d89468047 0x31a066c1d5061e 0x3a04066c0cd0592 0x57c0c0809100ba) (w 0x35e1c089f9033a 0x15c419b85950cc1 0x38e40298aa3057a 0x35c740830f1676)) (q (w 0x74011838113f2 0x2b1a011c189008e 0xdcc16a40d79b1e 0x14c2bf822706fa) (w 0x5e40bd830f1c72 0x45c11540d99d02 0x36343bd837d155a 0xc3c62e857f0752))) (q (q (w 0x36606c8e81074e 0x36e004800b0301 0x35fc6c682a5018d 0x24402e80cc8453) (w 0x57c0ce89f90302 0x24402e8228819b 0x116c03b829a8453 0x167440b83e50866)) (q (w 0x3b452c8e150ade 0x8a40c0811716ae 0xd5c1be83731afe 0x57c0ea8e81019a) (w 0x8c06c819d01b6 0x3360c48047003a 0x267a114c68318ad 0x27e4341873b0292))))) (q (q (q (q (w 0x54c25180e28293 0xf40908b0502b6 0x15c40358d988487 0x2cec71c8aa3073e) (w 0x52404889f9061e 0x3a040ce81d50486 0xdcc74382bc8293 0x7401180d90292)) (q (w 0x760668189008e 0x154a011c13d0c75 0x28b200ec19d003a 0x16ec48d40478896) (w 0x904122827b0b6e 0x366196813c819b 0x526496866f10f5 0x273a121c7c510d9))) (q (q (w 0x19ec40642659686 0x16ec332429b903e 0xb5623381488563 0x186216bc3371c55) (w 0xbe6341861d05f2 0x54a18dc3290279 0x4f4416432381e6 0xf26112882a86db)) (q (w 0x21f200ec01d0dd1 0x153441c44118cd2 0x23b221ac01d0833 0x1bcc5af895b17fe) (w 0x23bc23383bb11e2 0x19b43358e7b10aa 0x10de54c808b03aa 0x11c61c785bb1329)))) (q (q (q (w 0x1a941fb82450225 0xf1c34a868b0e1a 0x944e784510826 0x5b40b585190a3e) (w 0x256c38781a1056e 0x2664379821b126e 0x10dc47b83bb1436 0x13f425581d50282)) (q (w 0x392a012ca990116 0x265434785a90d86 0x1bcc1dc835706b2 0x91435c89370e8a) (w 0x104e3418b808227 0x198c00186390d01 0x118c1ab83590bd2 0x1bcc22883b907de))) (q (q (w 0x1b6c4ad876f0e2a 0x16402d82b90daa 0xb3416582d10d66 0x104c0b84003848a) (w 0x4240868003030e 0x23b408981a30342 0x19ac73d88ef16be 0x15340ea819d0cd2)) (q (w 0xb2404584fd072e 0x2154453881d11d2 0x10d401282d111e2 0xe47b8a99003a) (w 0x9fc20a893f0571 0x1cfc367874b0796 0x684086816d176a 0x247c12281130346)))))) (q (q (q (q (q (w 0x22f4740892716be 0x13f44338835122e 0x2a6416682cb05a2 0x24b433986770cda) (w 0x9416880030cda 0x22c00e839703aa 0x97a001ca99086a 0xac18784a90912)) (q (w 0x198c0ad815704da 0xd4c1a889f9132a 0x13f400181250702 0xe742801d0312) (w 0x16a41eb84e10cad 0x118c47685a50e16 0x90412283ed07ee 0x16402d82b908a2))) (q (q (w 0x1194069810d0d66 0x1c3c3b181a10346 0x1bcc37b893712b6 0xd8c29a83b9030e) (w 0x23a440e88a710aa 0xe5c25581d50d06 0x7400184190116 0x87410c40259532)) (q (w 0x86c48b875080b3 0x1bcc49b81a31436 0xfda02dc1d50772 0x1b3c386827f143a) (w 0x5ac0b68bb50d2a 0x16c1658059078e 0x156422884e1078e 0x5b428c851f021a)))) (q (q (q (w 0x6840d1846508c6 0x24dc4ad870f0e6a 0x19b433b86f30df6 0xe5c0ea83630772) (w 0x12ac0128bd30116 0x2a6400e80030832 0xea4187877a8007 0x153436f8e81004b)) (q (w 0x7400188eb024a 0x24c202cc1d51532 0x153436f8919004a 0x1643368673024a) (w 0x740ea8a990006 0xdcc1838d7a8007 0xe00186e8803b 0x2dc2012c4651c45))) (q (q (w 0x19b448240598d06 0xe0018c2280b7 0x230c069c5510fed 0x252a086c4670213) (w 0x44e65c87e703c2 0x1dda0b5c68317a1 0x21ea0b6c1e103d2 0x96c113417188ce)) (q (w 0x153c62941878ae2 0x86e1c782b08433 0x8761c386450cc5 0x259a158c6831c5d) (w 0xd661f982451406 0xd621e3c2451a91 0x30aa1ebc3630d06 0xc2409e43ef85a2))))) (q (q (q (q (w 0x16cc09c849b0bda 0xfac3418ab10ade 0x104e0f08ba487ef 0x1a0c6a985b107ed) (w 0xf5c48f43f78562 0xc62943d787ee 0x10d66c6816a882b 0x30ac086c66d0219)) (q (w 0x1cc02280ca886f 0x10dc29944658a06 0x117221bc5511856 0x4c21a445d8d06) (w 0x112221ac5510d5a 0x135417a878f03d2 0x10d42dd821b0c3e 0x112647585510d06))) (q (q (w 0x1f5c33184d5174d 0x11241d38387066e 0x11263368e7108ba 0x1a0c1d3839d106d) (w 0xe1c19b82648913 0x32e43f383b303c2 0x112422e8d470912 0x119410d42658aa2)) (q (w 0x1a0c6a983a7106e 0x2340a64449917e 0x10c4331817f1536 0xaa42f889ff0c86) (w 0x354c15885030aa2 0xe1c6cb414d8d06 0x86c0a6843508cb 0x22a43c782b10a06)))) (q (q (q (w 0x1a0c6a9866d1ce2 0x112423283b28437 0x249c158814d0a06 0x23dc45f879d0cee) (w 0xb3c6a98e810436 0x1a0c21b82650592 0xd8c47a414d9532 0x136c089421b90aa)) (q (w 0x2394433893306c6 0xe6462e4265821a 0x249c6b1856f1ade 0x19dc1b184db12a2) (w 0x239443388f71266 0x9941d483a7021a 0x1a0c1f78c2b1d02 0x7a4245878e821b))) (q (q (w 0x195421a867f139e 0x16a43eb8763074e 0xedc4a88ba70dee 0x23d422e821b09b6) (w 0x19b473888d711d6 0x122c41b42658d06 0x254408985a9074e 0x24cc6a3836309b6)) (q (w 0x994472886708ba 0x23b2089c5510d06 0x86c1fb84db06b2 0x42442a88d711ea) (w 0x3a043368e711c26 0x249a10dc6830592 0x136c740867707ae 0x23dc46a88bf1266))))))) (q (q (q (q (q (q (w 0xb2410d88e510ce 0x2a640a6810d0226 0x10542a881890006 0x136c57a410d9346) (w 0x3400b87368227 0x5c4436414d8026 0x434001821882e3 0x62633688ea821b)) (q (w 0xea41d386e7106e 0x8f41d9421b823a 0x86c21b845d0dce 0xdf4744421b823a) (w 0xc629811d0436 0x14ca001c9a3021a 0x1a0c1ce410d8aa2 0x3400b872e8437))) (q (q (w 0x166400142658026 0xac613587688007 0x66e1d782a90335 0x1a0c2ec82a11acd) (w 0xe763228e2a86b3 0x308a1ebc467094d 0x19dc44a40038006 0x19b444e43f79116)) (q (w 0xe0018c4e882b 0x198221bc2ff0689 0x2adc21f44498c8a 0x12261ef8b9c88bb) (w 0x2042245c1c90f99 0x82c516448f82f6 0xa7e14f86ac8927 0x5c71c44a984e6)))) (q (q (q (w 0x74c3bb44d7827a 0xcc0aa44d98392 0x13966dc880089c3 0x1a7c4b882b70342) (w 0x14c609e8e388a33 0x18ca26bc54f09ad 0x14d61948533866e 0x155e26184b502ad)) (q (w 0x378a26bcd8d09ad 0x5c1b6456d827a 0x2f843bc436d847e 0xb4c3c544d989b2) (w 0x19bc41b457d919e 0x1a0c588459d90ea 0x16b63418d53086a 0x16c633a866f1261))) (q (q (w 0x10462d884111101 0x24b42d8c46b0f39 0x17a633785cb91aa 0x354c1d284350045) (w 0xbdc5de83a10746 0x16b22f7c6830416 0x53a2d6c85b0742 0x17bc48345f18d06)) (q (w 0x353a2d6cc230b5a 0x1a0c1d084351b1a 0x1a0c6a780228c4b 0x18941d283a11b1a) (w 0x1ba42d682f305da 0x1ab22d6c00308ea 0x3634341816b1a9e 0x35bc63286ac8c4b))))) (q (q (q (q (w 0xe8c4648d8d11f2 0xc23a86830742 0x23b2313c5ad0dd2 0x30e4654463b8cda) (w 0x16b600185ad0c4e 0xd3c58281170441 0x74c033462786a2 0x2382033c8550f1e)) (q (w 0x15b231fc20b000a 0x20dc3368e8111d6 0x8a32ac3a30adb 0x1c1a339c3a10746) (w 0x27dc3394675800a 0x1ba42d68551071a 0x19b4033467f8006 0x136429687cf0172))) (q (q (w 0x2a6433f87070aa2 0x1ba42f7854d074a 0x19e2d6800308ea 0xc05cc3a50dd1) (w 0x2d3c152802289b3 0xe361c689f70742 0x19522f7c6830c7d 0x19c2f7838d0742)) (q (w 0x154437484d90a9a 0x19e61180030b5a 0xf1410086750761 0x8cc11a868305e6) (w 0x11cc3c3438d8712 0x15341c68c2b09b3 0xc03385ad1872 0x80400283b080cf)))) (q (q (q (w 0x308a002c683078a 0x6241b6406780ce 0xde41d583ad106e 0x27dc33986e8871b) (w 0x17be2a8838d06f2 0x19cc11e823b0ad9 0x15441c685ef0dd2 0xe362d6800300ce)) (q (w 0xd3c2b6ce870dd1 0xde400282670bdf 0xe343838233046a 0x16b400180670a9a) (w 0x7540e787a88007 0x1ec433d87a6800b 0x7540f387a080cf 0x1a0c25d8ada871b))) (q (q (w 0x40c26e80208977 0x5c6c685308043 0x4c006881e8a63 0xe6c3f245ad802e) (w 0x19dc3dc439b91ea 0x73c0e4879e8c7f 0x1e840ed87c28cab 0x243413246758caa)) (q (w 0x1eb427488d284cb 0x1a3e4a484670cff 0x1dd22d6c8eb0b59 0x19fc234879b09d2) (w 0x19c461446a58ab2 0x10d426b80170e7a 0x1e7c0f28776886b 0x13a449944d79be2)))))) (q (q (q (q (q (w 0x379c46044e98f82 0x15642948d468ce3 0x1a9429484e88d5f 0x1f0426e88e48d7f) (w 0x992367c66d0d87 0x996464846705ee 0x1ee2357c6bf0d5d 0x40c33846bf8cd6)) (q (w 0x6840cf808b0f5a 0x1b4659d8e808ce3 0x161454a86691221 0xdb436ac8371b1a) (w 0x1b6e37483a10746 0x35fc36ec6690f2d 0x1ba41d188371b1a 0x1b6c36fc37106f6))) (q (q (w 0xbc410283c48db7 0x9cc59d8b988dc7 0x1bd61bb823504ce 0x1a0c461814f1931) (w 0x9b436846fb8db6 0xddc2ac84d51a32 0x324411982350762 0x1c0636d86fb0172)) (q (w 0x1f9c46a808b17b9 0x25c4385c66d0e07 0x314c37d87010e72 0xec0a146fb8172) (w 0x1a8c23f83d50922 0x1a5434584af0e3a 0x58c0b080870cd2 0x1aac4dd8a810346)))) (q (q (q (w 0x156439c873112e2 0x229c46b810309ba 0x1f5c47b881d0f62 0x14b413182af0006) (w 0x2c243f3403b8aaa 0x25c433687c111ca 0xec36785590e72 0x2dc37d854d0a5a)) (q (w 0xc37a8cdb0426 0x2e41d88c53055e 0x155436d8233046a 0x327433684e88077) (w 0x24dc39885590287 0x23cc187883087ab 0x23dc338866902be 0x314c1bb870b1186))) (q (q (w 0xf5411982350762 0xec05c852d0db6 0xf562aa82af0006 0x12462aa868f0ab1) (w 0x39c09b800900e9 0x9b413c8353069e 0xbcc1e282131c92 0x358a03ac3770466)) (q (w 0x18e432889610c76 0x3ec3e3839b1c2a 0x369c1288351026e 0x30ac7408b3b061e) (w 0x1564399876300ea 0xf542a6852d1a3a 0x2e41d88c530076 0x155415780030d06))))) (q (q (q (q (w 0x1b6c1bb8233046a 0x74c0f287a08077 0x1de40e7877480eb 0x19d4371807580ea) (w 0xc36d83770076 0x1d5a01dc555055e 0x15fc009421386ee 0x14c1d18e390742)) (q (w 0x1ba42a78b0b061e 0x20da1cdc03b1d02 0x13a62d683d58cda 0x1e3a1cdc6df0735) (w 0xada334c8c30102 0x23c43c7866905a6 0x6b41d18dbe8ce3 0xdc41d18de48d17))) (q (q (w 0x1922351c30f0d1f 0x1a2c1a98351061e 0x17c437a8cdb035a 0x6b61bb8237046a) (w 0x369c029817f0455 0x6b47408b0b061e 0x8d411983770762 0xec2a780b90736)) (q (w 0x96c09b403b989e 0x6b6563834f06a2 0x29ba115cc070279 0x2b7400b439b840a) (w 0x2d941d181ad0b36 0xdec4fb830f1676 0x174c3f441ad8d0a 0x1f1c0728b851506)))) (q (q (q (w 0xd4412881370022 0xc3c59d8da70d0a 0x1a2e55986788be3 0x1a145b28cbd1afd) (w 0xb453546db954a 0x1bee0458c308dbf 0x18da380cab30d61 0x1c3e421870d8b36)) (q (w 0x3462386c70d069d 0xd4442188ad0b2e 0x327421c459786f6 0x1a94357886311ee) (w 0xdc409e8de48873 0x1abe04884608d4b 0x1c5611a8d8115a9 0x29b238ec3711bc9))) (q (q (w 0x1ce42e989711646 0x135425c85591506 0x2c8a38fc68501f6 0x88439c8aa312e2) (w 0x1c7c68c8e130922 0x9b409583a50a5a 0x2acc56c8b650be2 0x369c59d8af10aaa)) (q (w 0xe8c38e835101f6 0x165c387471f861e 0x1a14187837b158e 0x1c3e1d18d8c8b2f) (w 0xe842cb873398ba 0x166c2b84597861e 0xd44535837b1afe 0x4cc113473d861e)))))))) (q (q (q (q (q (q (q (w 0x22b4541473f8256 0x360c1a885711a32 0xddc56a825104da 0xc3c38f83a10b2e) (w 0xed401d82af0dd2 0x20da2cbc1cf0282 0xec57846dd8dba 0x119c3ff474b876a)) (q (w 0x24d449545398a72 0x27dc1d180d68e9b 0x2bc435840d786f6 0x165c1da803b0ea3) (w 0x1d5c2cb85388eaf 0xed401d87008a73 0x371229cc5970a72 0x1ac22cbc377046a))) (q (q (w 0xa3c2ef475795b2 0x8fc0068d908eb7 0x14e462947698026 0x29923bdc0670a73) (w 0x19e23c5c035097e 0x1e5e1da803b15b2 0x34623e2c16710e1 0x127407147db8b5e)) (q (w 0x4946bd84cd02ae 0x1fa65598a2c893b 0x1ffe4fb86491a55 0x1d2c1da803b0fd1) (w 0xf1417882648e97 0x82c1cd8ab30756 0xec2132c3b50076 0xf1453782f117c6)))) (q (q (q (w 0x82c3cb82af04ca 0x34aa132c74b0ef6 0x2a9c18ccac70632 0xc621cdc20b0756) (w 0xe6c4a18ac70652 0x1e5c157877b04ca 0x3c40a942658e96 0x996132867881e3)) (q (w 0x14e4132837900cd 0xec56c86be84cb 0xc6629c87c1076a 0x17c42b88dc10d79) (w 0x2d9438f83a306a2 0x18bc1bd830f1676 0xabc3e087bf0632 0x99429c83b50076))) (q (q (w 0x1c340098b9e8633 0x301c34283a30742 0x2cec128830f06a2 0xc641bc87570737) (w 0xeae1da803b04ca 0x1c5455985f90e99 0x9b41e2814b1a32 0x2d946c4868506a2)) (q (w 0xec157830f1676 0xc641bc83ab076a 0x19520a5ce8104ca 0x1bd40a64319874a) (w 0x27dc5a783a10746 0x1f921d5c379074a 0x72418c83ab074a 0x52e132814b0382))))) (q (q (q (q (w 0xe841d187150f69 0xabc317871f061e 0x193413283b50076 0xc660a585390f82) (w 0xc6432a83a504c9 0xe842cd8c5c8633 0xeae1878b3b0d0a 0x193418c83790d62)) (q (w 0xec1328ad90296 0xe843994539876a 0x18be1878ad90e2a 0xf1455985f90925) (w 0x2d946c486850e2a 0xed401d82af061e 0xde429c814b0c9a 0x52e74082650632))) (q (q (w 0x532132c98b0569 0xa3c1e4414d8fba 0x124e16982648633 0x60a0a5c14b18a5) (w 0x4b458f45398012 0x32c409881bc8cab 0x1c3633d87d68d7f 0x143c1ef85f50c41)) (q (w 0x210c6c485bb0d7a 0x4741bd80d70746 0x1cf462e849b0262 0x2a9457883a1197a) (w 0x35e206bc30f0d0a 0xabc3bf45f584f2 0x1cce08f8c028e3f 0x179239ec6011759)))) (q (q (q (w 0x12ac68f45e58676 0x1d362ff8d9e8e97 0x2a123bdc54b1a7d 0x180c4b7477f8a92) (w 0x1f763018e328f2f 0x12ea0dbc1eb036d 0x7b40ba44bb8b6e 0x103e1ed840e82eb)) (q (w 0x374a3f4c6011561 0x18245f8480d8aee 0x20ae2dd8e68902f 0x3382416c2351431) (w 0x153c35f48318d06 0x20e62bb8d348d7f 0x38da427c2a11bc1 0x74470341ff83fe))) (q (q (w 0x21661bd8b9890a7 0x360a324c9f70c91 0x27dc5fb4863846a 0x21ee2a7899c90cb) (w 0x391a0c5c6050315 0x35c740487d9aa6 0x155415783b50076 0x1832448c6e90296)) (q (w 0xf24551806b08b6 0x190c28783d9083a 0x193435e839b19d2 0xe8c1cf8b3b1b4e) (w 0x317220ec685061e 0x1a1420e83ab196e 0x6ac0d3839f0742 0xc3c0fa83511616)))))) (q (q (q (q (q (w 0x2cdc18c41a78782 0x4b409382228357 0x1ba40d38e808633 0x224415783b50076) (w 0x1c521e0c14b0aaa 0xf245b2817f1546 0x369c1878e130c5e 0x36241e2441d9616)) (q (w 0x3a0420e864d0736 0x52c1da803b055e 0x3a021cdc3c10dd2 0xe6e374839b0d46) (w 0x3a04187868f06a1 0x52c374839b0262 0xe6e15186ac8297 0x24021e0c2f11a41))) (q (q (w 0x1c62347c1fd0296 0x2414157868f034e 0x19e20d3c14b03fa 0x69c3478af101ae) (w 0x2b1a06bc1fd055e 0x2b640d3c71d0be2 0x2f7c47e88730746 0xabc482866b0cde)) (q (w 0x1a3e0a58e8101ae 0x90447f884113e5 0xd441a78af101f6 0x1f43358bdf11fa) (w 0x1a3c1bc820b0f22 0x52c15787f9120a 0x1ff2347c0d70382 0xe8c0d348419b96)))) (q (q (q (w 0x69e3428601061e 0x69c43b83f310d9 0x1c842588d550cde 0x179c60f81a30d72) (w 0x1a1415784750c02 0x1ee40d3816e9123 0x40c3e0866b0cde 0x317438a870e82df)) (q (w 0x1c3e33c83a1061e 0x19bc49984df0f81 0x224438781a71a26 0x83c62982af02de) (w 0x35c740868f0422 0x69c437416f8382 0x2394335866f11be 0x3a0406b82af02de))) (q (q (w 0x1e0a06bc68f041e 0x178c6e6416f8eba 0x139423586150fe6 0x1f6a0d3c8050ef2) (w 0x17c40d644e5968a 0x17a460d41ad86f6 0x199c0d686e88bc7 0x1a3c0fe80d7055e)) (q (w 0xf4431840d79d02 0x17a60ba8820835b 0x14462b38af90a21 0x1ec22f8c12d1445) (w 0x18563fb878f0396 0x1e82335c1cb0eed 0x70c3f341c5838a 0x70c3f1468f900a))))) (q (q (q (q (w 0x70c335470f9002 0x884421466b838a 0x8ac0068013002e 0x19341d086f5047e) (w 0x1bd6152837b13ee 0x36523aec3710b39 0x1b6c33c47838cde 0xeac6c446db95e2)) (q (w 0x3a041df86790757 0xf042f147b9855e 0xeac3dc8ab301ae 0x29e41578e81077e) (w 0xeac06b83c1193e 0x1ee455982af077e 0xc1c2ce45e39d02 0x1ee456c85e3158e))) (q (q (w 0xabc1df82a50756 0x1a8c33c459d9d02 0x3a0406b859d078a 0x2a5c5df85668bc7) (w 0x12b456684770ad6 0x195c3b089bb0e86 0x21dc43685ab07e6 0x21bc439887f1a26)) (q (w 0x159c51c8a8e895b 0x1e0c33789050f73 0x52c3ae82a9095a 0x1a8c1bc837706ae) (w 0x2acc06b859d078a 0x52474085e315b2 0x35c2ce83c50d46 0x84c36d43799d02)))) (q (q (q (w 0xabc740837901ae 0x5c1108c8281af 0xde611f800d0026 0x18144eb44ad9b1a) (w 0x18246ad459d8492 0x34b435845e384ae 0x205a351c0d71532 0x1b6e12b860910f2)) (q (w 0x27ba213c4270099 0x1f0446a8d5500fe 0x1d7647288050f3a 0x31722ecc6050bb1) (w 0x2a642bb87838742 0x19e2436c685061e 0x21b454c886f9a5a 0x2b1a06bc6a301ae))) (q (q (w 0xc3c6bf85ff0e2a 0x19e457885710d0a 0x1c3c3dd46a395e2 0x1c560e187d88e1f) (w 0x200c3fe85ab034d 0x15c43c141a79002 0xb4c3c3486d861e 0x1d640d389f31856)) (q (w 0x308c1088c1f0a32 0x57c54c81c10296 0x9041e280fb1546 0x10746de83510442) (w 0x1c746d38b3b0756 0x384c4368ab30746 0x35c7408685061e 0xf341ee8aea81af))))))) (q (q (q (q (q (q (w 0x1ac41878782834f 0x35e06b8d2d0ae2 0xb0a1d5c2090acd 0x35c374441d850a) (w 0x146611a8e6481af 0x19e2358c75701ad 0x35c3588ad90c5e 0x18be39683ea81af)) (q (w 0x19e61bb82df102d 0x35c351875101ad 0x146206bc0d7154a 0x2c3c563451986ee) (w 0x1ac60a58c468d47 0x7143e181d70ef1 0xb7c1e241c58cd6 0x1c761868dbc8cd7))) (q (q (w 0x69e1ec83d1034d 0x389a396c2491a51 0x88c6b74751811e 0x1d6603880ca8eaf) (w 0x1fba3c1c36f1321 0x1e1240bc005071a 0x7a4653486d83ca 0x79c3d3487798e2)) (q (w 0x375c62e47a790d2 0x21a61878aa30ae2 0x21fe1878a5b14d5 0x2972448c1ed171d) (w 0x271a44ac30d0256 0x49441e489983e6 0x89c6bf83c8907b 0x2445bd48a39c26)))) (q (q (q (w 0xc3452d8b56918f 0x23662b88e38919b 0x123a46dc4c508b5 0x1fbc0e487cd02f2) (w 0x9f450d448f98f6 0x1f0a470c39f11bf 0x1cda477c17f02f6 0xeea479c17d02ee)) (q (w 0x21b43d446d38da6 0x122e24587ee90db 0xe5241ec83d0f45 0xf2411682310282) (w 0x69e25581a7107a 0x122c0f081d50f85 0x224c0ea87fc8917 0x20f60ea86f08957))) (q (q (w 0x23f6245848f02f2 0x1d4241ec83d1021 0x85c0aa47518c0a 0x69e44a81a69203) (w 0x3172396c2e30e59 0x22561138231044a 0xb02483c66d1351 0x24362ff82e30492)) (q (w 0x11d2488c5ed17d5 0x1084206491395e2 0x24560778ad68843 0x221a434c8691145) (w 0x12421448a3990e 0x3b431b49178b7a 0x79c3ba491b81d6 0x784479492183d2))))) (q (q (q (q (w 0x23f2247c48f02fe 0x14fa47ec48b02f6 0x77c3c24923904e 0x369a0b6c16d0f9a) (w 0x1e0c3d041df9afe 0x7343d649259002 0x24a601b84d0924f 0x34644218cd515cd)) (q (w 0x121431b492b8412 0xf34264492f8622 0x4741ca493187a2 0x88411283c906aa) (w 0x25621e4c231045a 0x1e3a49ac97b05a2 0x5fc4e5493f88d6 0xae23a5c74b061e))) (q (q (w 0x179472a49438d3e 0x251627a89308bcb 0x209c54b8a4f1625 0x25260ee8774928f) (w 0x1dda4a5c12f163d 0x2dfa4a8c1d903c6 0x25243cf495d8252 0x1d5e11787569293)) (q (w 0x1d5a4b0c11b1445 0x9c40254757844e 0x6a025c61f0852 0xa245e4496383c6) (w 0x25ae17f8b3492cf 0x2fca4b7c11b1929 0x25e61e983d10032 0x88a4bec17f14e1)))) (q (q (q (w 0xcc407c4987851e 0x25224c5c15502b6 0x164c425494992a2 0x263604588d48b27) (w 0x30344498df31095 0xb426849958fde 0x1344206899d8062 0x1fe24c2c131130a)) (q (w 0x1d603a87b30fda 0x20823f6c1d51115 0x222a4cfc72f08ce 0x1fda4d0c78f03d2) (w 0x14dc48247ed8fda 0x1ec40ec87d68a6f 0x1fdc0e387d69397 0x1ea40e187ee939f))) (q (q (w 0x7343cf49e58f9a 0x27c65fd888a93df 0x2212501c36717d1 0x209c2a24a05839a) (w 0x284e57b856f0886 0x28566ff81011275 0x14fa50cc57f1a99 0x2b8a50dc3df07c2)) (q (w 0x78c3c84a1d8c8a 0x336a490c9210f66 0x1fb44734a2185e6 0x15bc22189229473) (w 0xbbc2d6492395ee 0x110c5234a3d85ea 0x10f472e877c94b3 0x2c073890e94b7)))))) (q (q (q (q (q (w 0x29962dd8b5a921f 0x1032317c9d30c5d 0x134466a89850a72 0x326c47345398262) (w 0x8f42bf8c5c930b 0x382c688865e94df 0x395a32fc53b0a7a 0x294a53cce0b0a9e)) (q (w 0x8247284a539c16 0xe2c52a8cda94f7 0xd2c304874e94ab 0x119c482434b8cca) (w 0x29fe103856694fb 0x239a4f7c1c713dd 0xb7c66d4a899932 0x2a6e1028bf4951b))) (q (q (w 0x2d02335c3890cd5 0x2a7e2bf82370b02 0x22343ec81c70ff1 0x26d40cf448b8916) (w 0x274c260859e9557 0x274e341857f0b02 0x2cfa558c08b1331 0x7743c74ab58266)) (q (w 0x2b0e16883b6956f 0x2232226c44d159d 0x211a436c92110da 0xcc12e49218202) (w 0x15bc1ff8b3109a2 0x4045554acf8c02 0x2b561788cda95a7 0x384c29f85471289)))) (q (q (q (w 0x22c21edc3db07ba 0xc3c56243dd8cee 0x25f43ba48b1952a 0x25160ec81dd0f46) (w 0x1cdc4778a7112a1 0x1cde0ce89450f3e 0x1f0e3d081d90f85 0x4bc0de80931291)) (q (w 0x1cde60085470e6e 0x1f0e4f289ef0f85 0x151c52c8a4916a1 0x159a477c5f91aa2) (w 0x1264276494589ee 0x24a443f44ed8a8e 0x11ac3c3492994d6 0x14824bec1fb12a3))) (q (q (w 0x1cac3a285dd089a 0x99435b86b904fa 0x314c0b3808b0e06 0x227448f82d112fa) (w 0x30ac46a87e71266 0x157c55e84770cda 0x23bc2a385230382 0x10f437489db1532)) (q (w 0x284c27685450886 0x99666a854108ea 0x1f02226c5411672 0x159c26a84f70f06) (w 0x30ac499889d123e 0x2a6447785470cda 0x110c21e86e913b6 0x11d450984ed0a8a))))) (q (q (q (q (w 0x14861328cd50a82 0x2ce427b87370829 0x1f9c0e3889c8a47 0x1f0c27b844c8abf) (w 0x1ba413285210a46 0x285c0dc42658a82 0x1fdc3d88b21023e 0x151c0e381d903ba)) (q (w 0x8341b787b0889b 0x11ac33e878f0ca6 0x1be43b189fd19de 0x16ac0e08dfb0dee) (w 0x12743d8452185a2 0xd5c1b1836f10aa 0x19f4328865309aa 0x1be43b189fd19de))) (q (q (w 0x14842268dfb0dee 0x10f44ed8a9905a2 0x23c42a285ab0886 0x284c47784ed11da) (w 0x23d43eb888b08ea 0x99446188f710e2 0x15042a38cd50b32 0x33e4560862084cb)) (q (w 0x15ac6998632889b 0x1d0c51a858d05fe 0x195c3b387610dde 0x1f04433824506ce) (w 0x30ac499891f1ac6 0x2ce426a84f70cda 0x2a642a380d703fa 0x99447786e913b6)))) (q (q (q (w 0x13b42a2843d0886 0x33542a084751426 0x14860b38b60893b 0x148e615821112a1) (w 0x1f040e1836715a5 0x914291856709ee 0x24cc48f886702ce 0x19b462988d50fce)) (q (w 0x1ba44ed8a99093a 0x13b42a2843d0886 0x151c66a88ef01ae 0x11d450982650a82) (w 0x207c0498992893b 0x19c41a18a6301f6 0x195c3b3869f0dde 0x135427b87b106ce))) (q (q (w 0x16ac0fe8c011672 0x148e476824511e2 0xd9c080895f0cad 0x135427b87b10386) (w 0x22c66682110ace 0x16ac54c85230fee 0x23b4478885513b6 0x230c43888f50fae)) (q (w 0x110c222843d093a 0x23bc276854501ae 0x166413284751426 0x9962a0854719aa) (w 0x12763dd836110c1 0x1504291c5471225 0x1e5412287808c43 0x1be63f086d30ca3))))))))) (q (q (q (q (q (q (q (q (w 0x151c29c81311251 0x1be444545398a82 0x1be638f866d1186 0x2c0c381c08112b1) (w 0x219c3e0879d048a 0x235444e891f125a 0x7ec38f85390df2 0x150454c81c103ee)) (q (w 0xa3c0c082bc8a73 0x9f42cc85391346 0x218406689208a73 0x3332066c7bb1002) (w 0x59c24946f98cda 0x23dc3f388050f3a 0x199413c80cd0df2 0x88c3568cad0786))) (q (q (w 0x307c4d1828f050e 0x29cc108820f1256 0x181413e8a990a72 0x18b431485d70bba) (w 0x7043108a530c8a 0x293c2a285670886 0x284c57784ed090a 0x99427a8e0b08ea)) (q (w 0x166466a85410a8e 0x9962fd8dc6819b 0x281a1e1c13314d5 0x22b457244938a9e) (w 0x124e0bb849289db 0xc1229cc179044d 0xffc1a543058cee 0x382c3148bb70b6a)))) (q (q (q (w 0x14f427a865f0c5e 0x169a1a5c5470a76 0x1886304840704b2 0xd3a29cc17b0a71) (w 0x18b61878dd504a2 0x1a22317c3a90025 0x13b4541465f8202 0xc1429544ed861e)) (q (w 0x14ae1448222860b 0x19de23a86051391 0x1be6221843d13b5 0xb8c639824b1c69) (w 0x1c7e3028911027a 0x10643368a7d1855 0x2af4184871f0e57 0x129424f8e150c6a))) (q (q (w 0x1be429f8a190932 0x181433b8a1b1246 0x22b637484750516 0x2a7c4a38d87159d) (w 0x23be2a386010ade 0x25ea495c36314d1 0xd8c49586f719d6 0x219c4998d63048a)) (q (w 0x19b4615889d123e 0x148c47785471532 0x3346c38475115a 0x3342a38d870756) (w 0xeac33689188757 0x2ad429c88688757 0x22c46c38bb716fa 0xeac1878ad914de))))) (q (q (q (q (w 0x11d406685470a76 0x2af21d5c8ad0dd2 0x14fa291c499093e 0x248c50d852314b2) (w 0x2e52434c4750756 0x1f042bd838d0116 0x22744828867100a 0x18d417f84190cda)) (q (w 0x296429f8499094a 0x2a64434854f0006 0xeac4918a1b115a 0x1ba406683a508ea) (w 0xe9c2e98c5c90d3 0x19b429b48ef873e 0x21a61d588690a6f 0x14fa4a3c1d30f0d))) (q (q (w 0x36324a8c3e707d2 0x29ac289824f003a 0xa3c0d3873f1252 0x23ba00ec07b0bb6) (w 0x110c21e801d032a 0x334291853f1162 0xc3c23a89231436 0x12642528e14803b)) (q (w 0x130c147884e834f 0x254400e86830bb6 0x385429f843d0886 0x11d449181a7158a) (w 0x21a41d2801d861e 0x1ba445683ab12a2 0x17b450443ab819a 0x305c7228665040e)))) (q (q (q (w 0x144e2fc85b90ace 0x39422dcc4f514f1 0x13d47058547032e 0x37e20cbc0cd0756) (w 0x17e43be85db0592 0x294a427c43d0886 0x14da314cabd0c52 0x14de23a819715e2)) (q (w 0x2d8c53b83a91b19 0x2d2c24c84a5104e 0x21a64a886f90a7e 0x12945b18a771bb1) (w 0x1e4c35648ad8932 0x110c5b182f90bb6 0x290c5a584b500f6 0x4044d842f98d06))) (q (q (w 0x1f04164838d048a 0x247c4828867100a 0x14fc336877d113a 0xc54c82f9115a) (w 0x254450d80cd10d2 0x14dc341854f0dd2 0x11d41d581971246 0xe362528a5285f3)) (q (w 0x14dc0cb82f90e55 0x296a17cc0cd0172 0x10c457945378bf2 0xd24267840d0012) (w 0x126425286630c6a 0x21d42f685370a7e 0x166450d8b5914ca 0x16ec6c643498bf2)))))) (q (q (q (q (q (w 0x14dc30c8ae90bae 0x290c5a584b50886 0xeac2fc89130692 0x254423a89231436) (w 0x21cc0b8819705f2 0x36220b8c1970b32 0x1df429b85d71baa 0x1be421e84430bf2)) (q (w 0x4cc4c385dc8693 0x14de494862916fa 0x13b42e9819514d9 0x286c06686850a6e) (w 0xd2437c843d0886 0x248c17c81a70a7e 0x65623a83ab032e 0x37546d3871d0355))) (q (q (w 0x1a0c2eb85db00f6 0x110c21e8349032a 0xeac0b881a70a7e 0xbe423a81971246) (w 0x1e3c080885280f7 0x80c10387f70f62 0x19dc41f85671bb6 0x23ac06685471b0e)) (q (w 0x1ec42a888b06c6 0x14fc52c8c9882e3 0x286c46188eb0a46 0x1ec47384751246) (w 0x65e145871e832b 0xc0458b950f61 0xbfc1848197107e 0x14fc24c84a50c6a)))) (q (q (q (w 0x215446188eb14b2 0x1fb464c89231436 0x239c0ca854f0fee 0x11d4445836302e2) (w 0x21542cc88711186 0x3341d2807b11ea 0x5c603d859910e2 0x7041018b030f61)) (q (w 0xadc4ad86f31ca2 0x23c43fb82d10116 0x20fc28982450b72 0xd2c5db867711da) (w 0x11d4066854709ea 0x5c442a88c311d6 0x2f920cac07b1116 0x186436b856b0b52))) (q (q (w 0x110c2fc884f0bae 0x91423388f1087a 0x65e43886f9107e 0x148c45688690005) (w 0x23b40cb853f1696 0x65450d892311ce 0x230c4758475019a 0x1ec42a859910e2)) (q (w 0x21c406683a502e2 0x207a0b8c59900f6 0x2df455a89a71546 0x23ac2a38d87176e) (w 0xd24478419590e2 0x248c473801d08ce 0x65429f86f91186 0x21c40b881a7019a))))) (q (q (q (q (w 0x52c03d84750b32 0x239c29f86f9107e 0x21c40b881a7032a 0x1664066847500f6) (w 0x1ee4da8688803b 0x2a22066cd291305 0x1ea0b8c7bd060a 0x47c54941958202)) (q (w 0x240c0ea8802832f 0x6ae1228194834f 0x37ea17cc36700f5 0x2ac2182c19f1272) (w 0xf6c00e434985a2 0x2af42918b26803b 0xcbc1a8434b803a 0xf6e23d8d8f0757))) (q (q (w 0xf6c1248c8b06a5 0x1a0c6d743db8d06 0x6b61e981ac88f7 0x12663d785e50fd5) (w 0x1e72115c3070455 0x26dc25944a58102 0x144e017826089db 0xb0a291c55d0cc5)) (q (w 0x215229bcc7317b2 0x14fe47688d7078e 0x1c222dcc07f0345 0x27aa271c4e309ce) (w 0x13d459c44e78112 0xdd469386628ba7 0x179666b8a628bbb 0x1332314c5471289)))) (q (q (q (w 0x2f1233bc90f0a9a 0x39640d146f98bfe 0x4409b470980fa 0x17ec545471d8012) (w 0x2c3e384d28e3f 0x514067819e89a7 0x6440aa40cf81fa 0x5fc5d740fd8ac6)) (q (w 0x158e69d85648323 0xc0a027c425009d 0x38fa320c6410dca 0x7d40dc46e5841a) (w 0x7c60f88c3c8e57 0x25d23b5c76b14b9 0x23c28b477d84aa 0xc34072839e8f5f))) (q (q (w 0x1f1e30485a6861b 0xa245188a330025 0x21a618788d8909f 0xd421b5c63906d5) (w 0x24c522487586fe 0xee01d888c915b 0x1992458c4ed0349 0x23be5a588eb96aa)) (q (w 0x1872487c32f0cc5 0x35c2489c61904e6 0xd7a491c013001a 0x164a2d7c5af0bf6) (w 0xd7c56f45938af6 0x1ecc4508a149253 0x26c249cc88d10ae 0x28524a2c101039a))))))) (q (q (q (q (q (q (w 0x18ec48f4951839a 0xdfc12488308c77 0x257e10883c492b3 0x12ba4bec549184d) (w 0x90a4c3c4df0206 0x93400949938a92 0x1946da8a310a6a 0x1a0c2b7873d02d6)) (q (w 0x257a032c28b0a92 0x73454049a385e2 0x27260e68ab8936b 0x27961878db100a5) (w 0x27ae19b83290c69 0x27d41248d290159 0x27d633685ac93df 0x16e24fec08b0349))) (q (q (w 0x83c3bb879f0206 0xf122dcc1c10422 0x17e414582e719a2 0x179602e85e4940f) (w 0x1a22294c5290ab1 0x35b2509c6f3126e 0x8e417d4a15865e 0xe1422442fb846a)) (q (w 0x143e001850e870b 0x144e16185130581 0x6ea4a2c2d11289 0x31d40f98c8d1036) (w 0x285e2a580029037 0x1b822b1c2030ac5 0x35418183cb0dfe 0x91419f83430b1a)))) (q (q (q (w 0x1a643a286530c7a 0x32f429940d58ec6 0x28cc13043038612 0x21f42b24261858e) (w 0x15bc0b5433f8ace 0x2afc27a834a8a67 0x15c4541434b8a8e 0xa2c59d8257173e)) (q (w 0x273c445463d8512 0x15242838d608ca7 0x2cb4740450795f6 0x13dc283840f0dc3) (w 0x399c57d85010886 0x8a207c4750a92 0x1444645018742 0x141e5d58a98800b))) (q (q (w 0x1bd61bd86f50789 0x170a223c683088d 0x123423f46ff8846 0x36ca246c4b10966) (w 0x313243ec42f051a 0x99c4ba49cf86c2 0x286614586050586 0x55a50dc3631451)) (q (w 0x238205dc1590176 0x1bcc49b81a102be 0x16b2470c2d11bf6 0xc5a514c37d06e6) (w 0x28d6122808b1bd6 0x13b608884ed16e9 0x4da2fac5f50189 0x3312521c4f51c62))))) (q (q (q (q (w 0x73c3db4a498c0a 0x12527c7fd11f6 0x1ecc3fc8005839a 0x10cc22d4a5b902e) (w 0x23ec01087b694c7 0x237647687fd11ba 0x2272532c5fb1825 0x198a534c92d05a2)) (q (w 0x22e43fc4a439486 0x1a244f38df49173 0x1ff4384879493cf 0xc2a6813694df) (w 0x1a0c147898894e7 0x27dc1c08d3694f3 0x176614585d894fb 0x2a261d0824906d9))) (q (q (w 0x2a64545c14b1845 0xd3c1d18a891527 0x8f436a4a9f9d0e 0x8de54f83a3046e) (w 0x161411d8a950db9 0x8dc1bb83710afe 0xddc1df84468477 0x23e40a58806847b)) (q (w 0x8f41d1837706e2 0x7211bc2370476 0x28b211dc6831796 0x21c211eca570146) (w 0x8dc37443718cde 0x235c5c987b0877f 0xdb2223c54d01a6 0x1b56326837b180e)))) (q (q (q (w 0x2a6236ec2eb0789 0x307c4f946b18d62 0x1afe0fd86be900f 0x145a52bc2db1531) (w 0x1fc54c87810c12 0x32254fc0770116 0x24ec4014ab1840e 0xd5c6ea80fb0772)) (q (w 0x1ab249dcb3b14d6 0x363255ac269065e 0x375412885950892 0xe761ba839c8893) (w 0x165610882e50789 0x1374560c1070961 0x14162828664958b 0xbf225fc4bf1279))) (q (q (w 0x90a17ec3c504ce 0x201c3f942438d16 0x704462857d03fa 0x201e0fe8dac8d17) (w 0xe14421842315cd 0xefa211c3071c7a 0x1e2121c2431326 0x52c48282371566)) (q (w 0x2a640a588c51532 0xe846c940798486 0xd3c1248255127b 0x1e44c9c3a31d0e) (w 0x8dc06b837b13ee 0x27dc4c940798486 0x90c06b899386f6 0x35a567c07912fa)))))) (q (q (q (q (q (w 0x1a12569c07912fa 0x210a56bc07912fa 0x3a1c1214adf9d0e 0x181c1d0864895c7) (w 0x2b8c1a880fb0d16 0x2b3c54c855515ae 0x1e437a821106f6 0x90c5698adf0482)) (q (w 0x394559881295af 0x13d4403868b0e3a 0xe8c1a886bd01f6 0x90456b830f1b4e) (w 0x199c10881fd15be 0x2a64569837b0dea 0x1e42aa897d159e 0x17e43de40798486))) (q (q (w 0x8da345c0790bfa 0x1af434586850aba 0xe8c56f86f506f6 0x165c49e42378486) (w 0x2b7c1d18da9046e 0x1e4121837b13ee 0x2bc43de407995a6 0x29aa11bc6850bfa)) (q (w 0x1b7a121c037006a 0xa84186402f805e 0x1a2e49387f28b2f 0x230a36fc4df1359) (w 0x227c3f9819f176a 0x229238ec0fb102a 0x29b41508ab51b1a 0x227e1978269061e)))) (q (q (q (w 0x313a452c8d10de5 0x229645288d18772 0x88c11383d11505 0x226c52887a8924f) (w 0x24dc3b186f30772 0xa4c541493d8d72 0x4418680e90b2e 0xd4444f83548527)) (q (w 0x166c43f4597861e 0xd542cb891b0aee 0xa4e187800b0526 0x166c2b88ab3184d) (w 0xd5618783550d0a 0x77c32e84d11c71 0xd4431982430526 0x309a0efc685061e))) (q (q (w 0x1a140ef887f0c0e 0x182c61341df86aa 0x236a0efc68503be 0x8bc09b806900c2) (w 0x35fc1e8838101b6 0x181c2b88ac71506 0xa4c613860b0c06 0xc3c1d482bd0466)) (q (w 0x1421aac0790472 0xd540bf812d0262 0x1e411c83a9057a 0x97a1aac293061e) (w 0x39840d68c971ad6 0x21a22bbc235066e 0x1ef2434c30f0322 0x1ef63428ad90c0e))))) (q (q (q (q (w 0x21a65368869124d 0x1ef4434817f00a1 0xa4c187812d0262 0x1423dec68503be) (w 0xeca028c293061e 0x1e4028886982f6 0x1a142bb81df06aa 0x1e44344051861e)) (q (w 0xc3c342857706aa 0xc1454c486983be 0x129c3d1860b039a 0x21a4408872f0de2) (w 0x1e40af8051024a 0x3ec3428293046e 0x4da028c7bd03be 0x49471c430591b6))) (q (q (w 0x15c43068a83060a 0x18c0358aa30512 0xa4c0288a6d124e 0x1a143de823703be) (w 0x1b2c1234051861e 0x57c536827d0e3a 0x256c4cc819f010e 0x1eb437981cd126e)) (q (w 0x2cec1ab837d076e 0x1fcc168826304a2 0x2a6446788871192 0x1442c386090c0e) (w 0xc3c03c833b0aee 0x1a140ef835501f6 0x261a028c7bd046e 0x26ec4d6812586d6)))) (q (q (q (w 0xedc46986f309be 0x2304168837f039a 0x221c46487f30f5a 0x91e1ab8079119e) (w 0x91c301860711b1 0x369c149830f1532 0x73436f88d2848f 0x1eb4460863906fe)) (q (w 0x325c41d88c90fe6 0xcbc12382af0c16 0x369c090813306ae 0xd543de8051001e) (w 0x1a1411b830f00f2 0x254c4bd405183be 0x17fc2dd8cfc8267 0x8de171826483bf))) (q (q (w 0x1b42123c08b11c1 0x10a2131c24f06fe 0x194c4c743058802 0x226a1aac7f71116) (w 0x22241bf893d024a 0x1bcc1dc8c6b0f52 0x67c35c89370e42 0x160c1cd412586ae)) (q (w 0xe6e149868486d7 0x1cb22bbca130771 0x5fc47945838bfe 0x1b7e2a7895c8d97) (w 0x1238ec6011911 0xa1c62540058282 0x8ee11d8d648e5b 0x65a397c1731121)))))))) (q (q (q (q (q (q (q (w 0x7ac36441978a9e 0x1ef63048bcc8d93 0x233241dc93117cd 0x243a548698016) (w 0x103e106840e8e97 0x206a444c1cd139d 0xaac2ec481b832e 0x22462a48a728bb3)) (q (w 0x1a9244fc9311579 0x2c52f46a586ee 0x1cde0e08736919b 0x14da46cc3df14b1) (w 0x8fc49145378bfe 0x3be0778676847f 0x8233bc5471949 0xf8448b4021839e))) (q (q (w 0x237652788dc91b7 0x181c01a84bf15f5 0x15440fd845f037a 0x2d6a22fc09b08b6) (w 0xdfc1a985a30f16 0x16dc12885a10c0e 0xa2c30282c2897f 0x168e2a888908b43)) (q (w 0x12fa448c3e711b1 0x39c07744bf8c5a 0x4ae09584d281df 0x27ba269c09f109d) (w 0xe0c006462d85be 0x22c54c484f8712 0x2386167870891b3 0x182e30580a91c2d)))) (q (q (q (w 0xc7c24a80d10c81 0xd9c50f81450682 0x1bbc35584df020e 0x3464dd87610e4e) (w 0x57218fc3dd1151 0x44c3fc4341842e 0xb2471d41138fde 0x12561df80d687bb)) (q (w 0x190624a81fd18a5 0x151c10485b90fa9 0x2a622dcc1c117ba 0x904544830d109a) (w 0xd441a7813701f6 0xc3c03f86a5160a 0x1ba43c38d510746 0x1e42258e8108ea))) (q (q (w 0x8440fe820f0382 0x35c2a386830c82 0x107454c40d7892a 0x1ec220ec0770116) (w 0x7040d185b90206 0xe8437445b9841e 0x1a961d18d008c83 0x1874226868319ad)) (q (w 0x125417682ab075a 0xe84274444d81ae 0x35c22682130dd2 0x18946a880128427) (w 0x348c17e86d08027 0xe8c27483770782 0x35e10980d70742 0x1f12009c6830025))))) (q (q (q (q (w 0x35c374421382ca 0x1ba217ec6d501af 0x16c21bbc0d70dea 0xddc10880790cde) (w 0xddc10880791832 0xe8417e41498292 0x1b4412883c18746 0x113606b837b0292)) (q (w 0xd442ae839b100d 0x3a1c324826d16b6 0xe8c1d083c11b52 0xddc0a486d1089a) (w 0x35c1bd864d180e 0x19245b287188293 0x52c48282390466 0x35c1bd81491532))) (q (q (w 0x2b1c1158864889b 0x125606b837b0c9a 0x20841cd8a9b0761 0x93c32483bf078a) (w 0x113424a823504ce 0x23fc06b837b00f2 0xe6e0a48a990296 0xe6c226cbdf1085)) (q (w 0x2a640a5890501ae 0x113406b439b8292 0x52454c814b120a 0x9441e08718889b) (w 0x52c482839b089a 0x34b20a5c1491532 0xe6e0a58149077e 0xcb42ee86ff0cc1)))) (q (q (q (w 0x34e41bd87ff0a32 0x210c0a58149077e 0x316a24ac0d715be 0x301c6d5839b1886) (w 0x108c56f837b0c9a 0x5241df8d39092a 0x39c4cf80d70296 0xdec03c884306a6)) (q (w 0x38a2073c14901ae 0x1e44cf80d706f6 0x34e42b880e704aa 0xe6e0a58149077e) (w 0x33a41cd83370c91 0x5241df8d3906f6 0x34b40a580e701ae 0x39e0a4814b077e))) (q (q (w 0x524664804700f1 0x2a4a023c0790896 0x9241e0414b8292 0x35c1bd86d10296) (w 0x346402780c48297 0xcdc17e806f0bea 0x23c0048ce90492 0xb941e2820b01ce)) (q (w 0x13e02380d706f6 0x398415f82830761 0x23c1e28205009e 0x39c06b837b05ca) (w 0x52c358814b008e 0x8f466340478292 0x17743c585a70aea 0xb641728c590456)))))) (q (q (q (q (q (w 0x113436d86090cf2 0x1e4225884306a6 0x35c1bd864d180e 0x39c00880150292) (w 0x95c549404f808e 0x11e0a48047009e 0x13e549899301ad 0x20440281f90f39)) (q (w 0x1e2c6b4406f8116 0x20ac2fd87db073a 0x1e422583510d46 0xbcc17e80d706f6) (w 0x8aa073c04705da 0xdec32682ed05e6 0x21ba0a4c04701ae 0x13c5458a99077e))) (q (q (w 0xca45c082fc809f 0x52e02382e70bfe 0x52c1a8834b026d 0x18b405680150022) (w 0x39141e286db03fa 0x112c2ff82e70b2a 0x13c333804700f2 0x1e606b837b1b56)) (q (w 0x20ac07385af09c9 0xdec3268c070d46 0x11c173804f01ae 0x524743841081cf) (w 0x1e437c40e781ce 0x279a09bc2a1008e 0xa4c30f414987e6 0x285442c88070762)))) (q (q (q (w 0xddc10480471a32 0xd3c01980e7009e 0x35c1bd856d06a2 0x4457882948297) (w 0xcdc16185231486 0xf0417e85ff00f2 0x11c0a585bb16da 0x39c027837703fa)) (q (w 0x15b41a8834f0066 0x2b1a027c0d706f6 0x1c7c0278233026e 0xdec02380e70ada) (w 0x1e9c439404781ae 0x19d438a87b2809f 0x35e5138a1880f3 0x277c62f82a70635))) (q (q (w 0x95c126828d144e 0x18cc31087c7044a 0x2a1c2b784850982 0x6b42a686831aa2) (w 0x35e06b8cae81cf 0x339c00985b30f79 0x14cc7068c5c826f 0x4c2f182850bb2)) (q (w 0x4e209bc56f026e 0x12a430c414b8bee 0x81621f85eb0c3a 0x1c74104c26704c9) (w 0x17b400985b30417 0x1a0c1f2854d0272 0x8ae53c86e8844b 0x153411287710862))))) (q (q (q (q (w 0x8ac0b5422587ca 0x153409c85f70546 0x1ba2115c68307ca 0x215211ec49b061e) (w 0x219a141c7b10202 0xa0c33687c10202 0x103409a84ce852b 0xc1cc816b0012)) (q (w 0x4c11e8bf301ae 0x894077822b0bda 0x153c2a686830272 0x2efc1f283e10a8e) (w 0x19d2077c4810936 0x11d2112c817074a 0x39c23a40ef81de 0x2a5c32584c104ba))) (q (q (w 0x39e18780ef0d06 0x1ef413988790199 0x1a0c22e40cd849a 0x6b432c84ce8457) (w 0x1a0c1e883cd06be 0xfac1158474847b 0x4d4073874f047a 0x274c077854f0d06)) (q (w 0x2402073c313061e 0x22d43d7822b809a 0x2d4c4c184c70c5e 0xc2a7835f0b3e) (w 0x13f4341874f0a8e 0x8f64e984bb027a 0x1ebc45a804d0681 0xc1d186830c5e)))) (q (q (q (w 0x8f432d8c63027a 0xc4c2a7854d0c62 0xc8427e86830e9e 0x39c4e984bb027a) (w 0x38c115404d8a8e 0x260c1d1862f0f5e 0x4f402683d10986 0x1a0c25d874f09fa)) (q (w 0xc4e980ef0a9e 0x2a5a026c54701ce 0x38c10b8c810aae 0x18bc23d87af0746) (w 0xc077854f0d06 0x260a071c13d0a8e 0x39c4e980e31c26 0x39c00180cd009a))) (q (q (w 0x2f6a026c5470d06 0x331a066c7bd04e6 0x4f407183210f5e 0x1a0c0018289019a) (w 0x20842a688c513a6 0x38e1898547009a 0xe8c44683610771 0x1e40cf89370de6)) (q (w 0x274c09e862f1142 0x1ecc08083131042 0x1fe4187885701c6 0x38e2a3854f009a) (w 0x1a0c12e84c1152d 0xa2406640e781de 0x208407184bb01ce 0xc4c1878547009a))))))) (q (q (q (w 0x1f641d68004809b 0x1ecc08085210d12 0xe8c44640058ff2 0x1ae434c833d06c2) (w 0x215c3d98101000a 0x163fc88e7118a 0x73c17f89c10d11 0xea43e940cd8202)) (q (w 0x10dc376869d0a42 0x153408080cd1186 0x33634185a70482 0xae413e85331745) (w 0x38e42a86bb0db2 0x38c5ee83a90f91 0x3344288855153e 0x904187854d039e))) (q (q (w 0x1e7a066c6830b4e 0x38e1d4867517ba 0xae413e85330c7d 0x22c07186bb0db2) (w 0x2406687b10f5a 0x274c129813d000a 0x1a0c20385a70482 0x13431080031532)) (q (w 0x153c2a382ff061e 0x162a78c530a9a 0x1a0c51282870a65 0x9b43b48c7f08ea) (w 0x18dc260859f0b4e 0x274c2a68683000a 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,73450766955286901938413748),(3,14794586003383372562438),(6,1026919682631073927),(9,8670974130622171545768),(11,1026919682631073939),(13,657604719695413264),(14,133605495595214),(16,436899197472727065),(17,68915671611059932532818076),(18,123315045737123898500702274),(23,1094477526070321287),(29,8265145753304180457519),(32,65289410570967669760229511),(35,1581239),(36,7822338328240803946633),(37,4888650044064419849602861156663430),(39,8265006138415116664865),(40,1094496767792570446),(41,73450139590326567721648266),(44,1085496717779247249),(45,15033172059),(47,9187577560622870315190),(50,601709892008019879543866613935),(51,12483493912),(55,7121168360166916481039),(58,1008893188151312417),(60,8264852999535111446559),(61,195611453197918226425913270294),(78,67708074110142646372671631),(85,589326561720673477681269047430),(88,927837191354318991),(89,963870386419859607),(92,1581213),(93,65288783350142316842197135),(94,7379494858986439647366),(103,708186330525489717430808944659),(104,6957173539756478022558477596229657),(105,122609438769182),(106,573056277536748356194017755358364885770287),(107,71939757254711857418461353),(108,1103507265045233832),(109,86871888846983),(119,8966135555948604465332),(120,55616491367525793297227912),(126,4564091871487704361947860422541448),(132,122601586933790),(133,14508844000472858901004305),(134,1004390136400453729),(135,19646778733835032893505553),(137,4543735167950094162212433896407070),(146,22198942558067263099275737205080271528598796714006),(149,69521425950597086451187859),(153,299616552525263421529146122272),(155,5030639291597622262490015802450088),(156,8781713157805590560972),(157,963870386017198219),(161,136349643186265),(164,255041945144283810672975011862),(165,72544330885527007301042348),(166,810742502202245148),(167,1121528814339891369),(178,85765866643483),(180,711654509138894875),(181,8670987650768647307402),(182,864776900026572833),(183,12483428368),(184,131957100642510),(186,999886538987937931),(195,8634098644228005576842),(196,1876093),(197,8670811983992216232071),(200,1058448728715944075),(202,195611453197918226425913270297),(203,968361341327909006),(205,544751652587908354480348020884),(211,9150593953745940783137),(213,255039526444008785631066185753),(214,16376553667),(219,716158662683549838),(226,711654513233231905),(239,136905372328105),(248,8302034735101583270038),(255,68917073752772812697968785),(258,72846562340431765448532148),(260,132506654679207),(261,8966203116541225787561),(265,837755294678491163),(268,14967037982),(269,1121528813333061777),(270,1121529912375025817),(272,873790146729820294),(273,873792345753075846),(274,842260001938219041),(275,124804368777350),(276,1058470172212813997),(278,873791246241448070),(279,873793445264703622),(280,873797843311214726),(283,132506654728361),(285,1099011914909606109),(287,71939498793112199188775054),(289,1094484123408851079),(291,463043376061025054576750100511),(302,71939609680754869359984774),(303,1035923583082487942),(304,71939572589095693147291782),(305,1121499123834757255),(306,132506654736553),(319,10994736881380184383498),(321,819738701105192983),(328,837765199746654346),(329,1094506113641406611),(330,100065758928919),(331,9187573052623585460403),(333,102264380407942),(334,85770296369245),(335,1026919682966642856),(344,126455515504777),(350,7084391996402779259034),(362,131953878376527),(363,1121528813870055605),(372,10470006812),(380,2454367173192523396179511424000022),(381,1080969475833340078),(384,1022419931294400669),(385,1094507216642728117),(386,8560262145931733958791),(390,842273747041968275),(394,837769598330101906),(395,108202661326189092844003375),(396,7158160953350030549130),(399,1917123),(400,136905372786861),(401,55617266144289887205113992),(415,72846562295392468492222624),(420,34155069282436736744677398),(426,58034269215240516255563798),(428,8707921672963121168558),(430,37783396393906147640672288),(431,130857454854339),(437,130304208887976),(438,8412544060560386654376),(440,12483272794),(444,4827785482884358016825210912997544),(450,1121529913448865973),(454,75264487744115471537578184),(469,100617462104214),(481,8966085996559346221191),(483,108202698242195238399959087),(484,614076899472173896322188918918),(485,194621209395299),(490,98967590600795),(491,7600716159789227188321),(493,564568062428483459448483168406),(494,1071952929722081295),(503,131945757810735),(507,15705047104),(510,932356187030143111),(516,1035945575865450695),(517,963883583378350214),(518,1035941177416278150),(519,8412728721340187746449),(521,4612122915974116999197),(522,12885647424),(524,14967038030),(526,71939757029513726859141135),(528,1035941177348661382),(531,72846562074686396581355654),(536,113263389532298),(537,128656552321162),(538,8412719699296049758367),(540,106394622638973023098249248),(541,282270278373146871828672757766),(543,1071985919098724522),(547,86446424282631552240975886),(548,75264598429086809742213287),(551,3210026233041166532633),(556,1058467972115964102),(557,113813011087502),(559,1013423729169129617),(562,136903694655641),(567,8597191663976556691608),(568,1121528812796190873),(570,234),(575,12470512453668838203410),(579,117661972979858),(580,614091710584585833374241366214),(581,1008911880251736097),(582,846853145309220564801958363154),(583,58035339139943329654644769),(584,871584749913088801011032358944),(585,968376734893449369),(588,963870386419859479),(589,133605831123122),(590,8855256894083166642233),(594,648586521364258831),(595,927821796849270862),(597,8486367051903113371681),(598,589329282578602936880413900968),(607,75264598429064819509657769),(613,999917878962053270),(617,71939498824640145560690827),(619,702645114417979425),(620,9664602209),(624,65288156192370657376403591),(625,123314123386405014953541657),(627,839347225355548572468436393994),(630,26297162157928485549760526),(640,68915893003514014439030940),(641,9187505488733100589209),(642,75264192587205291147804856),(643,1058448728715903022),(647,67708074123674889355853998),(648,74961702850856956573515928),(649,71939572589096243238879400),(651,8781492448434943303822),(656,10551947467966604615705),(660,12987070831177367224352),(661,7158178969948368552070),(662,15033663581),(664,8966144558197707735208),(665,73450914551757489147560074),(666,16309305525),(667,72846377850447738093035690),(668,1022419930287661190),(671,886434589258986293865833160751),(672,15034196124),(673,68916963040788673358667911),(683,67405547493827958780666004),(687,864776898683871263),(689,8412728729586524987545),(694,1499315),(696,15705358563),(697,7600878300365559554063),(698,16242262243),(699,23878683266345928245895190),(700,206716307021912),(701,1116992773347090489),(702,8855364976073895190575),(705,1085468127255666827),(711,31435871654537908059422734),(713,1116998272919207993),(715,1094477526070411414),(716,59),(718,8670811988390934077609),(720,1058448728581857422),(721,8228180197664971964550),(726,98967590600794),(732,5801326287066791774228020914806798),(736,1117024664621465768),(737,1080992019110232232),(738,1117020816129196200),(739,1117024664621220008),(741,131955220938876),(745,136904298913952),(748,1058470169796796589),(754,37389040554275987659962323342080483467),(755,15772426447),(756,554664238849610735929219137632),(759,12349530278),(760,932345738918355079),(761,1245208),(763,131957301805228),(773,932341891634372743),(776,10201571352),(778,711652313672663073),(787,7158165463548002771082),(788,123709487841433),(797,1884262),(798,73449143452635238231269527),(800,1581237),(805,136355885252788),(808,8486322008206566809616),(809,864778000343449633),(810,8191178615430451437703),(815,86441110935733452277014553),(820,927820694115704847),(821,869290946692645017),(824,91282754745880577390796838),(825,8412584595155250823324),(826,711654513232846881),(827,8412728725738905682080),(831,9150512885652569923662),(835,102816619479190),(836,10551893420373096783894),(837,7600770210677578539041),(838,86441406191725022686732313),(839,711654511353274393),(840,2312442300355490579888528234397714),(841,8781474434036165386382),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,299615645646426766220542205984),(846,3514655),(847,3547439),(848,36573843362457421347078166),(850,106114483208222),(851,3449113),(852,3514649),(853,3547417),(854,1026919682631098536),(855,8781650092015765037195),(857,1825580289944514897476308764278790),(858,157784281120800),(862,9187573042176412975271),(863,8302003207705168330897),(864,14647165183078376472610),(865,963853891463290969),(866,14315123807345938333762),(867,1360178899841269774),(868,999886538988003475),(869,842260551895662620),(871,963853889651302489),(872,102816686727334),(873,2398292928205697630240),(876,3481903),(878,869295894763405457),(879,1094493471136538771),(880,129758144553162),(881,869295894494945425),(882,68917073743771113484394641),(883,68915671624570731414888598),(884,186),(887,3547447),(888,711649014735487006),(892,1085463729074946190),(893,255042247670909137507758366745),(894,3547457),(896,16242163919),(897,11843165506083527901201),(898,1035908187906162790),(899,1753174),(900,14508844018487257410486289),(901,86445796863615927129997343),(902,10469466140),(903,8855148809893817745441),(905,3481935),(909,3187027),(910,1094503917638443174),(911,136905372786864),(912,3449175),(914,3514711),(917,8191223650876633850006),(918,1085496717980688557),(919,8191178614880561422481),(921,968361341193633816),(922,3514721),(923,557138004341023851702978617377),(925,1116972981198831736),(926,1094503917571096746),(927,1022435325195247754),(929,3383655),(930,3449191),(931,3481959),(933,8966085996559346163851),(934,1085463728873529489),(936,1058442681200550027),(937,8781663602815117344928),(938,1080987066475610142),(939,72544330885509411087925382),(940,6494033124652764766344),(941,8781708649256550097035),(942,4665484109442207906172535856365600),(943,589331096078066865362450088071),(945,3449209),(946,8523350641186648252554),(948,1026919682631073959),(949,8486326530506415587471),(950,8707921671312779993227),(951,3416445),(952,8966198612941531087050),(953,26599578134303431016497166),(957,123709823377553),(958,8670811988390866698375),(959,1013430876330533009),(961,299615645461891771488432029721),(963,1179664),(969,9187564045974891733137),(971,1058467972115964046),(977,684627416971264024),(986,810742502202212376),(988,557140119555420342278094463116),(993,864778000343957537),(999,14966972446),(1006,1085496716705767594),(1008,2914878323463230324753),(1012,73450914556265487358607560),(1014,864777996384026657),(1021,810742502202261534),(1028,9150404794861318774800),(1029,819735405792378934),(1030,1022418831984132266),(1032,864771402066083904),(1033,8633918497494601515146),(1036,12886425664),(1037,67102282787051949691879510),(1039,80273610948698),(1040,1008886590141939808),(1041,1896081970556502072),(1042,86441553801710807428620317),(1043,133605831188693),(1046,6678473543791827665040),(1047,9187573055923462873301),(1048,67404772608979124358602918),(1049,1022417731398590602),(1051,98967590600828),(1052,70730536080009972552138919),(1053,8191327264457341853834),(1054,58034269170230913495998497),(1056,8486430102296889712670),(1058,1080959577744744497),(1059,14206428078128464511811598),(1063,8412584594056007590023),(1065,2398328957001978265617),(1069,869291496448450713),(1071,15705309280),(1073,74962366987671961165291689),(1076,8486344547653704138899),(1077,8412692696941886718105),(1078,1008911879848984609),(1082,1121496924475957398),(1083,58034896418080613427060769),(1084,130857387450534),(1085,968361891486441614),(1086,1058470171138973835),(1087,73450729886136376067539078),(1089,963870381855465495),(1092,2398324453952106733582),(1096,9150670557278187004109),(1098,9150679541931815551110),(1100,8191196629278802469009),(1103,69521425955105635693084872),(1105,8486466157489234174016),(1106,7084261323834065633294),(1110,58034306050206611356115008),(1112,26297162157915291007500302),(1115,1099011914909532372),(1116,123155906273310),(1117,1013431975707648145),(1123,1058467972115472523),(1124,927840490828922958),(1126,69521425806464304645660819),(1128,175934745804832),(1132,95662813470735),(1133,596752388456989396940082192529),(1134,8486511197881273352294),(1135,6309079233575879180302),(1136,19646778751849431402987537),(1141,9187564047075007725737),(1143,5050916750347848072114930307317929),(1148,1008905284121591904),(1150,58035339135439730027274273),(1155,80273610948699),(1156,824254950418882710),(1158,1085468127255675049),(1159,136905573990581),(1160,132506923163821),(1161,132507124990121),(1162,116010826260627),(1165,133605830647955),(1166,9150620988537844391975),(1168,136187610749469958703415500814),(1170,39880044870635198900265773264640671774),(1171,73449143448125039587704966),(1172,71939646596776410226475208),(1173,1042418959786412277015595376678),(1175,1094498968694874259),(1176,122060287959235),(1178,34154552733070276633559054),(1179,3383583),(1180,554655172754509353296666558495),(1181,330792181284796317401469856504005494308890),(1183,79172421238863),(1184,8781713157805322133643),(1185,1950084479993561102),(1186,34154552728566677006180377),(1187,79171347030047),(1188,702645114417717281),(1189,8191322730618527293575),(1190,2941215),(1191,19647110820264355939139598),(1192,292764214429433881),(1194,1071975473000079495),(1195,1094503917638443206),(1196,75263860392666485421891753),(1197,3383599),(1199,1013416031379914897),(1200,932333094467477639),(1201,44131105699797613446176793),(1202,614090803816416130059610947782),(1203,569514986882342018429739950214),(1204,1080990364070625377),(1205,11437787536557365993494),(1206,100617260703894),(1207,1013397337601589383),(1208,3547423),(1209,1071974922706886791),(1210,1058448728514674830),(1211,11142297321521979711530),(1212,133603750527158),(1213,11806425149669892284448),(1214,15101321294),(1215,1053937981860438159),(1216,1008911880251637793),(1217,8965991420966902775942),(1218,131956429406298),(1219,12618117929806504124441),(1220,1080994768225058986),(1221,534854175943384603354314457224),(1222,927809696113614863),(1223,2398328948755641090070),(1224,299615645461891771489036132384),(1226,38219483530618670629929661365341126678),(1227,2398328948755641057294),(1228,2398292919958622093326),(1229,1121520017172856985),(1230,999917878961627271),(1232,864770299802632225),(1233,1013416031379857553),(1234,195),(1235,707150362641645626),(1236,80273610948732),(1237,3383607),(1239,2629943),(1240,19647073926779507122053142),(1241,2810167),(1242,10551929459065653248025),(1243,2810143),(1244,26599578080272879938953242),(1245,3383639),(1246,3088727),(1247,2547999),(1249,8191286716664982528139),(1250,16309330098),(1251,8191196629828960985235),(1252,1950094376537677849),(1253,702645110793838625),(1254,8191196639724632793227),(1256,7084265876919165763648),(1258,842260551895662682),(1259,8781708627814328426662),(1260,122060220686486),(1261,1062978718233223343),(1262,14899863727),(1263,1094504467595583658),(1264,2398292928205429145614),(1265,15973753039),(1266,73450139590326567721721994),(1268,1085494517078286505),(1269,16309174453),(1270,101167352160422),(1272,864774697849143329),(1273,14508844000472858901004302),(1274,98967590600829),(1276,842274297670213779),(1277,1085498366644265136),(1278,10551893420373029634070),(1279,130857655943341),(1280,1040453573605965959),(1281,4827785482278861670450123669446678),(1282,878307482668359705),(1283,72846451628422881728651424),(1284,7084382987553988771984),(1285,79172421296218),(1286,1035927975893524519),(1287,7969898772231695442056),(1288,8781650092012610896007),(1291,122607224742041),(1292,1058448728514699406),(1293,36572404367797585294180384),(1294,9187573055923462799541),(1295,13872496542762075086873),(1296,1121528811319795872),(1297,932333094467453063),(1298,1071985919098314891),(1299,1071985919098216587),(1300,833266547921461338),(1301,96718529974000387191210001),(1302,131955220938849),(1303,2398328961401299927062),(1304,130853629173902),(1305,1071952929991499918),(1306,255045269985458178479815516191),(1307,132507124957233),(1308,1008911880251195425),(1309,8855301948225745174700),(1310,1085466478122246234),(1311,8892402627248079364297),(1312,8191327264457946112150),(1314,864770300876283968),(1315,74962293209729256948269256),(1316,1058470170803527855),(1317,1013431976714297501),(1318,1116998273120706712),(1320,13872496542762007986201),(1321,9187577558973267247304),(1322,1121515067424448672),(1323,97318390079534),(1325,1008911880251703329),(1326,8486326530506415587462),(1328,106115020226720),(1329,8634008583782410600586),(1330,1121528813870399654),(1331,8191075032088930558091),(1332,1080969472007086127),(1333,1094477526070509718),(1334,1094477526070542490),(1335,4665345441417391235791046412861462),(1336,1013397337668722827),(1338,1013412731167121555),(1339,136905573990569),(1340,8855495625552797589643),(1341,75264044999740252650741917),(1342,1121522216330772663),(1343,1013431976445845649),(1344,10551929440923711389721),(1345,1094498968359362743),(1346,1013431976714576017),(1347,1099011915513651410),(1350,1121502421832769696),(1351,60452784991338113027678348),(1352,932341341543014542),(1354,1099011914909311159),(1355,1117026313418997970),(1356,1425454),(1358,1544765462205054998),(1360,569519823323580325634753282182),(1361,8966176068551893532811),(1362,16175128798),(1363,869295894494970001),(1364,1035925232752582790),(1365,16926990787607296603275286),(1366,100616656593031),(1367,55616491349509745386070151),(1368,8301827553025110163592),(1369,15772401871),(1371,648567828726947869),(1372,238048629948448),(1373,194068164837408),(1375,136904298954967),(1376,12617969311017995788313),(1377,1441214007528063023),(1378,12618009843414642122777),(1380,10551929453568162258970),(1381,2515308503280075497729613917339700),(1382,13208413754460270772294),(1384,824256049930616982),(1386,1121502421430042769),(1388,15772475614),(1389,9187550532427432263849),(1390,1121529913046130869),(1392,8781690634858376061063),(1396,1121529911972389045),(1398,98417969029258),(1400,16175161566),(1402,3579082729848245256224),(1403,73450951463264434129584322),(1404,123709958037664),(1405,123709555335328),(1406,123709823844559),(1408,4464634531777360429081),(1413,1094475876803010707),(1418,132506923172013),(1419,12618009843415447429145),(1421,188570606698528),(1422,123709823844567),(1424,1013428124329910414),(1428,74962366992199753001500882),(1429,869295894964723857),(1431,8191327264457341984921),(1432,1071983720075436198),(1437,1094477526137757862),(1438,534854176828936409132123234440),(1440,71939646596776408078729384),(1442,616566986015765833424005963970),(1443,1085496717980852429),(1445,9187505488733838868674),(1447,1121502421899804825),(1452,1121529912375042229),(1454,1121520016703463627),(1457,1121529911972421813),(1458,73450729886136926427529384),(1459,932347937874485393),(1461,71939757254709658328088714),(1466,10551929453568162258958),(1472,132507124498605),(1473,132507124637869),(1474,1094477525197996179),(1475,8781690634858376126599),(1476,8781695141206782566535),(1480,11437373169657520111641),(1485,8191178615430451503246),(1486,614091710584585833374241325254),(1493,1058448728716075162),(1496,544988887400325145),(1499,8412728729037172129949),(1501,102816485294234),(1503,133605831155925),(1504,8781442908838773792903),(1505,1094503917571219669),(1507,119311374639250),(1509,15973671119),(1511,1013412731167154318),(1513,12214558774),(1514,1490998),(1515,72845935015996678770720913),(1518,10551947455322220896270),(1524,4827785482278861670450123736801302),(1526,105565130203292),(1527,6899906535768877908119),(1529,8966135548799832473746),(1532,71938244391981243870298246),(1534,1116954837042126938),(1536,968376734960574611),(1538,1612398074918617126),(1540,279794095952418218034696757270),(1541,1080977170870575134),(1542,7600923336362504347663),(1543,1071983720074961031),(1544,8486511180284925698087),(1546,8191075032089131860107),(1550,1080987069697228864),(1551,927828394320977935),(1552,15033409632),(1553,1835104),(1554,16107962574),(1555,1687630),(1557,1966192),(1558,12885925952),(1559,69521499588903459315114023),(1560,255042247670909129261354000398),(1562,255035295166715121084143968278),(1563,7563957791726800871560),(1564,106114214731921),(1565,1080987069696950302),(1567,16106922063),(1570,15033172027),(1571,15033909344),(1572,12987070831177165439005),(1573,1085496717980573866),(1575,1572928),(1577,1294366),(1578,1071985919098462378),(1582,1117026313418735794),(1583,55012618834602977764950150),(1590,824256600088977543),(1591,1117026313418776754),(1595,72844938756707060769087634),(1596,1008919579114733632),(1597,7084391984856363483200),(1599,102816283992218),(1602,8966189605742276296870),(1606,999886538719502471),(1607,121510397894802),(1609,8264857502583775559738),(1610,1013397337601654926),(1613,131955220553818),(1616,132506722099376),(1617,8191322730618527391891),(1620,131956429406352),(1628,10469777501),(1630,16175194339),(1631,927825092631789585),(1632,62568405207193859814269073),(1633,55617118610871343442477204),(1637,113257281699857),(1639,1080987070837809296),(1643,1013431975439237276),(1644,8781708627814932406441),(1645,1121502421899878560),(1647,1013432525933666450),(1649,1004399485672153223),(1652,9187577558973266985127),(1653,123709958062113),(1657,134705611301043),(1658,1013431976446140561),(1661,1121528814339752105),(1663,8228225256203448934566),(1664,12483543070),(1666,10588822942266880737311),(1667,1094503917571219657),(1668,9187573052624927580329),(1669,7896161342680993431751),(1670,56221839824645732097507474),(1671,596759038692839543301761155248),(1674,9150548930945954291766),(1675,1121520013012099225),(1677,1008923974476701785),(1678,1117015867252736089),(1682,7896134288640320413774),(1684,1071953480082833547),(1686,15772401839),(1687,68917073752778312739192985),(1688,1071984816164249742),(1692,15503966383),(1697,128106460790951),(1698,79173159493711),(1699,113259362353249),(1701,1116998273120780456),(1704,130857656164558),(1706,1035941172315086919),(1707,1094475325906346131),(1708,7084252339176946802713),(1709,74962256325246109491724454),(1711,7121168378859754864656),(1712,68917073752785460169080992),(1713,1117019159747502185),(1717,9003105614086855344295),(1719,8855509141299683229866),(1721,71939498851661743459262606),(1723,711654513434615946),(1726,132506990764208),(1727,9150679559526753444023),(1730,596759038434490535833037570217),(1731,68917073748281861346967709),(1732,73450729886136926427553966),(1733,113258020085777),(1734,124806650757288),(1739,136903694680245),(1747,1094477526137757831),(1748,68915671629080378624761991),(1749,101167351849095),(1761,13208413754460270772262),(1764,8671010152272834715817),(1767,1013416031379914905),(1768,1013416030842986649),(1770,1121521114201645228),(1780,8486430115490425069607),(1787,11437373169657520111647),(1790,26296534901072137126412313),(1792,8265069139324829949967),(1793,23878056036510077672480790),(1796,136904298455193),(1800,8486213926217247629345),(1801,16644989123),(1802,1099011913835569335),(1804,6457081089160232771719),(1814,71939794179738397241114792),(1816,1121530462734844057),(1820,1094498968627724434),(1822,1121529912375124149),(1831,13208377720163478675494),(1832,75264044999740252650471581),(1837,601710798849972047855851192454),(1841,8892402629994106716329),(1849,36573216069575572493426702),(1856,242),(1858,2031736),(1859,12550856883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba2026c2850a65 0xa142894005800a 0x38e3418013019b 0x308c073cc3f0831) (w 0x28940c2413d8a8e 0x249c131864a830b 0xc12115c92f152a 0x3c1f58b4b0086)) (q (w 0x17b400985bb01de 0x1a0c6a882050272 0x248211ec54d027a 0x1e8c122808b039e) (w 0x208438284a70de2 0xc4c31b42539016 0x1a7c3634285890a 0x2c460f87390072))) (q (q (w 0x308c46d82250872 0x10c20084b50986 0x3c11e83eb152e 0x9f4115828504a6) (w 0x14077816b0522 0x81409c85ed0026 0xc2a686831aa2 0x153c09e8a990a8e)) (q (w 0x130446d804a800b 0x16f42a38003096a 0x4c077801507d6 0x354410281390bda) (w 0x24341813d0a9a 0x23bc54b4043800a 0x541f585bd0086 0x17b400980ef000a)))) (q (q (q (w 0x1a0c6a882050272 0x1ba2002c54d027a 0x17b4009800501ae 0x15346a882050272) (w 0x2b42002c683027a 0x59c3e4404384ce 0x2c618e843a8097 0xdb2002c00508e9)) (q (w 0x226a077c047072a 0x2494401413d834e 0x176c2208430834f 0x307202ec2ad00ba) (w 0x18742c984911576 0x198427c8e2c840b 0x86449c82050cc6 0x15bc07180030722))) (q (q (w 0xaac296848b08ea 0xc3c1d183a917da 0x153c2a686830c56 0x8160028d8d0a8e) (w 0x86449c8a8f1459 0x197427e8351042a 0x18d4206864b099e 0x121430e83df07ca)) (q (w 0x1a411384311aee 0xaac4ff848b01b6 0x1741d183a9054a 0x153434182870ade) (w 0x81463f85470a9e 0x192a02ec0051b1a 0x17423a40db8942 0x1e410c405d8dd2))))) (q (q (q (q (w 0x1eca102c5470a9e 0x295c3c742159112 0x1fe045807f083a 0x8ae17086831781) (w 0x1ba414585391709 0x8ac11682330766 0xb843a8800507a6 0x173c29b423d80ba)) (q (w 0x94e3418d7d0c3e 0x9242ce826f1675 0x8f42a68ca8854f 0x173c731423d8a8e) (w 0x1a0c124890d1062 0xb8c12982e307a6 0x142b7805d047a 0xab655d8438847b))) (q (q (w 0x215c3d98c110329 0x2cec1d74195918a 0xafe119826d04ee 0x29b429c824f0785) (w 0x186c1d983af0b9e 0x8cc0028683057e 0x266468042bf80ba 0x10c6c48c1f01f6)) (q (w 0xafc164826f05ea 0xc52d856f0a9a 0x8f454c85470076 0xafe002805d0a9e) (w 0x265a16cc6831225 0xb962a7854714b6 0x212c44d80d51139 0x1a24172863b0d72)))) (q (q (q (w 0x164c613808b072e 0x151c52d8c530a9a 0x314c37482950a9e 0x172431185a90b76) (w 0x8f40018a990ade 0xafc002854f0a8e 0xab43c240d580ba 0x164c629819508d2)) (q (w 0x2d2c332419594b6 0x9bc17a8419032a 0x17ac15f80d50c3e 0xf4c2a6868305b2) (w 0x142b7805d0afe 0x151c11e80031532 0x85442b40d58a9e 0x1fe444688ff05a2))) (q (q (w 0x153c2a38419187e 0x85670087f8832b 0x854605808b0831 0x153c2a3854d032a) (w 0x234c33f8782832b 0xab646588cf0f5a 0x8f400181951531 0x33fa0cac0d50a8e)) (q (w 0x1af215fca7719d2 0x18ac43a834f097a 0x8cc0028dd5057e 0x1a42ed42bf80ba) (w 0x17dc3748aa3051e 0x1cfc31a864b07ca 0x17411986830986 0x15bc06a8195057e)))))) (q (q (q (q (q (w 0x65402e896d000a 0x311c16a82ac80d3 0xec15f8069061e 0x2a6452d80d5032a) (w 0x15342b7823d0006 0x11d42a780050a8e 0x200404588ce80d3 0xbcc132857081ab)) (q (w 0x656034800500ba 0xa0a11ec0b900d1 0x94c54c86890e16 0x25c420c82f30a9a) (w 0x8640a185590e72 0x53c02381950ade 0x14b410280690d06 0x151c02e8005047a))) (q (q (w 0x2a6403b8a18840b 0x81461142198346 0x94c00142058a8e 0xbcc0ca856f040a) (w 0x11c02e80050a8e 0x151c61180e700d2 0x1762a38c22800b 0x155a034c6410009)) (q (w 0xca431a832f066a 0x1419b80e7800a 0x12d42618158832b 0x8f64f58004840b) (w 0x1411e83350409 0x65405f8005065e 0x54c25e815c817f 0x12d4261815a832b)))) (q (q (q (w 0x65419c832b0c6a 0x85c0734195800a 0x1a42a78547017e 0x28b205fc005066e) (w 0x8d42a68683084e 0xb12073c05d000a 0xae341802b004e 0x65401584271951)) (q (w 0x1411a854d0d06 0x151c10b80bf0006 0x39a0cac0690a9e 0x12d426181550056) (w 0xccc19383310c6a 0x2fc0018005032a 0x1a42a78547042e 0x8c414684748057))) (q (q (w 0x81405d803d0586 0xcd425a84c3090a 0x1a0c1948635065e 0x2fc2a38003000a) (w 0x1419b81ad0056 0x156455d8c4e8057 0x153c245805d0286 0x14b401580690b26)) (q (w 0x12d4487402b8a8e 0xac32286e916c6 0x2f4c506402b800a 0x1ba202ec63b048a) (w 0xac0028069874e 0xc1c26183aa8057 0x144f5802b000a 0xae0f68654800b))))) (q (q (q (q (w 0x2ee2eb836b0bbd 0x335c22f8d6115f5 0x7743c840bf8aa2 0x39e0b687d9111a) (w 0x6f20a1c49f0719 0x5b60e0811b004e 0x6560e0866b1301 0x6b63228add00bd)) (q (w 0xe20f6c70d0f95 0x2ea01cc11b014a 0x3114027411b835a 0x13e40c806703ce) (w 0x200a012c0250ab1 0x1d2102c7a106de 0xc247404195832a 0x8f612c82c6842f))) (q (q (w 0x3612132c8bb0ced 0x11461b86e50a76 0x7600e8e80855b 0x55215fc8b71d01) (w 0x3a02161c15b0662 0x5a43e542d58c6a 0x5960b2887102ce 0x8620b4c2ff089d)) (q (w 0x188c74042198d1a 0x23d41f98acc85b3 0xd8444542e591da 0x7443c742e78f62) (w 0x9dc2d242ed9116 0x68217ec2511676 0x1a2408888830096 0x13b2025c08b0e0e)))) (q (q (q (w 0x1f22182c4510a36 0x1f8a184cbdd16ea 0x6920e3c801038e 0x25c439084b30a3a) (w 0x1e820d2c7170e22 0x221a18dc80309be 0x15bc48d43278d16 0x120427884cc8653)) (q (w 0x7643ec432b800a 0xce65db8a4a8663 0x321219ec27d1285 0x152c01d43418c02) (w 0xdae28f88b08697 0x3a021b6c9831755 0x7444004377800a 0xfaa1bdc8970f32))) (q (q (w 0x13821c6cbc31a0e 0x181c5c44391807a 0x11c2a4803a8737 0xe7602388188077) (w 0xec1dfc0511d01 0xf061ce844b1532 0xf041e1c0a90ef9 0xe76023839d1022)) (q (w 0xfda1e0c607170d 0xefa1cec39d008e 0x17c44c043f78896 0x1fda206c0470382) (w 0xb450842ed85da 0x1dd401087908823 0x10663c6878f0ef2 0xbf4526832f01dd))))))) (q (q (q (q (q (q (w 0xf042c085751b4e 0x1a0c02384050736 0x3a02077c5490006 0x96c20282fd8682) (w 0xea46bb434188ea 0xa1c7408a6b14da 0x243688375001a 0xea43b4439b84c6)) (q (w 0x369c2cb83750302 0xcc131800b0012 0xe6e53e839b1d02 0x4943fa88b90225) (w 0x44e1ab80471276 0x29bc20c8709034d 0x9f42e7861b108a 0x44a092cd1d1532))) (q (q (w 0x3ec0928a6d02be 0x1a0c1ca824f12da 0x2824005830f1c72 0x11c001839b149a) (w 0xd046d3832f1b4e 0x152420684750786 0x2c1ce83f70aa2 0x17341fe41138012)) (q (w 0x38e42e285c10c3a 0x44c52682771412 0x3a040178da7061e 0xf0c00183410736) (w 0x1a0c2a8854908ea 0x44e005804707ee 0x49613b832f0729 0x6340c98a3b018d)))) (q (q (q (w 0x173453686190302 0x24023845b0baa 0x90c6d380970016 0x112c02885510d06) (w 0x293471c8571024a 0x369c18785490006 0x44c005804700a2 0x73440140c78896)) (q (w 0x31c74041258f7e 0x280417e80ee818f 0x25c063825b080a 0x62c23a40978226) (w 0x25e089809704aa 0x602063cda71d01 0x2c2a88c7f0752 0x3474383bf0012))) (q (q (w 0x112c13180c706ea 0x2a547404097812e 0x25c2bf858501df 0x14438040978dd2) (w 0x112c04b854d0dd2 0x44e1b98322812f 0x62e07680e90b2d 0x69e1878a831c72)) (q (w 0x3b44f58a31047d 0xc341cf886912da 0x10bc22a82270baa 0x15bc4e28683012e) (w 0x112c0288005034e 0x8a13bc30f08ea 0x5e4199896d13fe 0x271434189e501ca))))) (q (q (q (q (w 0x3960088005061e 0xc8e47a80211005 0xd0647189030f7e 0x1b4a1cdcd1b1601) (w 0x30ac59d82d10482 0xe6c1a087931baa 0x314c47087870be6 0x1ab454c8a5b0076)) (q (w 0x45c4f5827d0b9e 0x29b45d58c7f01f6 0x385431c80e50b2e 0x27142a48551008e) (w 0x69c13b830f08ea 0x62c2258051000a 0x3961ed887e8077 0x27ac24383e11541))) (q (q (w 0x3942d182a71b1a 0xa3c55182ab00c2 0xf4c01d82270eda 0x11d40d3856f04ee) (w 0x1441878005138a 0x1ba474080970896 0x14630189408077 0x39600480a312cd)) (q (w 0x62e27b854719d5 0x6a13bc11f0e55 0x4a4097873303ca 0x1da46c68a648683) (w 0xe762dd88ea8737 0xf842778481113d 0x7bc60a43c1800a 0xf0e1838e3883df)))) (q (q (q (w 0x328a1edc0770b41 0xe846b943f78a9e 0xd121fec6050b42 0x81c132440d935e) (w 0xa2c302898884cb 0x107626d8c488833 0x12c2211c2d30e11 0x25d221bc3f309b6)) (q (w 0xd0a21cc033005a 0x137c560444186ce 0x113e1c08350889b 0x34ba22ec9710431) (w 0x180472d445f841e 0xd2e023834a88f7 0x3a02248c60508e9 0xfdc3d144958dbe))) (q (q (w 0x19a24fc1751296 0x1e8c04681bb02fe 0x300403344a19296 0x1ecc0e086750942) (w 0xf4c1e78a488943 0x129e3928ac4879f 0x1fdc47884230f1d 0x1fac01088548847)) (q (w 0x12d638e8e808953 0x36225dc1010be5 0x59c55540d98b0a 0x130631b8e80897b) (w 0x22ba261c4770ad6 0x2bdc740435f86be 0xbce1798dd0898f 0x2462267c20f1a2d)))))) (q (q (q (q (q (w 0x19b46c541898312 0x14c417887871996 0xe8c0c48c2b1d02 0xfa42a244e18742) (w 0xf9e05f877f07ce 0x11d21f4cab308e9 0x2e1474044e595b2 0xc8450e839a89d3)) (q (w 0x157c33686528737 0xec2a944ef98a6 0x67c4a6859089e3 0xd4459d80fb0482) (w 0x28a43d844f9861e 0x22941aa807f0206 0x69c2b584f906ae 0x314c23a868309de))) (q (q (w 0x230c00288d707e6 0xd8c1aa407f8a92 0x1ba228cc8551106 0x1428c807f80fe) (w 0x2d9228ccc53189e 0xa2c15e8235065e 0x68a187ca6d061e 0x1c9c49b848d09ce)) (q (w 0xd8c1dc8ab90de6 0x58418788551106 0x14640af821302c6 0x230c47688f507e6) (w 0x19b4453881d11ae 0x313c00284ef0c46 0xba462984750a92 0x19b403f88ec82c3)))) (q (q (q (w 0x15ac06b80e280ff 0xb2429f858b1532 0x199410e83bb0b52 0x1ba41ab87450de6) (w 0x1ec435c893709aa 0x254456489b906aa 0x1524627868309de 0x314c441885508ea)) (q (w 0x1438388ed07e6 0x33cc11483b282c7 0x1424718821d057a 0x141a10ec35705ce) (w 0x28bc49b82ff0096 0x84c10e83b90de6 0x2154441816302be 0x11d462784ef0cda))) (q (q (w 0xba4002816118a6 0xd8c1b084ea82c3 0x1c20b83b90e52 0x11f423c80850112) (w 0x1c4c37984b3060a 0x1ae435d89370e42 0x59c08888251372 0x1f9c47b88671aaa)) (q (w 0x13bc0b08835117a 0x314c2a48555189e 0x152461380050e0e 0x1f4c0b3807e800f) (w 0x314c2a488d51186 0xc3c0b24085800e 0x1c629847502be 0x28c403b88a48113))))) (q (q (q (q (w 0x13bc145880d02c3 0x69c04484750d06 0x58e1ab8005000e 0x58c54c808b1149) (w 0x69c2b584f906ae 0x247c0428c5309de 0x1fc47285491aaa 0x1ba400280070112)) (q (w 0x140d386e8800f 0x1fe23a80070ade 0x259409c861718bd 0xf841f2828d144e) (w 0xcb418588b70462 0x15bc3418d51026e 0x1423d8d43049a 0x3544244814a810b))) (q (q (w 0x14c2044c56f0d06 0x1429a872d0b66 0xfbc15a41378ade 0x14cc35d827d0db2) (w 0x25f453c808b0096 0x19454c856f000a 0x12e34185491aa2 0x1cb409b820b0a61)) (q (w 0x1437485350096 0x15bc34185491aa2 0x11d4629800700fe 0x1e8a002cc4f09de) (w 0x33ec654400783ca 0x1fe04e80028097 0x2763ca81d11125 0x152c1d483a30009)))) (q (q (q (w 0x152434184ac8297 0x7343ba41638a8e 0x7443d041658ef2 0x235a0b2c16503c6) (w 0x3554566416785ca 0x59c33688e51266 0x191c54341678c76 0x277c740420b9652)) (q (w 0x8762b781ac8427 0x3a02114c3071d01 0x191474042b58616 0xba63188e8085cb) (w 0x3a02182c56f1d01 0x120474043079306 0xc3e2418e808617 0x3a021aac4851d01))) (q (q (w 0xc4c74043ef8c86 0xc461888e808627 0x3a0220bc6bd1d01 0x2ba474044799506) (w 0x11f65948e8088f7 0x3a02240c82f1d01 0x2c2c740448392ae 0x12264138e80890b)) (q (w 0x3a02246c49b1d01 0x2d94740449b96b2 0x139e5ce8e80895b 0x3a02275cbbf1d01) (w 0x1dc4740405f80be 0x141e6838e8089f3 0x3a0228ccc6f1d01 0x3174740451f9afe)))))))) (q (q (q (q (q (q (q (w 0x14ce3f48e808a47 0x3a0229bcd891d01 0x384c740453f90c6 0x157e70a8e808aaf) (w 0x3a022b7cb631d01 0x38e4740457597e6 0x162e39e8e808b0b 0x3a022cacd091d01)) (q (w 0x14d4740405380a6 0x16766b58e808a6b 0x3a022cfc8951d01 0x24ac74045a38e96) (w 0x169e4bc8e808b4b 0x3a0214bc2971d01 0x29b474044bf897e 0x14c62988e808b5f))) (q (q (w 0x3a022d8ce3d1d01 0x18f4740406580ca 0xe161c28e808b67 0x3a02181c3031d01) (w 0x112474045bd93d6 0x8ee11d8e808893 0x3a022cbc5971d01 0xbc74042938526)) (q (w 0x90e1218e80805f 0x3a02026c04d1d01 0xa1474041ad835a 0xa9e1538e80850b) (w 0x3a0208dc11b1d01 0xca474043c38786 0xe361c68e808653 0x3a021b6c36d1d01)))) (q (q (q (w 0xf04740432b8656 0x69e0d38e808783 0x3a022e0cd571d01 0x214740439b8736) (w 0x2260448e80810b 0x3a0209bc1371d01 0x52c7404005800a 0x82e1058e808297)) (q (w 0x1e1210ec21d1d01 0x3641a745c59012 0xcce11c82350666 0x1a122e6c54f09a1) (w 0x982248c4910a9e 0x1814004809f051a 0xc5441c858484c3 0x175e4a585e88bab))) (q (q (w 0x182417080990589 0x30e433945dd849a 0x178e2a48a7a8bbf 0x151c27a801d0ac1) (w 0x17a620c8b4089eb 0x5ba2f8c3050831 0x17d640c8c4703d2 0x8cc2ff82810a25)) (q (w 0x17fe17787588bf7 0x18661bb8ab30039 0xfdc0ba894b1021 0x79c198461b8a9e) (w 0xcc46ac888c8663 0x75c3d843318be6 0x1fe2310c78f0fae 0x153c25046238cea))))) (q (q (q (q (w 0x189645689d08943 0x1894408808d1489 0x21dc410462593a2 0x24a204fc09f014a) (w 0x32a21f1c3e30b02 0x171c1af45818bba 0x31da1afc68307b2 0x2c007800d04b2)) (q (w 0x20840f4881087b3 0xfc0a945dd8036 0xf8e2bf83e2807f 0x143211ec0a50479) (w 0x3494462450d8e3e 0xdd46ea83788aff 0x2b821bcc3e306fe 0x152c0f843e38c12))) (q (q (w 0x24441e882083e3 0x26f432b40919302 0x18b62b389808c57 0x42a317c56714b5) (w 0x180c531463185a6 0x1524208463387ca 0x24243802d0c66 0xec074813f006a)) (q (w 0xc21c86e88c6b 0x116c21986350822 0xd400480b30c66 0xf9401d813f005a) (w 0x207a059c0e9090e 0x25cc357813f920e 0x180c262854d01d2 0x74c31844118166)))) (q (q (q (w 0x1fdc3c788f1141a 0x2ac2a68d2c8867 0x48c20886030a9a 0x4d2055c0b3098a) (w 0xec07480ab12aa 0x11d430180b30972 0x2ce2a889c28157 0x247c44e8c350f81)) (q (w 0x104653480e990ce 0x2ae055855107d1 0x992050c0a103dd 0x6241f541ef8312) (w 0xfa60c4886a84cb 0x11f21f5c1890a85 0x62400b44398312 0x360c4800c802f))) (q (q (w 0x2d1222dc1890a05 0x624273447d8312 0x13160c48da88973 0x7fa273c1891ca1) (w 0x62437341ff8312 0x8e0c480228a07 0x291a21ac1890869 0x6246c345438312)) (q (w 0x18c60c48bb68a9b 0x14c211fc189047d 0x62426945318312 0x158e0c4856289a7) (w 0x1402032c18900c9 0x62453d45018312 0x18d60c486768c67 0x281a207c189081d)))))) (q (q (q (q (q (w 0x62414f46378312 0x18f60c48768853f 0xab231fc189109d 0x62405f42ad8312) (w 0x14160c48504817f 0xce21c6c1890719 0x6241fe43398312 0x4de0c4813687fb)) (q (w 0x82a0b1c18902c5 0x6241cd420b8312 0x117e0c4845e8737 0x178a2efc1890bbd) (w 0x6241ec45e38312 0xf6608384408313 0x8e41ba84c50da1 0x190e1bb85528883))) (q (q (w 0x191645e866d114d 0x2b0a104c2090969 0xddc56c46478dfa 0x193617182c48c93) (w 0xafa329c80d0a3d 0x14e41d9466389d6 0x19be18284748ccf 0x25c41de83dd0345)) (q (w 0xddc69643bd8dfa 0x3640a5831487bb 0x4dc5b54315865a 0xf841f284b90862) (w 0xddc2c28315057e 0xc1430085e70d0a 0x96412d848304da 0x966004800b05fa)))) (q (q (q (w 0x10f42b083150b09 0xfbc32c826516ba 0x96402f85b50236 0x120c13683050c02) (w 0xbf412d800f0016 0xc1469c825c8237 0xddc12cc11b0c02 0x161414b8084862b)) (q (w 0x2162d383050aea 0x8742468d0f0111 0x5ac00982bb056a 0x169c0428011009a) (w 0xc5412c854900ca 0x9b4182860104ba 0x13608d82fd0906 0x2dac0b585d106b1))) (q (q (w 0x3152032c377034e 0xf0c05d863d00d6 0xddc2a480650022 0x120c13683050c02) (w 0x2b6417e804d04ae 0xd1c2828438809b 0x180421f82651662 0xe6c2f44065860a)) (q (w 0x1942ba843915b6 0x10c40088585090e 0x9941fd841f07fe 0x180421f838d0b16) (w 0x19602683cd060a 0x19430084811311 0x10bc2994085860a 0x356c2e380370442))))) (q (q (q (q (w 0xc1430085f70466 0x242054089879a 0x162c1858afd0862 0xf34300843f071a) (w 0x19424483e1009a 0x2c74205411b860a 0x84c6258afd0ebe 0xf34300843f071a)) (q (w 0x19424483e1009a 0x21408d820b060a 0xd342f4857484b3 0xddc2668d5b0b8e) (w 0x9642fb80890466 0x10fc1c6858b0426 0xf8402683cd0c02 0x2141828065091a))) (q (q (w 0x2bf421840858236 0xe342c580850022 0x1341e68601087e 0x19618280650912) (w 0x992042c4b71a15 0x2261e683fb085a 0x10e455f86590a65 0x134182808505d2)) (q (w 0xd432d8d0c810b 0x52c260800b006e 0xafc685840b0a66 0x2b6c55f85610a62) (w 0x1341828601035a 0xd541184035810a 0x1d946858523080e 0x131c1ef80350872)))) (q (q (q (w 0xc1430080890272 0x1b84035804d079a 0x2bf409c406b80ca 0x1ac1f284eb0912) (w 0x2daa035c3050c02 0xdc30b8137058a 0x102c2998009181e 0x134300856106ee)) (q (w 0xf9427c8afd07c2 0x1224032806b0ba2 0x342a004c30509d6 0x21401a8439163a) (w 0x1341e682650886 0xa4201ac00900d6 0x2d042c281a70022 0xafc13382bb01b2))) (q (q (w 0x107c1ff84f90c3e 0xc1430083df1662 0x1ac15185d1009a 0xd2004c00900ca) (w 0x26300800913c6 0x934326403588ea 0x151c0f740378c12 0x196131800c809b)) (q (w 0x5e41cb8907134d 0x214c627406b82f6 0x1a1c54c878701f6 0x9bc13a80c106ae) (w 0xbc063824f1432 0xea4629806b001a 0x11d40c68193074e 0x2302035c04702ee))))))) (q (q (q (q (q (q (w 0x1ea042c7ad136a 0x88a03dc1cd06c2 0x2261478287098a 0x306482803b1a8d) (w 0xae4164806f0789 0x26a2037c24512ee 0x8fa06cc12f0252 0xa2c50c8a311776)) (q (w 0x17f44b9411b8c0a 0x33611980cc8253 0x2fba09bc30f04c9 0x27542b884850112) (w 0x69c1bf86d106a2 0xddc74384bf00ca 0x4e64548233046a 0x1fdc069854b1309))) (q (q (w 0x91c3fb40d38c1e 0x222c4618a990272 0x11c01d8e87054e 0x1ec209cc4750dd2) (w 0x12c4284872708ba 0x235c22583f30aa6 0x2c20bcc19d09aa 0xd146fb8083010e)) (q (w 0x25c43778a9916ea 0x12c40af87271756 0x5ee32283971372 0xd146fb80550161) (w 0x25c43778ac916ea 0x10341dd40b18c8a 0x163423f861301ba 0x1b142b5888b0e36)))) (q (q (q (w 0x1e1c29784c10dc6 0x156423b87d708da 0x1d242578c4908e6 0xfd405887270e72) (w 0x25f4473817b07e2 0x23a4069888302f2 0xe5c23a837711ae 0x135447b82410dd2)) (q (w 0x4e442a826d0cca 0x2bb2069c64504d2 0x33cc53c8d6f0832 0x8cc34188ed01a6) (w 0x198423a86e90c1e 0x143a069c26904da 0x34c2f880090a0e 0x9a4332866107de))) (q (q (w 0x1ba4307837704da 0x16dc25a40d388ea 0x10cc2a88cca81bb 0x26c462782f10f1e) (w 0x1094083827b0592 0xc2878a0d0f62 0x215430788d71532 0xb84505417b91ce)) (q (w 0x239c0bd828b0582 0x5e20bdc3770d06 0x25f428487f70976 0x5ea0bcc8550a96) (w 0x4e4330817907de 0x37447686e906ee 0x33620bcc47501a6 0x2834604417b8d06))))) (q (q (q (q (w 0x5ec54c818d90aa 0x222c42a87b1020e 0x5ee1c5837f071e 0x3740bd81790cc9) (w 0x235c374847501a6 0x1a0c4eb417986ee 0x2c40438b748327 0x1f5c624873912e2)) (q (w 0x1e3c59583a50fee 0x13740c684731116 0x239c00187b1020e 0x21541cb837711ae) (w 0x68a058ca99141a 0x22c1e38883129a 0x2c42a5897d0fee 0x9cc0c98a9911ee))) (q (q (w 0x4e40bc88550b52 0x34c06e88ed02f6 0xddc46b86e908ea 0x1a0c23e839c8163) (w 0x28dc4d840d38b76 0x1a0c42a8a0d020e 0xdc206ec7b11116 0xdfc47b861f0a6e)) (q (w 0x16ec1bb88d701ba 0x1a0c05888f1029e 0x16ec10440dd907e 0x37600180dc8273) (w 0x23c406e80d308e9 0x11d206ec8a90162 0x2c447880dd0272 0x2c605888f103be)))) (q (q (q (w 0x734473854b0fed 0x37644587b113e2 0x19942b485bf0c61 0xe3c2a580050a12) (w 0x11404c80c88273 0x1fb44d082e102f3 0x2a3406e813911ce 0x5ee05881c11152)) (q (w 0xc2848a550271 0x7942a588e6831b 0xf14178878f0c2a 0x6343d880dd0716) (w 0x22a405881c102f6 0x5ee66780748163 0x5ec2a580b90389 0xe2c51083c505e2))) (q (q (w 0x72c3f7417b8382 0x5960b287a90f0a 0x6b620a81cd18a5 0x8262f981e58a96) (w 0x32c018806d0169 0x1242df84290192 0x15a41f7853d0c62 0xc62a4854b14ee)) (q (w 0x1260bd82090161 0x2c402d81e70829 0x1260bd80490be6 0x1b63f88a050f55) (w 0x2b205ac19308e9 0x338c04f807f0122 0x1a0c0018d29058a 0x32c0e8801a8123)))))) (q (q (q (q (q (w 0x6640078015110a 0x152c2b4813918a6 0x2cf40ad80df0122 0xfbc13c827302ba) (w 0x29dc52a84170cca 0x704119823506ee 0x3302048c049071e 0x704321819505c2)) (q (w 0xc0bc80ad8006 0x12404885090382 0x22140f4878881bf 0x6d4078415d9156) (w 0x27e00181c1013e 0x14ac5fc828d0ba9 0xb1451981b70496 0x8cc11a83770d06))) (q (q (w 0x8cc11a83ae81e3 0x3c404f826b016a 0x37c073815d12b2 0xc54680ad071e) (w 0x12404885090382 0x10e08e8042816b 0x98420480390459 0x6dc02184750b2a)) (q (w 0x9c4073815d013e 0x154405a826705c2 0x14240018a8d015a 0x1241c780910a16) (w 0xdb201cc3770382 0xb8465440438366 0x126001855105c6 0x11404c81f30191)))) (q (q (q (w 0x1242a886830096 0x10b455040458006 0x92c2d3850b08b6 0xb1450c86650492) (w 0x190c1c786831a62 0xc23a8595008a 0x12e333836c8093 0x8cc11a83cf1492)) (q (w 0x156448240918dd2 0x1cc426a86390d02 0x105c67485e10ede 0x64c4ed86b7126e) (w 0x8041d8852d0612 0x11c5a787550e0e 0x2c411982350122 0x11d42ca838f0072))) (q (q (w 0x1fc05180a900ee 0x1240ef845506ee 0x12600180450c86 0x106405480a30095) (w 0xb7c37483cf1432 0x190c23a804905c6 0x8cc11a8003008a 0x4e433688be808b)) (q (w 0x9cc6e780050406 0x1142a585090cca 0x1262022c0b1071e 0x66a024c0fb06a6) (w 0x3a1c67980f7030a 0x8d4341834f0622 0x1423a8009008a 0x157433082670a96))))) (q (q (q (q (w 0x9cc33284ff0ab6 0xb8454c404b84de 0x12c336875d01d2 0x9cc024866509aa) (w 0x2c4164826704de 0xddc2a480450072 0x1262a584750012 0x114410383db0061)) (q (w 0x11ac26a851b0f0e 0x1c8438984b10966 0x86461586b90d76 0x23546aa810301a6) (w 0x17cc62988bf11ca 0xe405886e90cda 0x241bb8549008a 0x1242a5800508ea))) (q (q (w 0x1e1c2358c2a8063 0x268c0a7897d0073 0xc634180310716 0x19b42f980211209) (w 0x1745c888668093 0x198a025c66d0be6 0x86c6a2407f86ee 0x154446a8467125a)) (q (w 0x24140588021100a 0x239402287c10062 0x6442b8404586ee 0x14e0d38e8700a6) (w 0x116058866d0089 0x14e242837700a5 0x1f046aa80d10899 0x149456540919266)))) (q (q (q (w 0x148a04fc6450a4e 0x11404880a3860a 0xe9c1838c7f0026 0xb64374867b08ea) (w 0x239448288f703ce 0x285c2a7854b0f82 0x4400582af117e 0x1042008c86702e6)) (q (w 0x11d40a084e515e2 0x41c0f383b50676 0x26cc562409191ca 0x23dc0a08d550096) (w 0x5a42c240ad8676 0x2c623a830511ca 0xca418980110579 0x2b418285350162))) (q (q (w 0x201423a86e90aa2 0x5042aa88e50092 0x79c1da833b11ee 0x3552008c09106c2) (w 0x2b1456c84751566 0x76c2ac87311376 0x11d41d28cb90fce 0x25ac29140918dd2)) (q (w 0x10fc13240b19266 0x4c1f785b5050e 0x1a0c022805f1682 0xfb42534013860a) (w 0x24cc0588a030dda 0x22fc18285350026 0xcec23a86e905b2 0x154434182af020e))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c008889d0122 0x15544728049100a 0x5aa009c8f70282 0x9f417f856b0322) (w 0x1d1c0378345062e 0x1c9c391869f0dde 0x1740568ac506ae 0x2354009891f1aaa)) (q (w 0x4444e80910aa2 0x12440284750d86 0x1ba447b81410aaa 0x4647281070676) (w 0x17640a58849120a 0x14d40588045106e 0x41c23a86e905b2 0x294021401391ca))) (q (q (w 0x164412089750087 0x355456287230e8e 0x201454c855104c2 0x239445f80210022) (w 0xcec23a86e911ee 0x7341de405f923e 0x9041d2889d06c2 0x1d1c29085910fce)) (q (w 0x23dc393872312e2 0x172a037c6830dd2 0x20dc07182dd05b6 0x11dc499856f008a) (w 0xb6403784b3089a 0x41c19d84750dd2 0x16e2037cd55123e 0x1d2444e83c512e2)))) (q (q (q (w 0xc5c03d83570592 0x1740258a350116 0x201446a806f1092 0x17c482854b0a92) (w 0x23dc0a080130ad6 0x247c47281070676 0x1bc18b884880f7 0x15243a3880511aa)) (q (w 0x1ec48286eb0a96 0x15ac182805f123e 0x17e1bb88e508ea 0x14c450c845501ad) (w 0x14d43418a490bb2 0x1474259406f86ee 0x201446a8d5513fa 0x24142a585490012))) (q (q (w 0x1c9403788490022 0x17c00986ed0d3a 0x23dc1bb88e5020e 0xdaa008c4750dd2) (w 0x22c0d284510a36 0x227454287868027 0x76c0ec81d7120a 0x2343c3405f8fce)) (q (w 0x6e40dd81e301b2 0x7041d28177113a 0x7bc3c3407b8dd2 0x2460e781cb120a) (w 0x7402f807b100a 0xedc44e40a5917e 0x24b416086370592 0x2a646b186050516))))) (q (q (q (q (w 0xf6402586570482 0x26ec37e86ef0ec2 0x355426f844d0e4e 0x11d400880a511ca) (w 0x50419d88f70dd2 0x12e0e0893306ce 0x22fc40280910d1d 0x22741f387868123)) (q (w 0x17c0ec81d70a82 0x294048807b0fce 0x138466d405f8382 0x12c1d08af1106e) (w 0x75c3c380bf0746 0x17c0e083a50fce 0x11d400486e90022 0x139c5b3804a80f7))) (q (q (w 0x7640f187e70f0e 0x22fc004807b113a 0x4423a86e90382 0x1ee1d2889c8097) (w 0x24140ed81e70fce 0x1ea025c6e90096 0x12c402868f039a 0x5d44d4404b8dd2)) (q (w 0xeaa015c72f0056 0x1104032407b8452 0x2461d4853080cb 0x1332052c377074e) (w 0x46427e837706aa 0x1dc0af811a815b 0x1702058cb751592 0x9141ec40b584ae)))) (q (q (q (w 0x3261498684817f 0x159c2a3854d0ac9 0x35e107899a81a7 0x1a5206cc37709e1) (w 0x191435940df8c8a 0x3a6322843a81c7 0x92078c64509c5 0x1ac2d740258c8a)) (q (w 0x1e60ce807881ef 0x188a002c54b0009 0x153c4a5407980f2 0x4e624788fc8237) (w 0xce20a7c01d191d 0x1814066415d8a96 0x5a602383c8819b 0x1e20b5c2530ae1))) (q (q (w 0x112c0b341738942 0x176c19e874882cf 0x5e62b585710b22 0xdd40bdc915178d) (w 0x20da0c2c49b08f6 0x634273419586fe 0xea41d388370a7e 0xd444fc85b30112)) (q (w 0x3dc74388bf0da2 0xdf415088368113 0x241407b808906e6 0x7340ea84ef0f82) (w 0x11c44e819d0382 0x14e400286848113 0x1a1c023825b0b36 0x16320c6c8810b2e)))))) (q (q (q (q (q (w 0x1bcc49687431ac6 0x227415283b9162a 0x15c42b58357008e 0x20da0cdc91f0a3e) (w 0x6340cd81a5865e 0x9a4120851f0112 0xefa0c6c8810d0e 0x168454c80030116)) (q (w 0x1bcc49b81a100ee 0xe5441b82a50772 0xd5c023889d065e 0x165c0af868704d2) (w 0x3020cdc5551102 0x11c5268a17191a 0x165c0be89a904aa 0x6943438e870322))) (q (q (w 0x1a1c134819b100a 0x4a060c5551102 0x23dc0c68d5501f6 0x2bc41bb864311ca) (w 0xec46a8247125a 0xc14023889d1d0e 0x674440851f08ea 0x194c0af81608077)) (q (w 0x2a64302828b1756 0x3a1c023819d0076 0xee23a83571102 0x24b40fd84a51269) (w 0xefc5788a99037a 0x26a42a58255005e 0x304120817d120a 0x64441986870b2e)))) (q (q (q (w 0x147c23a803b100a 0x11c44e88811d0e 0x2044f0403b86ae 0x904062879d059e) (w 0x16843438a990562 0x25c017812d11aa 0x3a1c0c8817d1352 0x2062d78047113a)) (q (w 0xddc2d088d9077d 0x2a040d088e500ee 0x1bcc49b8081100a 0xa940af83b90426) (w 0x227414385af0556 0x2632040c2a9008e 0x24dc52e81a1012e 0xee44c786f301f6))) (q (q (w 0x227474384ad06ae 0x11d204bca99008e 0xaf40af80970426 0x8cc1d482a10556) (w 0x25e0238e870472 0x2ac34280050c85 0xcdc1d382d50b3a 0x1b441a88251106e)) (q (w 0x652060ce87008e 0x2352062c03b065e 0x211c534808b1942 0xecc07b827d0da6) (w 0x2aa407d823504da 0xd44060824104be 0x25c06286d1018e 0x674023889d1d0e))))) (q (q (q (q (w 0x11d204bc3971532 0x1bcc1dd82c90b42 0x26a40cf8061126e 0x16cc2d7830d02be) (w 0x3a1c063835101f6 0x25e04b8047113a 0x20dc3e0808108e9 0xec1ba838106fe)) (q (w 0x25e1cb809706ae 0x30646a8551077d 0x14b42248bb11265 0x4740528c7f0f82) (w 0xd4402982510362 0x11c44e8e870da2 0x152c4828377034e 0x6c40c38686818b))) (q (q (w 0x31fc040817f02fa 0xec1c08dd50f82 0xddc0d380c506ae 0x25c4028e87072e) (w 0x69c32e84d082c3 0x26a40c3824301de 0x1a1c2cb817f02fa 0x2040b08097100a)) (q (w 0xdd441b83810f82 0xd5c1cb803b06fe 0xea40bf82bc8103 0x11c093812d1352) (w 0xdfc41b80811d0e 0x20141cb803b06ea 0xc0c342403b812e 0x29a43ce802b057a)))) (q (q (q (w 0xa2454c86d30fc2 0x26a40bf839f04fa 0x121436880c70482 0x201406081610076) (w 0x11c44e8e87012e 0x3144e689a88057 0x7047438485018e 0xee0158089100a)) (q (w 0x1f045e781e71209 0xc64031811d057a 0x22fc1cf8597065e 0x2014023889d1d0e) (w 0xee01d802b0112 0x4b43e08c951209 0x26a40ec81e1005e 0x5dc0bf817d0fce))) (q (q (w 0xac04488050076 0x1ba4015c047113a 0xf8466f82d48077 0x9bc14f85430666) (w 0x108a031c0471476 0x187455881650cda 0xa1c2e7806500c6 0x69c00280f704fa)) (q (w 0x11d401586d11d0e 0xa4019802d0242 0x1a0c005804701f6 0xabc37485470a96) (w 0x1ac0024029806a 0xa437480470b2e 0x11d401789748053 0x1ba40148a9904aa))))))) (q (q (q (q (q (q (w 0x23fc0ff87ba8053 0x71c1bd81d5039a 0xae44b88011166 0x51c067801f01c5) (w 0x1c00d401f80aa 0x20140ea889c800f 0x18e6c680ba8067 0x276449884f70269)) (q (w 0x89c1cc84c080cb 0x1ae14d822307a2 0xb0a032c37700c9 0x148a040c123007a) (w 0xe943eb4089997a 0x17c374866d012f 0xd0202fc1db06ee 0x7041bb81bd182a))) (q (q (w 0x17c11280668177 0x15540b984d680cf 0x28405380068183 0x127c3ba80bb197e) (w 0x17c03380c107ee 0x175a003c1c106ee 0x311a02fc3f706ee 0x2082033c3a5000e)) (q (w 0xe5c6008c9314ce 0x311c050c11b06ee 0x1f640eb8791014f 0x1c2f981c100ce) (w 0xddc00e85648177 0x46c600813e8183 0x29c2062c1c10dd2 0xddc06281750bca)))) (q (q (q (w 0x7b2062c0bb0382 0x3142f9816f03ae 0xf4c1e88574818f 0x4860e083f7008e) (w 0x4842b384f302b9 0x2ec0e08377018e 0x1e740eb87e68177 0x31c3368620818f)) (q (w 0x17cc06280bb074a 0xddc4ee80c08177 0x72c3c440c58382 0xf7442f40c78fe2) (w 0x192003c007018a 0x19c026800f0032 0x33d200cc0bb008e 0x26ac3b0865709aa))) (q (q (w 0x1f7c12285ab0686 0x70c08087e515b2 0x17cc0238bd506ee 0x2a6405d801900f2) (w 0x11d405d8c53000e 0x1961bb8a84800f 0x174c3f28367000d 0x314c0e1804717aa)) (q (w 0x17cc00c80790382 0x2f5c31a40078176 0x194003870f05ee 0x1e462981c30fa2) (w 0x2ec2f981c10032 0x70429e8634800f 0x1d40e285f3018e 0x1d42b280bb000e))))) (q (q (q (q (w 0x7041bb80bb000e 0x660e08629000f 0x23e2032c123155d 0x19e0a687fb0392) (w 0x6400383890d4a 0x70436e40758172 0x2a9c3fd40bb80ea 0x1d603a80bb0382)) (q (w 0x19a05dc019188d 0x7240f640679872 0x1d603a80b90176 0x1c03a83a300cd) (w 0x3402033c0190172 0x2e40f68c470392 0x19e03383a10032 0x48c31f803f0019))) (q (q (w 0x13ec0918040807f 0x1e740e988048083 0x251c6294075920a 0x1d400c8c2100ce) (w 0x330a00cc01900ce 0x38400b885b0712 0x26a411689f4802f 0x60a00bc061002e)) (q (w 0x18400583ad0746 0x19e1bb887b04ee 0x19c01f818f01f1 0xcac1bb82770016) (w 0x5c43d400b823e 0xddc08f89d904ee 0x70400380190016 0x13f406d82d4802f)))) (q (q (q (w 0x8bc1aa80eb092a 0x21ec030800b002e 0x47c4ec82770382 0x2e1bb80070032) (w 0x54c27d816d0179 0xddc530833502ae 0x6408f81c110f6 0x2c0038383046a)) (q (w 0xddc27b80fc800f 0x39c24985f48017 0x2c00bc0070126 0xddc09781b9004e) (w 0x13dc00b400b8382 0x4bc0e0800b0586 0x192423a400b804e 0xddc00581bc802f))) (q (q (w 0x21b2005c12f0382 0x70408d8a230182 0x2e005812f000e 0x25243c281d70f99) (w 0x9bc152800c8033 0x100450740278196 0x1cc0388265001a 0x2674061403f801e)) (q (w 0x18b40e08377007a 0x2c00381c106ee 0x1c0e083770c5e 0xddc31740618016) (w 0x19e00580070382 0x15a431881990081 0x3d401f4041801e 0xf4040815b02aa)))))) (q (q (q (q (q (w 0x19c09180411302 0x2c00381c100c2 0xfc2b3848a807f 0x2c00381c106ee) (w 0x10625588fa807f 0x3cc0898d4b00c9 0x48c2ff82f5001a 0x70401e80cb09fa)) (q (w 0x122c00783e900e6 0x2c01f84f71302 0x9c6d5400d800e 0x30c04a80cb05f6) (w 0x260424580730382 0xadc2d286d6804f 0x1dc2d58245189e 0x18400b804080c3))) (q (q (w 0x34015802717aa 0xb2427e813d06ee 0x30c04a8a990196 0xfa403981c1007a) (w 0x1c4c0848b001e 0x36005803f09ee 0x5e3e1804d02c9 0x3c003800d14b6)) (q (w 0xcc482400b8016 0x1c00c85f2801b 0x1ccc27b84ca801f 0x22143c481e30be6) (w 0x660038377002a 0x1322013c377165d 0x49444d402b8156 0x5e03680168067)))) (q (q (q (w 0x1c51c866d0019 0x1c00b818b001b 0x189444b400d801a 0x78c59087b4802f) (w 0x2bc118822d045e 0x204424880190036 0x704374800d1802 0x1dea00cc00b000e)) (q (w 0x660068019003a 0x6e408f80d3001d 0x6400a817f14e2 0x704374800d06ee) (w 0x2d9c4b18732801f 0x3c059881103e2 0x704374800d1802 0x1cda00ac00b000e))) (q (q (w 0x2cc40880150316 0x30040058007001e 0x3e0e086e9001a 0x47c05081390371) (w 0x7041bb833101ce 0x1ba4006800b000e 0x79c30d400b801e 0x124c2f9886d00be)) (q (w 0x1ba4006800f0016 0x14c2003c1c1000e 0x2e1bb82ef05ea 0x18441bb86c30f65) (w 0xddc36788d6801b 0x36611800d09ba 0x1c1a007c32f1b2d 0x137c742401586ee))))) (q (q (q (q (w 0x14e463f4019802a 0x3a1c0d380050a62 0xddc02380290936 0x44433401b8062) (w 0x6c01fc66d007b 0x244400785ac8083 0x16f40a58062809b 0x524276842b08ee)) (q (w 0x541f986830116 0x23c416d893e80bf 0x3c02685130a62 0x18ec02f8a990516) (w 0x21544618475006a 0xddc34181030082 0x6c01880150a92 0xd1417f84c28083))) (q (q (w 0x314a026c245062e 0x135400c86e90082 0x17cc16c800d0a96 0x16c41d685308083) (w 0x13541bb80dd0fae 0xb6400680310082 0x1ba400d81c3007e 0x135400682d90032)) (q (w 0x342a58c530082 0x1a2454c400d8be6 0x25b403d83948033 0x644182883300a6) (w 0x69c743804708ea 0x6e06c86e906ee 0x294431c84770abd 0x27243938767130e)))) (q (q (q (w 0xd745d8404186de 0x11c027405386de 0x69c28b8300809f 0x2a6404c8693009e) (w 0x21b41bb86830696 0x13e0238a5b0662 0x186341830517d1 0x2944192841b013d)) (q (w 0x51c2ac85290af2 0x1aac3988761028a 0x41c56287271376 0x14c00884a880c7) (w 0xddc383800d0646 0x14c43340118036 0x2c5c28a8bb080cb 0x14c1cb806501a2))) (q (q (w 0x19600683770e0e 0x10dc1f6806111d9 0x215408380d1158a 0x3a1402980651186) (w 0xb6400680110aa2 0x1ba41cb83770e0e 0x4623a801b0af6 0x114c051875b060d)) (q (w 0xc140308535080a 0x18e450f40538d06 0xc1c3b1847705aa 0x1dc05486b90ee6) (w 0x1c1c07283fd0162 0x107400f406586ee 0x1aa434e8735088e 0x17405f8aab0dda)))))))) (q (q (q (q (q (q (w 0x14c46e80651532 0x2074454888b11ee 0x12a41b38c530042 0x3432184990646) (w 0xe5c1bb801b0e0e 0x355200fc0110dd2 0xd9c03183ed00c2 0x1c1c3368867020e)) (q (w 0x2a74562405386ee 0x14d429183ed05fe 0xd9c083830500c2 0xe9414e855880c7) (w 0x23b421b89bb0e62 0x222c08388f700c6 0x154402988c310aa 0x4474282d9003e))) (q (q (w 0x3400d87070dd2 0x208a008c47506ee 0x2b2455586b90b12 0xfcc46285510ff2) (w 0xfb428e806111f6 0x19b4068844d095e 0xd9c473885f0cf6 0x444818857020e)) (q (w 0x6c38382d9001a 0x2c400c401186ee 0x19b404b80dc8033 0x76c00d8bd50096) (w 0x4661186e90022 0x314a00dc03f10a9 0x313c2a586e90082 0x54742801b008e)))) (q (q (q (w 0x26dc226401b8022 0x18ec46183f30032 0x152c374803f18a6 0x3a14083833b0a92) (w 0x4400a801b0012 0x11c0d680dc8037 0x7e008854b0036 0x25a020c03f01b9)) (q (w 0xfc62986e90386 0x6c00f80410a96 0x462f984750022 0xde424d817b08f5) (w 0x1141bb868302c6 0xc84008401b8a92 0x14e0ce80d8803f 0x1ba2030c3770309))) (q (q (w 0x1140298005014a 0x1982029c2d90022 0x3c197849708de 0xb941bb86e90ade) (w 0x1a4002400f8022 0xea43eb4063801e 0x215447b82e70826 0x1ba4024888b11ce)) (q (w 0xddc2988015001a 0xb64022805300c6 0x52c374400d8022 0x1140318531001a) (w 0x3616c801106ee 0x87423a401598a6 0x43449640538022 0x152c00f805b0cda))))) (q (q (q (q (w 0xb640228053086a 0x326a031c0150022 0x10d403188e7003e 0x11400a854b00a6) (w 0xea00fc2d90022 0x1643c740538cda 0xddc030853108d2 0x11d464d8011008a)) (q (w 0xb6400680530212 0x5600a854b1846 0x2b1201fc03f0fed 0x21541f983611636) (w 0xf4336810911da 0x541bb8707189e 0x152c611800d003e 0x1f3c0068015007e))) (q (q (w 0x79c02d400d801a 0x10400680dd009e 0x3406e81e5001a 0x19b40108804801b) (w 0x239c02487f8802b 0xfe1d186e8803f 0x5400780418b5a 0xb6402283770e0e)) (q (w 0x1c1c00f800d0022 0x298421a400f86ee 0x1e1c02c81f905ee 0x239c46184691936) (w 0x11423a803d0cda 0x44007855105b2 0x2e0a007c00d008e 0x3200ac5310d06)))) (q (q (q (w 0xfc298401f8c82 0xb640078031003e 0x17cc0088377001a 0x3e3418a3e801b) (w 0x464ff84551461 0x2f5200fc2dd0bf5 0xddc383808b16ea 0x95c1b989ec8063)) (q (w 0xe1c16b403d801a 0x45c0354049801a 0x24245568583121a 0x4dc118404f801a) (w 0x21f45a383e3001e 0x27a2007c3050416 0x14c201bc03708ae 0x1141bb80490642))) (q (q (w 0xb6c066404985b2 0x21e463b853080a7 0x95c01e804f016a 0x11d201ec3770d06) (w 0xc3218557001e 0xb745c0400f801a 0x1a0c01b800f0046 0x190c374800d0006)) (q (w 0x13e2f88474801f 0x3c00680030dd2 0x1663378534801f 0x1ba432180370122) (w 0x3c1bb800d0006 0xde1bb8090801f 0x34001800f009d 0x128c286400f8dd2)))))) (q (q (q (q (w 0x6d40ad815313f6 0x1d3437c8427035e 0x14c40c4828105ba 0x1ba41bb86830726) (w 0x8dc0068003007a 0x3c006800300b2 0x8bc0be84e8807b 0xd7c2988281047a)) (q (w 0x1a0c269858706ee 0xc01e80590b02 0x3c2a886e9001a 0xc024804e801f) (w 0x3e00786e9001a 0x2ac0c0850301c9 0xcdc5d582d501da 0x8e429a82170ae2))) (q (q (w 0x15c201ec00d046a 0xddc34181a70022 0x12615285128023 0x1a0c29882810022) (w 0x15c2008c03d06ee 0x13e1bb81a7054e 0x44119803d0765 0x16e18f822c80b3)) (q (w 0x190a030c06f08e9 0x1ba4006800300b2 0x2f1c1c84059801e 0xb54113882d066a) (w 0x6cc0d881a9058e 0x2eac145833702fa 0x14d410b85710322 0x18e00683770d06)))) (q (q (q (w 0x31b42d7817d044d 0x341bb81a71d0e 0xddc29882810092 0x126341806309a6) (w 0xf4c2b880431431 0x1a0c26980610087 0x3c02c80630092 0x12600680030dd2)) (q (w 0x3400180110c85 0x29402440118dd2 0x14e41b640598dd2 0x15c450c80a900c3) (w 0xe64548406387a6 0xddc2c2805b0152 0x13c072806300de 0x3c024864300b2))) (q (w 0x16e00680030dd2 0x16c032c3130a45 0x11402780e500c6 0xe9c16c864300b2) (w 0xc374800f0092 0x4f801a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123160269013145),(2,123710024974492),(3,1761313),(4,15772475617),(5,1085490117823832209),(6,1826968),(7,127008627220672),(8,8486511202829746815132),(9,27506272485524495810158614),(10,8892335063905605157032),(11,8855301933930013384768),(12,5801351034983334026245465115451414),(13,75264155680205243925495922),(14,14832820430),(15,8892366574258851537069),(16,436899197472727065),(17,6899893026069574566044),(18,1010265462141132823407404638240),(19,972895730301067417),(20,123710024900743),(21,8191327264457946087575),(23,102816619290759),(24,86446424170001426496618527),(25,9150449838560012861473),(26,1892577),(27,1004405533321789597),(28,16107307087),(29,1499260),(30,569519823323512761193707323548),(31,1581229),(32,106114953052250),(33,569521032839628182882650153098),(34,136904164319346),(35,1581239),(36,123160269160604),(37,68173412179993),(38,7261870192064704909931283600498710),(39,123160269160606),(40,1062978719575564427),(41,8671005642625088069777),(46,126456051392551),(47,2620643852013600672826962708321907543288045590),(48,581900432162570829355681923206),(50,1117016964952653971),(52,1482909),(55,1058470172212813999),(60,1008893188419813409),(63,134155587018969),(66,708166387603330048300157231130),(68,1117025214779523250),(78,8486367044206531452959),(82,122608097231005),(83,8265109706913365500000),(86,136903627317395),(88,708172733763010338040922243103),(89,932347937941610635),(92,1581213),(95,93696215596118192817561625),(100,122058341539987),(103,708186330525489717430808944659),(106,8855364983772758269967),(107,1121520017173127321),(109,136355885293748),(111,1841990940500246534),(113,222846737750257574251306500102),(114,8486434621845811880075),(115,1008911880117420065),(116,34456525915544701768908806),(119,134155586724023),(120,15052993577442018426905),(123,102816619511965),(133,14508844000472858901004305),(135,19646778733835032893505553),(148,1085485721588998279),(149,69521425950597086451187859),(153,299616552525263421529146122272),(156,7084391982655930638369),(157,963870386017198219),(161,9187559539076595622088),(165,123710024933549),(167,121510196527250),(178,864778000075456545),(179,108208011476515440697294927),(180,74960558977053760920043654),(181,72846267156495037344645295),(184,131957100642510),(188,39549320092788741077594883280244883470),(195,8634098644228005576842),(200,1058448728715944075),(201,8670974120176542671014),(203,968361341327909006),(211,124259176767671),(213,255039526444008785631066185753),(226,711654513233231905),(258,9150296712868308394014),(266,8265069173412978876431),(272,873790146729820294),(273,873792345753075846),(275,124804368777350),(277,1004398935513636999),(278,873791246241448070),(279,873793445264703622),(280,873797843311214726),(285,134155587018973),(289,109413957820551),(306,116561924391106),(319,10994736881380184383498),(321,819738701105192983),(322,124259243876499),(330,100065758928919),(342,40047821143637916843475630610585952401),(362,16376283314),(364,115),(374,864777999538143265),(377,1085491218207809689),(380,2454367173192523396179511424000022),(385,132507191697589),(387,873801144060690566),(397,9150296712869919252510),(403,7600923336368410181665),(405,118211795427478),(415,72846562295392468492222624),(420,34155069282436736744677398),(426,14430134419),(430,37783396393906147640672288),(443,1827031),(450,136904768495797),(479,122058341539918),(480,1121522765482598606),(483,108202698242195238399959087),(485,194621209395299),(490,98967590600795),(491,7600716159789227188321),(500,977399330331181209),(501,8191322754810400415879),(503,16712114389),(519,1013423728632209553),(521,4612122915974116999197),(528,1035941177348661382),(550,12618117929805699014681),(551,1121496924475826326),(556,1058467972115964102),(559,8302034744449781211289),(562,136903694655641),(568,1121528812796190873),(570,234),(572,124258908332215),(585,968376734893449369),(588,963870386419859479),(590,8855256894083166642233),(598,8486344548204064129192),(605,83566574952471),(606,225322014140726817328243908630),(615,1121520015226691737),(617,8781492451183856705675),(620,9664602209),(627,9187491980682326179997),(631,105563720744993),(634,136904298913998),(640,7121285480151480778908),(648,74961702850856956573515928),(652,136354609963186),(657,136354609922226),(664,117659825176744),(668,1022419930287661190),(671,9150639005689429024937),(683,2031811),(689,1013431974969450649),(694,1499315),(696,15705358563),(697,7600878300365559554063),(699,23878683266345928245895190),(702,8855364976073895190575),(703,8265105228602035347534),(706,124259176693906),(711,31435871654537908059422734),(713,1116998272919207993),(715,102816619380886),(716,59),(719,1116999370014802054),(721,968376736504078475),(726,98967590600794),(727,102816619511962),(737,1080992019110232232),(738,9150449851753615007760),(742,972895730300870806),(750,67706930105748257946779681),(751,7121285472454094037137),(753,9187491972435989242013),(755,15772426447),(759,12349530278),(761,1245208),(773,932341891634372743),(780,15772393687),(787,7158165463548002771082),(789,1544801199621603384),(793,9187491980682326450333),(797,1884262),(800,1581237),(801,123160269275294),(803,1950120765420929071),(804,15772475607),(805,136355885252788),(808,8486322008206566809616),(810,8191178615430451437703),(815,86441110935733452277014553),(820,927820694115704847),(821,869290946692645017),(824,91282754745880577390796838),(835,102816619479190),(836,10551893420373096783894),(838,86441406191725022686732313),(840,2312442300355490579888528234397714),(843,15089887040847405711394),(844,3449143),(845,299615645646426766220542205984),(846,3514655),(848,36573843362457421347078166),(851,3449113),(858,157784281120800),(863,8302003207705168330897),(864,14647165183078376472610),(868,999886538988003475),(869,842260551895662620),(876,3481903),(884,186),(887,3547447),(893,255042247670909137507758366745),(897,11843165506083527901201),(898,1035908187906162790),(899,1753174),(912,3449175),(914,3514711),(925,1116972981198831736),(929,3383655),(930,3449191),(937,8781663602815117344928),(939,72544330885509411087925382),(949,8486326530506415587471),(963,1179664),(971,1058467972115964046),(977,684627416971264024),(988,557140119555420342278094463116),(1006,1085496716705767594),(1029,819735405792378934),(1033,8633918497494601515146),(1037,67102282787051949691879510),(1039,80273610948698),(1040,1008886590141939808),(1049,1022417731398590602),(1051,98967590600828),(1053,8191327264457341853834),(1056,8486430102296889712670),(1059,14206428078128464511811598),(1065,2398328957001978265617),(1078,1008911879848984609),(1096,9150670557278187004109),(1100,8191196629278802469009),(1105,8486466157489234174016),(1123,1058467972115472523),(1124,927840490828922958),(1126,69521425806464304645660819),(1128,175934745804832),(1135,6309079233575879180302),(1166,9150620988537844391975),(1178,34154552733070276633559054),(1179,3383583),(1186,34154552728566677006180377),(1188,702645114417717281),(1191,19647110820264355939139598),(1194,1071975473000079495),(1197,3383599),(1199,1013416031379914897),(1200,932333094467477639),(1204,1080990364070625377),(1207,1013397337601589383),(1208,3547423),(1209,1071974922706886791),(1213,11806425149669892284448),(1214,15101321294),(1215,1053937981860438159),(1221,534854175943384603354314457224),(1224,299615645461891771489036132384),(1226,38219483530618670629929661365341126678),(1234,195),(1236,80273610948732),(1240,19647073926779507122053142),(1241,2810167),(1247,2547999),(1251,8191196629828960985235),(1253,702645110793838625),(1273,14508844000472858901004302),(1274,98967590600829),(1292,1058448728514699406),(1293,36572404367797585294180384),(1296,1121528811319795872),(1301,96718529974000387191210001),(1310,1085466478122246234),(1312,8191327264457946112150),(1321,9187577558973267247304),(1325,1008911880251703329),(1336,1013397337668722827),(1338,1013412731167121555),(1343,1013431976445845649),(1346,1013431976714576017),(1356,1425454),(1362,16175128798),(1369,15772401871),(1371,648567828726947869),(1375,136904298954967),(1386,1121502421430042769),(1388,15772475614),(1400,16175161566),(1402,3579082729848245256224),(1404,123709958037664),(1406,123709823844559),(1443,1085496717980852429),(1466,10551929453568162258958),(1485,8191178615430451503246),(1493,1058448728716075162),(1509,15973671119),(1513,12214558774),(1514,1490998),(1534,1116954837042126938),(1538,1612398074918617126),(1542,7600923336362504347663),(1550,1080987069697228864),(1551,927828394320977935),(1552,15033409632),(1553,1835104),(1554,16107962574),(1555,1687630),(1557,1966192),(1558,12885925952),(1559,69521499588903459315114023),(1560,255042247670909129261354000398),(1564,106114214731921),(1565,1080987069696950302),(1575,1572928),(1577,1294366),(1596,1008919579114733632),(1597,7084391984856363483200),(1599,102816283992218),(1606,999886538719502471),(1609,8264857502583775559738),(1610,1013397337601654926),(1620,131956429406352),(1630,16175194339),(1643,1013431975439237276),(1658,1013431976446140561),(1666,10588822942266880737311),(1674,9150548930945954291766),(1686,15772401839),(1711,7121168378859754864656),(1713,1117019159747502185),(1723,711654513434615946),(1761,13208413754460270772262),(1764,8671010152272834715817),(1780,8486430115490425069607),(1790,26296534901072137126412313),(1793,23878056036510077672480790),(1796,136904298455193),(1800,8486213926217247629345),(1804,6457081089160232771719),(1831,13208377720163478675494),(1849,36573216069575572493426702),(1858,2031736),(1859,12550856883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8b202cce190019 0x10c02c80650aae 0x5dc2698037008a 0x1241d3804f03d6) (w 0xc16c8683001e 0x1904007c6e9001a 0x14c46e484748087 0x3400183a30086)) (q (w 0x10e1bb86e9001e 0x9ac16a80db02b1 0x64c6bb80ed01c2 0xc1c29185711756) (w 0xb7c2ab860b045a 0x4401e80450712 0xb64321804301ca 0x1ba400783a5008e))) (q (q (w 0x14c2008c00d0006 0x440fa866b0742 0xddc374800f0746 0x2dd2001c00d0006) (w 0x37c3a0400f9a0a 0xdf429f40118796 0x14e463f80a50036 0xddc01481a71d0e)) (q (w 0xb640018009001a 0xa601a80028037 0xa3c052837d0c4d 0x3a1c07b83d30ae2) (w 0xf60068377034e 0x7c0b582e30a61 0x59c615401f86ee 0x1ae43a2801f12fa)))) (q (q (q (w 0x11d403780b10ad6 0xf45ea83770e0e 0x1ba40018005074e 0x11401b401f8052) (w 0xc00283a7003e 0x23d200fc6e905b2 0xfcc009888b1ce6 0x18ec61381110116)) (q (w 0xf45ea87070a92 0xddc3748003000a 0xde00f8a990052 0x11d431d805f12f9) (w 0x7c54c8037008a 0xf43838bd50222 0xb641bb80050052 0x140200fc6e90006))) (q (q (w 0x152c33583a50746 0xde001800d041e 0x341bb82f30029 0xfcc72740158006) (w 0x17431d8c2b056e 0x1ae435d87450db2 0x544be80310116 0xe8401480371532)) (q (w 0xddc00f80470e0e 0xf200fc6e90006 0x7c629401b8036 0x8ea00fc0030a96) (w 0xc6001853b0c96 0xc42b480db00fd 0x19b40e8889c8063 0xc2a582ed0f0e))))) (q (q (q (q (w 0x23c0304037803e 0x14c2988a190456 0x6c1bb806f006e 0xc00283a70aae) (w 0xc201bc0290dd2 0x7041d380370ae2 0x1ba40018005003e 0xfcc00940318052)) (q (w 0x4442a582ed013a 0x14374801b17aa 0xddc00f87070006 0x2c1568530806f) (w 0xc00683770d06 0xea41d3801f0382 0x4c5fe400b8aae 0x30ac1f982d10b1e))) (q (q (w 0x2c627805d0c76 0xddc38381110116 0x14374801b17aa 0xc454c80370006) (w 0x2e001897d0052 0x1141bb814b0a61 0xb6400286e9074e 0x152c62980030016)) (q (w 0x177c01c40058006 0xe8400a897d0a96 0xe940018005001a 0x34b4001c0050dd2) (w 0x2e0018aa4800b 0x1ea2006c00315b1 0x3c40124013889a 0x5623183690d2e)))) (q (q (q (w 0x1a12002c0051531 0xc2b0401b8006 0x960018460803f 0x992014c00315e1) (w 0x33d2018c3e91482 0xc06b40378006 0x10e0018564807b 0x3012008c21f0021)) (q (w 0xc740744045848a 0x91404383450686 0xc018404980aa 0x9941fc83e90056) (w 0x1240d1402b8006 0xc64b886ef033e 0x11ac26a80370f01 0x23d46e188f0806f))) (q (q (w 0x1bbc05f404991da 0x26cc226404f8e4e 0xc2b34053817e 0x16600181bc80ab) (w 0x133202dc003037d 0xc0dc405f8006 0x18e00181ba80c3 0xfaa032c003138d)) (q (w 0xc54240678006 0x1b6001845880d7 0x20ea037c0031565 0xc64640718006) (w 0x1d60018cd680e7 0x1e5a03dc00315f1 0xc273407f8006 0x23e00185108103)))))) (q (q (q (q (q (w 0x1952048c0030f71 0xc46640938006 0x25e00188c6812b 0x4aa04cc0031131) (w 0xc364409d8006 0x2860018562813f 0x206a051c0030c65 0xc1df40a58006)) (q (w 0x14600180508153 0xcfa055c0031735 0xc22f40af8006 0x2d60018a7e8163) (w 0x10a001c0030191 0x24205dc1fd0c32 0xe14222853105d6 0x740a185c30a8a))) (q (q (w 0x2040358ad500ea 0xabc306406b807a 0x2f615784ac8123 0x25205fc2af12fd) (w 0xabc4094095855e 0x30e157876a8183 0x1c1a04ec2af0139 0x191c3b340c5800e)) (q (w 0x326195802a818f 0x1512009c8a30025 0x10e021807b1122 0xfcc22684df0c55) (w 0x32e103808080f7 0x1e72033c40300cd 0x1f5a066c7e703ba 0x7cc09d40d1956e)))) (q (q (q (w 0x7600e801e81a7 0x1ba200fc02908e9 0xc1c37440d7850e 0x36e0bf86e881b3) (w 0x1ba206ec1770dd1 0xe7c37440df82fa 0x3962cc827e81c3 0x1ba2032c0650dd1)) (q (w 0x29d437440e988f2 0x3b634386e881d7 0x324a05ec0bd0dd1 0x31ec37440f18b32) (w 0x3be07786e881e7 0x1ba2071c59901c5 0x1b2c37440998132 0x3e624986e881eb))) (q (q (w 0x1ba2060c0c10dd1 0x8c37440fd8b5e 0x40e0c886e88047 0x1ba2052c0a50dd1) (w 0x2a437441078606 0x4262cb86e88153 0x1ba2086c5990d21 0x90c374402f805e)) (q (w 0x45e14286e88227 0x1ba208dc1a70dd1 0x4e437441218b46 0x2ce05986e88247) (w 0x1ba207bc0f70dd1 0x6437440038006 0xc62cc80308033 0x3c2002c00508e9))))) (q (q (q (q (w 0xfbc52941238246 0x1d603a808e824b 0x3a009c0131135 0x17e4012408f86c6) (w 0xfc464402580ee 0x134259412795aa 0x49e3208126809b 0xb2c16680150771)) (q (w 0x2d200ac6f30e62 0x30e402040b589aa 0x1063d8878f0c82 0x23402d80d300c5) (w 0x1361f9804c81a7 0x39c436809f0bb9 0x184031802d0136 0x2582016c1c10166))) (q (q (w 0x88c070406183ea 0x3cc0ec87a2813f 0x3d606f80db01ea 0x212c44381ab1125) (w 0x37a44a2412b8fde 0x4ac3d4412d8cbe 0x3ec0af81088257 0x2a400286890342)) (q (w 0x4be05480050116 0x214067841301c5 0x1eb42bf88d50042 0x85449b86a7102a) (w 0x1bdc04180870116 0xb444bd894f0de6 0x52010c4990e0e 0x21845ba894f126e)))) (q (q (q (w 0x1eec4858829125a 0x8406a88ff119e 0x1200ac4990e0e 0xd8442840218692) (w 0x8424e40838f5a 0x1460e80150106 0x296c324849918a6 0x24d200ac0090052)) (q (w 0x2142010c08b185e 0x24dc01087ad025a 0x4ac61d897b0de6 0x30ac52d8005002a) (w 0x146178e028043 0xa0c1b08bd2810b 0x1416880850be6 0x1faa041c0831856))) (q (q (w 0x307404187a106c2 0xa452d80150042 0x43400080e48043 0x1a6436083450d9a) (w 0x265435c88470532 0x12ec1ad865f048a 0x3034449812b06ca 0x223c42588870f52)) (q (w 0x1416c87ef101e 0x1414a85768003 0x172400a8001184e 0xd842f9408398a6) (w 0x54000808317aa 0x13c00940018b92 0x12c2009c7a91126 0xd0c3768725016a))))))) (q (q (q (q (q (q (w 0x4c708824507e6 0x126404085930066 0x13bc5ea8165064e 0x40e08007018a) (w 0x600280150042 0x4e0008c2d0075 0x3da00ac6b5025d 0x9041d982b904fa)) (q (w 0x2f42f782350466 0xd5c00a4021800a 0x4bc35d86d90042 0x5600280a90116) (w 0xa4400404f801a 0x13c3fc80a908ce 0x13e0008a5b0026 0x34009801518a5))) (q (q (w 0x7342f940018002 0x16ac0638656802b 0x5440082050636 0x20401980131c22) (w 0x40e080c509de 0x14006804f0052 0x2afc044400188ea 0x32f408380e9029e)) (q (w 0xe2b6801b0006 0x4e00b80f300c5 0x16c070807711bd 0x7c6124015800a) (w 0x13e0148c248067 0x37f202dc4f50065 0x30ac02e85f305a2 0x34627805b0e0e)))) (q (q (q (w 0x1f5a02dc0050052 0x78c33687870196 0x16c2f9804b03b2 0x16e5ea8033189e) (w 0x1242c6866d1ac5 0x3fc08280570022 0x18ec4d882b3126a 0x1bcc4ad874300ba)) (q (w 0x172461582d112f6 0xa416c80050012 0x164c0198c4f0be6 0x16ac03d401180b6) (w 0x18ec33688c311ea 0x17cc062804b1856 0x1a451e40498b26 0x1e1c33689cb015e))) (q (q (w 0x313c0f181c10096 0x17e42f980490066 0xcc00880090092 0x4623a8bd500b6) (w 0x12600381c100e9 0x2a461584671841 0x1c2025c0110076 0x44c07785190cba)) (q (w 0xd4406f8221030e 0x48409880c101da 0x6a02bc56d000a 0x15c02dc11b197a) (w 0x4402580010052 0x24d433686688097 0xd4435f824106ae 0x4c4615809d01da))))) (q (q (q (q (w 0x19c202bc56d000a 0x7ec379895b0cda 0x9041ab80590772 0x20cc07683510186) (w 0x40c00680570236 0x11d401d80050ada 0x12c0088c4f0002 0x44001805a80af)) (q (w 0xbc02c40038096 0x25408d82271066 0x15b40028103001a 0x18c15080be8097) (w 0x252202dc00501fa 0x16c06e80f50126 0x15c0e080070096 0x462780110006))) (q (q (w 0x114012400180de 0x1a7408b81a30ad6 0x4a43a486ed0b3e 0x1e1c0188343012e) (w 0x2a4002863b00ba 0x1442982d90896 0x600084748007 0x17461382f91d09)) (q (w 0x13a008c0050202 0x44629402589ea 0x17cc0128bd5008e 0x960068001008e) (w 0x18ec022c04d0009 0x1ae434c87210e8a 0x257a025c0050d1a 0x3c164857d06ae)))) (q (q (q (w 0x844093404d93e6 0x11c6f4804d183e 0x1c843a28044809b 0x12c35c87b70d32) (w 0x13c002804d0032 0x11c01284990e0e 0x660008029001a 0x11ac3bc8d5f00d5)) (q (w 0x3400c87f31002 0x4014804f0aaa 0x218401b86fa8033 0x1fac42887a510ba) (w 0x13c00280290032 0x402380250e0e 0x11c0088019801a 0xf1a008c00d0002))) (q (q (w 0x1c9c3a484b10c9e 0x9141f98031001e 0x1eb43df87b70116 0x1c1c16c80050022) (w 0x402380250932 0x200a007c019001a 0x1e8442087fd00a6 0x1c1c0068005001e)) (q (w 0x30c2007c019004a 0x21443d2885d1a2a 0x6400787eb0ae6 0x1400680250e0e) (w 0x3e23a8001008e 0x3e007806f08e9 0x4600d8603009d 0xe4613401988ea)))))) (q (q (q (q (q (w 0x7f4037802900d6 0x2012c001001a 0x2e401280750176 0x11d4012c00103fa) (w 0x14c2007c00f0032 0x2e403c401995aa 0x71201bc001001e 0x179c014806b0146)) (q (w 0xdc00781c1001a 0xfc00c404b8002 0xd401b40198c82 0xfc0408022806b) (w 0x432080371442 0x712026c00f0382 0x13404880190bc6 0x1400d804b006a))) (q (q (w 0xdc00780070382 0x12400740198002 0x405c80370032 0x401280108003) (w 0xf84092400188ea 0x6626d8990801f 0x9626d835d15e9 0x207a01ac0970ead)) (q (w 0x1f742ed8067085e 0x42d680d70bda 0x10bc4d440378bf2 0x17b43ee85db00ce) (w 0xdc336883701ae 0x119423885f9015a 0x5e201bc00109fa 0x1b4216807707da)))) (q (q (q (w 0x3242f58b4700fe 0x141b1800301f6 0x18ec74285f90002 0xe002805d17aa) (w 0xac22180510ead 0x13d43018afd12aa 0x4284800f015a 0x83402a400f8012)) (q (w 0x1c1c088810b0f0e 0x17461582d1001e 0x2400280010a12 0xae01b84f4801f) (w 0x1c9c34489bf0089 0x1408880310e92 0x43c3c3403185b2 0x4440188c27081e))) (q (q (w 0x174007802b0e0e 0x4004863b000a 0x3e0088c4f17aa 0x7600084f70039) (w 0x3a14613808b011d 0x1400e870700ba 0x313c00780110012 0xd8c48e401d97aa)) (q (w 0x1dda015c94f13e6 0x1e3c32885c5097a 0x1f4167802a8063 0x46402f402b8062) (w 0xd2018c00106aa 0x13dc018860312e6 0xd8c49a40318002 0x1e1c03e8e8500ba))))) (q (q (q (q (w 0x240028c2b0062 0x313c00e80090006 0xaa001c011001e 0x1c1c08880a1081e) (w 0x3c00080050006 0x7462780110012 0x2342001cc5317aa 0x1b64379802106ae)) (q (w 0x4bc04586bb126e 0x314c00680050152 0x75461140038006 0x3e6298003189e) (w 0x13bc00780a10001 0x5c2001c4750006 0x34005801b0c0e 0xb44b081228017))) (q (q (w 0x2341eb400f8382 0x7cc61580a7032e 0x4001809900e6 0x1cc06983d68023) (w 0x161200dc0010132 0x7606d80d9044e 0x74069801b1041 0x1cc04c80111856)) (q (w 0x4665480030002 0x16ac1b184db0d41 0x29461580fb048a 0x1c14405873b0026) (w 0x16403180b301e2 0x7cc03980990136 0x2c0018001000a 0x38408a82228037)))) (q (q (q (w 0x5606c8001002a 0x11cc3cd85c50031 0x10844c5401992d2 0x3e427e83c10b9a) (w 0x26403981f3023e 0x34c00a40218002 0x2640398021003a 0x2cc3ab40158002)) (q (w 0xb4400a80218c06 0x1cc04c80131856 0x14001800103e6 0x308a00ac00b1952) (w 0x1bc00a402b89b2 0x6e00d8c24802b 0x30aa016c0151952 0x1c1c6278c230032))) (q (q (w 0x6c01686031796 0x11d40058005002a 0x2c00780108017 0x27a005c0030002) (w 0x7c005400f81b2 0x1743818a2a8017 0x1e1c1678e85184e 0x4c00b896e8023)) (q (w 0x2009c1f701d6 0x56001800b1c12 0x1a6c081867d1351 0x286c1b1813305fe) (w 0x18ec02e8e850b56 0x1cc61582d117aa 0x4c00680eb000a 0x5e00080030016)))))))) (q (q (q (q (w 0x4c00b801117a9 0x3400a80050002 0x11d401480030016 0x38406e83b2801b) (w 0x364111822f0462 0x3ac00689610166 0x4001800b03ee 0x74538800e801b)) (q (w 0x1c00080eb00e6 0x33433680d0800f 0x2840068007189e 0x1e001800b0002) (w 0x239c47a802511ad 0x9c01d8c790cda 0x325405580e702a2 0x5a4017811300e6))) (q (q (w 0x36c06e80df06ae 0x4241a8844f0896 0x1c2b6811d0152 0x8a001c0010006) (w 0xc61c803f0c82 0x1e00180b90002 0x7c003802b1855 0x8c44fa89a88017)) (q (w 0x194059822f045a 0xcc00581f500c2 0x8a005c0030002 0x190405082f3007e) (w 0x3600080030016 0x309c05886030ea5 0x16ac2c7846b07da 0x1f46158e8505a6)))) (q (q (w 0x314c3c3863b00ba 0x1c00284750012 0x3401e8047041e 0x16001800b0002) (w 0x30e401f83d50081 0xc3208141016e 0x82003c0390002 0x3ac0038c2700c2)) (q (w 0x2c1078475000a 0x133c02180030002 0x2c10784750012 0xc00280b90002) (w 0x134a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575931 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3977,(R u1 Z12 1),(R u1 Z12 1)⟩,Z815,Z1781,(R u127 Z2843 127)⟩,⟨⟨Z310,(R Z4064 u126 126),Z310,Z310⟩,Z1051,Z2093,(R (R Z3203 u30 30) u64 64)⟩,⟨⟨Z518,Z4138,Z518,Z518⟩,Z1238,Z2262,Z3632⟩,⟨(R Z666 u109 109),Z1430,(R u98 (R u82 Z2583 82) 98),Z3901⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z341,Z4080,Z341,Z341⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2157 98),Z3341⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,(R u18 Z1302 18),(R Z2298 u47 47),Z3719⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 Z1527 94),(R Z2642 u123 123),Z3919⟩⟩,⟨⟨⟨Z176,Z4025,Z176,Z176⟩,Z917,(R u98 Z1938 98),Z2990⟩,⟨⟨Z400,Z4103,Z400,Z400⟩,(R Z1177 u95 95),Z2207,Z3488⟩,⟨Z565,(R (R Z1364 u31 31) u59 59),(R (R Z2378 u109 109) u126 126),Z3774⟩,⟨Z777,(R u94 Z1644 94),Z2695,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,Z967,(R Z2009 u104 104),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2235,Z3559⟩,⟨Z619,Z1400,(R (R Z2482 u104 104) u128 128),Z3858⟩,⟨Z793,(R u98 Z1736 98),Z2753,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,Z819,Z1793,(R u127 Z2850 127)⟩,⟨⟨Z318,Z4068,Z318,Z318⟩,Z1063,(R Z2115 u109 109),Z3318⟩,⟨⟨Z524,Z4144,Z524,Z524⟩,Z1268,Z2268,Z3641⟩,⟨(R Z694 u30 30),Z1437,Z2604,Z3905⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z890 18),(R Z1850 u104 104),Z2946⟩,⟨⟨Z345,(R Z4084 u109 109),Z345,Z345⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2163 98),Z3437⟩,⟨⟨Z551,Z4162,Z551,Z551⟩,(R u94 (R u82 Z1319 82) 94),Z2332,Z3729⟩,⟨Z754,(R u94 Z1534 94),Z2647,Z3925⟩⟩,⟨⟨⟨Z186,(R Z4033 u126 126),Z186,Z186⟩,Z948,(R Z1955 u104 104),(R Z3016 u126 126)⟩,⟨⟨(R Z404 u104 104),Z4107,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1182,(R Z2217 u123 123),Z3496⟩,⟨Z597,Z1370,(R u127 Z2416 127),Z3792⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2700,Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),(R u40 Z2020 40),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u65 Z447 65),(R Z4125 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,Z2242,Z3575⟩,⟨Z628,Z1406,(R (R Z2487 u104 104) u128 128),Z3866⟩,⟨Z797,(R u98 Z1742 98),Z2776,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,Z823,(R u40 (R u34 Z1800 34) 40),(R u40 Z2875 40)⟩,⟨⟨Z330,Z4072,Z330,Z330⟩,Z1070,(R u34 Z2126 34),Z3324⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,Z1277,Z2273,Z3683⟩,⟨Z704,Z1441,(R (R Z2620 u55 55) u59 59),Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R Z1900 u109 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z350,Z4094,Z350,Z350⟩,Z1135,(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨⟨Z557,(R Z4166 u126 126),Z557,Z557⟩,(R u82 Z1328 82),Z2342,Z3758⟩,⟨Z763,(R (R u94 Z1551 94) u126 126),Z2679,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,Z952,(R (R Z1984 u47 47) u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4111,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1191,(R Z2221 u123 123),Z3525⟩,⟨Z610,(R (R Z1390 u95 95) u123 123),(R u127 Z2428 127),Z3816⟩,⟨Z785,(R u98 (R u65 Z1694 65) 98),Z2736,Z3948⟩⟩,⟨⟨⟨Z287,(R Z4055 u109 109),Z287,Z287⟩,(R u82 Z1008 82),(R u40 Z2029 40),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z486,(R Z4129 u109 109),Z486,Z486⟩,Z1225,Z2253,Z3613⟩,⟨Z643,Z1421,Z2537,Z3875⟩,⟨Z807,Z1754,Z2795,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1811 34) 40),(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,(R u18 Z1077 18),(R u98 Z2148 98),Z3333⟩,⟨⟨Z542,(R Z4152 u126 126),Z542,Z542⟩,Z1286,(R u61 Z2286 61),Z3691⟩,⟨Z715,(R u94 Z1478 94),Z2630,Z3914⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,(R u82 Z910 82),(R u40 (R u34 Z1917 34) 40),Z2965⟩,⟨⟨(R u40 Z363 40),Z4099,(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R Z1155 u31 31) u55 55),Z2200,Z3463⟩,⟨Z561,(R u82 Z1334 82),Z2354,Z3764⟩,⟨(R Z773 u95 95),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2690,Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4042,(R u1 Z211 1),(R u1 Z211 1)⟩,Z962,(R Z2005 u104 104),Z3111⟩,⟨⟨(R u1 Z423 1),Z4115,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,Z2228,Z3540⟩,⟨Z615,Z1395,(R (R Z2458 u47 47) u64 64),Z3832⟩,⟨Z789,(R u98 Z1730 98),(R Z2748 u125 125),Z3952⟩⟩,⟨⟨⟨Z302,Z4060,Z302,Z302⟩,(R u82 Z1012 82),Z2065,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4134,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1229,Z2257,Z3617⟩,⟨Z650,Z1426,(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨Z811,Z1777,(R u127 Z2834 127),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3979,(R u1 Z13 1),(R u1 Z13 1)⟩,Z816,Z1790,(R u127 Z2846 127)⟩,⟨⟨Z314,Z4065,Z314,Z314⟩,Z1052,Z2100,(R u127 Z3260 127)⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,Z1260,Z2265,Z3633⟩,⟨(R Z669 u109 109),Z1432,(R u98 (R u82 Z2586 82) 98),Z3902⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z2912⟩,⟨⟨Z342,Z4081,Z342,Z342⟩,(R u82 Z1109 82),(R u98 Z2158 98),Z3352⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,(R u18 Z1303 18),Z2329,Z3721⟩,⟨(R (R Z749 u31 31) u47 47),(R u94 Z1528 94),(R Z2644 u123 123),Z3921⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,Z934,(R u98 Z1948 98),Z2994⟩,⟨⟨(R Z401 u104 104),(R Z4104 u109 109),(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1179 u95 95),Z2209,Z3491⟩,⟨Z587,(R (R Z1366 u31 31) u59 59),(R (R Z2379 u109 109) u126 126),Z3784⟩,⟨Z778,(R u94 Z1646 94),Z2696,Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,(R u40 Z2013 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2236,Z3560⟩,⟨Z620,Z1401,(R Z2484 u128 128),Z3860⟩,⟨Z794,(R u98 Z1737 98),Z2755,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,Z1794,(R u127 Z2852 127)⟩,⟨⟨Z320,(R Z4069 u109 109),Z320,Z320⟩,Z1064,Z2117,Z3319⟩,⟨⟨Z525,Z4145,Z525,Z525⟩,Z1271,Z2269,Z3644⟩,⟨(R Z695 u30 30),Z1438,(R (R Z2615 u55 55) u59 59),Z3906⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),Z1852,Z2947⟩,⟨⟨Z347,Z4086,Z347,Z347⟩,(R u94 (R u82 Z1120 82) 94),Z2170,Z3439⟩,⟨⟨Z554,Z4163,Z554,Z554⟩,(R u82 Z1322 82),Z2333,Z3735⟩,⟨Z755,(R u94 Z1538 94),Z2652,Z3927⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4035,(R Z188 u66 66),(R Z188 u66 66)⟩,Z949,Z1958,(R Z3017 u126 126)⟩,⟨⟨(R Z405 u104 104),Z4108,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1184,Z2218,Z3505⟩,⟨Z598,Z1375,(R u127 Z2418 127),Z3799⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R u61 Z2718 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4052,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),(R u40 Z2021 40),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4126 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,Z2249,Z3577⟩,⟨Z631,Z1407,Z2488,Z3868⟩,⟨Z804,(R u98 (R Z1745 u66 66) 98),Z2782,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,Z825,(R u34 Z1801 34),(R u40 Z2878 40)⟩,⟨⟨Z331,Z4073,Z331,Z331⟩,Z1072,(R u34 Z2134 34),Z3325⟩,⟨⟨Z536,Z4149,Z536,Z536⟩,Z1280,Z2275,Z3684⟩,⟨(R u94 Z705 94),Z1442,Z2623,Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),(R Z1903 u109 109),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z351,Z4096,Z351,Z351⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3458⟩,⟨⟨Z558,(R Z4167 u126 126),Z558,Z558⟩,(R u82 Z1329 82),Z2343,Z3760⟩,⟨Z765,(R (R u94 Z1552 94) u126 126),Z2680,Z3931⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4039,(R u1 Z195 1),(R u1 Z195 1)⟩,Z953,Z1995,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4112,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,(R Z2222 u123 123),Z3536⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),(R Z2430 u109 109),Z3823⟩,⟨Z786,(R u98 (R u65 Z1695 65) 98),Z2739,Z3949⟩⟩,⟨⟨⟨Z288,Z4056,Z288,Z288⟩,(R u82 Z1009 82),(R u40 Z2031 40),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z497,(R Z4130 u109 109),Z497,Z497⟩,Z1226,Z2254,Z3614⟩,⟨Z645,Z1423,Z2538,Z3881⟩,⟨Z808,Z1763,(R Z2801 u126 126),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3996,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1812 34) 40),(R Z2907 u128 128)⟩,⟨⟨Z335,Z4077,Z335,Z335⟩,(R u18 Z1088 18),(R u98 Z2151 98),Z3335⟩,⟨⟨Z543,Z4154,Z543,Z543⟩,Z1288,(R u61 Z2293 61),Z3697⟩,⟨Z719,(R u94 Z1481 94),Z2633,Z3916⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4019,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z912 82),(R u40 (R u34 Z1918 34) 40),Z2966⟩,⟨⟨Z384,Z4100,Z384,Z384⟩,Z1156,Z2201,Z3464⟩,⟨Z562,Z1341,Z2368,Z3765⟩,⟨(R Z774 u95 95),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2691,Z3936⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4043,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R Z2006 u104 104),Z3112⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,Z2229,Z3542⟩,⟨Z616,Z1397,Z2462,Z3848⟩,⟨Z790,(R u98 Z1731 98),(R Z2750 u125 125),Z3953⟩⟩,⟨⟨⟨Z305,Z4061,Z305,Z305⟩,Z1021,Z2076,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1230,Z2258,Z3618⟩,⟨Z652,Z1427,(R u34 (R u18 Z2560 18) 34),Z3898⟩,⟨Z812,Z1778,(R u127 Z2837 127),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3980 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z817,Z1791,(R u127 Z2847 127)⟩,⟨⟨Z315,Z4066,Z315,Z315⟩,Z1053,Z2106,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z520,(R Z4140 u126 126),Z520,Z520⟩,Z1262,Z2266,Z3635⟩,⟨(R Z670 u109 109),Z1433,(R u98 (R u82 Z2587 82) 98),Z3903⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),(R u61 Z2918 61)⟩,⟨⟨Z343,Z4082,Z343,Z343⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2160 98),Z3424⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,(R u18 Z1308 18),Z2330,Z3722⟩,⟨(R (R Z750 u31 31) u47 47),(R u94 Z1529 94),(R Z2645 u123 123),Z3923⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,Z935,(R u98 Z1949 98),Z2995⟩,⟨⟨(R Z402 u104 104),Z4105,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1180 u95 95),Z2211,Z3493⟩,⟨Z588,(R (R Z1367 u31 31) u59 59),(R (R Z2380 u109 109) u126 126),Z3787⟩,⟨Z779,(R (R Z1657 u95 95) u128 128),Z2697,Z3941⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),(R u40 Z2016 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4123 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2240,Z3561⟩,⟨Z621,Z1402,(R (R Z2485 u104 104) u128 128),Z3861⟩,⟨Z795,(R u98 Z1739 98),Z2767,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,Z1795,Z2855⟩,⟨⟨Z328,Z4070,Z328,Z328⟩,Z1065,(R u34 Z2119 34),Z3321⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,Z1273,Z2270,Z3651⟩,⟨(R u94 Z700 94),Z1439,(R (R Z2616 u55 55) u59 59),Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4011,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z901 82),Z1881,Z2948⟩,⟨⟨Z348,Z4090,Z348,Z348⟩,(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3445⟩,⟨⟨Z555,(R Z4164 u126 126),Z555,Z555⟩,(R u82 Z1323 82),Z2339,Z3745⟩,⟨Z757,(R u94 Z1540 94),Z2673,Z3928⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4036,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R u40 Z1959 40),Z3071⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,Z1187,(R Z2219 u123 123),Z3521⟩,⟨Z599,Z1381,(R u127 Z2425 127),Z3800⟩,⟨Z783,(R u98 (R u65 Z1689 65) 98),Z2732,Z3946⟩⟩,⟨⟨⟨Z275,Z4053,Z275,Z275⟩,(R u82 Z1000 82),(R u40 Z2025 40),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R u65 Z450 65),(R Z4127 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2250,Z3578⟩,⟨Z633,Z1412,Z2513,Z3873⟩,⟨Z805,Z1746,Z2783,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3993,(R u65 Z30 65),(R u65 Z30 65)⟩,Z826,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z332,Z4074,Z332,Z332⟩,Z1074,(R u34 Z2137 34),Z3327⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,Z1282,(R u61 Z2282 61),Z3686⟩,⟨(R u94 Z707 94),Z1446,Z2624,Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4015 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z352,Z4097,Z352,Z352⟩,(R (R Z1153 u31 31) u55 55),Z2197,Z3460⟩,⟨Z559,(R u94 (R u82 Z1331 82) 94),Z2344,Z3762⟩,⟨Z768,Z1606,Z2681,Z3933⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4040 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z960,Z1999,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4113 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1196,Z2223,Z3538⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2435,Z3829⟩,⟨Z787,(R u34 Z1720 34),Z2745,Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4058,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1010 82),(R u40 Z2034 40),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z498,(R Z4131 u109 109),Z498,Z498⟩,Z1227,Z2255,Z3615⟩,⟨Z646,Z1424,Z2539,Z3895⟩,⟨Z809,Z1766,(R Z2804 u126 126),Z3970⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3997 u109 109),Z88,Z88⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z336,(R Z4078 u126 126),Z336,Z336⟩,(R u18 Z1089 18),(R u98 Z2152 98),Z3337⟩,⟨⟨Z544,Z4156,Z544,Z544⟩,(R u18 Z1290 18),(R u61 Z2295 61),Z3706⟩,⟨Z724,Z1490,Z2636,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,(R u82 Z914 82),(R u98 Z1936 98),Z2978⟩,⟨⟨Z385,(R Z4101 u126 126),Z385,Z385⟩,Z1167,Z2203,Z3465⟩,⟨Z563,(R Z1362 u31 31),Z2370,Z3771⟩,⟨(R Z775 u95 95),(R (R Z1631 u31 31) u64 64),Z2692,Z3937⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,Z964,(R Z2007 u104 104),Z3113⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2230,Z3543⟩,⟨Z617,Z1398,Z2468,Z3849⟩,⟨Z791,(R u98 Z1732 98),(R Z2751 u125 125),Z3954⟩⟩,⟨⟨⟨Z308,Z4062,Z308,Z308⟩,Z1023,Z2077,(R u61 Z3182 61)⟩,⟨⟨Z513,Z4136,Z513,Z513⟩,Z1231,Z2259,Z3619⟩,⟨Z656,Z1428,(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨Z813,Z1779,(R u127 Z2840 127),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3982,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z818,Z1792,(R u127 Z2849 127)⟩,⟨⟨Z317,Z4067,Z317,Z317⟩,Z1058,(R Z2112 u109 109),Z3317⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,Z1265,Z2267,Z3639⟩,⟨Z671,Z1436,Z2594,Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u61 Z2930 61)⟩,⟨⟨Z344,(R Z4083 u109 109),Z344,Z344⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3434⟩,⟨⟨Z550,(R Z4161 u126 126),Z550,Z550⟩,(R u82 Z1316 82),Z2331,Z3724⟩,⟨Z751,(R u94 Z1532 94),(R Z2646 u123 123),Z3924⟩⟩,⟨⟨⟨Z185,Z4032,Z185,Z185⟩,Z941,(R u98 Z1950 98),Z3001⟩,⟨⟨(R Z403 u104 104),Z4106,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1181 u95 95),Z2214,Z3495⟩,⟨Z590,Z1369,(R u127 Z2414 127),Z3789⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),Z2699,Z3942⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4049 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),(R u40 Z2019 40),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4124 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2241,Z3572⟩,⟨Z622,Z1404,(R (R Z2486 u104 104) u128 128),Z3864⟩,⟨Z796,(R u98 Z1740 98),Z2768,(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z822,Z1796,Z2859⟩,⟨⟨Z329,Z4071,Z329,Z329⟩,Z1069,(R u34 Z2122 34),Z3323⟩,⟨⟨Z530,Z4147,Z530,Z530⟩,Z1274,Z2271,Z3680⟩,⟨(R u94 Z703 94),Z1440,(R (R Z2619 u55 55) u59 59),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),Z1894,Z2958⟩,⟨⟨Z349,Z4092,Z349,Z349⟩,Z1129,(R (R Z2193 u47 47) u59 59),Z3449⟩,⟨⟨Z556,Z4165,Z556,Z556⟩,(R u94 (R u82 Z1325 82) 94),Z2341,Z3756⟩,⟨Z759,(R (R u94 Z1548 94) u126 126),Z2678,Z3929⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4037,(R Z191 u66 66),(R Z191 u66 66)⟩,Z951,(R u40 Z1965 40),Z3091⟩,⟨⟨(R u1 Z411 1),Z4110,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1190,(R Z2220 u123 123),Z3524⟩,⟨Z609,(R (R Z1389 u95 95) u123 123),(R u127 Z2427 127),Z3813⟩,⟨Z784,(R u98 (R u65 Z1692 65) 98),Z2733,Z3947⟩⟩,⟨⟨⟨Z276,Z4054,Z276,Z276⟩,(R u82 Z1007 82),(R u40 Z2026 40),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u65 Z452 65),(R Z4128 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2252,Z3579⟩,⟨Z634,Z1413,Z2525,Z3874⟩,⟨Z806,Z1752,Z2789,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z827,(R u40 (R u34 Z1810 34) 40),Z2898⟩,⟨⟨Z333,Z4075,Z333,Z333⟩,Z1076,(R u98 Z2145 98),Z3328⟩,⟨⟨Z541,(R Z4151 u126 126),Z541,Z541⟩,Z1285,Z2283,Z3688⟩,⟨(R u94 Z713 94),Z1447,Z2627,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),(R u40 (R u34 Z1916 34) 40),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,(R (R Z1154 u31 31) u55 55),Z2198,Z3462⟩,⟨Z560,(R u94 (R u82 Z1332 82) 94),Z2345,Z3763⟩,⟨(R Z771 u95 95),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2682,Z3934⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,Z2002,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z4114 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,Z2224,Z3539⟩,⟨Z614,Z1394,(R u40 Z2446 40),Z3830⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R Z2747 u125 125),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,(R u82 Z1011 82),Z2064,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R Z509 u66 66),(R (R Z4132 u109 109) u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1228,Z2256,Z3616⟩,⟨Z647,Z1425,(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z810,Z1770,(R Z2805 u126 126),(R Z3971 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3998 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z340,Z4079,Z340,Z340⟩,(R u82 Z1103 82),(R u98 Z2154 98),Z3339⟩,⟨⟨Z545,(R Z4157 u126 126),Z545,Z545⟩,(R u18 Z1297 18),(R u61 Z2296 61),Z3716⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3918⟩⟩,⟨⟨⟨Z175,(R Z4024 u109 109),Z175,Z175⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z2989⟩,⟨⟨Z396,(R Z4102 u126 126),Z396,Z396⟩,(R Z1176 u95 95),Z2205,Z3467⟩,⟨Z564,(R (R Z1363 u31 31) u59 59),(R (R Z2376 u109 109) u126 126),Z3773⟩,⟨(R Z776 u95 95),(R u94 Z1643 94),Z2693,Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4045,(R u65 Z227 65),(R u65 Z227 65)⟩,Z966,(R Z2008 u104 104),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,Z2233,Z3557⟩,⟨Z618,Z1399,Z2474,Z3854⟩,⟨Z792,(R u98 Z1735 98),(R Z2752 u125 125),Z3955⟩⟩,⟨⟨⟨Z309,Z4063,Z309,Z309⟩,Z1048,Z2089,(R u61 Z3183 61)⟩,⟨⟨Z515,Z4137,Z515,Z515⟩,Z1235,Z2261,Z3620⟩,⟨Z658,Z1429,(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨Z814,Z1780,(R u127 Z2841 127),Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
