import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2535828 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136353267253326) (lf 90119) (lf 90119)) (lf 32438747504683) (lf 14832804051) (lf 3211559)) (node (lf 96216999387271) (lf 133603213631667) (lf 121510733389981) (lf 3514795)) (node (lf 819742003734659206) (lf 35738221944865) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 122606352326811) (lf 120410416439435) (lf 16980582645) (lf 138550143057966))) (node (node (node (lf 9597689991) (lf 138553095848026) (lf 9597689991) (lf 9597689991)) (lf 90673421238059478307651596) (lf 53332287348809) (lf 3391803)) (node (lf 79724190736521) (lf 3691405335) (lf 14967070927) (lf 3285391)) (node (lf 32437673615379) (lf 811075) (lf 132507057873101) (lf 1278038)) (node (lf 35736342700049) (lf 14832738445) (lf 136905641238745) (lf 12482797626))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 50033349713947) (lf 3293509)) (node (lf 14161191059) (lf 11511308765289750265880) (lf 1859683) (lf 3506557)) (node (lf 102815008776339) (lf 47834058006599) (lf 1974385) (lf 119857371365406)) (node (lf 123705863938201) (lf 6510207049) (lf 139104597409980) (lf 123158187999296))) (node (node (lf 1171471) (lf 132504104607889) (lf 1810525) (lf 3424599)) (node (lf 47832447000599) (lf 68723839311931) (lf 127558517047462) (lf 128652524994576)) (node (lf 121508719763613) (lf 14564270217) (lf 134156727894226) (lf 16643981347)) (node (lf 1315106069726691362) (lf 63228026216531) (lf 3383707) (lf 15705071722)))) (node (node (node (node (lf 1138823) (lf 827478) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 16443449557) (lf 3359023)) (node (lf 113811198713999) (lf 1466517) (lf 139103322218701) (lf 3342691)) (node (lf 119307280507029) (lf 1441187618913386528) (lf 130307900137643) (lf 131951596797976)) (node (lf 8191075032088930599054) (lf 8634004080183119200394) (lf 991319) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 133055940280416) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 53332287332377) (lf 3277117)) (node (lf 97316510998665) (lf 100617260679318) (lf 1843297) (lf 3482023)) (node (lf 50031738740763) (lf 1859779) (lf 138554371817676) (lf 16107405424)) (node (lf 88521357631641) (lf 5302214671) (lf 136905574121688) (lf 119859250413626))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 62125695688745) (lf 1558295504352788506) (lf 3342663)) (node (lf 12013756563) (lf 1414163272303001642) (lf 827491) (lf 10470162448)) (node (lf 120409073868947) (lf 113812943986823) (lf 132507124990184) (lf 131951999451166)) (node (lf 106113677861009) (lf 7583948817) (lf 1949918) (lf 136352327729216))) (node (node (lf 43432789811215) (lf 131954281685136) (lf 68725718605909) (lf 3359067)) (node (lf 47830836371463) (lf 12953559227) (lf 66528037642313) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 58829979623499) (lf 133605831098546) (lf 105564793733166)) (node (lf 10846928731713944436742) (lf 133605361344659) (lf 3408159) (lf 16241942642)))) (node (node (node (node (lf 1597579) (lf 16643981398) (lf 1597579) (lf 1597579)) (lf 129204361715851) (lf 5973401623) (lf 3522863)) (node (lf 96217938911367) (lf 2007189) (lf 139103053652125) (lf 3342697)) (node (lf 119307280490633) (lf 12953551024) (lf 1071986469458493610) (lf 10604478494)) (node (lf 999886538786652302) (lf 6241755211) (lf 712759) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 16241279077) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 123709622493337) (lf 3408193)) (node (lf 792721505079378056) (lf 12282282134) (lf 1585320401323098144) (lf 3252619)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 16175194319) (lf 95668115193886)) (node (lf 88521357598865) (lf 1071978770998051014) (lf 1711436585663037532) (lf 133053390143546))) (node (node (lf 13624270987) (lf 35737416605713) (lf 122610245066907) (lf 3359055)) (node (lf 10268876947) (lf 103916399583387) (lf 16040927459) (lf 102264245534736)) (node (lf 8043618171440365453450) (lf 1646665) (lf 132506990739632) (lf 11677319203)) (node (lf 7084274890716363292816) (lf 6510157841) (lf 3260675) (lf 704579))) (node (node (lf 25840603750407) (lf 11289920813158002606098) (lf 12839366271999406669900) (lf 3490139)) (node (lf 100615582834835) (lf 16980091067) (lf 16175145161) (lf 95667712540696)) (node (lf 8117414157133615890572) (lf 99740291179273090748661770) (lf 68727597867093) (lf 11677646894)) (node (lf 12282290311) (lf 1744981) (lf 3522847) (lf 16913031292)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 12617969311018801217558) (lf 3424567)) (node (lf 6420178585566483398790) (lf 31339772698647) (lf 9298167940976408625308) (lf 3506539)) (node (lf 972861642219094152) (lf 1597507) (lf 62129722712109) (lf 12886179904)) (node (lf 53328528793625) (lf 6241755149) (lf 8121131097) (lf 133053121708086))) (node (node (node (lf 109960827576454) (lf 133056611369066) (lf 109960827576454) (lf 109960827576454)) (lf 8781442908838841073806) (lf 136904298930329) (lf 3178821)) (node (lf 3422740499) (lf 66524816023607) (lf 123709958095064) (lf 3219847)) (node (lf 120407060603027) (lf 1745097) (lf 16040943791) (lf 10603749406)) (node (lf 123705863954577) (lf 1071978770998018190) (lf 139104664527069) (lf 13087801408))) (node (node (lf 86321394720907) (lf 62126769446929) (lf 999920078253867162) (lf 3211601)) (node (lf 1237015) (lf 103366643761306) (lf 15637995687) (lf 113259361976336)) (node (lf 121506840682651) (lf 14564270279) (lf 134706483716307) (lf 14630469667)) (node (lf 352291) (lf 1728595) (lf 3449251) (lf 15033172035))) (node (node (lf 87420906365067) (lf 12550824083) (lf 123709890977949) (lf 3375457)) (node (lf 100615985488019) (lf 139101174472861) (lf 1925227) (lf 10201096216)) (node (lf 1288047087694594062) (lf 113813212455051) (lf 16712114419) (lf 128654538260526)) (node (lf 7046766631) (lf 7852466261) (lf 3260709) (lf 13825253454))))) (node (node (node (node (node (lf 155655) (lf 138552290541646) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 16443416787) (lf 3309863)) (node (lf 113809185431687) (lf 133602945163411) (lf 139103053766813) (lf 3539297)) (node (lf 1253401) (lf 35737953509409) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 122606352326807) (lf 129206509461643) (lf 16712114389) (lf 102266795671606))) (node (node (node (lf 10134560903) (lf 15033213024) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 66526963769431) (lf 3473723)) (node (lf 97316511015053) (lf 3691307031) (lf 14967070879) (lf 3375473)) (node (lf 50029859659795) (lf 1630403) (lf 139104127639757) (lf 14631010394)) (node (lf 53328528744465) (lf 15906480269) (lf 136905574121688) (lf 13087752250))) (node (node (node (lf 5033287691) (lf 138554572243056) (lf 5033287691) (lf 5033287691)) (lf 35737416622125) (lf 1558296054712647754) (lf 3342661)) (node (lf 10403111059) (lf 1531963) (lf 13060808269526108487714) (lf 3539325)) (node (lf 120407194820755) (lf 47834057990151) (lf 7584194609) (lf 123155906297886)) (node (lf 106113677893777) (lf 7583948873) (lf 139104597278908) (lf 128655746220096))) (node (node (lf 17043571204107) (lf 105564995960976) (lf 53332555817045) (lf 3473751)) (node (lf 30238650327059) (lf 68723570860077) (lf 130857454583974) (lf 131951059927056)) (node (lf 121506572181645) (lf 15638012041) (lf 134156727894194) (lf 16912449571)) (node (lf 1368103) (lf 50033618214931) (lf 3211543) (lf 16107044931)))) (node (node (node (node (lf 1204359) (lf 15704342614) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 14564368533) (lf 3408175)) (node (lf 96217938911371) (lf 2007219) (lf 123709890863261) (lf 3178857)) (node (lf 119307817394327) (lf 1441187618644951072) (lf 129207851638955) (lf 133051108442136)) (node (lf 999887088878043286) (lf 8634058123378647646346) (lf 991287) (lf 113261912113206))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 66526963769369) (lf 3309885)) (node (lf 6493974569610265067656) (lf 12282380454) (lf 6510321753) (lf 3539313)) (node (lf 50031738707987) (lf 598083) (lf 138554573168844) (lf 16241623154)) (node (lf 88521357631633) (lf 1504245711217672206) (lf 16712007896) (lf 123157785346106))) (node (node (lf 13624254603) (lf 35737416622097) (lf 122610379350227) (lf 3162443)) (node (lf 14161240211) (lf 1414163272303001626) (lf 860261) (lf 86871082516496)) (node (lf 120409073868939) (lf 13490512007) (lf 1085498367919587504) (lf 133051511095326)) (node (lf 123705863905425) (lf 7584096333) (lf 3162371) (lf 138551351017536))) (node (node (lf 43433863553039) (lf 1466419) (lf 68725718605901) (lf 3391835)) (node (lf 47832447049751) (lf 106115557187741) (lf 66528037642281) (lf 10470227992)) (node (lf 8117414157133615939732) (lf 58829979639883) (lf 2007157) (lf 11677491246)) (node (lf 100617059360903) (lf 981901281160872082) (lf 3440927) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 16912449622) (lf 1597587) (lf 1597587)) (lf 102266259726474) (lf 5839151175) (lf 3162419)) (node (lf 113810124955783) (lf 134153036513428) (lf 9298167940976811344076) (lf 3359083)) (node (lf 720660063086346376) (lf 12953551008) (lf 1071985919098699946) (lf 11678220334)) (node (lf 1318945) (lf 761933) (lf 1684412238985347126) (lf 12214640694))) (node (node (node (lf 7305658333200028598407) (lf 16643981413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 136903762026649) (lf 3473729)) (node (lf 792721505079361672) (lf 100617260679318) (lf 123710025212121) (lf 3277175)) (node (lf 102815008792731) (lf 1679555) (lf 16175194287) (lf 100066161770526)) (node (lf 106113677910169) (lf 999912930287337614) (lf 1711436585663037500) (lf 136351925076026))) (node (node (lf 11476885643) (lf 62126769446957) (lf 120410684874907) (lf 3408207)) (node (lf 10537345173) (lf 846779546229620890) (lf 15638225095) (lf 105562780467216)) (node (lf 8043618172539877081226) (lf 598087) (lf 1990771) (lf 12214255651)) (node (lf 8264866511433774596240) (lf 7584096273) (lf 3293443) (lf 1597526))) (node (node (lf 43432789794823) (lf 12550856883) (lf 123709890978005) (lf 3539291)) (node (lf 87421443301511) (lf 139100906021021) (lf 16712016073) (lf 100065759117336)) (node (lf 1302559) (lf 99740291233316286277107722) (lf 13724918087124272316500) (lf 119858445107246)) (node (lf 100067236438150) (lf 5973385299) (lf 3178789) (lf 13825130574)))) (node (node (node (node (lf 2617368583) (lf 131956025983066) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 1777753) (lf 3211577)) (node (lf 7600842263877932630150) (lf 3825655847) (lf 15101321435) (lf 3539307)) (node (lf 972865490711134344) (lf 581699) (lf 68726792478765) (lf 1278019)) (node (lf 35736342749201) (lf 14832738507) (lf 8121131065) (lf 136351656640566))) (node (node (node (lf 109961364447366) (lf 136355146301546) (lf 109961364447366) (lf 109961364447366)) (lf 1071953480082866318) (lf 136903761928345) (lf 3195205)) (node (lf 3422773267) (lf 35737953443865) (lf 123709958095008) (lf 3375485)) (node (lf 102814874558603) (lf 1745101) (lf 1958095) (lf 13087522846)) (node (lf 123708011454623) (lf 8781650092016033906830) (lf 139104664527037) (lf 113262583201856))) (node (node (lf 112709673787531) (lf 106114751783057) (lf 999920078253801626) (lf 3293521)) (node (lf 17044108140551) (lf 102816283967642) (lf 16040878247) (lf 9664380944)) (node (lf 86322065875085) (lf 15638012103) (lf 134706483716275) (lf 15033172003)) (node (lf 417827) (lf 50033618231379) (lf 3482023) (lf 15033983072))) (node (node (lf 96216999387275) (lf 16308986035) (lf 139103053766869) (lf 3408225)) (node (lf 100615985488007) (lf 16980091037) (lf 59930564976683) (lf 13087473688)) (node (lf 1288047087694561294) (lf 129207314784459) (lf 139104664576213) (lf 131953073193006)) (node (lf 3825606697) (lf 7852499029) (lf 3309861) (lf 128656685744206))))) (node (node (node (node (node (lf 548871) (lf 14630469718) (lf 548871) (lf 548871)) (lf 32438747488267) (lf 14295916693) (lf 3309867)) (node (lf 96217938927759) (lf 133603213598867) (lf 139103322218709) (lf 3162467)) (node (lf 84628054252200188107210772) (lf 1441187618913452080) (lf 130307900334283) (lf 10201374744)) (node (lf 122606218076303) (lf 129207314768011) (lf 16980549845) (lf 105565330604086))) (node (node (node (lf 11208302727) (lf 128657893703776) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 53332287348761) (lf 3506491)) (node (lf 97316511015049) (lf 11437233557518980268054) (lf 14966972575) (lf 3408241)) (node (lf 32437673615371) (lf 1663171) (lf 139104396091597) (lf 15033663584)) (node (lf 53330676293657) (lf 1695823) (lf 16712106216) (lf 113262180548666))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 1558296054712647706) (lf 3211591)) (node (lf 12013723795) (lf 33539064487963) (lf 16309379299) (lf 3383707)) (node (lf 102815008776331) (lf 12027628456416746422278) (lf 1657386792527921200) (lf 10604027934)) (node (lf 123705863938193) (lf 7584096335) (lf 139104060407996) (lf 131954281152576))) (node (node (lf 17043571204103) (lf 131954281685166) (lf 53332555817037) (lf 3539287)) (node (lf 47830836371475) (lf 68723839311917) (lf 130857051930790) (lf 133050571571216)) (node (lf 121508719730829) (lf 1044953874296258696) (lf 134156727763122) (lf 100067235512366)) (node (lf 30239724216359) (lf 102158438002440724053245970) (lf 3375385) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 16107044950) (lf 1597575) (lf 1597575)) (lf 102816082649227) (lf 16443482325) (lf 3457327)) (node (lf 113810124955787) (lf 1548437) (lf 139103322218653) (lf 3211625)) (node (lf 119307280507017) (lf 106115557105825) (lf 1071986469458690250) (lf 136349643374616)) (node (lf 999887088878043278) (lf 1679437) (lf 942167) (lf 12214517814))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 1360113478899384334) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 720655664502898824) (lf 12282380438) (lf 6510321697) (lf 3277173)) (node (lf 50031738707979) (lf 630851) (lf 16175194347) (lf 16644276344)) (node (lf 106113677910173) (lf 122609439695047) (lf 2072701) (lf 128655343566906))) (node (node (lf 10403045515) (lf 62126769446959) (lf 122610379350171) (lf 3293515)) (node (lf 14161436819) (lf 1414163272302936090) (lf 893029) (lf 95667175669776)) (node (lf 6862900449933387776138) (lf 13893165191) (lf 132507124990128) (lf 136350046027806)) (node (lf 123708011454617) (lf 6510190609) (lf 3187075) (lf 13825065027))) (node (node (lf 25840603750411) (lf 32439284424723) (lf 68725987057749) (lf 3440987)) (node (lf 84023517546404981246148614) (lf 139101174472891) (lf 13282196222757233557544) (lf 86871619387416)) (node (lf 8117414157133615939724) (lf 58829174300683) (lf 68727597867123) (lf 13087653934)) (node (lf 12282355879) (lf 1089987672217763986) (lf 3473695) (lf 16644595832)))) (node (node (node (node (lf 106662426919046) (lf 123159932829786) (lf 106662426919046) (lf 106662426919046)) (lf 128654538793098) (lf 5839151127) (lf 3309875)) (node (lf 113811198697607) (lf 1499191) (lf 8265136760400524181660) (lf 3391851)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 1941613) (lf 12215091254)) (node (lf 18144022437905) (lf 893005) (lf 2039929) (lf 128655075131446))) (node (node (node (lf 84122371432583) (lf 16912449637) (lf 84122371432583) (lf 84122371432583)) (lf 97318524477583) (lf 136904298930377) (lf 3506497)) (node (lf 1204243) (lf 35737953558569) (lf 123710025212065) (lf 3449251)) (node (lf 120407194837147) (lf 1745091) (lf 1958123) (lf 102265185058846)) (node (lf 123705863954585) (lf 1071970524325265550) (lf 1711436585662906428) (lf 138550948364346))) (node (node (lf 13624369291) (lf 35737416572945) (lf 999920078253867210) (lf 3457359)) (node (lf 117108525703317) (lf 103366643826858) (lf 15638225063) (lf 9664225296)) (node (lf 88521223397525) (lf 729161) (lf 7852679267) (lf 12482723875)) (node (lf 8265006124671624773776) (lf 12396644405983100600336) (lf 3326211) (lf 14630469699))) (node (node (lf 43433863536647) (lf 12282388627) (lf 123709890977997) (lf 3244381)) (node (lf 100615985504407) (lf 12953559197) (lf 136905372803273) (lf 102264782405656)) (node (lf 17044242358287) (lf 120410416455883) (lf 139104933028083) (lf 123156980039726)) (node (lf 3288670247) (lf 6241820755) (lf 3195173) (lf 119860592590926)))) (node (node (node (node (lf 2617434119) (lf 133055537627226) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 53332287348821) (lf 3309881)) (node (lf 7600842271574514024582) (lf 3825655831) (lf 15101321423) (lf 3244397)) (node (lf 972865490711117960) (lf 614467) (lf 110016824868412175078228012) (lf 1597596)) (node (lf 53328528793617) (lf 15906480331) (lf 8121032761) (lf 138550679928886))) (node (node (node (lf 1138699) (lf 138554169589866) (lf 1138699) (lf 1138699)) (lf 1071953480082833550) (lf 1008925627771322520) (lf 3227973)) (node (lf 5570256915) (lf 66524816023593) (lf 123709958062240) (lf 3391869)) (node (lf 120407060603019) (lf 116561924391106) (lf 1958063) (lf 113260301500446)) (node (lf 88521223381137) (lf 6510207053) (lf 139104127525053) (lf 12885606464))) (node (node (lf 112710479126669) (lf 132504104607919) (lf 990912328639266970) (lf 3162451)) (node (lf 30238650343447) (lf 1548349) (lf 130857454813382) (lf 119856431841296)) (node (lf 121506572230805) (lf 13490512009) (lf 134706483585203) (lf 16107044899)) (node (lf 811043) (lf 47834460741651) (lf 3514795) (lf 1597541))) (node (node (lf 113809185431691) (lf 16308920467) (lf 121510733455517) (lf 3473761)) (node (lf 711652314142883974) (lf 1135012671898730652) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 1288046537603203086) (lf 120410282221707) (lf 16980549875) (lf 133052584837166)) (node (lf 7046897705) (lf 6241820693) (lf 3326245) (lf 131955220676686))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033172054) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 14832836821) (lf 3375405)) (node (lf 113810124972175) (lf 1548467) (lf 123709890928797) (lf 3309923)) (node (lf 84122774184073) (lf 1441187618913452064) (lf 130307900334251) (lf 128653061865496)) (node (lf 720663361889681550) (lf 8043708269824413548682) (lf 991347) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 11142049619144025096206) (lf 66526426882073) (lf 3522875)) (node (lf 97317584773263) (lf 100617327796375) (lf 1008928926708908190) (lf 3457393)) (node (lf 50029859659787) (lf 1728707) (lf 131957302051020) (lf 15704752234)) (node (lf 53330676293649) (lf 5302214727) (lf 16712106200) (lf 12482953274))) (node (node (node (lf 10403029131) (lf 138554706460786) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 1558296054712582170) (lf 3293511)) (node (lf 14161207443) (lf 33539064422427) (lf 133056612294850) (lf 83572547584016)) (node (lf 120407194820747) (lf 13893181639) (lf 132507057856689) (lf 128653464518686)) (node (lf 123708011454621) (lf 6510206993) (lf 1958111) (lf 133053792796736))) (node (node (lf 25840603766799) (lf 131953275027600) (lf 68725987057755) (lf 3293529)) (node (lf 30238650327047) (lf 1423205656064114732) (lf 1908841) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 1663051) (lf 1099011914909499570) (lf 102266258800686)) (node (lf 30239724199943) (lf 133605361361107) (lf 3359007) (lf 16241279043)))) (node (node (node (node (lf 1204363) (lf 16241279062) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 5973401683) (lf 3506479)) (node (lf 113811198697611) (lf 2007229) (lf 139103053717661) (lf 3309929)) (node (lf 119307817394325) (lf 106115489988768) (lf 1071986469458690218) (lf 138548666662936)) (node (lf 999887088878010510) (lf 630859) (lf 942135) (lf 119858981978166))) (node (node (node (lf 13355901063) (lf 16107044965) (lf 13355901063) (lf 13355901063)) (lf 1360112928808026126) (lf 136904298930389) (lf 3375425)) (node (lf 792721505079378060) (lf 100617260679318) (lf 6510288929) (lf 3309941)) (node (lf 87421711769747) (lf 696387) (lf 1974511) (lf 16912711804)) (node (lf 123705863954589) (lf 122609439662223) (lf 68726792364093) (lf 131953878499386))) (node (node (lf 11476787339) (lf 62125695688721) (lf 122610245066955) (lf 3342667)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 958565) (lf 100065222246416)) (node (lf 8043492070650799079562) (lf 927851487757353094) (lf 132507124957360) (lf 138549069316126)) (node (lf 123708011454609) (lf 7584096329) (lf 3195139) (lf 13826023502))) (node (node (lf 43433863536651) (lf 63225878470707) (lf 68725987057741) (lf 3473755)) (node (lf 87421443301523) (lf 12685107357) (lf 16712081641) (lf 10200834072)) (node (lf 8117414155484147122316) (lf 99739700883462732043010058) (lf 68727329415253) (lf 113261375242286)) (node (lf 11745419399) (lf 1089990970752647314) (lf 3490079) (lf 16912449603)))) (node (node (node (node (lf 1105927) (lf 14630559834) (lf 1105927) (lf 1105927)) (lf 128655344099466) (lf 5839052823) (lf 3359031)) (node (lf 113811198828687) (lf 3825655859) (lf 9298154428528259072156) (lf 3457387)) (node (lf 972865490711134356) (lf 12953452704) (lf 68727060930667) (lf 12483526714)) (node (lf 35736342749209) (lf 7315628109) (lf 8121131113) (lf 131953610063926))) (node (node (node (lf 110511187435657) (lf 131957099724906) (lf 110511187435657) (lf 110511187435657)) (lf 1071953480082866342) (lf 123709622395033) (lf 3522881)) (node (lf 1812127763) (lf 35737953558553) (lf 123710025179297) (lf 3187075)) (node (lf 102814874558611) (lf 1679561) (lf 16040943823) (lf 105563719991326)) (node (lf 106113677910161) (lf 1071978770998050958) (lf 1711436585126035516) (lf 12885450816))) (node (node (lf 13624500363) (lf 62126769446953) (lf 8191345281055680184474) (lf 3490127)) (node (lf 954848893111279762) (lf 103366643826842) (lf 16040927399) (lf 13087408144)) (node (lf 103914654638235) (lf 860233) (lf 7852679251) (lf 704547)) (node (lf 319523) (lf 12396716463577138528272) (lf 3350935) (lf 14631329882))) (node (node (lf 43433863667727) (lf 16308953267) (lf 139103322218715) (lf 3318163)) (node (lf 100615582834823) (lf 16980123837) (lf 136355549880520) (lf 105563317338136)) (node (lf 1288047087694594070) (lf 129206509478091) (lf 136905641320661) (lf 11677769774)) (node (lf 3825541159) (lf 7852433491) (lf 3227941) (lf 123159127523406)))) (node (node (node (node (lf 4764917767) (lf 136354072559706) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 48934106603545) (lf 3359035)) (node (lf 1187857) (lf 3691405351) (lf 15101321375) (lf 3309933)) (node (lf 1269787) (lf 680003) (lf 139104396091627) (lf 13825704014)) (node (lf 53330676293663) (lf 15906611405) (lf 8120901689) (lf 105565599039546))) (node (node (node (lf 1812062219) (lf 133057014022256) (lf 1812062219) (lf 1812062219)) (lf 1071952929991475342) (lf 1794139) (lf 3260741)) (node (lf 5570453523) (lf 66524816023577) (lf 123709823844512) (lf 3416479)) (node (lf 120409073885339) (lf 1630279) (lf 16040714415) (lf 10603905054)) (node (lf 106113677893785) (lf 7583948877) (lf 139104597410012) (lf 119859653066816))) (node (node (lf 112159850864778) (lf 132503030849681) (lf 999919527894007962) (lf 3359063)) (node (lf 47830836387863) (lf 35738222026797) (lf 130857454813350) (lf 123154966773776)) (node (lf 121506572230797) (lf 15638143177) (lf 133605898215603) (lf 16241279011)) (node (lf 368681) (lf 63228026200147) (lf 3547567) (lf 15704342595))) (node (node (lf 87420906365063) (lf 102816619585683) (lf 139103053766861) (lf 3490145)) (node (lf 819738705199775878) (lf 1581121) (lf 1630362445917470762) (lf 10201251864)) (node (lf 88521357615255) (lf 129207314800843) (lf 139104933028053) (lf 136351119769646)) (node (lf 1400875) (lf 14564368595) (lf 3162407) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212e36f824f0ee9 0x1da2426c4cd0a39 0x1b4a427c24f04b2 0x213e42786cd049a) (w 0x214641583c51001 0x19c11548539082 0x215e36285e690ab 0x1b1431748598c5e)) (q (w 0x2176094817690b7 0x207c3a687b3033e 0x18de2ef863690bf 0x17bc18585dd0c69) (w 0x218e08f82d690c3 0x1372432c1290f55 0x1b143044867898a 0x21ae42b867890d3))) (q (q (w 0x187a436c061076d 0x21be33c861f8d8a 0x78432086770bf5 0x216c30448718662) (w 0x21d61bf845490e7 0xeda43bc6c50d45 0xe0422d8879809a 0xcf41bb83b690f7)) (q (w 0x17c62ef85f090fb 0x147431e86b10d39 0x7fc16c451d8662 0x5e4115811f10ff) (w 0x22062f085e70c12 0xac2441c3d30dcd 0xc2a442c0f703d6 0x1aa42f64887849a)))) (q (q (q (w 0x3c415648898c1a 0x223606c82ac9117 0x67c447c12902f1 0x1dfc2c487709123) (w 0x16242c8879a9127 0x20442c5878c912b 0x81c1154897912a 0x226e39887351133)) (q (w 0x22760cf819b0dbd 0x184a44fc2850029 0x78413885f30d6e 0x228617083048c27) (w 0x228e12484eb0a89 0xc1c0bc82dd10c5 0x17842ed862f0bda 0x5ea304c6090c1a))) (q (q (w 0x18ba431c19901ba 0xc1c16488a58c3e 0x1f02453c19f05c2 0x1522454c1bf0382) (w 0x126c25d48ab8a3e 0x19d4358863c915b 0x137a238c4710662 0x15d42b2463d83da)) (q (w 0xc2442c817a8ceb 0x1f2c17587b490b3 0x22c621b84bc915f 0x22bc17c82f30f3d) (w 0x1af435f867a915f 0x62c07a878c9167 0x63404b87f2916b 0x22e63e98014916f))))) (q (q (q (q (w 0x19fa45dc5e10d75 0x22f631a867f8d02 0x195a32ac6a90ca9 0x176430c46578d02) (w 0x186645d85e68bb3 0x22ee35e86bf0c61 0x22fe09c813d0029 0x19e4460c6c50cd1)) (q (w 0x23162ee86249187 0x17a4463c6bf0c41 0x231646286709193 0x232e3d188bf0f51) (w 0x4ec466c7d70029 0x232e465813f026e 0x52467c7f10029 0x1f6c00a48d18f72))) (q (q (w 0x23563d1801491a7 0x235e24484850679 0x8b4306c5db0c19 0x4c0a648d98c66) (w 0xc9c22a48db8022 0x1b1430b48dd864a 0x237e13582ca8c2f 0x197a330c6b50cc1)) (q (w 0x1624424465f8d8a 0x21dc2f346b59026 0x1ef42c887848bcf 0x238e2c8873e91c3) (w 0x1e2400a48e58e66 0x18462ef861091cf 0x1ef43c682b91021 0x23ae2c8879c91d3)))) (q (q (q (w 0x1af2476c47f0679 0x17742f746bd8d7e 0x186c35c85f48bbb 0x162441545ef83c2) (w 0x2340c648ef900e 0x23ce31c833091e3 0x1eca47ac49f0b91 0x1d3247bc7a70b12)) (q (w 0x225a47cc73f0b12 0x175c2fe48fb8872 0x3bc0c545d783c2 0x169a47ec1410bfb) (w 0x240621c88ff8aea 0xb52481c5790b4d 0xb6a482c2d700a6 0x241e0a2818d009e))) (q (q (w 0x642484c8bd0611 0x1f1a485c097094a 0x1f1a486c7c90b0e 0x20a2487c7bd0b1a) (w 0x244e40389118b1a 0xc4248ac53f0b91 0x15d42b1491784ba 0x246e262850e9233)) (q (w 0x172248ec8d90611 0x1b14328491f893a 0x248635f866a8ca3 0x16ac27a88d70971) (w 0x249627788429247 0x17b2493c5750b45 0x13bc40649298caa 0x10e414785a69257)))))) (q (q (q (q (q (w 0x262496c1cd0626 0x2661dc83b100a2 0xec4192839b0679 0xa1c155492f8976) (w 0x138a499c1ed1263 0x8fa49ac1ed0a7a 0xedc02b893783da 0x1cba49cc08f0a7e)) (q (w 0xca4272493b85c2 0x21840bd493d8646 0x17be2f782c090c3 0x5249fc76d0029) (w 0x83411d49418f9e 0x22240bd4943811e 0x9cc16a4945845a 0x9fc156494785d2))) (q (q (w 0xd7c2a7494981e2 0x25362ed86a69297 0x253e3b884230efd 0xee2362c6c50d25) (w 0x92c1854951869a 0x151443b869292a7 0x216c349487789fe 0xc1a4abc30712ab)) (q (w 0xf4c40649599176 0x257601783b892b7 0xc1c4afc8a50595 0x258e35b85ca92c3) (w 0x25960f080070be6 0xe24b3c2410a99 0x21cc184436186c2 0x172c00349698456)))) (q (q (q (w 0x1a4c27f45cb8b9a 0x1af435245cd8bc2 0x1a4e2b585b28bc3 0x1884352c6bf0c15) (w 0x229645282cc8c43 0x25ae3d982070efd 0x63a2efc5df0c4d 0x15428946278126)) (q (w 0x1454287496d80a6 0x13c028851292df 0x25ce1e987fc92e3 0x176e35385db0c65) (w 0x1d22353c3d30e11 0x256c36d497587a6 0x23b623d88ec92b7 0x188c4bbc6a90d2d))) (q (q (w 0x171414785be92f3 0x25f6103850092f7 0x25fe28089790599 0x15224c0c6bf0d29) (w 0x1a9434a498389e2 0x1a96120854e8d2b 0x2616192832708bd 0x197631c86b70cb9)) (q (w 0x18e4325c6b70c95 0x24fa4c3c33106de 0x170a4c4c093012e 0x92c371498b8afe) (w 0x88c126898d8ef6 0x2636427898c931f 0xeda4c8c5170b6d 0x11d419e49938a7e))))) (q (q (q (q (w 0x264e04b8992932b 0x12ea4cbc3c90da5 0x10d419e4999835e 0x267613582b29337) (w 0x26524cfc4010679 0x139c2d5447388e6 0x2686108823e932b 0x268e29f80970775)) (q (w 0x2b24d2c6fb0029 0x26a603c89a78076 0xcc400389630c71 0x26ae143831292c7) (w 0x6324d6c26d12c9 0x139c2d249af80f2 0x26ce14082da9363 0x6324dac5351015))) (q (q (w 0xd3a4dbc0790372 0x242425849b986b2 0x26ee14082ac9213 0x11644dec40d0ac1) (w 0x109425849bf87ce 0x270e23b85c29383 0x27163b280670d9d 0x12c248dc5351235)) (q (w 0x37c0bb49c790d6 0x272e14085689393 0x17a24e6c2750559 0x23240bc46bf8d7e) (w 0xb840cd82cb139f 0x274e0e784ba93a3 0xe224eac8c90599 0xe2622c845500aa)))) (q (q (q (w 0x13f24ebc39f0a51 0x13bc2a749d98a2e 0x12c24eec5c713b7 0x6fc18949df8822) (w 0x19ae35f866a93c3 0x1afe094844710ba 0x258a4f1c5c70975 0xcf21f1c3e307b6)) (q (w 0x266a218c4370862 0x275c2a4499b885e 0x1a5c354866e93af 0xdac28184430d2f) (w 0xa2c14782d48d53 0x2bc010803a93cb 0x119c22340218166 0x21e602a887893cf))) (q (q (w 0x27a622288c30961 0xdc42ea862d0c9d 0x6c40c749eb800e 0x15a24f7c08713db) (w 0x158a4f8c5610516 0xf143ba49f384ee 0x1e40d8818693eb 0xed62e383b493ef)) (q (w 0x27824fcc2f30e25 0x190c19849fb85d6 0x27f617c89e08c87 0x17224ffc03109bd) (w 0x22ec2db4a018a6e 0x28160e584bc9407 0xec2503c86b02ed 0x12ea1d8c3b70056))))))) (q (q (q (q (q (q (w 0x106c2d54a098326 0x283626289f09417 0xcc434286b70c71 0x283e06382ac8c73) (w 0x144a508c5350b91 0x15e44f94a138426 0x1dc42c8876513e7 0xf2c1984a15898a)) (q (w 0x15cc35686a10c7e 0xc41a746ad8b62 0x139250bc4dd09be 0x13dc26e4a19869a) (w 0x285650a88929437 0x16fa50ec4ef0b45 0x4a41674a1f8aea 0xdec23a84549443))) (q (q (w 0x28960e286cc9447 0x1592513c3c90976 0x111a514c57904ee 0x289425f4a2b8252) (w 0xcc2512c7130792 0x64c4f146418c82 0x28b629685c893c7 0x27e609489f90ecd)) (q (w 0x169a32ec65d0661 0x1a043384a2f8866 0x1a060a5845e8ce3 0x19a6183885b0cd1) (w 0xe1a23dc47b0b7d 0x216e287850d00ae 0x12f2518c4850b7d 0x12e2519c4bb080e)))) (q (q (q (w 0x13bc2a44a35893a 0x62c026818e946f 0x1a40bc4a398b8e 0xab401682aa9477) (w 0xfae19383ea947b 0xe1a1a7c323069d 0xc9c1f64387864a 0xfbe19383ee87db)) (q (w 0x264a1c5c3250715 0xbfc4c64993894a 0x2360468988931b 0x26e24c4c4a51345) (w 0x76410549a38646 0xdce18e83728417 0xdba1b8c31d06e1 0x132c276436f863a))) (q (q (w 0x15ce267857289db 0xf92138c1db04e1 0x75c0f443e5863e 0xd1618d834483d3) (w 0x250a0eec1dd0985 0x127c4db44c38a7e 0x26de04589a09287 0x12f243ac4a110e9)) (q (w 0x76c30949b9893a 0x27ae18e89ea8c27 0x24ba1f1c31f07c5 0x174c003492f866e) (w 0x17562ea80068ba7 0x1a2e7c5cf000d 0x17cc0f040078ba2 0x17ce2fa81e08ba3))))) (q (q (q (q (w 0x7822fac5f703c1 0x17ec0f045f78bf2 0x886303822083c3 0xcc22fcc63b0661) (w 0x1acc2c943318c7e 0x17ee35b86848b27 0x173a2ffc6b70bfd 0x1ae42f945cf8d72)) (q (w 0x17e635c85f88be7 0x1a2fac6b10be9 0x1a842fb40078d42 0xcc635083308bef) (w 0x1932303c6770c8d 0x19dc32d463b8cee 0x191e33b86668c7f 0x19022e9c6770ba5))) (q (q (w 0x18b42ea46418cee 0x132419081dc8bab 0x18b6194801483bb 0x52326c3190029) (w 0x14e44db465b8fba 0x19de39d80148ccf 0x52342c7e90029 0x1fb400a46a18fca)) (q (w 0x1ace3f080148d63 0xfaa35bc6d70029 0x231c16546b9819a 0x28fe23084ba936f) (w 0xb6a520c0530429 0x3c0658a43842a 0x9c42e98614948b 0x29260f182b0948f)))) (q (q (q (w 0x26f24dbc9b70bd1 0x100c2b449bd8802 0x122c3894a4b8ac6 0xeac4948178949b) (w 0x168c26885c8949f 0x14bc2e444d19126 0x1cc2529c77b14a3 0x14ec2e44a5582f2)) (q (w 0x26f252cc76f14af 0x1036203840d09a2 0x12e4268c99b1125 0x1db419e840d0eda) (w 0x296e2948548881b 0x28c252ec66b0891 0x4cc16b4a318a4e 0x3a407285d494bf))) (q (q (w 0xb942eb4a6182f6 0x29961b383b694c7 0x224c533c5771439 0x13ac274887094d3) (w 0x2894243871289d3 0x1dbc3b6833d0ef6 0xcf4534840d093a 0x10363b684d10eda)) (q (w 0x13462068a4d0971 0x2892275ca030611 0x12743b7840d149a 0x31c1f544d189a2) (w 0x293627785aa944b 0x1346268877b1126 0x289e389848b144d 0x29a624581c50975)))))) (q (q (q (q (q (w 0x10322f0c5e10b65 0x289e52c877b144e 0x5b234bc6970891 0xc4a535c2dd023e) (w 0x1c4c25b8a6d85ea 0xc22537ca2709a2 0xb7402e80af0482 0x18403482d70d9a)) (q (w 0x17c44e4817b023e 0x29c60cb80df0c6e 0x130450b85a10ac5 0xa04538869b13b2) (w 0x29c63b787710eda 0x2fc10181fb0c25 0xb342248309060e 0x231c490862f0596))) (q (q (w 0xb8442e85e910ae 0x1d9453887670252 0x29bc3b481970b22 0x224c21c86f101be) (w 0x1dbc398836b0e26 0x127424f84b70ee2 0x1ddc3bd8a270b8e 0x28543bc840d0aa6)) (q (w 0x273c16640bf89a2 0x289e52880be939f 0x5ea537c3d90ac9 0x654034869b0be2) (w 0x130436680df09fa 0x285c13086f10a2a 0x13bc4ee84390a92 0xdac3b8876d1126)))) (q (q (q (w 0x1cc4268849d0ede 0x2fc2978a27093e 0x2722538ca150ef2 0x18dc2f8830914d6) (w 0x13040cb84fd0d36 0x90437885150746 0x277421c8549142e 0x29c43b4889309de)) (q (w 0x1dbc398836b0e26 0x127c25b84b30ee2 0x2fc2978a27093a 0x1de4206876d09a2) (w 0x71438940bf942a 0x18bc184884f09a3 0x37c4fc817710ae 0x289e3b4819305ba))) (q (q (w 0x172429d83c90edd 0x1cc4535c1b90d9a 0x10e437882f7144e 0x14943bd84b90976) (w 0x224c2ba8a1f0b86 0x2fc3c084890ee2 0x2c0a84a27881a 0x1dbc1e48a5282a3)) (q (w 0x294e4e986cd14ae 0x82538c2f90e25 0x1b3431783090482 0x65c4e483c910ae) (w 0x10e43788a710ed2 0x12743b78771097e 0x170c4fc82dd0746 0x289c24f87310aea))))) (q (q (q (q (w 0x224c50f85250ef6 0x2fc3c0840d0912 0x12de25b85a694e3 0x289c449857514e2) (w 0xab205fc0bf0f02 0xaaa513c28301f2 0x29ce2d28a7189aa 0x13aa4ebc4ef13ad)) (q (w 0x15242a785150482 0x7c449f44eb89de 0x29d6140814b0556 0x1c4c170813f0ecd) (w 0x126c5294a77860e 0xfec4384a5388ea 0xb342db85b30406 0x1dbc3b3834105c2))) (q (q (w 0x1dac3bb853b14ea 0xaec2e4811f0ea2 0x1984317841914ee 0x17ac42b88c70d7a) (w 0x47c06f89c90bd2 0x115422d83d907d2 0x29de2b5856094eb 0x1dbc1e484d10d99)) (q (w 0x29ac3988a7506ea 0x1dec28b85910eca 0x64c3c0838d0ef2 0x11d425c841b0976) (w 0x10e43788a510936 0x126c52987690972 0xe9c1ea44d188ea 0x17ec0ee835309fa)))) (q (q (q (w 0x94c0f085d10c7e 0x106418383090576 0x27c4c086610c5e 0x7442f485eb10ae) (w 0x64c0b980df1392 0x24fc0f882b086a7 0xd4c398814702fe 0xbdc3b485910eca)) (q (w 0x47c20d84390de2 0xb740ab83d907d2 0x115422d84bb0972 0x14941ce85c30ef6) (w 0x134450f85750a2a 0x126c23a88930ee2 0x1d443bb80bf0ee6 0x28543bc85530952))) (q (q (w 0x1dc205fc40d071a 0x11120abc77d0b1a 0x19541d5417f8cd6 0xf5606a816a86a7) (w 0x116a206c26b1119 0x1fc0c744d186fe 0x21e41d8893e8c7f 0x99c18b445388a6)) (q (w 0x1b3624e8a008cd7 0x5da3a8c57f0b4d 0x149c2df488d823e 0x116a535c57f14a7) (w 0xf9253ac367023e 0x124419e43e58cba 0x29e62e2865d891e 0xc1a53dc1ff1235)))))))) (q (q (q (q (q (q (q (w 0x145c2d84a7d834a 0x2a0627884dc94ff 0x1112541c28b05ad 0xbe43b44a8587b2) (w 0x2a1e1ad854885f3 0x1d9a433c53510cd 0x1314286487f90fe 0x158a545c5351513)) (q (w 0xdec2864a8d8afa 0x98418b4a8f8a42 0x22ae29688aa9523 0x2a4e1cb839109f9) (w 0x12c254ac5d70d21 0x139254bc307117a 0x15ac2b14a998696 0x24fc0f88a989537))) (q (q (w 0x13941ad84de9533 0x2a7e09f82d6953b 0x1314544839b10b5 0x2a8609d82d890b7) (w 0x2a8e22d80cb07d9 0xcec23a837b1446 0x3241564a238936 0x29160668a44954b)) (q (w 0x296a553c52b0a19 0x2aa619b852f09e2 0xaaa455c4f11155 0x130454d4aab8502) (w 0x5fe0bf81769537 0x2ab6240847d0679 0x2abe286839f0a55 0x16da558c4a314a1)))) (q (q (q (w 0xc40f948b39166 0x275a559c4df09ba 0x106c2d349d78a5e 0x2ade2908548956b) (w 0xcf255cc5210a19 0x13cc26e4abb89ea 0x13741ac8a16957b 0x10ec219833c957f)) (q (w 0x2b0e17a89e09583 0x1152562c4f50b55 0xb841834aa39546 0x2b2609c8458958f) (w 0x1692565c2e10611 0x174c3014acd8b02 0x160417885c28c07 0x150e2a185b6959f))) (q (q (w 0xbbc568c27305ad 0x2b56297854e95a7 0x242256bc4d50561 0xbc4d14ad985c2) (w 0x2b6e08f81869347 0x15a24acc9590b69 0x23b450f4add87d2 0xd641af886695bf)) (q (w 0x2b8e27985a295c3 0x13aa334c2e10cd1 0xbec3894ae585c2 0x772573c4610b86) (w 0x28a43b246398c72 0x224c0ab87710b22 0x2ba42ac85a495d3 0x1dec277852f157e))))) (q (q (q (q (w 0x55c1d2876d13ea 0xa0416b49f59126 0x224c481815695d3 0x9ec2b249f593ea) (w 0x1ae42b14aeb8af2 0x13cc05f46b98ac2 0x16ac449815713ea 0x55c4fa80bf086a)) (q (w 0x6ac0c640bf9126 0x2fc52c49f5810e 0x2bb6290833c94b3 0x2b02577c045130d) (w 0x23452a4af18a4a 0xddc19e408d80c2 0x2bce0fa887094ab 0xdc257ac4030679))) (q (q (w 0xcf21b8c8f30c96 0x2ab422d4a6b94d6 0x2be6094817c95ef 0x2ae257dc0d902f5) (w 0x114a55cc53706ee 0x14dc43a845b0196 0x95c2eb445386fe 0x3ac0bd425784a6)) (q (w 0xbe617c871290eb 0x15ca57ec1c30625 0x111a2b9c6410d5e 0x145c35646af8ce2) (w 0x1dac3bb8a150ef2 0x1af43c0877b0aa6 0xfe42b946ad8cf6 0xe742a447778b62)))) (q (q (q (w 0x2bfe27587688a93 0x296a580c5a10d71 0x6b418a45498a92 0x2c1614282da9607) (w 0x47c094887f09fd 0xfdc35c89e90982 0x15ac1e786ad07e2 0x1af42db85b105ba)) (q (w 0x12c433c867b0d8a 0x1e043bd85170ee6 0x1ab420d89028d5b 0x1cc42ca8a150ef2) (w 0x2fc3b784a1094a 0x106c52646ad9126 0x13040ff850290ff 0x110414089cb05b6))) (q (q (w 0x21740bb8767023e 0x1a0c2f883d9082a 0x16443b286790d8a 0xb741758afe8883) (w 0x1c4c3b3828105ae 0x11044f4811f0252 0x1e0425885910eca 0x55c3568a150ef2)) (q (w 0x129439884a10ee6 0x171c05f876f0ee2 0x1ab443f877514b2 0x224c3ba8a5902ae) (w 0x1ab60c9831285d7 0x1c4a50ac19f0ed2 0x67c37887691586 0x1cc43ba82eb0332)))))) (q (q (q (q (q (w 0x2fc3b78a59094a 0x1ae41ff875085d7 0x224c2ba84c50ac2 0x2fc3b784a102ae) (w 0x1d9a57fca5905d6 0x47c4fc812915d2 0x11042c889e90eca 0x23fc4a744418962)) (q (w 0x2bfc3bc84410836 0x1dcc25287310ee2 0x55c05f876f0942 0x11063ba8a5905d6) (w 0x11040cf82f91429 0x2964252873105d6 0xbae3ba80bf0ede 0x1284175846108a5))) (q (q (w 0x140a17cc0bf0ede 0xbe43b944418412 0x1dd4175878108ce 0xfa454c833c85f3) (w 0x11644df838106ea 0x14ec250876d08b6 0x1cc60f88a1888a7 0x114c09e8139127e)) (q (w 0x7c427144538a76 0xcf449f84f30692 0xe041ba83e707d2 0x12843b6845b08b2) (w 0x2341dc47678a76 0x2fc3b7869b0be2 0x27641b383b0811b 0x4e449f834d011a)))) (q (q (q (w 0x13043b3811f027a 0x16443b2853b08a6 0x128438984611126 0xbac3c084670ee6) (w 0x55c05f876f0eea 0xbe43bc877b0ee2 0xbe61f48ac8811b 0x114e0f8834d09c5)) (q (w 0x1d943b3813d127e 0x224c2c8808d09de 0x1c4c25082f90ee2 0x1dd43c084670ee6) (w 0x1dbc29d82eb08c2 0x2af2046c157017e 0x295a389c53b068e 0x12842e447678942))) (q (q (w 0x224c2ba8ae68edb 0x12b4175808d02ae 0x62a046c77505d6 0x2314166415781f2) (w 0x1dce06f817a85d7 0x23405f891f0edd 0x23605f876f0a76 0x169a05fc26b0555)) (q (w 0x10d446b476f8b02 0x170a3bcc4bd0976 0x22cc258477b8afa 0x224e07a818e8f03) (w 0x13da2a1c6bd0a85 0x131450d48b386be 0xb40638014929f 0x27e60f7823c937f))))) (q (q (q (q (w 0x1c5250ac3c70f15 0x2866233879d05e6 0x2b6252cc3d30d9d 0xf143c54a9988ce) (w 0x2b2609788e6957b 0x1b3a56cc1ff0455 0x1e42573c78b0792 0x2c1e3cb8aff878a)) (q (w 0x1b3a584c3c50f2d 0x21c52c4b0b878e 0xf243c54b0d957a 0x2c4650a86ce961f) (w 0x144a589c0530029 0x7fc11d4b15898a 0x2af655e8796962f 0x1e5a564c1311591))) (q (q (w 0xafc54b4a5994b2 0x4942ea4b198856 0x22945654b1b8242 0x49c2e94b1d85c2) (w 0x121c19e4b1f8246 0x2c8e25c8b218916 0x2c96121824703c1 0x1582593c2ef05b1)) (q (w 0xb62204c40907fe 0x20411e4b2985e6 0x2cb626284089657 0xeda1ddc08f0775) (w 0xffc1f54b2f8942 0x2cce14385c29663 0x8fa59ac4bb0f21 0x32c22a4b37842e)))) (q (q (q (w 0x2adc4cd4b3988b6 0x4cc0d7818c956f 0x11842584b3b893e 0x2cfe1ff8a24967b) (w 0x230e25888c30885 0xe1a5a0c27b05a9 0x2d0e289850f073a 0xb5a43cc87911cd)) (q (w 0xd8c0104b45850a 0x14ac5444b478166 0x2d261af833c9513 0x2d2e13d85790ac5) (w 0x2d3616c80c905a9 0xcf243cc0c310f1 0x78c1164b4f868e 0x525a9c61116a3))) (q (q (w 0x8aa5aac0c5004e 0x22941844b578c22 0x2d660628014914b 0x2d6e11f8053166d) (w 0xac25aec3c90dbd 0xc944c44b5f83da 0x7cc27249898646 0x2d860d2870083e7)) (q (w 0xb224a8c53b12a1 0x1a542804b638c42 0x2d960a3818c8d2b 0x15125b3c39f0929) (w 0x169c273856b0bc2 0x21cc11445e18b56 0x2da61b3850290e7 0x2dae014802b09c9))))))) (q (q (q (q (q (q (w 0x2db607d80f91171 0x116a5b7c02f09c9 0x1a0634083ed0802 0x3fe004800f01fd) (w 0x8a416481e3017d 0x2dc630885df017f 0xac415580fb16b1 0x15344a58aec96e7)) (q (w 0x2d265a485a495db 0x2dd629182870b81 0x15845ba83271691 0x169c20485750ac6) (w 0xe742894b758aea 0xf243684b778a1e 0x1eea5bdc7a516f3 0x2dfe3e08b7d878a))) (q (q (w 0x1b2a5c0c3c70dc5 0x1b625c1c06b00ee 0x2e165c1873d00ce 0x1f125c3cb5d0fed) (w 0x2dfc3e24b89878a 0x1cdc0ce86d296ff 0xf143a14b8b8f82 0xf144034b8d8e7a)) (q (w 0x2c1e583878a971f 0x1c7a5c8c591100d 0x16444954b93878a 0x5bc5838b911726) (w 0x2afc1d182870512 0x126c2508a8b1512 0x1ae422784510896 0xc9c5ba8a110a6a)))) (q (q (q (w 0x113e20485630ac2 0x14b435c8a8f1691 0x15841938409089e 0x1e3c2c88804889f) (w 0x2e5647588129693 0x1d225c8cb910f21 0x113c2d34b8d971a 0x1d241e2873c889f)) (q (w 0x2e661e287f2972f 0x1dc39b4b9b901a 0x14e44d04b9d8f76 0x1b9412d87c69343) (w 0x3cc048818e973f 0x2e8e29e823a9743 0x189a5d2c3c50d41 0xf2439e4627894a))) (q (q (w 0x1b4c1e487ba974f 0x7ac07b82b29753 0x1b4c1e387c09757 0x2ebe1e386d2975b) (w 0xd3a019c34d0065 0x13142724bb1953a 0x2ebe5d787ba9767 0xfaa5dac1b10c7d)) (q (w 0x170c2b28bb78802 0x2eee1e387a49773 0x2ef640083c91081 0x1cba4b9c3c712e5) (w 0xf4c3684bbf88ce 0x2e4c3944bc18f5e 0x1fd41e2881a9727 0x2f16298854e9787))))) (q (q (q (q (w 0x175c5e3c68903b9 0x2df65be87c49793 0x2d0a5e5c3c50dc5 0xf1c3704bcd8a72) (w 0x2f461e286fc979f 0x2f4e40083c70dcd 0x1b925eacbbf0e45 0x13c16c4bd787a6)) (q (w 0xb5a5ecc145031a 0x17025aac18d16aa 0x2f645aa4bdb8aea 0x2f66174831296ab) (w 0x137a293c39f0a4d 0x3bc0c34bdd89ce 0x83c5e64bdf8282 0x29be2b58a6e979b))) (q (q (w 0x1fdc5f0cb5d104d 0x2f961e386da97c7 0x2f2c36c4be78fe6 0x2f8e5f18bcb92e6) (w 0x125e19b8339092d 0x12ea5f4cbd50e49 0x13045ee4497892e 0x2d14065856497bb)) (q (w 0x2fae28b8746968b 0x2fb62e085270b85 0x27e25f7c49b07d5 0xb411e49f996d6) (w 0x2d642e38bf1804e 0x12525f9c2b10556 0x266c2d34bf591da 0x279402982d697ef)))) (q (q (q (w 0x85a5fcc28b051e 0x260a5fdc23d009e 0x14bc2a549838a5e 0xbc42e0454b89de) (w 0xf1c3654bfd8b02 0x1cca600c73d17ff 0x16343a54c038b22 0x301e2778acc980b)) (q (w 0x111a604c36b0e81 0x4fc22c4c0b86d6 0x303617d85c288b3 0x291e00d80bb148d) (w 0x8a411582c9059a 0xc1431788690c3e 0xfc1664c0f840e 0x3046434861f0456))) (q (q (w 0x81c1828c0f0c5e 0x30461038c10981f 0x1d02609c20709fd 0x2c1f54c1588ce) (w 0x241a74c17869e 0x15e447c4c19870e 0x158c13b844e9837 0x23e460d84c5183b)) (q (w 0x307e2628b749837 0xcf2610c4f30b55 0x143a611c52109e2 0xeca612cb770a56) (w 0x109c37a43b3876a 0x127c25e43b58f66 0x108c2138702984f 0x1c34212882a9853)))))) (q (q (q (q (q (w 0x10ac37f4c2b9852 0x30ac4088c2d900e 0x30be1b5883c9857 0x30c637e84250fe5) (w 0x24da619c28b0555 0x109438349378a7a 0x10944144c35904a 0x13c11b4c378e16)) (q (w 0x30ee29c85c89873 0x17a61ccc390479 0x5c42e280470746 0x10c425e405f82d6) (w 0x30fe60d874a987b 0x1a9c3634c418b0e 0xb641068b588d4f 0x14f42e44c4385ae))) (q (q (w 0x17e400281e8988b 0x13b4345868d0bfe 0x1d0a002c4cb03f2 0x1a2e44e86cb034e) (w 0x22b244ec5830679 0x122c61e4c4788f2 0x312e069811c9893 0xcf2626c0770f15)) (q (w 0x2b046254c4f8b0a 0x3bc07988e698a3 0x31560dc84ba98a7 0x26fa263c329098d) (w 0x14b454749bf864e 0x315e2978a36951f 0x30b25c5c68b1715 0x3d46294c299852)))) (q (q (q (w 0x11ee2bd847a985b 0x28024fac4a513e9 0x3cc5da4c538942 0x24be19d892e976b) (w 0xf921c4c8dd0711 0x133c2b943e5863e 0xdc618e83708ae7 0x26a255bc52d156d)) (q (w 0x14cc2e449a98012 0x13ae29784ea98b3 0x14342878057070d 0xa161428b4498b7) (w 0x2a22497c49d125d 0x6dc4d44a898a6a 0x216e29a885a9353 0x253a58cc1a51631))) (q (q (w 0x128c5dc494f8a6a 0x2ee612f854e968b 0x219c26289ff069d 0x546004815093ff) (w 0x12c262ec37f165d 0xbdc1884c5f8cfe 0x200c1e386e898c3 0x1b241e3871e98c7)) (q (w 0x142402b821698cb 0x319e04b89930476 0x27325fdcbfb046d 0xa1c1564c6981f2) (w 0x31b601382b098d7 0x318a637c12f02ad 0x2a7427b4c718b6a 0xf1c40044f789be))))) (q (q (q (q (w 0x3e4552815698e7 0x31de25185c898eb 0x62a63cc9bd0d71 0x15c1094c7b81ea) (w 0x1436287850d18fb 0x143e48d8c7d1515 0x137254aca9509d9 0x136c2b14c7d898e)) (q (w 0x32060d68a6c98ff 0x52641c0471351 0x52642cb7303d6 0x1692643c0f901f6) (w 0x23c33b4c89851e 0x12342e14c8b812a 0x169414582ac991b 0x324613b84c6991f))) (q (q (w 0xaaa649c2770555 0x325e13b8c9583da 0x2a925d8cbb109c9 0x3214643890b01f2) (w 0x157c22f490b9312 0x1634403445f898e 0x2a961b584489313 0x140a643c9931761)) (q (w 0x30c0a74c9986d6 0xee1b1803a9937 0xb5a1b1c49b08b5 0x290416b4c9d8186) (w 0x251e17489471483 0x20fc37283c90ffd 0x10142018292993f 0x2e9e5d386ca9943)))) (q (q (q (w 0x2d3416c8055029d 0x328e29f891e969b 0xca41928333154d 0x329624e83b6954f) (w 0x19da4a3c273128d 0x8ea653c949110a 0x32ae2998ca984be 0xb4a656c27305b5)) (q (w 0x1442169c2ef04e6 0xa0416a4caf8a6a 0x2aac01682ac9963 0x9cc1564cb38502) (w 0x169a65bc02d196b 0x31b265cc57f080e 0xd241d94c6d8052 0x32ee21c80fc8693))) (q (q (w 0xb4a65ec1eb047d 0x30c15642d38276 0x144e29c8512997f 0x7ac660c2730555) (w 0x111453785b49987 0x331633886bb14df 0x1d1a663c58d0e7d 0x247a664c74b1836)) (q (w 0x15c6434ccb8a76 0x333617882d6990f 0xd3a667c4ef1565 0xd9c4c94cd19996) (w 0x33560d784bc99a7 0x159266bc8d90609 0x171c4fc4cd9948a 0x9d613a82aa93f3))))))))) (q (q (q (q (q (q (q (q (w 0x1c8a06bc10f01ad 0x13bc2d2410f911e 0x81c34a889899b7 0x33762ba85a48d2b) (w 0x1c8a4bfc20712fd 0x37437f4cdf8252 0x81c3ca40dd81d6 0x4a43884ce18f06)) (q (w 0x1cd406f87a699c7 0x37c3c64ce58dea 0x1b7a06ec0dd0de6 0x223a673c1950332) (w 0xc4a674c22b1112 0xd9c2804ceb85ee 0x33be0338ce899db 0x1ffc678c58d0fe5))) (q (q (w 0x81c0ce8cee99e7 0x33d641c86e50e96 0x54a67bc52f09bd 0xeaa67cc0110026) (w 0x9341844cfb80ee 0xadc0cb830699fb 0x32de65b82b099ff 0x52680c1f909d9)) (q (w 0xb41478bf9193a 0x340e14582ab055a 0x23bc2c685791051 0x1dc3fb4d05900e) (w 0x342603b89449a0f 0x124a1b8c39106e1 0x124e0b5816700ba 0x16ac62b85211581)))) (q (q (q (w 0x92c03388609a17 0x163c2c8880e9a1b 0x309e21c8c269a1f 0x15ac55a4d11836a) (w 0x344e2da84b1156b 0x263e4c7884f0f89 0x304a501ca031141 0x1f4c2184d158a2e)) (q (w 0x2ba68bc7210916 0xc9c4f84d1984ca 0x30e45b94d1b8652 0x32a60428ca89a3b) (w 0x111a0dac1b51161 0x14dc62e42eb85d6 0x22c62c48804888f 0xb844098c8d0e41))) (q (q (w 0x32362c7878c98bb 0x17ec35181dd0b99 0xaf42ce85d10a8a 0x88c28745cd8b0e) (w 0x4a403381789a3f 0x33be1038cee9a43 0x22e2691c46d0c81 0x349e5d08d258262)) (q (w 0x1cfc0998b550315 0x2b2c256899096ab 0x34a635d862f05c2 0x11bc695c46d0ae5) (w 0x34b628b89910b66 0x34be237846d0c85 0x8a2691c46f1a45 0xe542d84b6396c6))))) (q (q (q (q (w 0x7c407b82b09a63 0x16cc2b68bc89a67 0x2f260f684f68adb 0x8a4115801b03d1) (w 0x2cee0428b3a9a6b 0x18e213cc27905ad 0x11bc2368555079e 0x18c435e89910b66)) (q (w 0x261a2aac5170612 0x119c237846d078a 0x18c435e8991079e 0x15c427446398612) (w 0x2a4c2d985450406 0x1b1435e894d09fe 0x280c31786310c66 0x13a628b82e11142))) (q (q (w 0xf922b8c1371171 0x16d41fb8557017a 0x201423389e70886 0xf3c1e287f306fe) (w 0x18bc46083671012 0x59a1fbc6310d7a 0x4fc268455780b2 0x261e09785fc89a3)) (q (w 0x280e2e885ff1a69 0x203a549c4c51a1d 0x34de4088587098a 0x45a69cc08312a1) (w 0xdac4024d3b81ee 0x29ee28a8a7a9a7b 0x1c821cbc3970a39 0x1184233880505f2)))) (q (q (q (w 0xc1c2a1863085f3 0xec61d888b88a3b 0x20142a1c1290e7d 0x116c09e83b09a7f) (w 0x350612f8be48763 0x350e39f807702f1 0x26ba6a2cbb51171 0x167c62f4d478262)) (q (w 0x1b062da89590d82 0x1b042cd8599152d 0xb3453a85028b33 0x158a360c61f0d8a) (w 0x2566405878d1526 0x169a53ac1250b95 0x345c08b4a978872 0x225a6a4c1c102d2))) (q (q (w 0x343c4ac8d4b8af2 0x308c2a649598f1a 0x2034495854e9847 0x353e66d880c9a9b) (w 0x1b1435d83cf1a59 0x353c696c51709fe 0x138a6a7c1ff0fa2 0x85c118800919a2)) (q (w 0x20344958d4d1552 0x1c840e088ac99a3 0x1bfc0948461100a 0x1aec67f82cd1322) (w 0x1a6c36286370bbe 0x201c668851709fe 0x130444b858b1a9e 0x16b43c685630a7a)))))) (q (q (q (q (q (w 0x7fc39f87bd05c2 0x154c3d3895909f2 0x25663c68d0f1a96 0x201423082f90761) (w 0xddc28842f988ce 0x2b8461043778a42 0x2a4c5bb8a4b067a 0x14e43c687d3112e)) (q (w 0x343c3c643b19016 0x315a1d8c3b119a3 0x96436d4d4b8a2a 0x35465348c3c9a9f) (w 0xbe462b839d14b5 0x128439084ef0b5a 0x67c2758467100a 0x11b42338aee85f3))) (q (q (w 0x276469683cf08de 0xe9417c880d1322 0x154c27c88090fa2 0x14f46a0854e94b7) (w 0xf144064aef89de 0x158a577caef1a5b 0x203426085170d26 0x2bbc3f982f914b6)) (q (w 0x18bc31886c50d7a 0x67c18388970b16 0x14f427c878d100e 0x1184504885c85f3) (w 0x230416584450542 0x296e09488570c3e 0xc1c4c88193147d 0xb8452d862f0d76)))) (q (q (q (w 0x5ec21c80dc947f 0x66c0348857143a 0x228436d862f0af2 0x13bc2a7824104be) (w 0x3740bb4a5b8a7a 0xd8c25c811f0872 0x27644c8836708c2 0x18c442b86c50d7a)) (q (w 0x1bfa6a9c3070c5e 0x65c25d84bd1a2e 0x28fc4028d530326 0x28fe44b82e10f1a) (w 0x354e36d8d510e41 0x4a41b5869709f9 0xf6451f849b100a 0x145c2b185650982))) (q (q (w 0x1fcc52d880d0af2 0xb8417c88971996 0x15e466d42f98e7e 0x2246a788588d2f) (w 0xf143f9823f00c2 0x14f42b185a509aa 0xdbc4ec4a3f833e 0x193c1e283cb03ba)) (q (w 0x5dc12b803f0d12 0x1b14184885d02f6 0x1b0c35d86370be2 0x145c51f856b0b66) (w 0x67c14e8697101a 0xb843ab8809100e 0x126c69e4a3f8aa6 0x77425e87f313b2))))) (q (q (q (q (w 0x1a2436281cb1372 0x96412b86bb0db6 0x24ac28b85e10b66 0x10e42d385ab0ad6) (w 0x23a415b86ff147e 0x1d5c404855305f2 0x1cfc3de82e10f1a 0x1e344ac8d0f0762)) (q (w 0x354c40342f98f4e 0x1f4c0c9819f0336 0x22da1d8c1970dfe 0x178608f87210352) (w 0x18943388cd313cd 0x129440285e10596 0x22de275880c8bc3 0x68437f89870e41))) (q (q (w 0x24404586db1172 0x22da4acc193010a 0x296e44b8a3f878a 0x3be077812f030d) (w 0x334e2b48a4b07d5 0x27640ff8cab1019 0x9046a64cab8a06 0x18dc35d88a11322)) (q (w 0x225c655869b0d8a 0x1304262880b06d6 0x1c8404280ef19a6 0x6940d386ff0db6) (w 0x1fcc1708a5b0326 0x127c4038467094a 0x14f463b8805188a 0x119c1708a3e94b7)))) (q (q (q (w 0x20340ff8ca8947f 0x1b142ef8d290592 0xdac65582970d36 0x334c26084c51016) (w 0x1b6c390808501de 0x28fc0c981a70606 0x296c47482b70dfe 0x127c40287f3100e)) (q (w 0x14f46228c77094a 0xbe43de82e10f1a 0xf1c40342f98f4e 0x1e3417c8d0e8607) (w 0x119c4c888b685f3 0x1bfc6938720916f 0x63c0c680c30342 0x1fca52dc9590326))) (q (q (w 0x278406e45e18bc2 0x111433985f110ba 0x32a6094856907b2 0x15ca655cac301b9) (w 0x12c41c783f306aa 0x279c693c4450b6a 0x215c49086bd0cf2 0x3312694c4670bd2)) (q (w 0xa8416586250c3e 0x119c2c58d2910ba 0x1b6a662c1290aa6 0x97412d880d0792) (w 0x1af44908a6e9a7b 0x1c840e3831694df 0x201c65187f31a7a 0x33163e8878d198a))))))) (q (q (q (q (q (q (w 0xb3a655ccab10b9 0xf9427d8d4d84da 0x2a4c1f987771016 0x1114258838f06aa) (w 0x1f4423389e71952 0x162c09485531012 0x34f418a43e58f1a 0x201c65181c70fe6)) (q (w 0x1af449088c707ca 0x32ac42b86790bd2 0x201466282dd0e42 0x96c4ad43e58e7e) (w 0xb340308b169953 0x71c4564b1782f2 0x2f92655c72108f2 0xc5617a83150386))) (q (q (w 0x1fca5f2c25d1a59 0x1fcc5f28721062a 0x311424d84a1100e 0xc563d382f907ca) (w 0xf962f885df162d 0x145428b8c571019 0xd5444b858b0eee 0x119c4f384b106d2)) (q (w 0xda63c688090fa2 0x12ea58bc3d3100d 0xc546874be588f2 0x2b0c37f43158f1a) (w 0x23240be4cc58e42 0x1c826a7c2cd1a7b 0x6546624d539586 0x331612d86db032b)))) (q (q (q (w 0x32ae0948cab1009 0x1cfc662ccc5062d 0xc5618a819305f2 0x31126aac3c90fe5) (w 0x1b6c58b8d57893e 0xc5412e880d04b6 0xf1c3f94d5985f2 0x35762e484a51ab7)) (q (w 0x14cc6afcb171019 0x6dc40386db1aba 0x356418a83170376 0x319c2a642f985f2) (w 0xf1c40687f30a66 0x6dc40386db162e 0x12846ad43158376 0x13c6278854e962f))) (q (q (w 0x45c62580230201 0x2592011c27d0512 0xc2407182b504a2 0x17743178177060e) (w 0x189430f806500c6 0x319e17082cb13a2 0x14f4577876d0fe5 0x2bbe403876d912e)) (q (w 0x225c1458cdb04d1 0x20143908aef038a 0x18bc30f82cb0252 0xbe413582410612) (w 0x1e9c39f87bd05c2 0x2c5c2e44aef8326 0x319c0948805100e 0x1d5c3c6826b0db6))))) (q (q (q (q (w 0x25ca58bc7d11012 0x1b6c58b85330a7e 0xbe40e081bd100e 0x8e24b9c1930f4e) (w 0xb2403081e303fe 0x187c29e817b054a 0x33fc31788570c2e 0x1e3437f80dd056e)) (q (w 0x25cc390423985c2 0x9ac0c98aef0472 0x1e9c39f87bd05f2 0x4a43b688048c2f) (w 0xc24317861f0596 0xbe413582e10482 0x311c403476d8f4e 0x4a440287210eda))) (q (q (w 0xc24317861f0596 0xb8417c826b0482 0x147458e476d8f4e 0x217440681ff053a) (w 0x22469484eb0476 0x2014253812908ce 0x1cfc25482e10fa2 0x2774696423b8b16)) (q (w 0x172411d84a10fe6 0x154c3c68b17112e 0xc1a11dc73f0952 0x147642e862f053a) (w 0x1db417c853d0475 0x1ef439f87a70c2e 0x187c2ee851c8477 0x201409482cb0c4a)))) (q (q (q (w 0x311c390451d8e7e 0x1e3428e823b100e 0x1ef417082f904d6 0x8a11dc6170f4e) (w 0x67c403872111f6 0x1cfc3de82f90476 0x1db411c40238c2e 0x185c01186ff032e)) (q (w 0x1ef417c826b0f4e 0x8e3c68d0f0e7e 0x62c0c6808b16b1 0x28fc2f042399742) (w 0x225c29e8c77100a 0x8ee3de82e104d6 0x1fcc40584a51401 0x31dc4028a3f116e))) (q (q (w 0x18c435e88970a7a 0x8ec37f82b714fa 0x8ee3de82e10f1a 0xbe411d8d57100d) (w 0x2d6211dc0230f4e 0x8e45d0818f0262 0x16941e2892a8473 0x8e425287f3112e)) (q (w 0x1bfc36d80850516 0x1f4c0d281a70e42 0x64c01187bd05f2 0x29a45fb42398476) (w 0x1b6c1458721112e 0x8e4403849f14b6 0x1ef417c87d30476 0x70c18b40238046)))))) (q (q (q (q (q (w 0x19e41b4423984b6 0x17a442b89210d7a 0x203412e89dc8477 0x1b6c44b8c4507a6) (w 0x8e601187210472 0xb7465589b702ed 0x2b0c0e380dd0626 0x8c17c826b0f4e)) (q (w 0x1c8411c88070e7e 0x8e40c98cc48473 0x1b6a11cc0230e7e 0x357a181c7f30606) (w 0x6dc36d831504ba 0x26ac11c80230376 0x204a011c02305f2 0x34c149423985f6))) (q (q (w 0x8c40982390afa 0x8e6011823885f3 0x159218ac575112d 0x10c425f451d950a) (w 0x17a4490851c8b17 0x44c01283608a3b 0x1c822f0c28d022e 0x13bc66e42f985f2)) (q (w 0x1db629f8b988c2f 0x2014094851d10b9 0xc542e184610906 0x8c40987a70472) (w 0x1c8417c873f01ba 0x6f401b80b08473 0x70425d42f98db6 0x116c4024315891a)))) (q (q (q (w 0x1dea28ec11f0252 0x8e466848b785f6 0x26ae0e584be92e7 0x2cca4dbc5751819) (w 0x204c66888970aea 0x203a4b9c02312e6 0x1e9c135826f0472 0xe3c4b142398f1a)) (q (w 0x39c0218a3f87e6 0x28ac22284b101c6 0x19c433f885d111e 0x4a416586250bba) (w 0x12344028351100e 0x20243e884830cba 0x118439f87d30eae 0x28fa52dc78d0e42))) (q (q (w 0x12c407180e70082 0x5e41678a2b088a 0x187c460867f02ee 0x4a4317863510ae) (w 0xb3c4628a2a947f 0x39c2e580410086 0x4a40bb817901c6 0x12c41ef842c8083)) (q (w 0x215c4908679088a 0x23fc40780410bd2 0x10ec2e881e10c8e 0x1f4447482b9056a) (w 0x40c3c687571012 0x10e3de812906a2 0x1842e8825505f1 0x20243e881790082))))) (q (q (q (q (w 0x10612081290eae 0x82c12a836b07ad 0x18140f082570cb2 0xe3c32086430bf2) (w 0x1114258804507e6 0x248433c82cf1456 0x1042f48857118e 0x4a451f80430616)) (q (w 0x12344028351100e 0xb7c39084830cba 0x1d5c40487d114b6 0x1ef4111878d0fa6) (w 0x2bca020c4610e7e 0xa9425882df07e6 0x33fc185838f088a 0x28fc49085d90cf2))) (q (q (w 0x1afc2f485eb10ae 0xd44403812910ba 0x120c32e848d100a 0x1f4c3ab88090fa2) (w 0x37439082b708c2 0x8e44b980410dfe 0x8c409878d0f4e 0x23a2020c73f0f7a)) (q (w 0x23ec47f40439202 0x204c0cb86ff112e 0x1040cf88070046 0x1e34687873f0f7a) (w 0x11602888b88083 0x170a071c0d9030d 0x185c68740e78aea 0x8c409878d112e)))) (q (q (q (w 0xc1c14b82ca8417 0x95e0738d0e8473 0x201c1e2820b1019 0x3114252849f0fe6) (w 0xbdc40940418082 0x95c105c0410046 0x8c40988970f1a 0x201c6038ca884af)) (q (w 0xa941058310854b 0x8c4098041112e 0x235c21a876e8083 0x8c40980410fa6) (w 0x3452011c257112e 0x10612682e10aaa 0x336c2b58d4b0b65 0xb2212bc80d0417))) (q (q (w 0x7fc152c229053e 0x202c29a8a93184a 0x1af412b85410082 0x18c4434861f0d8a) (w 0x1f441208acb0c5e 0xb843b8878d1012 0x1ef439f819f1026 0x20344958ad4856b)) (q (w 0x1fcc03b89688573 0x201448d8c5303fe 0x16d42d984670a2a 0x202c549844f0ad6) (w 0x343c36286bd0082 0x934565862f0c62 0x67c44b82b50572 0x1e3440487d1100e)))))))) (q (q (q (q (q (q (q (w 0x204c3de82e10ee2 0x1dc3f942b58e7e 0xf7e170825685f3 0x202c29a8a931849) (w 0x150415281ff040e 0x21a430f86bd07be 0x1e34565862f0c62 0x90440982e10ee2)) (q (w 0x10e4526880c87bf 0x10b61b5897e87e7 0x9922aac80b0a2e 0x65c37f83f30a82) (w 0x225c39f87bd07be 0xf7e01187a7056a 0x246c22785150d25 0x81c4058a930bb3))) (q (q (w 0x187c35e82a503fe 0x2b2c317863110d2 0x1e3468782b9049a 0x122c25f460585c2) (w 0x16ac2bb84f3067a 0x10e43e98a93089e 0xfcc2aa878d1a1e 0x127440287f30252)) (q (w 0xec437f87210936 0xf7c3028193032e 0x225c39f87bd05c2 0x1e9c15a87711026) (w 0x4bc69242b58046 0x1bfc36d89f5176a 0x12940d281a70e42 0x90412682b887bf)))) (q (q (q (w 0x20344958d0a87e7 0x29ec2d945558fa6 0x21a430f86bd054a 0x1816170862f0c62) (w 0x1294043871310f9 0x1b6c2aa8b990a6a 0x2b2c0d281a70dfe 0x343c54987d30c0a)) (q (w 0x113c2b5857707e6 0x1dc44098d0f1526 0x187c15246058f1a 0xa6c5b1464790d2) (w 0x191c31788a1052e 0x202c10383f305c2 0x1e9c40388970c0a 0x204c01187710f1a))) (q (q (w 0x12f2302c2b50f7a 0x14b40dc8a3315da 0x934125880d0db6 0x1a4e24f87d30482) (w 0xcf235fc8731141 0x21f62a6894b073e 0x1a1c28d81dd1825 0x9b42e585d30ba2)) (q (w 0x1b1460882c904de 0x18bc0f381e50c3e 0x81c17088a10d7e 0x1afe2bc844e84db) (w 0xb24137880f098a 0x18bc30f82e10f1a 0x13142ec426f9142 0x1af413781ff1a1e))))) (q (q (q (q (w 0xb843c688a10c62 0xadc68886fe84df 0x1e34349826f0bb3 0x2d1c2a8426f9026) (w 0x266c21c839f0742 0x1b6c0dc84bd0976 0x904126824b101a 0x9b2349c49f0fa6)) (q (w 0x9bc40586930bb2 0x1ef415a8605112e 0x1e343ab88090fa2 0x1e9c40980230ee2) (w 0x9be14c817a84db 0x1afa14cc2071015 0x16ca15ac78d1526 0xae22eccc131536))) (q (q (w 0x176428b880d04c2 0xa840bd819d0db6 0x1af42ee82c904d6 0x182c30788c71302) (w 0x345415c45d99026 0x188c344897703ba 0xa7c6a782c91636 0x8bc12081e70546)) (q (w 0x1d5c3e885d90456 0x2f122ecc5531026 0xdba302c80d1256 0x119c1b7c6870c76) (w 0x14044c881dd0722 0x187c4bb86bb1a2a 0x9244d682c90c46 0x9043028517048a)))) (q (q (q (w 0x1fcc3ab88090fa2 0x119c1b781dc848b 0x16dc60985010732 0x88635d851b0442) (w 0x145c2a283cf1529 0x1d5c4048261101a 0x34545ee85448493 0x88412486050a2e)) (q (w 0x78c0f2862312ee 0x154c2ca8229054a 0x191c35187f30a76 0x7745b48b2e8443) (w 0x4a458d88050d12 0x182c4638981059a 0x1b6c29d82450442 0x1c403b80670fe6))) (q (q (w 0x202c2ec806100da 0x1dc43ab87d1056a 0x9b43d388130046 0x29d2110c78d0aa6) (w 0x34f416742458242 0xa7c0f285d1048a 0x5f20f3c1e70546 0x15120bec2c50542)) (q (w 0x278437f42a58a2e 0x8bc30785dd10c6 0x1d5c40487d103ce 0xb8c16e878d0ee2) (w 0x90418742c58e42 0x3454302436f8452 0x188c4a689770492 0x17ec12281dd059e)))))) (q (q (q (q (q (w 0xa7c0f282250ba2 0x16543ab88090fa2 0x1b6c03b87f300e2 0x98430241e580ce) (w 0x2c6c6a64225901a 0x77434386890ba6 0x231c4c082251a2a 0x70c0f2836f0c16)) (q (w 0x1dc03387f30db6 0x202c162806d00e2 0xb741718721056a 0x1e343ab87d10442) (w 0x1e9c40980230ee2 0x2aca0f2c55304da 0x15dc5bb833d09e6 0x886549844f0a6a))) (q (q (w 0x7940ff82071016 0x1dc43c687a70fa6 0x225c68788070046 0x8ba0f2c73f0f1a) (w 0x353c31182a30c1a 0x5f41674225859a 0x182c30788c70bba 0x89417181e7045e)) (q (w 0x12ec1cd899a82fb 0x14ec0e789b9076e 0x19c3f986db093a 0x1f440be806100ee) (w 0x1e343e987571012 0x8820bec73f1956 0x81c405878d0fa6 0x1dc444b817d03fe)))) (q (q (q (w 0x8c13681e51026 0x5f63c68d0f0f4e 0x1c820f2ca6d0e41 0x14ec5cd41ad835a) (w 0x792110ca5103cf 0x5f6136817d035a 0x38a0d6c4670b69 0x266c25e40e380c2)) (q (w 0x896456847503cb 0x79625d848b03c9 0x904126854b1019 0x81c27f82290a2a) (w 0x92626084c51016 0x9b6323862f0609 0x252c1ff85250679 0x20342978a1d0a96))) (q (q (w 0x81c1368241049a 0x24642b28a931016 0x15d43e9826b052e 0x1e345498b74852f) (w 0x28743028abe856b 0x934406892b0a5e 0x25dc11482490482 0x81c16486230c1a)) (q (w 0x1f4c14b82b51016 0x1bfa124c5750f1a 0x29f450e854b15e2 0x904126862f101a) (w 0x81c164826d0c3e 0xa5c15a829b1016 0x1e9c3e985750492 0x5f401187710f1a))))) (q (q (q (q (w 0x225c3c68d0f100e 0x317c34c426d8f7a 0x202c37f8c13034a 0x1304262841b1582) (w 0x120c27986b90b46 0x1184247865d0922 0x15d45ed80e70a2a 0xb7468788070fa6)) (q (w 0x1ef413688970e42 0x8c3b8878d0f4e 0x149c5ed426d82fa 0x15d460382f70b86) (w 0xcec4de8a6a852f 0x23b42e142c58672 0x307c14b42e389e6 0x343c44b817d04da))) (q (q (w 0x1b42e9426d8f1a 0x15ec2e1429780e2 0x2f6c29380e686df 0xd5c2764391983e) (w 0xe6610d821f0a8a 0x266a1cdc0dd0e7d 0x287c28e85a7073a 0x1c84402848d0936)) (q (w 0x11d62ba87d30252 0x39c27fc48d0e41 0xa7c124451d85ba 0x1bfa124c51d0f1a) (w 0x1ef43c682b70086 0x33fc48086fe8087 0x924165861f0c5e 0x1ef43c684750a3a)))) (q (q (q (w 0x1e343d38d0f0e7e 0x9b40be80230ee2 0xa643234249912e 0x1e34182862f056a) (w 0x5f43d3851d0086 0x225c13682490d26 0x8e01187710f7a 0x1f4c39081af03c9)) (q (w 0x8c6874043893e 0xbdc07340238f1a 0x1f4c47f899b0912 0x8c44b826d02fa) (w 0x8aa011c78d1a1e 0x4a4537417d9112 0x7fc58e424988ce 0x27e449b82450482))) (q (q (w 0x1f445d88b6b002e 0x8c0f687a70eae 0x1cc58d42458a7a 0x1172039c17702f6) (w 0x24dc00b8461008a 0xb2c0ff811f1636 0x9ac141855f114e 0x91403980d90566)) (q (w 0x1fcc1e08d2f11e6 0x11b44028c450942 0x16640f6846708de 0xc1c31788570c3e) (w 0x1d5c40487d1033e 0x20443d382e1100e 0x14fc5cd40178046 0x256444940458a66))))))) (q (q (q (q (q (q (w 0x2c642cc86ff0326 0x14f463b880508ce 0x20443d382e1100e 0x1ce00b873f0046) (w 0x1bfc122c0f516bd 0x128c40284671632 0x201c00b873f00e6 0x8c40887a705c2)) (q (w 0x202c020880c802f 0x20243e88a1114a2 0x1b1400b87710f4e 0xb840cf83070c5e) (w 0x10640387a71026 0x8bc1d5820706e5 0x2c6c325801d003e 0x5ec69788f3024a))) (q (q (w 0x1fcc03b83c102f2 0x11bc23688050942 0x1944020859908ce 0xc1c317885710d2) (w 0x1d5c40487d1033e 0x20443d382e1100e 0x7e40980170ee2 0x303c1268a511019)) (q (w 0x1d5c3e88a111016 0x154c3d382e1052a 0x10600b87710046 0x61c4fb807f1171) (w 0x18941b386ae80e7 0x47c09882cb1426 0xab4135828300e6 0x8c07a87a71a6e)))) (q (q (q (w 0x1cc14182ac8533 0x81c1b582eb023e 0x1c8436d82991016 0x3d42cc8193034e) (w 0x20142338b190dfe 0x171c25284a30fe6 0x1dc400f873f0082 0xb844038023002e)) (q (w 0x5e40887a71026 0x5c00fc587101d 0x13145d840179022 0x15c02889368083) (w 0x2ec409e855f08ba 0x2d7c64a80f716b2 0x201439084a103da 0x171c2cc846108ce))) (q (q (w 0x1e9c17087d3188a 0x8c40882bf0dfe 0xa66403873f033e 0x201c110c2210b91) (w 0xf046918b24853f 0xab2159c62f1596 0x5ec06c830584ee 0x1fcc03b82b310ae)) (q (w 0x119c402829f0942 0x67c14c87710b32 0x1d5c40487d10e7e 0x1e9c40982e1100e) (w 0xa660118811002e 0x1c8409a81a91169 0x22e214fc467100a 0x1b6c03f82b3809a))))) (q (q (q (q (w 0x64c0d388b5031e 0x201c14a829f0b32 0x8c07a87a705c2 0x4c40f888b8853f) (w 0x69c39086db00e6 0x201423385990326 0x3d4158829f0946 0x201c0118299144e)) (q (w 0x1bfc3d3881305c2 0x5e4088017057e 0x1ce40785871021 0x5e4088017003d) (w 0x92609488df0491 0xa6631786310c3e 0x1a0c3618d271455 0x2b2c12083e50ce6))) (q (q (w 0x201423381290532 0x1f4429f89150942 0x16543d3881305c2 0x201c0cf8553002e) (w 0x17242998d2c853f 0xf9614f87f3100e 0x145436d825f0a99 0xf142db880d078e)) (q (w 0x16ca23ac6310d7a 0xf042a685150ae6 0x11b423785950fa2 0x18c435e85531a82) (w 0x149e2e38d2d08ea 0x9042a5c5410571 0x1fcc1f285271596 0x204c1708017053e)))) (q (q (q (w 0x34b43d38807033e 0x201c39f829f0fe6 0xf962338ae4853f 0x18c435e854104ad) (w 0x1e9c17082410612 0x5c39f8807033e 0x5c2a082b91026 0x304431c85008a4f)) (q (w 0x18bc36282070a2e 0x1766170824d0612 0x20342ec8a011015 0x204c40487d10a4e) (w 0x201c39f819f0f4e 0x2b2a293c29f0ee2 0x1284402829907e6 0x1e9c40982e10a4e))) (q (q (w 0x201c39f819f002e 0x164a14cc29f0ee2 0x8b4090801d000e 0x81442b886902f2) (w 0xc244b488590c5e 0x1dc3ab87d10482 0xa7c3b882990fe6 0x16542a9873f033e)) (q (w 0x201c40982e1002e 0x763d38023052a 0x3644348b510561 0x48618488590c5e) (w 0x34b400e854b002d 0x7640382990fe6 0x15ca102c2070591 0x16dc2da839507f2)))))) (q (q (q (q (q (w 0x2a6431883550d7a 0xa6623382e10612 0x201c63b83e51009 0x7400b87a71026) (w 0xb2405d8612853f 0x14bc14f4395859a 0xc1607a8304853f 0xa7c1f2c1a50dfe)) (q (w 0xa7e011801d100e 0x1fcc1f9c4a50b91 0x203400e8807078a 0x4c464243f9853e) (w 0x20343b688068a4f 0x2e622a5c3f9053e 0x14de2ec880b0a6e 0x1f441fc854b0ee2))) (q (q (w 0x1e9c40988071012 0x741f2829f101a 0x95a00ec023100e 0xa7e18486310d7a) (w 0x1e9c40982e10482 0xae42a083e5802e 0x24da1fcc541002e 0xb242a5c06103fe)) (q (w 0xaac06c826b10b2 0x18bc30f81ed16be 0x1e9c40982e10612 0x2fc445c45fb8046) (w 0x7b45af8c3904ea 0x1dc42fd82410c0b 0xe0c48545fb8046 0xc2423a87f31326)))) (q (q (q (w 0x201423387a705c2 0x204c403802318ee 0x9040f68d1c88eb 0x1f4c2fd873f08ea) (w 0x18f223ac7710046 0x18cc4a6854509ce 0x8c3d382e10612 0x145c00e84c70ee2)) (q (w 0x203440984751016 0x2fc45ac43f987f2 0x7b45af82ab1872 0x8c302877088eb) (w 0x1ef21fcc3f90482 0x25bc2d943e587ca 0x5c1f282b88bf7 0xf2c4f543e58f7a))) (q (q (w 0xb2c038806d0172 0x223c42e8a2b078a 0x187c42b84670252 0x934184862f1182) (w 0x314c17c460585c2 0x1e9c40982e10242 0x13e430288050046 0x1d5c3d388071026)) (q (w 0x1ef41fc83e5049a 0xb8414f42f98e7e 0xae612082b8853f 0x1e9c00b8813053e) (w 0x1f4417c880b0bb2 0x204c40387a71012 0xeda14fc7bd07f2 0xfdc36d84a5010e))))) (q (w 0xf141e583d30fe6 0x2b94406824d0612 0xb8463b880508ce 0x5c40983f9100e) (w 0x878f4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(11,9298276029014987161665),(14,9298253511016850309185),(15,16241336406),(16,7379490350989369811084),(17,12483739734),(25,7637699726526800527495),(29,128103306305670),(32,8966189605740598313094),(33,136904298455126),(34,131403384365142),(47,76472675504782428916056208),(57,16644980822),(67,5111756550611577669306992837533728),(70,1425454),(76,589326561720673477681269047430),(95,777517625322378296533493080106),(107,8006841779632104186002),(110,100065758928919),(113,720663361888641039),(115,1139547611231649980),(119,5903674262249740066958),(127,100065759912075),(135,86446239585456102966550542),(144,453105701636843405805099409422),(168,981886983818403975),(171,8191178615430451511443),(190,1292559484488859662),(191,27808651527870649867649046),(202,869242009297346577),(214,14020088509750865256508),(218,1013431975439229081),(238,23757471843),(240,1819509227992186914),(242,9187491980682326179997),(243,131957435146326),(244,1324087979945549830),(249,8781668101465398689926),(258,11585037196439035723823),(261,1711504763772706876),(272,14898962518),(274,9187491980684004180128),(284,792376528217830102324822147098),(285,47689746056851189699685453314801270810),(290,100617059295385),(292,8458542304514273450104985848602655),(299,14020646961053468115004),(310,123157786050646),(311,86440299278989811010232334),(312,1378164161762451474),(314,12282282131),(316,103366643630227),(322,1099011912359174291),(331,122406174417886809864421391),(332,20771621605571397480369911150154219552),(335,623993719151104867400573173792),(338,13577366650333239771184),(345,698138216188919894),(346,9335174031210683220054),(348,136896714555441),(354,626472924476872042156522119362),(361,842273747042017419),(369,76473745668180419538337980),(373,27808651491857247890653210),(385,123159127916630),(386,133602944999577),(394,1139534415682314393),(408,14794739153262386675778),(418,1468216364308684806),(420,932356187030143111),(423,113263121064070),(425,1914073277308387342),(432,119306676412550),(433,1013430877135913114),(436,4237620762786245604013287165601483000146821146),(439,1139544311153205436),(440,262473514905463726972644950026),(441,12175328519691929477130),(443,8892402629445827535018),(451,981897982156300426),(452,70730351792736862400528588),(453,1053962173263995018),(456,1139547611231813820),(458,6368958896100940945218756199923752),(459,2515288693821595332952751874785324),(460,111234457600773036735569960),(461,819742003801276439),(472,999846400638591007),(473,113813011087502),(474,9150422813659485626426),(477,71939277553795349765021835),(490,66498779238544706291056793),(495,7637668172188592119841),(497,2028466291749516060052333485178886),(501,119860996235410),(502,133055135768722),(503,133055538421906),(505,15973605535),(508,623993719151077790820986109984),(516,133605831155925),(518,12281339927),(534,267427390608980069483643527194),(536,1013429226861772953),(544,13355924648406880313355),(547,129207314800782),(551,9187577560622870315190),(553,1071984268556034183),(556,8191345281055680061597),(559,70730536269184798213693594),(568,247617025508246573941046968386),(569,1013431426891710658),(570,1071963376224436399),(573,1139544312226996437),(585,41875225666782005104206695762565955729),(587,76170628670473784838586524),(603,1121530462735163553),(609,932347939015483531),(611,16242262243),(616,71032583247640519492722845),(628,1393961290351269586469455073771754191682142242),(629,75264524164654729448095776),(630,1621361843598065704),(632,132507124703408),(635,1117024664956977318),(639,139103322218582),(646,8781713157805590397102),(647,1094504467595215022),(649,1058470170803429546),(654,9335174031210011344957),(659,58639654547857849170747538),(667,325330714256011212921620343559855534366752),(673,711618774675447835),(676,9298244511517399384267),(677,100617058344975),(682,1121525510100090966),(683,56825417187140972093513867),(694,63140865400598094615720154376354201634),(696,6899789433930282745942),(697,36272091640008665385730114),(709,8302025737250526199961),(713,1801505829296980022),(716,37783396411922745173442592),(741,14351864145614343323654),(742,164715443125939864841309377263715427368994),(743,14499438098204019736582),(744,1747451633954258978),(745,14942159955973048975366),(746,15089733908562725388294),(747,1842027226129039394),(748,20771479611373918284407259527203119136),(749,3023169),(750,3514655),(751,3547451),(752,6973621448971180490896),(755,3023135),(759,297135834677153674679864803352),(760,3547423),(761,1769969632091111458),(762,1787984030600593442),(763,1805998429110075426),(764,14499591248083033849922),(765,940906369614143700985382338620),(766,8191075032088930623635),(767,3186983),(769,10883876259756947619846),(771,3318087),(772,750248187656341085507639566350),(774,3481903),(776,3547439),(777,34458075451054093767082002),(779,139104933011697),(780,3121439),(783,3383611),(784,2580783),(787,932333094467453063),(790,124804368777350),(795,3547457),(798,1071984269831102639),(799,8191075032088662122631),(800,14942313105852063088706),(801,15052993570294320398402),(806,80273610948675),(810,3481935),(811,3514703),(813,80273610948709),(814,1139532215182966941),(815,3383639),(816,3449175),(819,1058442130840871051),(820,12802603372845937917984),(821,1080970025119252624),(824,3514715),(826,1139547611231568050),(827,711649014735487006),(831,3514721),(832,599230082477696399194557923467),(834,1089951383434608754),(837,1008893187613794337),(841,75263934021963459538067503),(842,32644945066125572801159182),(843,16712098033),(848,1080944184179867760),(850,132507124957233),(851,1080947483117101080),(852,32342381650910976496230442),(854,12953550881),(856,1116972981198831736),(857,1053922586415644778),(858,16913465468),(859,657604719695413264),(860,1099011914909565140),(862,3416445),(864,8377184878184582828580199610146858),(866,3383659),(870,15772426447),(905,136904365957321),(920,1071980970021150855),(936,139104932790485),(947,1794255),(951,16980582616),(953,10551929440923711381518),(955,517249969341432039186687935647780430217282),(956,9335174021314206253216),(957,139104530170044),(960,37782916796576830268604448),(1061,8264925050529462878257),(1062,13429788191944845393964),(1063,864786795631353905),(1064,1117015866715603057),(1065,1117024664017289336),(1066,11142049619144025038865),(1067,3383583),(1068,19647258394216945615552526),(1069,73450951463258936370118850),(1070,10551947470165694996502),(1071,5801383230797183359292692140400662),(1072,19647110820264355939139598),(1074,8264979067335235330075),(1075,133606435258566),(1076,3383599),(1077,2892063),(1078,1071978770998050831),(1079,2892091),(1080,247613398103517356856353030178),(1081,1445681871819456550),(1082,10551929453568162258958),(1083,34156139382775536758947882),(1084,589326561720601409641400811574),(1085,8781650099164000411787),(1086,72846562277375322411778224),(1087,16712081497),(1088,1022595298862544476828044877838),(1089,1116971880479072353),(1090,100617059246215),(1091,11806425149669892284448),(1092,2482463),(1093,100617260572819),(1094,1288114707726852118),(1095,10551947470165694996494),(1096,86441775180659589822799886),(1097,8191178615430451503246),(1098,16644489303),(1099,2031798),(1100,11142315338119512449038),(1101,747772005199160331514836926478),(1102,1121531011081502914),(1103,8965991420966902775942),(1105,13577348635934796931113),(1106,19647258443765338347929626),(1108,725165861937872960),(1109,139104396075209),(1110,123709823869088),(1111,851266649557827642),(1112,14630723674),(1113,136355549880537),(1114,67101286662872519668318262),(1115,139104530170013),(1116,80273610948694),(1117,3121473),(1118,2892097),(1119,986394981559394438),(1120,3383643),(1121,29319845736440270149992480),(1123,3416379),(1124,2580767),(1125,707150362641645626),(1126,981864992377716826),(1127,1134987379708313724),(1128,864771402066083904),(1129,1008886590141939808),(1130,837749804301860922),(1131,1139534415615557826),(1132,1445681871819423758),(1133,878304192523108507),(1134,122060556427459),(1136,12886392896),(1137,10603651102),(1138,12215107614),(1139,819735405792378934),(1141,138550679928919),(1142,1139532216458084546),(1143,16644833376),(1144,8191286701821508403339),(1145,14315123807345938333762),(1146,15973752991),(1147,16644522042),(1148,16644292638),(1149,123709622239385),(1150,8191196629828960985235),(1151,139104933011672),(1153,16712098008),(1154,103366643826827),(1155,8191196639724632793227),(1156,29319845722916825407553568),(1158,136355683762240),(1159,16241918016),(1160,133055940132951),(1161,16242180192),(1163,132504104698031),(1164,1139547611231699122),(1165,133606502391978),(1166,19647258394225192422604814),(1167,15973753039),(1168,3416411),(1169,76473745654665222811222210),(1170,1135044010932404336),(1171,1139547611231748312),(1172,2744607),(1173,136904834941014),(1174,136904298733721),(1175,8781663602815117344928),(1176,12685074598),(1177,12685074607),(1178,127556637876399),(1179,100617059385486),(1180,999912929012080779),(1181,1134992872366907451),(1182,15973507238),(1183,783706608773414958),(1184,927821796849270862),(1185,1013397337668722827),(1186,14508844000472858901004302),(1187,1053948428227633326),(1188,102816619372691),(1190,3481969),(1191,9150679567226556186822),(1192,122059683381383),(1193,11806208971939372072977),(1194,2974017),(1195,1634842402890383392),(1197,131951059804246),(1198,8781650092012610896007),(1199,1445688469694595098),(1200,19647258443769736931311642),(1201,2028448957264014187361744988487686),(1202,247607956756593337525648572422),(1203,132507124990001),(1204,19647258394225192691040270),(1205,9150422825756194070571),(1206,1071985919098314891),(1208,1071985919098216587),(1210,1080950778497318929),(1211,3481963),(1212,2974011),(1213,16980476124),(1214,13355929156954310008879),(1216,3416427),(1217,16175169737),(1218,122060489121946),(1219,8191075032089131950227),(1220,15033327712),(1221,1139547609688088764),(1222,1080959577744744497),(1223,8855301942176215605295),(1224,14020088508102268911676),(1226,16711876713),(1227,864770300876283968),(1228,1013431976714297501),(1229,1121520016837673154),(1230,100616455241779),(1231,995411529817456834),(1232,1058442130840731787),(1233,119310837670039),(1234,684627416971264024),(1235,60452194623461913275760774),(1236,60453412140099823989784715),(1237,1013430876934185105),(1239,8191075032088930558091),(1240,16712106089),(1241,1094477526070542490),(1242,16039886934),(1243,1139547611231649949),(1245,133603213631638),(1246,133605831188693),(1247,116009685147786),(1248,12986944727638752886809),(1249,1139544861244612796),(1250,6715398548333900587023),(1251,1292586425544015904),(1252,10551929440923711389721),(1253,1094498968359362743),(1254,12282151059),(1255,18136064199188913963876366),(1256,309504657042854804172140847118),(1257,1013431976714576017),(1258,1292566082363932698),(1259,1135044011470176477),(1260,13356005721448725102666),(1261,136905372844208),(1262,136905372721328),(1263,12986944727638752886807),(1264,106115489833113),(1265,131406740815905),(1266,16443203754),(1267,12765709902292852490266),(1268,29319845736440270149648410),(1270,8191070525190499868814),(1271,8191286701271349903505),(1272,16309305554),(1273,136905506963639),(1275,5866758253904959512715),(1277,106115422724249),(1278,139101174210713),(1279,8966189605742343471304),(1281,6125535304632931208008994249834530),(1282,1013431976445812881),(1283,1589788262728417302),(1284,123709958094881),(1285,16712007769),(1286,16309379282),(1287,116010759110803),(1288,1925342),(1289,71939757254709658328088714),(1290,927841585306451985),(1291,8781695138457936527554),(1292,57128644878783260614418486),(1293,9150666055327558467782),(1294,136905574195416),(1295,1139547611231781084),(1296,11584965138294637936671),(1297,1090000317541212365),(1298,119860996235415),(1299,133602944999571),(1300,136905506832567),(1302,16175161566),(1303,136905573965977),(1304,76473561182725834091962572),(1305,123709958037664),(1306,123709823844559),(1307,136905372844268),(1308,1076448282543308939),(1309,10551893412126692425745),(1310,12282380423),(1312,8633923006042299809963),(1313,8633918497494601515146),(1314,1053958323832209555),(1315,2312358119223856406878364540985354),(1316,12282150951),(1317,133605831123122),(1318,16712081624),(1319,23879015370781403396653070),(1320,1974494),(1321,9335151511563212128460),(1322,8670924591577570017474),(1323,1818831),(1324,1080963975791517750),(1326,1292583126337929242),(1327,846779546229530781),(1328,8296213655892576140887563882840074),(1329,123617277192009961460531234),(1330,1071978770997559371),(1331,1121529914053034197),(1332,1013431975707648145),(1333,626472924366164548418442690754),(1334,12953321629),(1336,128108339847346),(1337,1121530462869053618),(1339,133605831098485),(1340,9335115460773275992221),(1343,14020088509751939129436),(1344,1085498367248244934),(1345,134702792401050),(1347,1085498367919333575),(1348,9298253519816232632522),(1349,133606502392010),(1350,139104530219186),(1351,1085496717980950733),(1352,132504104468625),(1353,15772442679),(1354,36271648855093902355791906),(1355,136905574064281),(1356,309514329630174497402702397472),(1358,130857051955366),(1359,986391685037965469),(1360,846779545692643467),(1361,8929224051753676865738),(1362,12765628834200420999194),(1363,1135039063466533059),(1364,138554640253129),(1365,133603213631654),(1366,995415927595483293),(1367,76171182144862937690120394),(1368,16175030431),(1369,1071984269831094446),(1370,16711065689),(1371,75264524660127665011499202),(1372,1085496717980852429),(1373,9187564044324886380738),(1374,1080977172481187894),(1375,8781695138458674774210),(1376,1121515617918664857),(1377,12953297049),(1378,136905372664009),(1379,11806479192865622130720),(1380,6715331001493094449206),(1381,11806479192865622065184),(1382,16980582632),(1383,139104932823227),(1384,103366643867802),(1385,102816619405466),(1387,128108339847318),(1388,1360181098931675150),(1389,720663361621180443),(1390,1094498968963268755),(1391,76473745663678469178458306),(1392,133606435135689),(1393,136905573990601),(1394,616566986125964337928605229088),(1395,927841588461051958),(1396,1094478076094898330),(1397,136905506832571),(1402,1103497920874348738),(1403,67103463572353292891824282),(1404,10551947470165627813902),(1405,1288112508703596558),(1406,106115489833105),(1407,1008906379673067574),(1408,75264598438093461590319316),(1409,869298093987979421),(1410,1094477525197996179),(1411,1080987069697146934),(1412,1080963972637253686),(1413,819734303528837174),(1414,6715330993793694179382),(1415,927841586380193809),(1416,927841588460920886),(1417,873792346357121158),(1418,1094505567106973866),(1420,4464548965583463874585),(1421,123615100291544634567647238),(1422,37781330205425513064038426),(1423,122407096840658888262115334),(1424,1013431425616593053),(1425,8302034751047253639325),(1426,14905419607257471377442),(1427,102815746990234),(1428,1139513521471725722),(1429,8781442908838572466311),(1430,133606435135701),(1431,1071977121730609294),(1432,119861331779730),(1433,139104597278899),(1434,8191345260711358758966),(1435,71939720181062681064751242),(1436,999920078253801619),(1437,8301877102517555536017),(1438,1585388571379564576),(1439,119861331779735),(1440,133603280773290),(1441,71939757254718455763255434),(1442,626471413319520937384399331474),(1444,14631223386),(1445,136905506963643),(1446,65893947393870761792094364),(1447,954876934147858626),(1449,1950150451093954574),(1450,549704017281778184386761113630),(1451,1950085030084952078),(1452,873796744135131270),(1453,71939720181062681064857742),(1454,1008885488952279119),(1455,12282355862),(1456,8043465016613079097377),(1458,8191340745017036750987),(1459,8744765618765524795548),(1461,130857051480199),(1462,824246153117778006),(1463,1071980967269425287),(1464,130872971751863002314694698),(1465,873798944165191818),(1467,1071985919098724522),(1468,837748703112060986),(1469,927843787484307514),(1470,1080977173152276544),(1471,1080987069697228864),(1472,1080943082923106383),(1473,711647911263723535),(1474,927828394320977935),(1475,1008919575893254240),(1476,1080969470195392576),(1477,1008911880251637793),(1478,1080987069696950302),(1479,123152886317135),(1480,15033876576),(1481,131955221037153),(1482,16912924796),(1483,1080977170870575134),(1484,113257281757270),(1485,131955220553814),(1486,7600923336362504347663),(1487,8929021365024385925136),(1489,96768768688270),(1490,8855094756801476567119),(1491,927828394321518622),(1492,927847086019190848),(1493,824256600088977543),(1494,1008911879311581248),(1495,927847086019059776),(1496,1071980969953902726),(1497,1094505567106941094),(1498,999886538719502471),(1499,121510666330258),(1500,1085498367650685073),(1501,927843784329740305),(1502,1117024662808625169),(1503,1134992874514653275),(1504,1080966174814773306),(1505,1080983771161567322),(1506,132506722099376),(1507,27381350499),(1508,9150666055327558328495),(1509,131955220938849),(1510,71032730812578761746538634),(1511,1053921484756230223),(1512,927825093706129432),(1513,1117005966950203489),(1514,1135026963334570077),(1515,1089950282312196193),(1516,12953542816),(1517,1139547611231781052),(1519,6899802946929194852494),(1520,1080987065535692879),(1521,131956429406352),(1522,1013431976647196829),(1523,113259362132054),(1524,1135030266030686301),(1525,8633787863964255625246),(1526,1139544862251368636),(1527,1013432525933666450),(1529,67404772604471676373352586),(1530,626465367878716594196974157980),(1531,1121530462735007938),(1532,16443203723),(1533,8781704123664945242278),(1534,139104932954299),(1535,711647912471945246),(1536,927828394321387550),(1537,100066162040862),(1538,133051510874142),(1539,16980582641),(1540,8043492043707663343646),(1541,12765628834750780792858),(1542,139104597278877),(1543,155186539079191546771280519075977541050402),(1545,13355929156955920621615),(1546,8043492053604476100638),(1547,8043735295270669844679),(1548,8043708269824413597895),(1549,133606434652190),(1550,1121530463943221474),(1551,139104933011691),(1552,16711876809),(1553,72846562340434513287987376),(1555,1121520013012099225),(1556,123155503849561),(1557,136354475475033),(1558,716156463526002742),(1559,9298212923638247186507),(1560,927825092632322126),(1561,16443170982),(1562,8634085116382599127127),(1563,8929233021562488823895),(1564,1071953480082833547),(1565,15772401839),(1566,8302034744449780940953),(1567,129203220398110),(1568,129203220455454),(1569,58639839069350577686372486),(1570,1818799),(1571,123709756276893),(1572,68010268703093799133618329),(1573,972865490979594376),(1574,7600878243190485016591),(1575,1139545409590984898),(1576,75263159416379038799962248),(1578,1013431976714297489),(1579,16712081644),(1580,16175055023),(1581,71939794188743398680805580),(1582,73752776878049562263527483),(1584,16980123824),(1585,1135020365459718241),(1586,113260167823457),(1588,12282224787),(1589,12685074582),(1590,12282093703),(1591,8191178615430451536019),(1592,940910599784231871054202241084),(1593,1117005965339402257),(1594,999899733328912531),(1595,15973703839),(1596,1099011914909589722),(1597,8191178615430451511449),(1598,1090001967412740294),(1599,1099011915781652647),(1600,12953313437),(1601,60453412140101473727029387),(1603,589327769465779870005114003590),(1604,16712007869),(1605,7637740263321761865758),(1606,12214755414),(1607,136904768413846),(1608,128658095661235),(1609,16308953254),(1610,12282380463),(1611,16308953263),(1612,13355924648408021327914),(1613,8043492070650799120522),(1614,846779546229465235),(1615,1090003065044598898),(1616,117112149868722),(1617,15101190319),(1618,1071980420265492622),(1619,56524034363531698090623006),(1622,102816619511962),(1623,129758144315562),(1624,1094478076094898346),(1625,133603213631623),(1626,12550856854),(1627,102816619348103),(1628,139104932831445),(1629,75263934283211826116313222),(1630,8781474434036232470663),(1631,100617260589203),(1632,12550856870),(1633,102816619552903),(1635,10604142622),(1636,86869069873182),(1637,1843407),(1638,139100771729562),(1639,9187564047074604794030),(1640,16241836118),(1641,1094498968896159890),(1642,1013431976445862045),(1643,19647258430254539801411598),(1644,73753441168057331587858579),(1645,16712106225),(1646,139104933011688),(1647,981870484633411611),(1648,8633913996085943459883),(1649,711654509138894875),(1650,837756402310529047),(1651,1008885483583037465),(1652,225322920576877649162462814222),(1653,16980123808),(1654,1630414672786972714),(1655,264946673646399610962649014289),(1656,13825368142),(1657,16242032718),(1658,40213893347573537596200208750065614895),(1659,132506722255014),(1660,981891933634019483),(1661,12322780866295170981919),(1662,11806425149670160719904),(1664,1621361843598065703),(1665,134703195054263),(1666,16443506784),(1667,8265069139324829949967),(1668,23878056036510077672480790),(1670,19647110815760756311769105),(1671,1982519),(1673,940940824516056648283975024672),(1674,109412398870107956040917039),(1675,1013431426757107798),(1676,72542633510316360774828172),(1677,1990851),(1679,1094504467595214895),(1680,86441553675605619815735313),(1681,122408351372412926619615298),(1685,2535598341431173812536387584983106),(1686,131947905597519),(1687,123315045737123898500644930),(1688,1711436585662906445),(1689,12282175623),(1690,91284746309640615218200616),(1691,136355214286934),(1692,122059683405959),(1693,7969817686545534189703),(1695,981871585957208091),(1697,86444025660926280027340826),(1698,67101249742358375902036054),(1699,8191075032089131884683),(1700,557120473699127305818548043862),(1704,68010268581477917295583377),(1705,12953264214),(1706,113257281667089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2535828,get4 s2535828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2535828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac11481e319ed 0xb84184862f10d2 0x5c40982b9101a 0x202c103801d098e) (w 0x17641fc87a7010e 0xfe414f80871016 0x201c3d388090fa2 0x201a043c7bd1026)) (q (w 0x14bc4064045808a 0x1143b88537053f 0x1e9c40487d1010e 0x1163de8813100e) (w 0x2140778527030d 0x2afc2d5408781ea 0x1f4c2aa84c71256 0xb2c0308ada8573))) (q (q (w 0xbe6434861f045a 0x171c51c8c751a89 0x3d43f983c50572 0x1cfc37f86db07be) (w 0x64c0cf81a5034e 0x8c00b801d008a 0xb3200bc8070f7a 0x4a4447801d8a96)) (q (w 0x217420682ca808b 0xc2431788570c3e 0x100451242b98252 0x15f42b282ad0896) (w 0x30e45f943e584ee 0x8c64b801e87ef 0x24ac56643f99022 0x2f221fcc01707f2)))) (q (q (q (w 0x150401187711a6e 0x2f2464b84c68803 0xfe420080230a82 0xd7c32e44018ee2) (w 0x103647f8cdd01ce 0x148c65c865d17e9 0xa1c27985c10b86 0x1f4c64a8acd0b02)) (q (w 0xa1c5f645278046 0x149c0f682ab0b02 0x1dc41fc85410802 0x2a321fcc0170046) (w 0x149e262840184ee 0x14de3e9865d0e41 0x5c00f85270045 0xbec390454b9022))) (q (q (w 0xc2c2cf84b08aab 0x1a6c34c86370cfe 0x170c28a84611826 0x100426085550b82) (w 0x201c01187a70afa 0x187c1ca44019022 0xc24607862f057a 0x100400f4605840e)) (q (w 0x14944cf44019022 0x15542b285c10b86 0x8c3e982770afa 0x1004120801f09e2) (w 0x1512200c80b1022 0x181460785190b3a 0xc243198587129a 0x2cf42e24519849a))))) (q (q (q (q (w 0x304c18585150b3e 0x21a44c0867f0c5e 0x77469a860b0c1e 0x175c2f986890c02) (w 0xeca2cec553040e 0x1974281834706ce 0x145427b85c50982 0x228c3f9806103c6)) (q (w 0x25341e288990452 0x18bc31988690d8a 0x1f4c2ce82bd0616 0xb7c16e824d040e) (w 0x204440685190e42 0x1d5c3d38023052a 0x100400f87d11012 0x1ef4408854b1016))) (q (q (w 0x10061fc8017100e 0x160427985370b7d 0x14de2008017159a 0x14542dd89b10a89) (w 0xc24319894d0a6e 0x301c406824d05ba 0x1ef41fc80170802 0x14de2c085c087f3)) (q (w 0x13cc19e865d1315 0x1c8429b8523159a 0x5c20083f90fa6 0x21a430f80be87f3) (w 0x81c12683090c5e 0x14de2c08bec817f 0x10041fc8c070aaa 0x1f4c04343f9802e)))) (q (q (q (w 0x1714455865c810f 0xbec69687d30a3e 0x267416744018fe6 0x1840f18187023e) (w 0x152e10388990452 0x22d40c78bb50565 0xace07a829518de 0x152a2aac98314f1)) (q (w 0x34b22a5c6110bbe 0x1a6c28085150aaa 0xf5419e459d8fa6 0x13c408f85250cba) (w 0xc0440682cd0aaa 0x177c2a58241049a 0x202c103836b0b3a 0x3d43d387d30802))) (q (q (w 0x1fcc043877105f6 0xacc251880507be 0x69437f81a70db6 0x1cfc01181930e42) (w 0x16aa043c807033e 0xfe2180c4f30876 0x21e00b87bd010e 0x1b6c39f81bd0565)) (q (w 0xafc03580770dfe 0x8c3d3830b1132 0x21c29781e68567 0x126c5164087900e) (w 0xf56120847483cf 0x11440243df9596 0x1e9c24f849b0e7e 0x187c2e480458046)))))) (q (q (q (q (q (w 0x1f4c1ef862f10ae 0x1e9c40982e1010e 0xfe63b880230f7a 0xc1c0ff859b0bf5) (w 0x231c35e862f059a 0x1dc0bc85e910ae 0x1fcc402873f0252 0x294436681e7093e)) (q (w 0x1ef43d382e1010e 0x165c2a241e7898a 0x253468f85150b66 0x2b2c31886330d7a) (w 0xb840f3880d049a 0x79e40887bd0f4e 0x100624f849b1a7d 0x145428d89670c09))) (q (q (w 0xa543ab88090fa2 0x1ef43d382e10046 0x1e9c20085c88a37 0x15b4609454b810e) (w 0x91c12189770d76 0xb3458e86230c3e 0x146c2a5820705c2 0x79c4058519101a)) (q (w 0x1d5c40487d10aa6 0x1e9c1708023052a 0x204c1fc88110f7a 0x12f20f3c811003e) (w 0x28421fcca3310fa 0x18bc42b861f008a 0xb8404387d307be 0x8c3de87a71026)))) (q (q (q (w 0x146e03b888e808b 0x13bc2a5cab70b55 0x79c043856d8fa6 0x10046a187f283cf) (w 0x215c2e4849f093a 0x20341268acb0c5e 0x21c3de87a703ce 0x11602287711026)) (q (w 0x215c30f801d02f1 0xf7a00ec0230f4e 0x8c3e9801d0c5e 0x273a0f3c7a705c2) (w 0x79c3b8820700ee 0x1274200873f0fe6 0xb8404385c9093e 0x202c3de87a71026))) (q (q (w 0x33b45514045808a 0x270c2e2857f0a2a 0xf5418441e788ee 0x14944cd892287ab) (w 0x22dc00f43df8fa6 0x21c390848d1022 0xdac4be4597808a 0x7431783d48b37)) (q (w 0x10043de80230fa6 0x21c2e4849f0e7e 0x15fc55d401d8f4e 0x14944cd85a70b56) (w 0x160462e43d58fa6 0x1e9c00e859d85ba 0x165c04380450f7a 0x9342ce8308803b))))) (q (q (q (q (w 0x18bc3de8c57101a 0x1fcc03b817910ae 0x100424f873f093a 0x1142cb87a7010e) (w 0x16762e4801d0ee2 0x148c2a2899b1329 0x166c406880b049a 0x25342ce851507aa)) (q (w 0x5e42f485ed1302 0x165c00e877100ee 0x100439f88050fe6 0x172424f849b093a) (w 0x21c3de87a70fa6 0x1464405401d808a 0x1f4429e85350ee2 0x8c14a87571012))) (q (q (w 0x14bc40687a705c2 0x11640887bd003a 0x1ac0c681b90db5 0x2c744b4811f00c2) (w 0x11440943d585c2 0xf542a18b1c808b 0xb34464888e87ab 0x1a4c39f812900ee)) (q (w 0x1fcc405820707aa 0x14cc298852d0ee2 0x26d2298c2e10b8e 0x14ec3f983d5040e) (w 0x203429e8771049a 0x171c04388050a62 0x1ef43d38813003a 0x3641584045808a)))) (q (q (q (w 0x721eac17b03c6 0x6e411245318a5e 0xd5c23842258db6 0x16cc2a283fb0726) (w 0x18cc35e894d1322 0x20243e88acb0c62 0x145c21f82e10952 0x7402285351016)) (q (w 0x204c3d387bd010e 0x1dc2022c531101a 0x741c9c24d0a7a 0x14c440687bd008a) (w 0x18dc30882b2808b 0x171428a859b0d36 0x146416e8721091a 0x14d4405853b0fe6))) (q (q (w 0x14bc406853d0ee2 0x1d5c40487d11022 0x21c3de8023052a 0x2014022801d0b8e) (w 0x1dc67442b38f4e 0x14ec3f980430e7e 0x1dc429a880b040e 0x21c3d382b30a7a)) (q (w 0x72159c805003a 0x93414f44718a7a 0x1ef4238829f8ee2 0xa7a159c2b3003a) (w 0xea4280429f8a7a 0x18bc43486c51132 0x171428a85cd0616 0x1fcc28c82dd05be))))))) (q (q (q (q (q (q (w 0x14d440582070a76 0x14f43b8852f101a 0x1e9c3ab88090fa2 0x11dc00e8023052a) (w 0x204402280870566 0x72c25d45198f7a 0x1ef414f85188a63 0x14d400e429f803a)) (q (w 0x1ac112873e8a33 0x79a112c7d300ee 0x182c16e851d1302 0x1fcc112889912d2) (w 0x146440582070a76 0x1ef43d384710ee2 0x11400e85c7010e 0x12e20f3c29f0566))) (q (q (w 0xf7c2a885bf0b42 0xe4c40642258b8e 0xa7c0f38241044a 0x21c3de82b308ee) (w 0x21a00ec045003a 0x97c23a4045923e 0x1484287801e83cf 0x188416642259022)) (q (w 0x89440582071132 0x10c40f3877100ee 0xb8401187d30872 0x100402287f31026) (w 0x1b6c0cb86ff0f4e 0x1ef424f873f0336 0x312a022c087003a 0x121c245833d006e)))) (q (q (q (w 0x1bfc02284bf044b 0x66c0cb87210db6 0x1f4c2e4849f0e7e 0x1ef400e8193010e) (w 0xa7e23c8720808b 0x2822159c49b1412 0x9040c987d307f2 0x202c21687708727)) (q (w 0x1f4c218852103ce 0xacc40280230f4e 0x21c2a68515003a 0x122c278833c83cf) (w 0x1bfc0f384bf090e 0x66c0cb87210db6 0x1274200873f0fe6 0x1141208393093e))) (q (q (w 0x1e9c3e9881305c2 0x1ef4043801d0326 0x79e27f8a08808b 0x10c429282fb0b89) (w 0x1c8437f848d097e 0x79c24f873f032e 0x21c3de87d3008a 0x12f2022c01d0326)) (q (w 0x43405641e79a2e 0x24c41438235055a 0x22e2159c0d302e2 0x1ec1568d490192) (w 0x2bc01a810d0222 0x10c402e82b30166 0x64c01187d3097e 0x1bfc0cd86db0e42))))) (q (q (q (q (w 0x172424f873f032e 0x4463de801d010e 0x134159c0d302d1 0x17468c8c6d013a) (w 0x1f4c08884bf0862 0x11424e81930046 0x1bfc0cd86db0e42 0x172424f873f032e)) (q (w 0x1163de801d010e 0x66c36d87d30449 0x65c37f80450966 0x172424f873f0e42) (w 0x740c987bd010e 0x4460b1811c808b 0x1120dac49f0369 0x896043801d13c6))) (q (q (w 0x1142e3819303cd 0x202a0f3c087003a 0x203412684e91a6e 0x130429e852f0ee2) (w 0xafc2c3880f13e2 0x204c1f581e51022 0x1c842468c6f090e 0x89414f81e70dfe)) (q (w 0x1f4c3ab88090fa2 0x64c04380230f4e 0x1142e383b10e7e 0xaa200ec01d0f7a) (w 0x3482022c2870bc2 0x72043c467138e 0x108c63941e794da 0x16242c68844844b)))) (q (q (q (w 0xab4154c281053f 0x7540c188950727 0x1e3c2508a1487bf 0x10b606c8cb48803) (w 0x330c466447182f6 0x215c33c84b108ce 0x11de4a484c308e2 0x7fc113c1e3044d)) (q (w 0x47c06c82d90562 0xc240bc817b05ba 0x13a631b86110be2 0x11dc04684ff8496) (w 0x8f40f586b088ef 0x184033877f0986 0x119c258868308ee 0x1d344a484a7103e))) (q (q (w 0x130e2508c7288ef 0x11de2c487c908ee 0x143e00681eb07ed 0x32b223bc4770d69) (w 0x2eac15588cb0462 0xb0c258846704e6 0x14761068aa08a33 0xac407b858d0d09)) (q (w 0xb5c16c82810462 0x7ac34245219292 0xf8415682b10502 0x47c0bb844501b2) (w 0xf864a484670a42 0x2502169c20d05a5 0xf8403488cd0942 0x252428e8ca708e2)))))) (q (q (q (q (q (w 0x17c446082ef110a 0x1a628c86830cf2 0x221403482d3119d 0x162440f40699292) (w 0x2002238c46707c3 0x11c425085198b12 0x13a434184b1078e 0x23e4046824100ce)) (q (w 0x1a635a847700d2 0x1a4238c5890f91 0xb4e16986b080d3 0x16343bb44778a1e) (w 0x21041e6854d0a2a 0x108440f846707a6 0x1b0c21188330fd6 0x92c03384e90986))) (q (q (w 0x108c3a68477011a 0x252444282d288ef 0x2124169c47704c6 0x252403484230f92) (w 0x64c1ef81a9112a 0x11de2c486e687bf 0x89425843df87be 0x5ec444822e844b)) (q (w 0x78c06c81ff0987 0x13a615582ad05b6 0x6f4287c5890e59 0x14ce02a83b28a43) (w 0x25121efc52107bd 0xbbc16b454380ce 0xf7e1ef88ee8b2f 0x344a200c4010d9d)))) (q (q (q (w 0x215c33c85e90d7a 0x2e1425086dc8b3b 0xfb422e45bb80ce 0x12c41e88d2e87db) (w 0x34bc69886428b7f 0x281a2e6c421083a 0x17864f484b1082a 0x1784207841102fd)) (q (w 0x4fc5a4846702ff 0x9ec2cb45e1823e 0x164421f84008b2f 0x1e642f085968803) (w 0x64c2c8858d0e66 0x2322f0c8eb0352 0x181606c85fb96be 0x18862c68d330d09))) (q (q (w 0x188231cc9490502 0x26fc31dc62d1396 0x18e415682ab01ee 0x5ba31cc9490276) (w 0x18e456946478092 0x19c42c45e18bc2 0x192e2628b768c73 0x1e62328c3c5107d)) (q (w 0x1732344c5910b1a 0x16c417284cd0bae 0x15ac2f486bd0b3a 0x19e4258841b0b4e) (w 0x157c227459d90ae 0x164438a45cd8aba 0x1caa357c5e10d27 0x42c48146bf8b1a))))) (q (q (q (q (w 0x1afc3b6c281055a 0x17861ef85e10d5e 0x18e2357c095047d 0x16443c846398496) (w 0x24423bfc5e10ee3 0x1db448848638502 0xf7e2f0877f07be 0x137e66d855b09bd)) (q (w 0x1e5a2f0c1bf0d25 0x163440e476d89de 0x21f62c686e48eff 0x53c444c2e905ad) (w 0xab408585a717f2 0x9cc4a481b3037e 0x240c5fc86209143 0x9cc156810b0b4e))) (q (q (w 0x1b92451c5e11292 0xf7a453c7ff078e 0x108c39648a39146 0x5dc08f88889157) (w 0x22ac25886830be2 0xaa45f482ad01b2 0x64c4518c650942 0xf7c2f081c9037e)) (q (w 0xb5407b8b129113 0x1cec13982ad05ae 0x25240d9888905d2 0x137a2f0c3df0bc2) (w 0x17843b844df89de 0x234c17489049113 0x218c4a482ad01ee 0xf7e1ef85e11112)))) (q (q (q (w 0x17b433e89df02f5 0x1786125822b0c1a 0x207a444c5910d9d 0x12c411284230942) (w 0x5840ac82d6844b 0x228e211806882c3 0xb4e21182d30dcd 0x228e37488a31091)) (q (w 0x10f2455c5910f2d 0x169c2d2840706be 0x206e66d881a880f 0x1cca45ac5910de5) (w 0x38437648c5989a 0x1dc0bd40e181ba 0x2b3a46fc0df1197 0x23fc344415982b2))) (q (q (w 0x23a62e383df0836 0x2f6a480c5750d71 0x39a485c0e716ce 0x163425887c708c2) (w 0x19c43a88570cf2 0x64c17981bd0da6 0x21d639b87850e32 0x27140ff84610bc1)) (q (w 0x56416c80e70d9e 0x2340c982f3037a 0x164434487330e2a 0x129404688e910ea) (w 0x5663b885c707be 0x42c3b745e184e6 0x5642f08875855a 0x17120acc5c707be)))))))) (q (q (q (q (q (q (q (w 0x178632e833d0a4a 0x336a474c29b0459 0x9ec68749118516 0x176c2a249158f1a) (w 0x56413989148bb7 0x138c3068226922b 0x540bc834d0bda 0x241408f813703fe)) (q (w 0x13ac16e82d705aa 0x19c1e9880d1256 0x171c0de86db0496 0x129439f87d30326) (w 0x1c84250880508ce 0x169a113c7bd100e 0x89c40944eb9a06 0x89e48a8159011a))) (q (q (w 0x23fc2b28cd91661 0x128468782b50aea 0x245411388750f1a 0x89e44a815982b2) (w 0xad6420851f1075 0x21d6371851f0dc1 0x89e0ac82a9044d 0x8542838cd3053d)) (q (w 0xb5448285c5026e 0x143c0b082f305ae 0xf7c0ac84a1044e 0xa0400f42278b8e) (w 0x182456c82d4803f 0x7c2cc859f05ba 0x19c27f86830962 0x7e40984670496)))) (q (q (q (w 0x1b6c2ccc1bd0e41 0x1ef40c98897003e 0xf2c4b1459f9022 0x24560ac88968c13) (w 0xa040b08d030b85 0x7541798587101e 0x1cfc2cf88110fa6 0x89c40384a1100a)) (q (w 0x2454252808d02b2 0x14da0acc2270b32 0xc8c0f9416185e2 0x1dbc5608227801a) (w 0x9ec26381610a4a 0x1f3a0b0c5c707be 0x340088013174a 0x147c291876f1582))) (q (q (w 0x5862e383df02c2 0x148e2b083291581 0x287c225847f0ede 0x129c0b086890aea) (w 0x5860ac85c707be 0x15d42b284511999 0x245652082d48b3f 0xf7c253859f0d11)) (q (w 0x5860b081590b8e 0x167e2e2844d05ad 0x1dba0b0c1610ee1 0x149400889239582) (w 0x85616c8537042a 0xbc410a851f1795 0x1ac4b4421597fa 0x56410a494b8496))))) (q (q (q (q (w 0x6c40c085c707be 0x21020b0c77102c2 0x58444a4181878a 0x8562c687fe82c3) (w 0xbc4568844d159d 0x256607b8cb6889b 0xf7c253844d02c1 0x32d2226c1590b8e)) (q (w 0x11360b0844d0306 0x56425381830725 0x1ac21c9c44d02c2 0x52c65a80f70b12) (w 0xaa416b49679292 0x1dc27442a992ce 0xf7c17882a892cf 0x5841c9844d0b8e))) (q (q (w 0xaa61268b9c82c3 0x1b721c9c29d02ed 0xc0a226c6e908ce 0x1d3a0acc16102b2) (w 0xa8c116496f982a 0x2a0a4b9c62f10d2 0x9bc116497d85de 0x18dc30885f112a6)) (q (w 0x16640ac426f8496 0x2204317415982c2 0x934474888682c3 0x5860b0830a8b33) (w 0x22063418b530561 0x23a617080eb0c71 0x1ea43c786dd1042 0x210c3f1829892ff)))) (q (q (q (w 0x1eaa14cc7af131e 0x20b43c886df11d2 0x260e094817e91d3 0x23aa4c5c5910f05) (w 0x23ae4c5898308ce 0x2340c9897f11d2 0x2d224bfc4a102b2 0x33bc3ca49938942)) (q (w 0x1a243678c1f0496 0x2344c9898b0b22 0x25fc0c98995803a 0x746018159003a) (w 0x724bfc4a502b2 0x25fc0de899d8d26 0x1004253497f82b2 0x23a600e817311d2))) (q (q (w 0x743b885911621 0x26b62008770933f 0x25fe0ac897f133d 0x1a4a4cfcc070e91) (w 0x56400e897f037a 0x26c644a801c92ff 0x56400e897f1129 0x7dc2ce497f91c2)) (q (w 0x92c686817b128a 0x22044ef459d80ce 0x92c233859d01b2 0x2b5c35c459d80ce) (w 0x23fc66e810b0866 0x1ec42ce87b50aea 0x12943d487350b1a 0x1d5400e81930942)))))) (q (q (q (q (q (w 0x1b445dd86d10f42 0x16760ac897f011a 0x1c5a3aac1f70bdd 0x16760ac859d037a) (w 0x219c55c83231581 0x21d451b4881907a 0x260a43ac5c70dc6 0x19c2dd89b5889a)) (q (w 0x26d436e49b982e6 0x29342628880936b 0xf4c4238299124a 0x2084677883d0b1a) (w 0x26d4125812105c2 0x12842ca808d1372 0xb74073887c8533 0x185c372487d8572))) (q (q (w 0x118443e898d0b1a 0x64c03385bb1306 0x1ae230bc173011a 0x15d420684330652) (w 0x147c41f487d91fe 0x33d423083d30b8a 0x21f440e86e51306 0x5cc09082dd0b1a)) (q (w 0xb3c10388749103 0xab42f4826b118e 0x1b740858129111e 0x2204427824b0ede) (w 0x64c0ea82990c2e 0x25fc0ac801d011a 0x185e25081730b3a 0x2fa443ac9830e45)))) (q (q (q (w 0x249625087229103 0xae416e80e70d7d 0x9344ee8728939f 0x11844e789e38482) (w 0x22044e7c9251306 0x64c2508617037a 0x25fc0ac801d011a 0xb8463146178b3a)) (q (w 0x5cc5c281930242 0x9044ee898c93d3 0x1dc38f49e993d2 0x278c49d812113d7) (w 0x64c4f481bd13eb 0x39c45349e9811a 0x2e14090858d05ba 0x168460649f982e6))) (q (q (w 0x9044c6876f0a9e 0x171c0ea848313f2 0x2340b984a70326 0x25fc2ce861713d2) (w 0x148a500c159003a 0x23fc2ba844b08fe 0x163416e872b01ce 0x278c38f80770242)) (q (w 0x27a450081bd08ff 0x64c0b98617094e 0x25fc0ac801d011a 0x17643a345238b3a) (w 0x1d2c5728c1b0e92 0x171c3a7896f0b1a 0x129425087450e72 0x1b2c1e9899e8c2f))))) (q (q (q (q (w 0x1c424f4c4a513c7 0x129430b89e9037a 0x15ac63846178326 0x106c31885a70d7a) (w 0x2fa449d89090612 0x27a60c984a70352 0x25a42c682071991 0x28063a78b8505c2)) (q (w 0x64c50084a313d1 0x128c5f48ae493d3 0x92c37486cb0352 0x64c2e389e9131a) (w 0x6f40d8871093d3 0x6a463249e993d2 0x148c30b89e913c6 0x564046801d0b3a))) (q (q (w 0x1cf41e2899e93c7 0x185c4f489e30362 0x74046859d0a46 0x2774413452382b2) (w 0xae42cec241049a 0x20540c9882d05c2 0x21f441446178942 0x92c15c858d05ba)) (q (w 0x5cc0c986df03aa 0x6f4392499f902a 0x128430b899f13c7 0x1eac4bf801d011a) (w 0x1b7a30bc1590a46 0xb84090824b13c6 0x1034414499f8326 0x92c090858d05ba)))) (q (q (q (w 0x1f6c0c986df03aa 0x267c41689e302e6 0x23430b87f700ee 0x148c3d5897f003a) (w 0x6a4392461782b2 0x148e29186170e86 0x185e291815911ed 0x12c415e846310e1)) (q (w 0x19e41e883cd12a6 0x108c44788570c5e 0x1d8c42488210dd2 0xb8416f87ef106a) (w 0x2c6c21185be857b 0x205c3ac87d51042 0x22440bc881f0dba 0x18bc31a88570cfe))) (q (q (w 0xaf442c830901d2 0xaf64da89b90496 0xaf40de8bd510e9 0x162444142bd8326) (w 0x1b9c42b8d20879b 0xf4618485890c5e 0x16243738cef0569 0xf4416e83cd0b8a)) (q (w 0xad61f0898308c2 0x148415a824b08ed 0x2340c98617057a 0x12842918159003a) (w 0x2f4a15ac52311de 0x148c15a801d0b12 0x56400e852102b2 0xad629188ef0a46))))))) (q (q (q (q (q (q (w 0x148c15ec4a511f1 0x6a438f43cd856a 0x6a45ff43d18e7a 0xf1c36443e187a2) (w 0xad41e683d107c2 0xf340d888f8879b 0x148c4778523056a 0xab40858a4c856b)) (q (w 0x2c541d684e4879b 0x243c0ff81e3098a 0x22643e1822b045a 0x17b430680670b8e) (w 0x64c25087bf1a42 0xddc5608a4c875b 0xb3c0ff82070f86 0xeb44c783cd04d6))) (q (q (w 0x1b4c69085e9118e 0x4a43dc81930b8e 0x1c621d6c4a10f7e 0xeb61d683d1837a) (w 0xeb43dd83d11759 0xad43cf897f011a 0xad400e847102b2 0x6c45d7415982b2)) (q (w 0x1f040ac8737094a 0x9044ee4159856a 0x334c482862c856b 0x17ba1d6c2811966) (w 0x7dc10c829b0f26 0x8ac4a9830903ae 0x215c306862f045a 0x92c2ca819f0bda)))) (q (q (q (w 0x3ac3c743d180ce 0x16fc3ce43e1900a 0x1a24208867f10fa 0xb640ff822b0c1e) (w 0x17543c9811f0496 0xf8407480b7024e 0x3ac3c3875302f2 0x67c08183d102f6)) (q (w 0x58205bc2ef00ce 0x95a093c19f053a 0xb74179881307a6 0x1e3413786c3024e) (w 0xf440bd824b016e 0x2de0cf80670206 0x23405b88890db5 0x25241d6877e816f))) (q (q (w 0x67c0904127900a 0x9be033824b04af 0x252413989050c41 0xf464958a0a85b3) (w 0xf8623383d30962 0xf84409865d159d 0x49c16c87d30602 0x1a0c13782dd075a)) (q (w 0x25240cf806709fe 0x25241d682d8824f 0x2dc09382ef0db6 0x228a05bc4a1011a) (w 0x171c4a4806905a6 0xa7a034c19f02e6 0x1a41798949075a 0x25241d64069912e))))) (q (q (q (q (w 0x7c2c382f3101e 0x67c03488051022 0x1b6a00fc08d112e 0x2dc00f806988ee) (w 0xb7416c401f8942 0x67c274826f0502 0x1004046813f0fe6 0x129c3f98b850db2)) (q (w 0x7e0468173003e 0x2de00f87210d26 0x9bc16e83ad0d7d 0x1c844a4808d0942) (w 0xb4e2878720824f 0x2dc38f81270d91 0xc8c26e401f803e 0x17468c40b78652))) (q (q (w 0x113c3898577067a 0x49e2e38aa7098a 0x10621f0c1f70581 0x197c1a2840187c6) (w 0x12c433c83cf0796 0xf2c479444f88ce 0x19242278421083a 0x5fc09185cb0baa)) (q (w 0x1e1c3a9879308ce 0x113e046806d00e2 0x113c3ce82f30721 0x16444c9819f0a82) (w 0x9ec48a43918d12 0x333c26282ef089f 0x1e72274c5c708ef 0x11842338a1901ce)))) (q (q (q (w 0x13a41c8879689ff 0x1a2427f817f02ea 0x5d60cf89930b22 0x93444383e11289) (w 0x17e430e865907ae 0x103c221838f0c82 0x19e42588421083a 0x17a442b89210c5e)) (q (w 0xe3e2c8819f02f6 0x93444383e10459 0xe4427487968723 0x1a0c30e86370c22) (w 0xe3c07489df163e 0x1e1c27f817f02ea 0x164434487930ea6 0x67c04681031326))) (q (q (w 0x2b0204fc595013e 0x5ac0b385a70742 0x3a606982ef12fa 0x1e342c7823b02ed) (w 0x5d602e80ac8207 0x202a11dc7d301d1 0x21f440981270206 0x215c317830905ba)) (q (w 0x1284402819f02ee 0x47c274880d049a 0x1e340468d0f0476 0x49c405410380c2) (w 0x128440285ad06d2 0x13cc1b2412789d2 0x39c248865d1582 0x19fc093881305e6)))))) (q (q (q (q (q (w 0x18c431a88c10d7a 0x40c14e88870c5e 0x4dc45c8035069a 0x203411d811f0276) (w 0x184687858f09d2 0x1e343e9819f011a 0x17b430685988207 0x2032093c8570c5e)) (q (w 0x335a1b2c5c708ee 0xa8c14e816105ba 0xd94126812702f6 0x27c3c681031a1e) (w 0x242a04fc19f011a 0x1a4a081c8ff0866 0x1c840ac801f013e 0x225c00f8159013e))) (q (q (w 0x49e2c8878a813f 0x334a04fc09f0fe6 0x5861408cb30c5a 0xa8e4a482ef0759) (w 0x128415182ef05b1 0xb6609d80e88547 0xa8c3e989591172 0x13542d242a39292)) (q (w 0x2aac66983291a06 0xa8c4a486bf0502 0x1c842508159013e 0xa8e0ac809f0546) (w 0xca1b2c6bf0e41 0xd407b808303e2 0x20e09d85708067 0xa0466980330c59)))) (q (q (q (w 0xda609b813b0942 0xda414f89590105 0x1ce14f807286d3 0xe3e02c807d0159) (w 0x53a1b4c36915a5 0x44a1c8c0090016 0x3dc51e83ad8512 0xda416943d7806a)) (q (w 0xa8e00f809f0546 0x25021b4c13f15a5 0x2aa0a4c14b0292 0x32d466d810d04ca) (w 0xb6c024804f0b4e 0x5243e782731a06 0x129c1eb89491282 0x5640b9801f013e))) (q (q (w 0xa8c3f985190546 0x27e2c888e6803f 0xa8e00680110026 0x8ea074c13f01d2) (w 0x56444b80e9027e 0x5cc00f83a5094e 0x95e03b825681d3 0xe94253836901d1)) (q (w 0x1a4c074c173003e 0xeb2074c0e90e42 0x3dc51e82b1004a 0xf5e1398966875b) (w 0x2524228814b0c75 0xe9425383ad07ae 0x2340ac819f02e6 0xf5a1f0c0e9003e))))) (q (q (q (q (w 0x25241d688b90296 0x129c07483e1033e 0x5cc0ac801f074a 0x2c0a9401f811a) (w 0x23ac4c940e98012 0x5cc253819f075b 0x49a1ebc01f003a 0x7c00e83d70942)) (q (w 0xd40ba8c5087af 0x22742d34175802a 0xf866288ac1006e 0x59c249805d066a) (w 0x12442e1433581a6 0x11de2c082fb07c2 0x11da274c05d02d1 0x67c4ca801d0546))) (q (q (w 0x740ac83d7024e 0x3404f42a3803e 0xf5e2c88b08813f 0xcf227fc28f02e1) (w 0x44a290cac1158a 0x5401a8523804e 0x4e404f80d302ea 0x23a40b984a7027a)) (q (w 0x74151819f074a 0x27e0ac808d003e 0x5d62e38329044d 0xf82113c52107ad) (w 0x89a1ebc2b300ba 0x27c1eb848108fa 0x2340cf815911d2 0x5d40b983a5094e)))) (q (q (q (w 0x27e00f801d0546 0x5d404f84771359 0x56415183a5094e 0x27e00f801d02e6) (w 0x5d60cf82991781 0xce406a80390239 0x2772113cac10a42 0x324445429984c6)) (q (w 0x5d614c81748547 0xddc4eb84ff19b5 0x5d468c80d307c2 0x54c0298047009a) (w 0x5642e38cf90546 0x27c00f801d02e6 0x35469d41538942 0x89e5608521044e))) (q (q (w 0x235414cc4671305 0x4400988cf119a 0x1532151c19f001a 0x521bbc5c704c6) (w 0x124a23ecd1900fa 0x13fe06780f118d6 0xa8c68c8c6d08f9 0xe7c27f8c570942)) (q (w 0xf8419d805d0566 0x12840a982a302ea 0x27c00f801d02b2 0x23413786d882a7) (w 0x5d640187a505c2 0x44a137c7cf07c1 0x3dc01a82a381a6 0xacc09e81391282))))))))) (q (q (q (q (q (q (q (q (w 0x5d4137848100ba 0x5cc0ac8153094e 0xcf209cc09f003e 0x92c67741538602) (w 0x235446687e102eb 0x4c1928a130d6e 0x171c194800d0022 0x34c17d805e84df)) (q (w 0x9bc491849100bf 0x5aa137c4a1033e 0x260c23080d305f6 0x4c67c88d5119a) (w 0x9bc23b800d0022 0x67c04681730942 0x1b6412589f884df 0x1f3c2418477033e))) (q (q (w 0x56409c826f094e 0x7c00e808d02e6 0x89c5e54139813e 0xad43504227874a) (w 0x1f8417085d904ae 0x1f7450988d5119e 0x440098319064a 0x67c2e38329001a)) (q (w 0x94151426f811a 0x89a151c0f70562 0x34c0b5422784de 0xddc4c7825705ba) (w 0x89c24082b30746 0x9bc15188bf011a 0x17424082b2844f 0xa8c45f822707c2)))) (q (q (q (w 0x11dc02f422784de 0x9ac48c405f8906 0x17a446382cf0c42 0x1174103811f02f2) (w 0xc9450988d50d66 0x3419380110026 0x89c241805f0652 0x4e41d28077094e)) (q (w 0x5cc0ac85c7013e 0x7c00e819f011a 0x4e600f899d013f 0x89e0cf88810e2d) (w 0x89c25089f50e2d 0x1c5a113c19f011a 0x9be0cf808d139e 0x89c137847f094d))) (q (q (w 0x2340b9809f0272 0x27e00f801d033e 0x162440f82991091 0x12840cf813991ee) (w 0x9be4b5883a844f 0xae2151c2dd0ef5 0x89c14f82a3033e 0x207c0cf898308c2)) (q (w 0x9dc14942a38942 0x3542bd82fb0567 0x149414f84f1067a 0x90412688410a9a) (w 0x171c3f6872d0546 0x23dc2c4808d044e 0x7c04f89b1003a 0x2124241877a81ab))))) (q (q (q (q (w 0xa7c12b82dd05c2 0x89e04688010a1e 0xb84556877b1091 0x95e3f682dd0a1e) (w 0x12ac0bd86190eed 0x16ca151c58d0822 0x17a435e85b71a56 0x29846978780856b)) (q (w 0xa8c15a8179024a 0xaca092c58d033e 0x212406982fb0afa 0x145412b872d024a) (w 0x13c41de83c10a9a 0x9041268841053e 0x1d844008077044e 0x23dc2e387eb1066))) (q (q (w 0x3542538589011a 0x7c00e809f1362 0xa74684401f82e6 0x25cc430409f8536) (w 0x1ffa04fc09f0616 0x18bc11c40d58b0e 0x4962f48857118e 0x2e42113c3c11a5d)) (q (w 0xd5c2b94239803e 0x15142d9846b08d2 0xb6446942578b6e 0x8e44a487db12b2) (w 0x7c0ac882b0e4a 0x241451e80148537 0x201c2c4829a8547 0x34142e1429b803e)))) (q (q (q (w 0x23bc3ed89230922 0x1b0c12b42b3905a 0x81c28b8b710d56 0x334a12bc24d05c2) (w 0x27ca15ac2ad01e2 0x341466d42d9898a 0x209412bc257104e 0x16542c6882905b2)) (q (w 0x205440387d9011a 0x8e415988ef0942 0x1c9400f829b0f56 0x95c41642b3803e) (w 0x209417d87ab0fb2 0x23bc2c6882905b2 0x2054403808d0b12 0xacc00f829b0942))) (q (q (w 0x8e600f87250472 0xb84392805f1059 0x1f6c477859d0242 0x129c3fb877100ee) (w 0xa6c3d581730472 0x564046801f100e 0x2ab445f83d68243 0x1c9447783011a66)) (q (w 0x129c3b881210d16 0x1f6c0b981590472 0x1d0200fc01f100e 0x2932090c4a1094a) (w 0x128c4724239957e 0x239212bc01f1692 0x4cc11d429b803e 0xcd211dc5910e42)))))) (q (q (q (q (q (w 0x262c00e42b38266 0x1e2c1598b0a866b 0x8ec21f8715094a 0x95c0ac829b112e) (w 0x171c5a1423b866a 0xa6e0d386c884af 0x5645ef827b1689 0x9ec16b42b38aea)) (q (w 0x616159818506ef 0xace00f88e31a1e 0x17042e1850718f1 0xf8632887fe87af) (w 0x1a22159c2b3112d 0xacc399878d030a 0x1eba0c2c897003e 0x61419a42b3878a))) (q (q (w 0xa043a541858476 0x1cfc39d858d0546 0xa8e07a8cb48477 0x19da11dc9490476) (w 0x7c11d445d81e2 0xc142c687b08477 0x8ec00f8735003a 0x16444064185830a)) (q (w 0x1fec28b87fc8477 0x11f62c88abc88ef 0xbbc38a447f9736 0x124617787208903) (w 0xcd40c284810b22 0xace15987a4866b 0x12064c689f70d41 0x7c15182ef0e21)))) (q (q (q (w 0x27da151c335030a 0x3d463544ff8262 0x61419a82a30e6a 0x13bc6474185803e) (w 0x20f423388188547 0x14362e3850c866b 0x289c56b8b310ac1 0x3d42ba8cdd11fe)) (q (w 0x1e402380ae8a43 0x289c69986a10902 0x26343cb883f01ea 0x9042c6859113ba) (w 0x614161801d049a 0x1ca240c159011a 0x1204182c897060a 0x23e44ee87488903))) (q (q (w 0x234120824d0902 0x16c0554481803e 0x1ffa055c10d1582 0x1a5c344410d878a) (w 0x15062c8878b1612 0xf822b8c0f50545 0x135435c43e1894a 0x16662d385a50866)) (q (w 0x13742d08289022d 0xd3c1f085990ab6 0xab42b883011a66 0x171c2a080f50562) (w 0xc1425184a50b1a 0x5640c282c3003a 0x23942cc8c92860b 0x1c421f0c8f90aea))))) (q (q (q (q (w 0x23e439d83e100be 0x82e10588f880bf 0x1d244c884ad0bb1 0xb845b886c30416) (w 0x1d1c103805f0e9e 0x1d14472874b1836 0x163424083050e72 0x56400f808d003a)) (q (w 0x174a02fc1850586 0x171c11c4185825a 0x1484414420b89de 0x23bc2c8858d0f22) (w 0x7c3a188070946 0x13fc5ae423980be 0x16d41058be9104e 0xbe42b5855b0d76))) (q (q (w 0x9ac00a81e30b32 0xab45138d330562 0x1e4441480f50b3a 0xb8447785910b1a) (w 0x1f6c0ac8239105a 0x12943fb84a3100e 0x17c3ba801f0e86 0x82e02f8b9082b3)) (q (w 0x1eac07a88630559 0x1d0c0ac820b100e 0x61200fc01f00be 0xef41f1405f8256) (w 0x61600f88e082b3 0x3345988a4d0589 0x15d448c85610d72 0x8e62bc85a48417)))) (q (q (q (w 0x1ef2162c337129d 0x81c51042f98b1a 0x243c34b8b88860b 0xf8600f87bb0f82) (w 0x82c56b8b3f1451 0x1ee448788ff19ba 0xf6453b85b08417 0x1aec3e284450a2e)) (q (w 0x189430f86970ce2 0xa043cf8129060a 0x129439b82b504d6 0x12843df87c108ce) (w 0xc144bc8d14856b 0x2aac155879f04d6 0xf8c2bc859887c7 0xad426086970f8a))) (q (q (w 0x61410587cb121e 0x1f0c3b484a50e6e 0x7c1f084a10f7e 0x82c16c890e8417) (w 0x1ef20c2c185003e 0x7c0c287c90b12 0x6165e787fa803f 0x1e62105c6891919)) (q (w 0x1b82105c20b1a1e 0xad63d687471a42 0xf8639e8d210db1 0x1b221f1cc07112d) (w 0xbdc5f64481833a 0xa1c14785628a43 0x82c34b88968a83 0x15c634b820a8ac7))))))) (q (q (q (q (q (q (w 0x16762b1847d04d9 0x16863d288990ff5 0x16fe3d78207106d 0x82c00f82e9089d) (w 0x170a105cb910b3a 0x1cc1f2c57d07ca 0x17e60e48a908bdf 0xc5c18882870799)) (q (w 0x150230bc01f0416 0x171c2a7893109aa 0x82c188861700e6 0x12043884617803e) (w 0x12044a28c008903 0x78c06c80f5170a 0x2341868931008a 0x185c2fc8ac30482))) (q (q (w 0xf32022c01f0416 0x177457d430d9222 0x226413b860f055a 0xc3447b807311f2) (w 0x2345c28193030a 0x90402283130366 0x7c10585f90c2e 0x7c5618b92808b)) (q (w 0x251c1054045808a 0x2f62022c045003e 0x2b0c39241858392 0x116022801f0417) (w 0x1a24186c4c50a81 0x7c189804504da 0x6fc2ce87248c2f 0x1ba20dfc01f0c2e)))) (q (q (q (w 0xba4188459d8792 0x18660d98bd88c2f 0xba418983df0605 0x2d5c34184b08607) (w 0x327401c81190836 0xe4424a814f066e 0x64c0ff82d70b3e 0x2fe42c282910516)) (q (w 0xc4c2308d0513ca 0xbb428f85c50b82 0x185c30c8b850482 0x2340df89fb030a) (w 0x171c181801f008a 0xe600f81bf030a 0xc4c18881c904cd 0x6fc00f82e90233))) (q (q (w 0x31ac18940398072 0x1ca0c2c1b301ea 0x131403941bf8a82 0xc5c1e681bf0607) (w 0x7c0228039050e 0xe465618480837f 0x251439f8c1b1809 0x17e45c28391079b)) (q (w 0x78c0df82410416 0xa1c15682ab01b2 0x11401c8185011a 0x2e4c39241bf803e) (w 0x6fe0df801f1586 0xe46394824f0d91 0xaac06c81e30799 0xc441208193055a))))) (q (q (q (q (w 0x23418981c9170a 0x11401c8185037e 0x31944774039803e 0x7244f080391222) (w 0x99c00f81bf0626 0x6fc18983110392 0x342433b4039803e 0x3640f18149127e)) (q (w 0xaac51e82d7120a 0x26d43654045855a 0x64c0e483d30da2 0xbd4349826c8293) (w 0x12944724185803e 0x129424083ac837f 0x27841888261037e 0x7c1f1877104da))) (q (q (w 0x6fe0c2803904da 0x128444a81030d11 0x9b400f89fd0072 0x5241894103830a) (w 0x128413684a51156 0x6140df81030ee2 0x40e01c826d003e 0x7c08182ed0231)) (q (w 0x15f45f6411987c6 0xf7c2278cd08293 0x46417485c70626 0x256a0c2c01f0206) (w 0x333a0dfc1c907be 0xf7c3c685c71526 0x40c08c85c717b2 0x6160c28897003e)))) (q (q (q (w 0x6fe5ec85c7037d 0x4640c28103003e 0xbdc2f741039722 0x7c0818c070233) (w 0xb5c482814e830b 0x9b64c18716829f 0x614176c2670621 0x7c17b83130392)) (q (w 0x43e435810e830b 0xeb62e383df17b1 0x129400f8ac30e21 0x9b439043cd8072) (w 0x12942fc848104db 0x2f621efc4a10e46 0x128456183df1142 0x16ec087822487bf))) (q (q (w 0x9b43d488050dba 0xeb4390410f8902 0xf342fc83df021e 0x40c2528ac317d2) (w 0xe42508185003e 0xa3c2cc8364821f 0x2b0c0c983131262 0xe4250801f0206)) (q (w 0x40c13687228207 0x7c5618be9079a 0x6fc01c84a1030a 0xe6087801f030a) (w 0xe400f8ac305a5 0x40e46382488073 0x82a043c19d010d 0x7e00f808d0072)))))) (q (q (q (q (q (w 0xe62c084070b85 0x43e38481a50f89 0x6160cf81990ded 0x6fe0cf81a50dd9) (w 0x47c3cf88af15d1 0x1f220bfc17f1306 0x5fc2c48461136e 0x1ef438c85ad121e)) (q (w 0x7c3df8737030a 0x5fe25084a90446 0x82e37f858d0e15 0x1bfc112c5890e19) (w 0x12a417b80388493 0x162406f870c8073 0x7c01c8118875b 0xab201cc4a90446))) (q (q (w 0xb5c48281199936 0x66437543cd84e6 0x9840e943df8e22 0x5fa1f1c3130622) (w 0x1624420417f8072 0xab464e8044889f 0x116188824104e6 0x120640085890fe5)) (q (w 0x18442f883d50459 0x99c60385ee87ab 0x161646f87bc892b 0x170c2c0857d1219) (w 0x1f222ccc4b108c2 0x166420d842b0ede 0xbec2c288570cf2 0x1cdc0c286f70f76)))) (q (q (q (w 0x88c00f817f0072 0xe601c87190952 0xc4418981b70929 0x1b6a0bfc22305ee) (w 0x243a215c6ff0346 0xbec38c43e587ca 0xe601c817f07ca 0xaf40bfcd210db5)) (q (w 0x119c40943e187c2 0x19c36843e58962 0x4e415e449582f6 0x2bf437342bd894e) (w 0xad22c2c3c70b12 0xf543a6889b1882 0x17c430882231706 0xf843d342b58d06))) (q (q (w 0xf9434185f1056a 0x34844e486c6856b 0x339424a43e18252 0xaf415a43e187c2) (w 0x7c615843f0952 0x1cfa15ac4a90446 0x25d20bfc7a702fe 0x8a40f182ab09be)) (q (w 0x1d2c60d8747040e 0xf8439a86cb0b1a 0x1a0c30885f102fe 0x12a4111801f0b8e) (w 0xf420bfc241056a 0x204c36d808707a6 0x211a043c7a70e7e 0x33bc2c6833505b2))))) (q (q (q (q (w 0x119c4b7844d0f6a 0xaf621f82410962 0x106c2128a4d0d4d 0xad40bf8087057a) (w 0x9042548223003e 0x2f9c2c28518810f 0x1b920bfc3130386 0xad61e3858d0d2e)) (q (w 0x25143ff81e31925 0xad437e80df0b1a 0x88c00f82411796 0x5fc5f38c010952) (w 0xc4c0c981c3170a 0x15e440d417f8622 0xf4c09c858d103a 0x128409086dd100a))) (q (q (w 0x64c0e1808702fe 0x2012043c3110626 0x12843808be91382 0x12a4111801f1726) (w 0x2e5c4f583d48243 0x48434189250482 0x1c445df826c8243 0x64c04383e30242)) (q (w 0x88c00f83130622 0xda425340878952 0x70c02283cc8243 0x1c3c2128812808b) (w 0x5fe0e183cc8273 0x74a136c8b1103d 0x486111801f0242 0x48411180450625)))) (q (q (q (w 0x28f407e40458626 0x9cc09b8121855a 0x88c00f81d315a6 0x114250817f0952) (w 0x2002022c4a90626 0x11404340d581aa 0x15941b240458d5a 0xab451e80fd018e)) (q (w 0x7c17a8287051e 0x11602284a90446 0x21e0ce81a30dd9 0x21c36581990d8d) (w 0x240c5988a28810f 0xad6513817f8946 0x3204634817f06c9 0x3204169417f808a))) (q (q (w 0x2032022c04502fe 0x11dc2db417f889e 0x1a5c3e442bd9006 0x1f1400b890f0b12) (w 0xe402287bb078a 0x271c4e443358952 0x1efc00b812908ce 0x1bdc3e583350942)) (q (w 0x11439b81850f3e 0x12a4111801f0072 0xcd421287bc866b 0x7c01c80450dee) (w 0x1f2219ac4a90446 0xad64878589056a 0xe40228335002e 0xda438c40178952)))))))) (q (q (q (q (q (q (w 0x2b4a19ac4670f7e 0x1a0c38c85f1111a 0x1ef421280df0962 0x61437b87cb066a) (w 0x7c01c80450e6e 0x5e00b84a90446 0x1ef219ac13315a5 0xe40228017056a)) (q (w 0x2f2c0e18a6c802f 0x295c2e4852f1726 0x64c53683de8073 0xad60138950808b) (w 0xe617f80170071 0x172455584db13e5 0x79e0e181e686d3 0xf363da81291041))) (q (q (w 0x1b421e8c07d0771 0x5dc03386dd0252 0x1dc26143df82f6 0x1ed4103883c87c3) (w 0xf9607889cc87c7 0x1136133828f0621 0x1d2a227c28f0625 0x21743914495998e)) (q (w 0x14662ca807289bf 0x522c2ca11128d 0x20321c1c3250706 0x202a2ccc709084a) (w 0x10943d3459f986a 0x11342d245bb8dea 0x17be03c8b64889b 0x17e600a81f116e5)))) (q (q (q (w 0x55a30ec0fb0c7d 0x25c64541438286 0x1886111898e812f 0x38231dc5351629) (w 0x79c00e40e1852a 0x18f629e863c83cf 0x3152278c52f09e1 0x6a4077463f893e)) (q (w 0x192629f86ae81df 0x17ba328c1ab1a8d 0x14d44ff45ef8946 0x3160628c9c8cb3) (w 0xfda23ac53d08e9 0x132c54a43f78b8e 0xe5e26683968d13 0x18e2345c1bd1aa1))) (q (q (w 0x261457b46398336 0xe660ef83988d4f 0x28c2055c0110155 0x42c055457b8af6) (w 0x1abe2978ae48157 0x209235bc2f705d9 0xe447746bb8a2e 0x29446658bbc8d7f)) (q (w 0x355440647138b12 0x1c4c5288ccb0e8b 0x1c4e35f81cf00d2 0x2e1a3a2c7450db5) (w 0x6dc528882714ae 0x5ec425817c836f 0x1c0c52880df104e 0x1eac5088825040e))))) (q (q (q (q (w 0x1b7c03382230b0a 0x161445487248b0b 0x1c922c2c19305fe 0x1d0c2c287598386) (w 0x6de01c8807036e 0x1616277852f0d49 0x15123b1c3270ac1 0x145c127817b0bce)) (q (w 0x20e441f80df00ce 0x163438588470dca 0x15141ea86aa8bcf 0x20340338517049e) (w 0x179c40986db1016 0x2944111844d09ce 0x1c4c49681cf0326 0x28440db81bb092a))) (q (q (w 0x113460386b6889b 0x6dc38981cf0446 0x16846368950889b 0xac414183c901fa) (w 0x17b40f1860d0556 0x1b44033817b128a 0x1baa1b4c36919ca 0x226430785dd0ee6)) (q (w 0x168403386c88b43 0xe4439483690e4e 0x28440c98a510e42 0x11340e781c70e22) (w 0x1c4c0db892d0376 0x6ee63a85f8836f 0x244a1b4c3b50f4d 0x16c4d443918072)))) (q (q (q (w 0x24b43e98b6d17ee 0x13cc15683910b1a 0x19ac143828f0b4a 0x1cc11181b70626) (w 0x24bc04e80ac80b7 0x3c5fb89d30742 0x169401d81210026 0x320c4a14121925a)) (q (w 0x48463a805b0d0a 0x135c0f884d909e6 0xa1c14789310b4a 0x88c1c8892d0cd6) (w 0x16e03981b70626 0xc4c02d828f19b5 0xc4a02dc1b700e6 0xf242404121836e))) (q (q (w 0x24c463f85c8836f 0x48413b8391851e 0x6dc034405b80b6 0x202c21387068243) (w 0x7b429e84f6836f 0x1e9c21187aa8743 0x14f449e8474876b 0x1136046842383da)) (q (w 0x8de0f6853d046d 0x135e046825d062d 0x172427bc53d0119 0x119c258405b80b6) (w 0x1fec1e486e08b43 0x180400181e88bcf 0xe0ed85f30c26 0xc26484cd1825)))))) (q (q (q (q (q (w 0xb34117821b03ea 0x18341038899060a 0x17a42f688c71302 0x163440640038252) (w 0x7d644d874683b7 0x1d0210dc3b50f65 0x146a1dacce319be 0x1cda264c0770006)) (q (w 0x1b4a300c185037e 0xaa4117460f8346 0x69437a422f8452 0x6ac0ab42a98f3e) (w 0x1ade0d888fc8cd7 0x1a9a369c08513d9 0x6f42ab46e1827a 0x117607a845c8aaf))) (q (q (w 0x1bda389c8730611 0x6f40b3460f8c1e 0x1c640cf87108ee7 0x1eec0cf873c8eeb) (w 0x1efc55287ba8eef 0xd84089477f8f86 0x67c33b4361822e 0xdc056467791a2)) (q (w 0x1e9e13782cc8f03 0x31ea3eec28315b9 0x33450748178352 0x20d61458b329037) (w 0x32606480cb0ad1 0x218e0d381a50d8d 0x16ca14dc29b0e31 0x83416d486b88ee)))) (q (q (q (w 0x3c0a5868090e3 0x221c12688d88d03 0x21d6126854490e7 0xe6a340c3810d01) (w 0xf9c1c440e181c2 0x684364439b8676 0x189e079862690fb 0xbaa440c4ef157d)) (q (w 0x21f4375488385c2 0x1b1e1e486c690fb 0x1112444c19b0d91 0x339c3a1488b8252) (w 0x2b2043c0870e06 0x1ddc3fb48998076 0x20940cf87c28eef 0x1d040cf87be9137))) (q (q (w 0x226e44d87468e83 0x1efa44ec1970dd5 0xf1408748a196c2 0x228e0cb87b8821f) (w 0x1b7a454c5791439 0x218e43187030342 0x146a3a0c7411029 0x22ae046862f10ae)) (q (w 0x1d22457c1030bd1 0x71c0f248b197d6 0x1aee35d8826917f 0x2762466c5170b35) (w 0x1dd439248d586d6 0x236612f823c8eeb 0x183e431860f0f81 0x232354c2070d51))))) (q (q (q (q (w 0x227438848e388ea 0x22ec67e489d8e32 0x23a60f78b2a9177 0x5244fc89f1485) (w 0x32c45748053026e 0x23f609b862c91d7 0x23f2485c6511349 0x1aec416413b8276)) (q (w 0x22ee45d89908d77 0x12f247ecb850455 0x67c3a6490d8372 0x67c39949239056) (w 0x30243a349258f22 0x2ba40298cb0925b 0x24fe59f82ac925f 0x32f2444c8890e21))) (q (q (w 0xca43b14941804e 0x37407087328ec7 0x38649f856681bb 0x2b122b3c5790d71) (w 0x1d8c24488d71336 0x236c4c244898aea 0x24fe42e871691b7 0x83e1078b4d0a25)) (q (w 0x2582289c3c51051 0x5a24a3c2a1053a 0x71c395494980b2 0xedc25d80a704c6) (w 0x152431e8881093a 0x2adc263854f13ae 0x343c3cc87e9149a 0x13bc56684ef0a5e)))) (q (q (w 0x253e3178aca814f 0x904471495390ae 0x327a471c30919fa 0x256e6658959814e) (w 0x256e4ad81c50e55 0x13ec20c83db06e5 0x13b43218545083e 0xd0c1d583c3077e)) (q (w 0x1a442ff81e90002 0x8642eb85d10c9e 0x253430686550456 0x17ac2f681f70cc2) (w 0x237c684885910c2 0x6126807701be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10962522408212892592038465779626861628013003661337),(1,5821333838919109726230351664373774),(2,36271648783038509220282407),(3,14794586003383372562438),(11,1004403328727646255),(14,12886425686),(15,123160269013145),(16,7379490350989369811084),(17,12483739734),(25,932345738448478343),(28,106115153797167),(29,128103306305670),(32,8966189605740598313094),(33,136904298455126),(34,869281599702442017),(45,14899749047),(47,122407096840672632358789126),(52,16644177936),(57,2031858),(65,842259452384034902),(67,1008893188151312417),(70,1425454),(75,932341339932188702),(76,589326561720673477681269047430),(79,195614173281016867888986054670),(83,1121529364297293938),(85,616559730283776518244101374091),(91,15973810371),(95,453120210480749292626196684832),(98,103366643605651),(100,133605830647955),(106,136355683876942),(107,8006841779632104186002),(110,100066162573335),(112,73753441132045579616444594),(113,720663361888641039),(115,1139547611231649980),(116,981886983952621703),(119,716158662683549838),(127,100065759912075),(129,1032515439619671655611281924127),(134,1089984367172657249),(135,8855301930078433828897),(136,66801121247810366739685512),(140,65893209479055873278173322),(144,136353267449969),(146,86742825904327642453377050),(147,113261912186958),(156,1134990677303369817),(157,1022419930287661190),(161,8191340757661487718547),(164,1139544312495554748),(167,65893393987040002270527634),(168,981886983818403975),(169,1121512869139595417),(171,8191178615430451511443),(172,16617317566374386972359879544117739526),(176,8966099507358228168842),(186,264946673867810079443064709137),(190,1292559484488859662),(191,16644964464),(192,1117024657037074511),(194,864774697848676383),(202,869242009297346577),(214,14020088509750865256508),(218,123708548309145),(219,1053925883809448025),(221,8191228167670803456138),(223,711652310518341665),(237,16107069552),(238,23757471843),(240,1819509227992186914),(242,9187491980682326179997),(243,102265118662742),(249,8781668101465398689926),(250,747786512751789650465547075598),(258,11585037196439035723823),(261,16241590296),(263,581900130816564151434351984796),(266,133054732099662),(269,1117015865373171770),(272,14898962518),(274,136349643104280),(275,123315045737123898500702274),(279,747778050492341194612722188326),(283,100617126535338),(284,16712098024),(285,16107044919),(290,100617059295385),(292,16644243480),(299,71032730835103358228185226),(310,16644784218),(311,9150639005139001606187),(312,1378164161762451474),(314,12282282131),(316,103366643630227),(322,1099011912359174291),(331,122406174417886809864421391),(332,37782510941182860168790047),(333,864776900026572833),(335,16644980823),(337,136905372393622),(338,13577366650333239771184),(340,7084387477404552478753),(345,1080977172749623354),(346,122059683455111),(348,453113559839192391425502478367),(350,940910601039015841510602686524),(354,9150679567226556227782),(361,2031772),(364,136905507037367),(369,76473745668180419538337980),(373,27808651491857247890653210),(374,1080970026058891408),(380,12885844032),(384,16711753881),(385,16644923619),(386,94904624852840169098043423),(390,16309379261),(394,1139534415682314393),(408,14794739153262386675778),(410,102816619421853),(418,1468216364308684806),(420,932356187030143111),(423,113263121064070),(425,1914073277308387342),(432,5903647236803349577862),(433,1013430877135913114),(434,1982620),(436,1116994972370542650),(439,1139544311153205436),(440,262473514905463726972644950026),(443,133603280773274),(449,1058459725509836934),(451,981897982156300426),(452,70730351792736862400528588),(453,1053962173263995018),(455,7637672708777528352904),(456,1094496767926788274),(457,10551794345579341144090),(458,6368958896100940945218756199923752),(459,307042076882487431396084695084),(460,13578425000094364835885),(461,73450877617735296687448270),(464,1117024664151318703),(470,1116976276310319127),(472,999846400638591007),(473,113813011087502),(474,981871590654828571),(477,71939277553795349765021835),(486,9298140900131283918875),(488,8781650092015765037195),(490,130872971697813208642609166),(491,76473561196237182259921067),(495,708167595791243854139286085654),(496,23878019120503932116525078),(497,9298212957725321977899),(498,12282175635),(501,119860996235410),(502,73148129640482377456369810),(503,133055538421906),(505,15973605535),(507,8228121655819296432294),(508,596759038323855116732902801568),(512,3813563557017258452111071658619218261641871366),(515,1121530462668038296),(516,133605831155925),(518,9335174031207931805853),(529,12282364079),(533,684626314707779617),(534,12550856727),(536,1013429226861772953),(544,13355924648406880313355),(547,129207314800782),(550,12282363950),(551,16443252896),(553,1071984268556034183),(556,8191345281055680061597),(558,6752197464743073595422),(559,70730536269184798213693594),(568,136352327458880),(569,1013431426891710658),(570,106664910258351),(571,8855491110951476633678),(573,1139544312226996437),(574,1080977172481187927),(575,131955221250145),(576,16644685902),(580,9335174031211086225629),(584,12685107286),(585,41875225666782005104206695762565955729),(586,16241639454),(587,76170628670473784838586524),(603,1121530462735163553),(609,14206428078128464511811598),(611,16242262243),(612,2312459641490674747247342876098591),(616,71032583247640519492722845),(619,132504104468526),(623,86446239585456102966550550),(628,66498483964537087903039633),(629,1121515067491705015),(632,16174882992),(635,1957934),(639,5866771764703841624203),(646,8707921672963121168558),(647,16644276311),(649,1089994262777307215),(652,1982585),(653,86441553765684210439553055),(654,846779546028187787),(656,1139544862251368641),(657,5903647235703502340231),(659,139104530292919),(664,1013431976714248337),(665,932353984919879819),(667,1139547611030438076),(672,16309305533),(673,14508844000472858901004305),(676,9298244511517399384267),(677,9187564045425740357826),(682,9335137998562622144669),(683,56825306493165181198278795),(689,1974454),(691,1121529913046417620),(694,1121528814138826838),(696,16712081590),(697,36272091640008665385730114),(701,76473524289237686672859340),(706,16712081457),(709,8302025737250526199961),(713,1801505829296980022),(715,133603213418650),(716,1080947480969617497),(717,109411771653779054783848495),(718,1134986279256989775),(719,1053965468308422745),(720,12987070831177367224352),(733,837753100084912186),(735,8855491099955487432747),(741,14351864145614343323654),(742,9187573052623585460403),(743,14499438098204019736582),(745,14942159955973048975366),(746,15089733908562725388294),(747,1842027226129039394),(748,20771479611373918284407259527203119136),(749,1445717610041507888),(750,3514655),(751,3547451),(752,76473450376141908490027165),(755,1053955572166959210),(759,986376289995858059),(760,3547423),(761,1769969632091111458),(762,1787984030600593442),(763,1805998429110075426),(764,873798943695323274),(765,12282150958),(766,8191075032088930623635),(768,864778000075071521),(769,10883876259756947619846),(770,12281298967),(771,3318087),(772,18777373921608059592012752877174996998),(774,3481903),(775,1008911879848984609),(776,3547439),(777,34458075451054093767082002),(779,12953542832),(780,106115422740633),(782,8191178615430451437703),(783,3383611),(784,1080969473349263407),(787,932333094467477639),(790,124804368777350),(795,3547457),(796,2398346971400487747601),(797,133606435012778),(798,127558516924591),(799,123709823377553),(800,14942313105852063088706),(801,15052993570294320398402),(803,66497856824778177679360139),(804,932341341542989959),(805,1094505567106998442),(806,80273610948675),(808,999886538987937931),(810,3481935),(811,3514703),(812,1094503917638238408),(813,80273610948709),(814,1139532215182966941),(815,3383639),(816,3449175),(819,1058442130840871051),(820,12802603372845937917984),(821,67102135213101559642742929),(824,3514715),(826,1139547611231568050),(827,58034269170230913495998497),(831,3514721),(832,8929224051203115540619),(834,1089951383434608754),(836,4427691495236538007586),(837,8302034738949739716753),(841,12215091287),(842,32644945066125572801159182),(843,16712098033),(848,1080944184179867760),(850,132507124957233),(851,8191340768109532520602),(852,264948790484262719457119920175),(854,12953550881),(855,75264524164654729448087584),(856,1116972981198831736),(857,1053922586415644778),(858,16913465468),(859,8191196629278802469009),(860,1099011914909565140),(861,9298240005718076661856),(862,3416445),(863,1117015865843703855),(864,8377184878184582828580199610146858),(866,3383659),(867,684626315781464088),(870,15772426447),(873,8191142586083274047633),(880,8191340768109532520587),(905,19647258394225192691089440),(920,1071980970021150855),(928,8265123235304366096417),(930,131955220938838),(936,139104932790485),(938,297135834677153674679797694488),(940,1008912430208786528),(945,16376553667),(947,1794255),(950,1121524412534620214),(951,16980582616),(952,123157516910679),(953,56825306493165181198278796),(954,1008911880251736097),(955,8265069192108837552161),(956,9335174021314206253216),(957,139104530170044),(959,856725237389638869256136818714),(960,7416311777693990502540),(979,6369290704535133481679323430084634),(1006,1094498968963309715),(1035,8191178614880561479833),(1037,14161469587),(1050,16980345011),(1061,8264925050529462878257),(1062,13429788191944845393964),(1063,864786795631353905),(1064,1117015866715603057),(1065,1117024664017289336),(1066,11142049619144025038865),(1067,3383583),(1068,19647258394216945615552526),(1069,73450951463258936370118850),(1070,10551947470165694996502),(1071,5801383230797183359292692140400662),(1072,19647110820264355939139598),(1073,1008889889078911009),(1074,8264979067335235330075),(1075,133606435258566),(1076,3383599),(1077,940906974040069923420387262524),(1078,1071978770998050831),(1079,2892091),(1080,842270998598467723),(1081,34154552733070276633559054),(1082,13577312604388730609711),(1083,34156139382775536758947882),(1084,589326561720601409641400811574),(1085,8781650099164000411787),(1086,702645114417717281),(1087,16712081497),(1088,75264524673635164821766338),(1089,309512818472836928721450778650),(1090,100617059246215),(1091,11806425149669892284448),(1092,711654512695713825),(1093,12765561280206010277919),(1094,1288114707726852118),(1095,10551947470165694996494),(1096,86441775180659589822799886),(1097,8191178615430451503246),(1098,16644489303),(1099,2031798),(1100,70425832635282603967086726),(1101,8634085138376321482785),(1102,864778000343957537),(1103,601709588411321238805166506118),(1104,8043645190835213647905),(1105,878307482668359705),(1106,19647258443765338347929626),(1107,1089984369185931361),(1108,136905507086552),(1109,97022716900882642953830431),(1110,123709823869088),(1111,710651029405472784137509625887),(1112,8855491084563197567006),(1113,136355549880537),(1114,100065759387672),(1115,139104530170013),(1116,80273610948694),(1117,309519165923766780676683456544),(1118,2892097),(1119,9187491980682326450333),(1120,3383643),(1121,29319845736440270149992480),(1122,7600878300365559554063),(1123,3416379),(1124,2580767),(1125,10551893420373096783894),(1126,896306371543924372040243961903),(1127,1134987379708313724),(1128,864771402066083904),(1129,1008886590141939808),(1130,109412398870107956041179215),(1131,1139534415615557826),(1132,8892402596457726746766),(1133,8191340764260302307484),(1134,122060556427459),(1135,86441406191725022686732313),(1136,12886392896),(1137,96721223730091791860858912),(1138,12215107614),(1139,819735405792378934),(1140,1071953480082661511),(1141,73449401725068868234485894),(1142,1139532216458084546),(1143,16644833376),(1144,8191286701821508403339),(1145,14315123807345938333762),(1146,15973752991),(1147,16644522042),(1148,16644292638),(1149,123709622239385),(1150,91281500151110780208930858),(1151,139104933011672),(1152,9335174031210079535316),(1153,16712098008),(1154,103366643826827),(1155,8191196639724632793227),(1156,29319845722916825407553568),(1157,549693438037000790127145959448),(1158,1013431976445862033),(1159,16241918016),(1160,16712081587),(1161,16242180192),(1162,1053945679448522926),(1163,132504104698031),(1164,1139547611231699122),(1165,133606502391978),(1166,19647258394225192422604814),(1167,15973753039),(1168,3416411),(1169,9150593953745940783137),(1170,8264961087019841667105),(1171,1139547611231748312),(1172,2744607),(1173,136904834941014),(1174,8634058098081557733406),(1175,1094478076094898315),(1176,12685074598),(1177,12685074607),(1178,127556637876399),(1179,100617059385486),(1180,999912929012080779),(1181,1134992872366907451),(1182,15973507238),(1183,86445058993852977741291542),(1184,8781474434036232544391),(1185,1013397337668722827),(1186,14508844000472858901004302),(1187,19647258443769185967489047),(1188,66496823744058005491163275),(1189,23878683284360327426474001),(1190,3481969),(1191,15200680102428179562528),(1192,122059683381383),(1193,10588994084000791658528),(1194,2974017),(1195,1634842402890383392),(1196,9187568543526064095346),(1197,1121529363223027826),(1198,8781650092012610896007),(1199,1445688469694595098),(1201,2028448957264014187361744988487686),(1202,247607956756593337525648572422),(1204,19647258394225192691040270),(1206,1071985919098314891),(1208,1071985919098216587),(1211,3481963),(1213,16980476124),(1216,3416427),(1217,29319845736439718850330655),(1219,8191075032089131950227),(1220,15033327712),(1224,14020088508102268911676),(1227,864770300876283968),(1228,1013431976714297501),(1229,1121520016837673154),(1232,1058442130840731787),(1233,119310837670039),(1235,60452194623461913275760774),(1237,1013430876934185105),(1239,8191075032088930558091),(1241,1094477526070542490),(1245,133603213631638),(1246,133605831188693),(1247,116009685147786),(1249,1139544861244612796),(1250,6715398548333900587023),(1252,10551929440923711389721),(1253,1094498968359362743),(1256,309504657042854804172140847118),(1258,1292566082363932698),(1259,1135044011470176477),(1260,13356005721448725102666),(1261,136905372844208),(1262,136905372721328),(1266,16443203754),(1267,12765709902292852490266),(1271,8191286701271349903505),(1272,16309305554),(1273,136905506963639),(1275,5866758253904959512715),(1277,106115422724249),(1281,6125535304632931208008994249834530),(1282,1013431976445812881),(1286,16309379282),(1288,1925342),(1289,71939757254709658328088714),(1290,927841585306451985),(1291,8781695138457936527554),(1293,9150666055327558467782),(1295,1139547611231781084),(1297,1090000317541212365),(1299,133602944999571),(1300,136905506832567),(1302,16175161566),(1303,136905573965977),(1306,123709823844559),(1309,10551893412126692425745),(1310,12282380423),(1314,1053958323832209555),(1315,2312358119223856406878364540985354),(1316,12282150951),(1317,133605831123122),(1318,16712081624),(1319,23879015370781403396653070),(1320,1974494),(1321,9335151511563212128460),(1322,8670924591577570017474),(1323,1818831),(1324,1080963975791517750),(1326,1292583126337929242),(1327,846779546229530781),(1328,8296213655892576140887563882840074),(1329,123617277192009961460531234),(1330,1071978770997559371),(1331,1121529914053034197),(1332,1013431975707648145),(1333,626472924366164548418442690754),(1334,12953321629),(1336,128108339847346),(1337,1121530462869053618),(1343,14020088509751939129436),(1344,1085498367248244934),(1347,1085498367919333575),(1348,9298253519816232632522),(1349,133606502392010),(1351,1085496717980950733),(1352,132504104468625),(1353,15772442679),(1355,136905574064281),(1356,309514329630174497402702397472),(1358,130857051955366),(1359,986391685037965469),(1364,138554640253129),(1365,133603213631654),(1366,995415927595483293),(1367,76171182144862937690120394),(1368,16175030431),(1369,1071984269831094446),(1370,16711065689),(1374,1080977172481187894),(1375,8781695138458674774210),(1376,1121515617918664857),(1377,12953297049),(1378,136905372664009),(1379,11806479192865622130720),(1380,6715331001493094449206),(1381,11806479192865622065184),(1382,16980582632),(1383,139104932823227),(1385,102816619405466),(1391,76473745663678469178458306),(1392,133606435135689),(1393,136905573990601),(1395,927841588461051958),(1396,1094478076094898330),(1397,136905506832571),(1402,1103497920874348738),(1404,10551947470165627813902),(1407,1008906379673067574),(1408,75264598438093461590319316),(1409,869298093987979421),(1410,1094477525197996179),(1411,1080987069697146934),(1412,1080963972637253686),(1413,819734303528837174),(1414,6715330993793694179382),(1415,927841586380193809),(1420,4464548965583463874585),(1422,37781330205425513064038426),(1424,1013431425616593053),(1425,8302034751047253639325),(1426,14905419607257471377442),(1427,102815746990234),(1428,1139513521471725722),(1430,133606435135701),(1431,1071977121730609294),(1432,119861331779730),(1434,8191345260711358758966),(1435,71939720181062681064751242),(1436,999920078253801619),(1437,8301877102517555536017),(1439,119861331779735),(1440,133603280773290),(1444,14631223386),(1445,136905506963643),(1447,954876934147858626),(1450,549704017281778184386761113630),(1452,873796744135131270),(1453,71939720181062681064857742),(1455,12282355862),(1461,130857051480199),(1462,824246153117778006),(1463,1071980967269425287),(1464,130872971751863002314694698),(1465,873798944165191818),(1467,1071985919098724522),(1468,837748703112060986),(1469,927843787484307514),(1470,1080977173152276544),(1471,1080987069697228864),(1472,1080943082923106383),(1474,927828394320977935),(1477,1008911880251637793),(1478,1080987069696950302),(1479,123152886317135),(1480,15033876576),(1482,16912924796),(1484,113257281757270),(1486,7600923336362504347663),(1487,8929021365024385925136),(1489,96768768688270),(1491,927828394321518622),(1492,927847086019190848),(1493,824256600088977543),(1496,1071980969953902726),(1497,1094505567106941094),(1498,999886538719502471),(1499,121510666330258),(1500,1085498367650685073),(1505,1080983771161567322),(1506,132506722099376),(1507,27381350499),(1509,131955220938849),(1510,71032730812578761746538634),(1512,927825093706129432),(1515,1089950282312196193),(1516,12953542816),(1517,1139547611231781052),(1520,1080987065535692879),(1521,131956429406352),(1522,1013431976647196829),(1524,1135030266030686301),(1526,1139544862251368636),(1527,1013432525933666450),(1533,8781704123664945242278),(1534,139104932954299),(1539,16980582641),(1541,12765628834750780792858),(1545,13355929156955920621615),(1547,8043735295270669844679),(1548,8043708269824413597895),(1550,1121530463943221474),(1551,139104933011691),(1552,16711876809),(1553,72846562340434513287987376),(1555,1121520013012099225),(1556,123155503849561),(1557,136354475475033),(1558,716156463526002742),(1559,9298212923638247186507),(1560,927825092632322126),(1561,16443170982),(1563,8929233021562488823895),(1564,1071953480082833547),(1565,15772401839),(1566,8302034744449780940953),(1567,129203220398110),(1569,58639839069350577686372486),(1570,1818799),(1571,123709756276893),(1572,68010268703093799133618329),(1573,972865490979594376),(1575,1139545409590984898),(1579,16712081644),(1580,16175055023),(1581,71939794188743398680805580),(1584,16980123824),(1589,12685074582),(1590,12282093703),(1591,8191178615430451536019),(1594,999899733328912531),(1595,15973703839),(1597,8191178615430451511449),(1598,1090001967412740294),(1599,1099011915781652647),(1600,12953313437),(1603,589327769465779870005114003590),(1604,16712007869),(1608,128658095661235),(1609,16308953254),(1610,12282380463),(1611,16308953263),(1612,13355924648408021327914),(1616,117112149868722),(1617,15101190319),(1618,1071980420265492622),(1623,129758144315562),(1624,1094478076094898346),(1625,133603213631623),(1626,12550856854),(1629,75263934283211826116313222),(1631,100617260589203),(1632,12550856870),(1635,10604142622),(1636,86869069873182),(1637,1843407),(1641,1094498968896159890),(1642,1013431976445862045),(1645,16712106225),(1646,139104933011688),(1647,981870484633411611),(1648,8633913996085943459883),(1649,711654509138894875),(1652,225322920576877649162462814222),(1653,16980123808),(1656,13825368142),(1657,16242032718),(1661,12322780866295170981919),(1662,11806425149670160719904),(1664,1621361843598065703),(1665,134703195054263),(1666,16443506784),(1667,8265069139324829949967),(1668,23878056036510077672480790),(1671,1982519),(1674,109412398870107956040917039),(1675,1013431426757107798),(1676,72542633510316360774828172),(1677,1990851),(1681,122408351372412926619615298),(1686,131947905597519),(1687,123315045737123898500644930),(1689,12282175623),(1690,91284746309640615218200616),(1692,122059683405959),(1705,12953264214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2535828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc24185821f0ea9 0x18343178545045a 0x9342f68857129a 0x364148811683d3) (w 0x16ac27381e91196 0x43858439152e 0x343c3af87e71062 0x1dc053883f0b2a)) (q (w 0x203c3a58ccb0ffe 0x2c8425f400192b6 0x1cac1808439022f 0x1fa400081970e16) (w 0x169a000c95b0e96 0x2c74423421f9866 0x141c40e85c10252 0x85c0ff84e51446))) (q (q (w 0x1ec40048941005e 0x904139828b01fa 0x11d415584391336 0x9d4498821f16be) (w 0x7b429e874b0fd2 0x343c3cc8001011a 0x1c2c21c821e86e7 0x2340f68373032e)) (q (w 0x1d2c68787990002 0xdce1e4883e8003 0x1b940e78a6d0e55 0x29c00087c706e6) (w 0x2432000cccb0ffe 0x44ac80a7893e 0x2564534872a86e7 0x127c3f483731336)))) (q (q (q (w 0x194439540018002 0x1cc665800086e7 0xe412687c68003 0x44148d0f0f32) (w 0x25441c0868487b7 0x107e250853b076e 0x20fc0008bd71051 0x131a27dca4d09db)) (q (w 0x3dc5ac8bb10422 0x7b449b8b5f0556 0x1ffc03b808d0a7a 0x141e68787990fd2) (w 0x20a4233876f108d 0x136410f45d18002 0x211a2ffc5ab0766 0x15fc4a683db054a))) (q (q (w 0x24dc19e866f0efa 0x15c1bc84431072 0x1e643f483670706 0x139c2ff86851a1e) (w 0x20fc2d585a70602 0x1e6401985d1149a 0x103c20f881d1a1e 0x414f8c3709f6)) (q (w 0x2b0c39540338836 0x4414819f0f8e 0xe4499808c854b 0x211a0e4c1c90626) (w 0x9cc3b787b11596 0x7b423a82ab0482 0x20a40e487c70fd2 0xe0e68787990002))))) (q (q (q (q (w 0x25140f483cb0009 0x18bc1c1877d07b6 0x1d7c418817b10ae 0x1f1c1528a4d107e) (w 0x1e6400088290392 0xcc28341c99a1e 0x106c27d81c900c2 0x109421085890e96)) (q (w 0x30dc2088829083a 0x1822019c29f0002 0x20c40e4807100da 0x20fc05a875f0fce) (w 0x3c45af877d149a 0x44148d0f0f32 0x293441f803317ae 0x30dc212841d0822))) (q (q (w 0x20a42c48421053e 0xce3a5841b0002 0x16ac2d384f515e9 0x11d41e98b9e8393) (w 0x20a401c808d0fd2 0x343c3cc87c70002 0x20fc12e847483d3 0x1f1c01c808d03d2)) (q (w 0x20a468787990fd2 0x43441441e98002 0x1fa423a410d8002 0x1e6214fcd0f0f32) (w 0x321a152cd0f16be 0x22c333823f098e 0x3ec342853d03da 0x343c3cc82a501f2)))) (q (q (q (w 0x207454c8846854b 0xcc49c84a117da 0x24c4145880f19b6 0xaac10682110f62) (w 0x343c3cc81ed126e 0x1d2c0cf829f0482 0x441481e9054a 0x142c1d942a5811e)) (q (w 0x25041c1c4e5098e 0xaac5ac8c6d069a 0x1fa429f82a503da 0x144a152cd0f0f32) (w 0xa9408644fb8002 0x20fc12f88a6821b 0x20a414f82a5021a 0x343c3cc8b5f0002))) (q (q (w 0x5f40bd410d80e6 0x3f214fc06702fb 0x1c2a152c009001e 0x67c0d2874b01ea) (w 0x44148d0f0f32 0x12941b9450783d2 0xf4c37283c50ffe 0x101a1b9c0011052)) (q (w 0x142e0b681670522 0x3e407d83730d09 0xdce68787990e96 0x2424230828d02d1) (w 0x6ac02c850b05ba 0x30dc0f488290262 0x142e0398001101e 0x20a445382631789)))))) (q (q (q (q (q (w 0x4340f482ff0002 0x141c395850b09de 0x3d407c80fb0d0a 0x1d2c0398373107e) (w 0x13bc3528d0f0f32 0x1cc1b9883f0a5e 0xe8c1cf817084c7 0xdce21e833d0216)) (q (w 0x342403083b30ffd 0x138c28281e3128a 0xdcc1ac8aa909ba 0x160c148872b18ae) (w 0x2b3466d8a4d051e 0x14bc277854f0482 0x4343be80010fd2 0x98c039850701b2))) (q (q (w 0xd141ee84188523 0x1c43038641052e 0xcfc200881c86b3 0x7c07883b9083e) (w 0xe640f082bb0e16 0xf3c1e583590d1e 0x5ec030807100da 0x197c4a6830b0612)) (q (w 0x19e433e86370be2 0x1d7c3f388310d06 0x16240f48d0f0f32 0xf143ff853b07b6) (w 0x141c13181730066 0x20a4086877d01b2 0x2f44b143738002 0x48c40e40bd87ea)))) (q (q (q (w 0xee432284a10b9e 0x1d7c3f3833f068a 0x107c40e43458ffe 0x8a205ac0b50246) (w 0x784163812383ee 0x1a34697839905ce 0x173c2ea82970c52 0xc2c18480b5000e)) (q (w 0x198c31b8611129a 0x2f41a284190cca 0x5ec030807100da 0x1d7c3f3883102ee) (w 0x14ec1ed858903d2 0x1df406c83c50ffe 0xf2c1e784b1021a 0x98c0b9803306e6))) (q (q (w 0x1e00088290a0e 0x1c6426820705cd 0x7dc2a282290b5e 0x1a7c1cc81e103fa) (w 0x20c41ac862b0d1e 0xf142c4875f0fce 0xf2c1e784b101b2 0x98c0b9803306e6)) (q (w 0x17ac33080011052 0xc2c2f6860d129a 0x1c42b862f0612 0x141c086877d07b6) (w 0x348c03840b583d2 0x784314869d0a8a 0x8642fb85f50d12 0x2d44a2817d03ee))))) (q (q (q (q (w 0x2534317830b0612 0xf2c00385ed10ae 0x20c41b984b1079e 0x4414875f0fce) (w 0x162428380d903d2 0xf6c13181730066 0xa4441f810d0efa 0x14bc4ed4007901e)) (q (w 0x1e6400382a280e3 0x62a05ac0731a1e 0x295a05ec1330356 0x2b2c42641f7894a) (w 0x2d42764263840e 0x7f60fe86888523 0x343c3cc80071969 0xab414585c2852f))) (q (q (w 0xa8e0038d0f0f32 0x1ec4170884705ba 0xb1e23081e9052e 0x17d2091c1231405) (w 0xc0434e870b0576 0xa8c2a2865d04c6 0x253418581fd0246 0x1a0c33e86370c22)) (q (w 0xb7c42382c70962 0xa5c3d8872b05c2 0x1d7c41887e905ba 0x1df41ed81e91a1e) (w 0xf2c1e78845021a 0x2d441f80011052 0x118c1bf881c84c7 0x1f9c2d68397195e)))) (q (q (q (w 0x32ba14bc5151072 0x211c54c881d06fe 0x44148515052e 0x2d441f83db03d2) (w 0x1df4103883903fe 0x2b344234297821a 0x184223881d1532 0x139c34481f9045a)) (q (w 0x81c41c82970a8a 0x1df41ed81e90ebe 0x1ffc1e78845021a 0x20fc0008829078a) (w 0xfc5234297816a 0xb34164871312d2 0x343c3af87e7052e 0xf6c00088291212))) (q (q (w 0x2534317861f10d2 0x20fc0f48cfd0c66 0xa5e086877d016a 0xfc05d801b0c05) (w 0xb2438989691a6a 0xa5c0ef8201059a 0xf6c687875f0fce 0x33f4317861f10d2)) (q (w 0x1df405a883f03d2 0x2924389401b821a 0x20fc0f483db000e 0x1e64086877d016a) (w 0x47c594403f9a1e 0x1c2c3a589c90e56 0x295c00f84a5101e 0x1a120efc10d0002))))))) (q (q (q (q (q (q (w 0x21ec69c82db019a 0x2074250813f08b2 0x77c42384670e56 0x6c3d8803f03fe) (w 0x2424317846110ae 0x1ffc29d826319fa 0x7a40008829078a 0x1df405a883f07b6)) (q (w 0x6e28c8291021a 0xfe05a84fb107d 0xcc61b84a513dd 0x6c01f87ff101e) (w 0x6e00380010522 0x205c0978bb50d09 0x1cac372801f09fe 0x6940d3874b0e16))) (q (q (w 0x434003801b033e 0x1e64000882903d2 0x312425d40019a1e 0xd7c2948550800f) (w 0x3354296848d1642 0x5a200dca690c7e 0x162a019c0590262 0x93c42a403f8396)) (q (w 0x8cc1188382816b 0x19240478014819b 0x9fc06182da821b 0x3f20efc27f055a) (w 0x7b427241e99282 0x5e00b87c08403 0x127c5e6851d041d 0x20ea107c49d0936)))) (q (q (q (w 0x14bc05b424f86d6 0xbcc073426389de 0xa460cb88de84ff 0x13bc05bc0b7142d) (w 0x4a452e888e852f 0x137c49f87a88547 0x12142dc86b8858f 0x131424d849d10b6)) (q (w 0xb9e24e84808593 0x83e2628541041d 0x200a1a2c49d19e5 0xc1c56382dd01ce) (w 0xc4c17a871e86b3 0xb9c24e8579096e 0x15e454b435f868a 0x1314170886a86e7))) (q (q (w 0x337455f856b1006 0xdfe3e785ab0b4a 0xadc26a8c930f15 0x12cc21783590d72) (w 0x18bc1bf85790b4e 0x27242f488570d7a 0xb9c3f985c7032e 0x127c39e87a50252)) (q (w 0x1eec1a2849b0fea 0x1bf21acc49d06be 0xd14173835906e6 0x171c3254345893a) (w 0x3f4061889e86b3 0x32cc64a82ad054a 0x1ffc09386590ab6 0x10e421a8abf0b1a))))) (q (q (q (q (w 0x1f3c2e385ab0b4a 0xb9c24f849d0fe6 0x1354555437f868a 0xd141bf85910f16) (w 0x2c021c1c49d0fe6 0x2fba1cbc49b085e 0x16443c589cb1036 0xe0c1cb85a70aee)) (q (w 0xd14173849d0fe6 0x12743f9821506fe 0xa0465f8160842b 0xa3c143856482c3) (w 0xb9e0e38a6c850f 0x2321a2c76f00e5 0xec45aa437f83da 0x2c21c1c1930fa6))) (q (q (w 0x9e2040c081006a 0x147404088b90106 0x1244390819304be 0x20418b801c8103) (w 0x1cfa040c25f0326 0x65c40387211676 0xc5c3de4397834a 0x1bfc12f8193072e)) (q (w 0x135c00e40818102 0x2060c982230102 0xe5e0c98a910039 0xfe21ccc1931521) (w 0x1cfc24f863f0036 0x6940cb88070e42 0xe643de81930fa6 0xf6e24f868a8037)))) (q (q (q (w 0x2ed432886b71171 0xf6e3e983db003e 0x164057804f164d 0xdc590803e87bb) (w 0xfd605780b10746 0xf6c04183dd0139 0x1f4c00f83f5093a 0x46c1d1843087bb)) (q (w 0xf7401a80270166 0x171c00f854d07ea 0x1c841ed873f0762 0x64c3e9801b0dfe) (w 0xe643de83970102 0x5c425981148037 0x5c601a80a3004e 0xe8e02e84311895))) (q (q (w 0xbbc01a8171015a 0x2a41d1417181a6 0x34c0b8808302ce 0x127c39f81970dfe) (w 0xe643de81930fa6 0xe0c1cb801b05de 0xe5c17783990f7a 0x1bfc1ed873e8037)) (q (w 0x6c40381a5033e 0xe643de83970102 0x79c390401b8e42 0x225a040c19317b2) (w 0x29a44868b6d1336 0x1f4c24f8943017a 0x2a63908081003a 0x310c0b380a10229)))))) (q (q (q (q (q (w 0x740c987d305de 0x10c2050c7210102 0x27205ec4b309d2 0x1bfc45c80cf0142) (w 0x1ef439f8721032e 0x122c27440a18102 0x79e177816682e3 0x59401b8c430229)) (q (w 0x740f3803f1642 0x5c41d887d3017a 0x65c37f88b9019e 0x2043de80a90e7e) (w 0xfa0f3c1930e42 0xe0e06781710fa6 0x59401b80c50229 0x2f400e83831642))) (q (q (w 0x65c37f88b9019e 0xec43e981930e42 0x2043de80a90e7e 0x2f405081e71a32) (w 0x64c3e988b9019e 0xec424e801b0e42 0x2a439f81970dfe 0x472050c0810f7a)) (q (w 0x2f40b48b21006e 0x65c37f81930fa6 0x1cfc1d8872100b2 0x34c04087bd0152) (w 0x65c37f87210142 0x2043de80a90e7e 0x10e445984e2806f 0x171c00d84bf0143)))) (q (q (q (w 0x2b4014802b0762 0x1cfc0cb86ff006a 0x64c04087bd0152 0x345c08d40cf806e) (w 0x64c0568027019e 0x65c37f8037006a 0x2043de80a90e7e 0x1740b1803e819f)) (q (w 0x1bfc39087d3019e 0x1ef4054873f032e 0x2f408e40cf8102 0x1bfc01b8035019e) (w 0x2a439f83b1032e 0x2043de81930fa6 0x148c05640378e42 0x64c3e9803f00ba))) (q (q (w 0x1cfc0cb86ff006a 0xdc04187bd0266 0x2a6040801d0e42 0x57c08a80270159) (w 0xd40c980a91a2e 0x4cc39f81970dfe 0x1c8401b80830f7a 0x282054c081003a)) (q (w 0x2b425f802b0052 0xd4054815b02ba 0xec40cb85c70dfe 0xdc04181330e7e) (w 0x1ef400e801b0326 0x310a00dc7210102 0x2140c380f305de 0x1bfc39f83db0266))))) (q (q (q (q (w 0x6c40381a5033e 0x20400e87bd0e42 0x1ef200dc1930fa6 0x10ac36d81a71aa6) (w 0x1ab2014c01b100e 0xae02d80230922 0xac24f81950e7d 0xae014801b0db6)) (q (w 0x1c8439f849f000d 0x1ef40d0819b0dfe 0x6c36d80290056 0xcf2003c7d30326) (w 0x16443ca401b8f02 0x32c00a40299016 0x1dc04f402b95d6 0x168455a81ac806f))) (q (q (w 0x8c16e82f3172a 0xddc040c897000e 0x19fc0bb811f0e42 0x18c431a88570d7a) (w 0x2d2415b830b0c5e 0x7c25086ff01ba 0x332c29d88070b92 0x1c0b980370fe6)) (q (w 0x88c011878d1a1e 0x8c1bb8d0e806f 0x204390409f8f1a 0x8842518b490103) (w 0x1af401b873f100e 0xc2431a867f0c62 0x225c021800705ba 0x1c82021c0370e7e)))) (q (q (q (w 0x1cfc021809f0266 0x12c201bc023006e 0x10e460867910fe 0x2baa04fc4c51695) (w 0xdac22180a187b2 0x27c40540a98fe6 0x1c02180a9013f 0x204c13f87208087)) (q (w 0x34b2054c46108ce 0x2d243f980a90086 0x14f444b8c77094a 0x8c01b808d188a) (w 0x1112021c78d1a1e 0x343c1bb811f0142 0x28601188970f1a 0x18dc2f883930615))) (q (q (w 0xddc08f80a10ce6 0x1e3468780070046 0x202050c0430e7e 0x18c431a86bd0cfe) (w 0x1c05082dd0612 0x12845cc4081900e 0x2346228081100a 0xdda040c807006e)) (q (w 0x22a2050c30905ba 0x2f600384b10836 0xc2c050829d1119 0x1a0c067c6370be2) (w 0x8c040880d017a 0x1e346878897000e 0x20640380430e7e 0x286050813f0e41)))))))) (q (q (q (q (q (q (q (w 0x1c51d8bb90db5 0x225c277873f0a7a 0x4562cb8720817b 0x18bc42b80bd023e) (w 0x1fcc02180070142 0x20405488050942 0x2346228897100e 0x1e346878023006e)) (q (w 0x201425087f31a5a 0x225c40380810152 0x8c01b808d188a 0x204a021c78d1a1e) (w 0x20628a851717fa 0x24ac06786ab0a8a 0x286687800709ce 0x15ac5ca84690b61))) (q (q (w 0x1a1c2d389270c82 0xefc26081dd157e 0x202404084fd0786 0x14f42c787d10fa6) (w 0x2d2466587f306d6 0x83c01480a10936 0x3114021849f0e7e 0x225c01b808d1a1e)) (q (w 0x1b0c34d80230f1a 0x32241428b308103 0x2a657585791152 0x28405480811019) (w 0x127c39f820f0052 0x2340218c450936 0x225c3c68d0f006e 0x10e437f40818046)))) (q (q (q (w 0x202054c2b70b56 0x284054830b0c6e 0x127c107873f0052 0xdc0468c450086) (w 0x1e346878897000e 0x114459840298046 0xddc57589030196 0x35a01bc2e9188a)) (q (w 0x29141ff82d702aa 0x9ec48182930626 0xba401b8aeb0af2 0x1e34687889709f2) (w 0x27c01487bd0046 0x8c3c68d0f112e 0xa1448280148053 0x23a42bc827b1912))) (q (q (w 0x9043e982590db6 0xdc3de853d0052 0x8c44b878d1a1e 0x30e401581148087) (w 0x10c3e98b4b09aa 0x203412c86db11d2 0xdc3de8c4513ba 0x8c44b878d1a1e)) (q (w 0xae29e80290482 0x9ec4958c891229 0x93430b87bc806f 0x2345a58a93006e) (w 0x343c01482410056 0x8e3c68023112e 0x292c065845107d5 0x9ec2a082d70ad2))))) (q (q (q (q (w 0xae56088fe8053 0xedc1dc8375169d 0x10e21b8a04806f 0x20655684a109a1) (w 0x27e20e84210c85 0x9a2050c4351841 0x1ee61c823f00f6 0x1a054c1ed1555)) (q (w 0x6143e040bd8a1e 0x35e1268228819f 0x16e424189c303a5 0x13f43ef41158b7a) (w 0x297a08dc31d0642 0x163445c413385e6 0x56e1a484a682ab 0x33a0aec62111f9))) (q (q (w 0x18043818743032e 0x57e1c583b2819f 0x163400041638676 0x209c35d887482cb) (w 0x166441341858f82 0x6161e28184832b 0x24da0d0c1a517a1 0x9343e541ad841a)) (q (w 0x7c07e41e79086 0x8862178750841f 0x8a6465892919f5 0x9fe2e0828b1929) (w 0x26f42b0844b0d71 0x9fe17b827e85af 0x454284815b0cb9 0x3dc4a08c6d03a6)))) (q (q (q (w 0x60c630825b0b8e 0xa2c2908ceb0562 0x20d413f82f7122e 0x23c5e541158556) (w 0x45400a815b9342 0x148413a8c6104b6 0xaac17b89170516 0x4560f685c7127a)) (q (w 0x74e0ca83c51861 0xe8213fcc971225 0x87c4d08277098e 0xc4a1a4c1ed192a) (w 0xe7c1f643779266 0x129c288852b0676 0x8cc0478051098e 0xd2402681150742))) (q (q (w 0x22140858015043e 0x9d45af818304fe 0x171c49e847504ba 0x14664a827703da) (w 0x7a401780cd1795 0x97413a827f01fa 0x60c0288c9504ee 0x24f423a825b16be)) (q (w 0x1461bb81ed0b8e 0x1b7c42580870a85 0x1afc046408782e6 0x336c47740cd80a2) (w 0x14404680391a0a 0xa0402981188217 0x1f1208acae91962 0x46628a851718ae)))))) (q (q (q (q (q (w 0x19c40bb84150891 0x46416c87c28307 0x1e142c487c902ca 0xb640b241198b22) (w 0x1e142c487c903d3 0x17c40c142338b22 0x60e280869b0d32 0x14ec04684c90f75)) (q (w 0xc0bc42758a7a 0xd9c436827f8252 0x81c3dd8183093a 0x163413a81290992) (w 0x32943dd42d98b22 0x7fc02b818306d6 0x7b43e18937166e 0x2c820c1c5910f0a))) (q (q (w 0xa0c15543498142 0x59404a808f11a2 0x2562c8878503da 0x1dfc1b584130755) (w 0x248432a80950f76 0x1840bc85e90bda 0x1f0416c87690306 0xb0c094829904ea)) (q (w 0x1f0c21f858d0b22 0x60e1778914812b 0x60a13accb311d5 0x2543cf82810152) (w 0x1e1439b81190466 0x2560b285910e32 0x4662d584f3022d 0x60e3c4821503c9)))) (q (q (q (w 0x7f62a2835703f9 0x2bac1428ca107d5 0x1c54177857904f6 0x10fc2c485910f36) (w 0x206c669423382ca 0x59216cc2811396 0x13140b243778152 0x1ca466d872c8707)) (q (w 0x1c4c12682ef051e 0x2aac0ff82dd03c6 0x245404685891366 0x16a21c5c1650502) (w 0x27946358a29167e 0x7c426a813b0e5a 0x24541c582d11556 0xa042c483770706))) (q (q (w 0x8cc0b282d902ca 0x8e204ac095087e 0xb46649823389aa 0x5921bbc55b0b4d) (w 0x1ecc2c8878305a2 0x240a168c0950b12 0x38613b857901c2 0x3821c1c4390b55)) (q (w 0x2543c187b305a2 0x10fc2c481650b22 0x38612d8316812b 0x153a168c2630fc9) (w 0xb4423a87970eda 0x1fb423a42d18a7a 0x90c04682d10f36 0xc4a129c24104a6))))) (q (q (q (q (w 0x81c14f42d19262 0x1d3a1c5c6c90e4e 0xe4e1f186e9053e 0x16a1cbc5810a41) (w 0xd7e02d810b06be 0xbd453681c305d9 0xbb604680390e4a 0x16c1af821500a2)) (q (w 0xe661398c9486bf 0x5431683271395 0xe42062c0c50743 0x32cc06243918502) (w 0xe464dd8391125e 0x262049c0930321 0xbcc54f409987a2 0xec644487188747))) (q (q (w 0x11720a1c4a30285 0x15d42b043b781ee 0xf4619d857a8773 0x19aa1ddc53f0775) (w 0x6ac01943db825e 0x6a60d489868067 0x3120b8c1c502e1 0x129404940c5925e)) (q (w 0xf76250887a8127 0x83a1f6c4a10d01 0xc9c0e4420f893a 0x26600480988393) (w 0x2202107c4a5041d 0x70462343f584c6 0xd8e1ba836287f3 0xa7a1bac53b165d)))) (q (q (q (w 0x52c43844018496 0x16e066805a8297 0xac2066c6950e69 0x37c380441f96de) (w 0xbde17b877a8857 0x16e16982e700b5 0x322426a89f306c9 0x16c18982e705a2)) (q (w 0xb9c0e3872885cf 0x73c364835f0792 0xb420e7c2e7038e 0x1c941e486df0386) (w 0x23401c882706be 0xa0c48942d1839e 0xa0e0e7808d0072 0x64c18982f50e49))) (q (q (w 0x9043ac831685cf 0x1d0c04382e71a12 0xab406c80f101f2 0x78c0f888d30506) (w 0x23401c882705a2 0x311201cc1cf06be 0xe60e7803900a2 0x1394263815b17c1)) (q (w 0x96c13b821f1346 0xac416884230a7a 0x16c1af83a50556 0xbb201cc039039e) (w 0xe60e7803903da 0x14601c810b1459 0x293434b89a318f9 0xe9415684ef0a5e))))))) (q (q (q (q (q (q (w 0x21e01c805b06be 0x16c01c80511222 0x21c131854a80a3 0xe4028805b09de) (w 0xe601c805b1222 0x2242028c2a90f55 0x316a02dc2e1115e 0x13243da40878a56)) (q (w 0x200c3a7883d1042 0x20f41b582a28217 0x200c3a788210f6a 0x73e617882082b7) (w 0x5b60c9816d0ee9 0x1d0a141c9230f91 0x1dc3fe42a99a0e 0xa140a742d18e92))) (q (q (w 0x1c5a0a7c27b05d2 0x17c416342e79276 0x436086823e85db 0x1b8211fc1ab0c39) (w 0xe4011435f8702 0x43c258401d803a 0xa6e14d8724821f 0x1ea21bc5791839)) (q (w 0x89c258407b8422 0x9d61798274844f 0x23e40508b210e21 0xf5c16a44458e76) (w 0x9ee178827b0292 0x7216acce30e2d 0xb543d443d782ca 0x12cc1a242d599be)))) (q (q (q (w 0xfac0608292868b 0x225a060c57d0aca 0x52424480c104ee 0x225a060c4850936) (w 0xa1c47f83eb1036 0x121424d84b30182 0xd142be87630592 0x52615f872c8183)) (q (w 0x337448084d51261 0x884060872b01ce 0xadc38a849b0292 0x1cac073850e8293) (w 0x3040a4830705ba 0x744e488570c5e 0x127c44e849b05aa 0x720a4c01d0b1a))) (q (q (w 0x8cc49842218b1a 0x1f24149c0e70a82 0x8843e3858911c2 0x52600e80c10292) (w 0x164438682930de5 0x5240b2801d0b12 0x1fea0a4c01d0182 0xc341eb42b7840e)) (q (w 0xc36287801c8593 0xfac54b83e5112d 0x126c0a4857d050e 0xb2616483d707a2) (w 0x1dea1a2c5890fd9 0xb261eb80c10592 0x159421881c90619 0x149441a857d0ec6))))) (q (q (q (q (w 0xb241eb81490182 0x23e20a4c0c112f6 0x52424a88e50526 0x30417b849f0182) (w 0x22da0a4c01d02ca 0x5260a483d70182 0x7263c2819b0d9d 0x3060a480c1159d)) (q (w 0xd143e9429380e6 0xbde17881488593 0x452186c0c1112d 0xbdc164830d04ea) (w 0x126c24f80c10526 0x45650880c18292 0x5263a684270dd9 0x9d60b28cc10039))) (q (q (w 0x1b9a149c0d916bd 0xbde39681ab8356 0x107a064c4c50191 0x25b4358889703e2) (w 0x1cc06484c50a6a 0xc36247836e8193 0x1f221b7cb211331 0x14d45d943d18b0e)) (q (w 0x10e021847287af 0x101a174c2e91681 0x15d401588ff1336 0x1b8c0cd87488057) (w 0x72439943e58f8a 0x2cb4570833c8393 0x111e29d8452883f 0x1cc2225c1290891)))) (q (q (q (w 0x9c4ae44518a76 0x11660f88cc088a7 0x117638681970e99 0xaba15ac4a10569) (w 0x254401381f104ee 0x31b40b1843c88eb 0x13cc23a849d1a66 0xf5c0048767088e)) (q (w 0xaaa0b1c34d03e2 0x58c22881f106ee 0x58e22c801d02ca 0x1dd2066c0cd0e8d) (w 0x2b1a1a6c0391996 0x161c396437792be 0x114606084ba888f 0x186c2c380db0581))) (q (q (w 0x7842f986130ba6 0x1e4c4b240db8172 0x94412a87870ea6 0xb04072801c8583) (w 0x36c4e882c180ca 0x1d4c3c982c30412 0x94612882550f0e 0x17740bc80630581)) (q (w 0xb0c12882cd0c4a 0x1634076425185c2 0xaec30a85e304e2 0x2e406d85d30b9e) (w 0x187c0bc82cb00ca 0x18bc104820310ae 0xb841288309163a 0x36e3c387530f26)))))) (q (q (q (q (q (w 0x185400e858d04e1 0x18c03280b90ba6 0x215c30f81790596 0x1d4c17082c30c5e) (w 0x36c18340638f0e 0x225a031c2e100c6 0x90412c879700e2 0x5dc42b862f1596)) (q (w 0x251c0bb406380c6 0x18e1708063024a 0x19614a85910045 0x2e6098812f0d61) (w 0x49206dc8bd158d 0xa741bb40ed85c2 0xb84076885d0542 0x1acc2ec88d0824b))) (q (q (w 0x233c350865b0c9a 0x80629e8200825f 0x80e0d7849f0319 0x334a104c4251185) (w 0x5440c3425184ee 0x2dca048c09101e6 0x1e6c49b82350116 0x22e3a687ed00ca)) (q (w 0x22c03282370f35 0x1142045c26f03fe 0x126c00f4151891a 0x7360e68c3c846b) (w 0x1da211bc039121d 0x8de01c8237192e 0x102001c00315f1 0x9ac64a40418a6a)))) (q (q (q (w 0x9c628a859a84ab 0x153c05880250075 0x171c0c9825f11b2 0x1c0c0df8863010a) (w 0xee1eb8000804b 0x129401281a10e11 0x22d2012c703037e 0x1c0c0df86ff01f6)) (q (w 0x6862c886fe8163 0x2c40d082b10de5 0x2c40f888b48163 0x7a438640b18dfe) (w 0x1bfc2c886f30b12 0xa86233888283d3 0xb744bb82710b81 0xdac60582eb0cde))) (q (q (w 0x118445b4271840e 0xa84387857504e2 0x1bc43758051040e 0x16243868165004a) (w 0x7a4383836b0dfe 0x128c45084a50dfa 0xcd417f8703037e 0x1bfc37585910de6)) (q (w 0x22d20b2c703037e 0x6fc37586ff066a 0x119447941e98e06 0x13bc386427188c6) (w 0x230433c810f0b12 0x1c1c43383a70886 0x1bc437e86ff0d52 0x7741388159067e))))) (q (q (q (q (w 0xd0c02f85cb0d0e 0x1c1437c86ef0682 0x4b409586fd0dfe 0x28a4379405f8aa6) (w 0xf642c485910e1a 0x38c20c410f8dfe 0x19b432a86610756 0x3fa071c4430cde)) (q (w 0x1e46698187054e 0x1042628a13001e 0x1bf41b3836b0e0e 0x43c25680e281ff) (w 0x3fc37e86ff00be 0xbfc450811f0416 0x6fc2e384a3094a 0x7a402884af0326))) (q (q (w 0x2c4012886302ca 0x242a012c2ff0e06 0x1bca028c61d18de 0x6fc0c980510342) (w 0x218c38186eb004a 0x1460818000804b 0x338202fc38b0e2d 0x1722058c0230b22)) (q (w 0x19d400040e38182 0x40e582800081ff 0x1dd444e837305a5 0x5e00b8236821f) (w 0x325c046412b91c2 0x104c527412d80ee 0x1c541da812d0546 0x1c9c2c8809506d6)))) (q (q (q (w 0x1c7c39087230e5e 0x30424d849d021e 0x4b40bc41598e22 0x1ca403882d282cb) (w 0x904211808d19fa 0x59442b862f0612 0xb9c24e810f0e3e 0xb6416a80c10e32)) (q (w 0x1c4424d8159098a 0x316c2a38ba282cb 0xcec10889711436 0x9f435c80150672) (w 0x136426285c70516 0xb1404341798082 0xa2043c4c50b8e 0x1a4c01141a1898a))) (q (q (w 0x9437b416582ca 0x6fc0d2812a837f 0x7c640804483d3 0x1c01c86930952) (w 0x116254801f03d2 0xc5c12e825b14b1 0x1c2c881930072 0x1e5c12f807083d3)) (q (w 0x12943c5820b878a 0x1c2c889250d9e 0x1140f4812b034e 0x1160228c970952) (w 0x7a600f8089094d 0x8a108c55b14e1 0xb2a11bc01d05b2 0xb3212ec12905c2))))))))) (q (q (q (q (q (q (q (q (w 0x246c00042a185c2 0xb0626284368547 0x213bc2770001 0x15e4000427d84fa) (w 0xbae2be8000858b 0x217fc5650001 0x154c2634317898a 0xd0e2ad80008683)) (q (w 0x21b9c55f0001 0x15d400043778ab2 0xe9e1f380008717 0x21ebc55307dd) (w 0x157400043e787d2 0xa06140800087d3 0x21f7c5770001 0x287c000443793e2))) (q (q (w 0x1196514800088a3 0x223aca0d0001 0x219c000448594ce 0x123651380008913) (w 0x2247c9bd0001 0x11ec00044919496 0x1256545800088f7 0x2256c6b90001)) (q (w 0x102400044af9206 0x131654480008813 0x2142c2850001 0x196400044c79232) (w 0x135e659800089a3 0x226ccaab0001 0x346c00044dd97b6 0x138e66e800089bf)))) (q (q (q (w 0x2274caeb0001 0x39c00044ed95be 0x13e647f800081cf 0x2206c40d0001) (w 0x27cc00044fb8a4e 0x13fe669800089fb 0x2282cc1f0001 0x154c03945078c76)) (q (w 0xd962a9836480e7 0x206ac55301a9 0x1f74000450b98fe 0xfb62a983ec8a1f) (w 0x21cdc39b0001 0x23ac0004511925e 0x14662e680008a27 0x228ec9b30001))) (q (q (w 0x159c00045219202 0xee61dc80008a47 0x2293c7630001 0x58400040298052) (w 0x2a6054800082c3 0x211cc2390001 0x2ba4000435986b2 0xa1e14380008a53)) (q (w 0x21c8c3910001 0x8cc000452b8d2e 0xb5e16b80008467 0x21d0c3a10001) (w 0x314000452d9376 0x9d62a98274818b 0x213dc27b0001 0x53c0004541916e))))) (q (q (q (q (w 0x16e02d8000829f 0x2186c30d0001 0xba4000402b8056 0x946128800085d3) (w 0x220fc41f0001 0x325c00042d985b2 0x10602080008a87 0x22a5c8a90001)) (q (w 0x4b4000410f821e 0x5660ac8000825b 0x20bcc1790001 0x6840004087810e) (w 0x5960b280008343 0x2022c0450001 0x8dc00042118422 0x61608000846f))) (q (q (w 0x1f0a021c0430a61 0x1efc39b879f060a 0xc1602986468583 0x17142e18525189d) (w 0x1e2c57f876c8a4b 0x960d280248a63 0x311a2a6c58d0045 0xbd438a4551835e)) (q (w 0x7a2a9c193061e 0x12bc44b40e181c2 0x156647d80230b1a 0x4462188111097d) (w 0x30b44928ac30f09 0x34c38a81930226 0x2b402e80590222 0x2b638a81930f12)))) (q (q (q (w 0x44603c807f11cd 0x1dca0b8c1710861 0xc3a218c71505ea 0x1e1421880a305ea) (w 0x239c0618171124a 0x47438a8789185a 0x2b40c98113004e 0x3c03c81008147)) (q (w 0x64c08980270146 0x34c38a40a3815a 0x2b242fe40a38146 0x154c3c289250222) (w 0x29401a87150326 0x1c543c4868b0146 0x1c543c4868a814b 0x2494564818c815b))) (q (q (w 0x1c540c982f50f0a 0x2b405280a3006a 0x41c2ab8c2c8187 0x1c540c98ac90312) (w 0x30c05280a3006a 0x249418987848147 0x30c0c980ad0146 0x2960c98a6c8147)) (q (w 0x69c59a40ad8e2a 0x1b3c0c980ad0f0a 0x6d459040ad8146 0x1e140e481a70f22) (w 0x28c36787150f12 0x122c0e640c3815a 0x2b2447888e6820f 0x1ccc0d481930c4e)))))) (q (q (q (q (q (w 0x2b40838791033a 0x1c5405186cf0f12 0x41c3c88a150186 0x1e2438a80ad0186) (w 0x1c52051c0a30d9e 0x163414340ad9586 0xcc02c8bb702ce 0x128c0c98ac911ce)) (q (w 0x1b3c04280ef0046 0x1e144928791034e 0x34c051801f015a 0x3cc08940338e2a) (w 0x64c0698033006a 0x24943c881a70d9e 0xce38a80ad0f0a 0xca051c0cb17dd))) (q (q (w 0xbd458140338ab2 0x6940cc87850e66 0x2b601986f30e2a 0x63c4a8853b10f1) (w 0xf14586878b031a 0x1e5c0cc87330326 0x1e140d186cf04c2 0x2b401986f3034a)) (q (w 0x12943c540c38f22 0x9843cb80c3078a 0x2b43c286cf0e66 0x1e440d281a30332) (w 0x225a056c0330de6 0x64c3c480c383ca 0x2b6056849f0e2a 0x1ccc0cb80a50f09)))) (q (q (q (w 0x1c5401986f3015a 0x13cc2d588968067 0x71425f8b21112e 0x2b2c04a40a58f12) (w 0x1e5446a869b0c6e 0x148c3cb80010982 0x90412d825f0f0a 0x843c780230066)) (q (w 0x10d44cd842f00ba 0x7143c480a50872 0x126c24e878b093e 0x29644b80c10f3a) (w 0x10d44cd805d0041 0x71408c81c50872 0x168a010c8970f12 0x2c8427980ad858a))) (q (q (w 0x71444b8789097e 0x132417480948197 0x7fc1ac87950162 0x23ec4cd80dd02fa) (w 0x231401082410196 0x1e2444b80a50eca 0x1e2c24f87330066 0x126c3c78023093a)) (q (w 0x8c2c680c10f3a 0x863c481c50186 0x1e2424f81af0185 0x1b3c1e48182814b) (w 0x4a41b1878e8163 0xb7418440c3823e 0x215c3ce862f01ce 0x964061817700c6))))) (q (q (q (q (w 0x266c06e88bf0f0a 0x1ccc01987890872 0x84367854d014a 0x1e54591849d0f2e) (w 0x1e240508b210002 0x2c3c24e854d0f06 0x15c401086cf0f2e 0x30418a4063912e)) (q (w 0x225c05887968187 0x2f6404a40b18042 0xcc25d80c10f3a 0x2b2065c0230586) (w 0x32c590843509ea 0x1e24623878f014a 0x225c058854d00c6 0x145c0408794815b))) (q (q (w 0x86404a81fd0f1e 0x39c3b280b50f3a 0x284622894d0c1a 0x216443085ed05ba) (w 0xcc3c4875302f6 0x18c16180a50e66 0x1e143cb82590a9a 0x8436780ad038e)) (q (w 0x158c44b8595093a 0x2b40e0802301ba 0x1ccc0108ca3138a 0x225c3c48349014a) (w 0x1b3c2b18797161e 0x30462240218042 0x2865438a808103 0x3400886770fb5)))) (q (q (q (w 0x2b62c68006814b 0x6fc38c81a50e49 0x213c5da88d08163 0x176a05ac223049a) (w 0xcf2065ccfd049a 0x2a3c28f847b0142 0x14bc1fa40a1862e 0x3ce01c854c81df)) (q (w 0x74a083c58d0dfd 0x1c82088c41b149a 0x163400e854d066a 0x4661e486d68227) (w 0x47614b83f51589 0x22b20b3c2e70e31 0x19dc46941718326 0x6265c5807d0307))) (q (q (w 0xb841c9840d0e21 0x1cd4103896905ba 0x23e41c88c3f1992 0x69c1258327198e) (w 0x36401c87370d96 0x25c107808d00c2 0xf5a04bc0c7004e 0x23e20c7c39107da)) (q (w 0x66606380fd02c6 0xfac20185a711f1 0x67606384a11662 0x68e0ce8939076d) (w 0x9342a28b710d55 0x1d24273851705c2 0x13e424285a90e9e 0x1cdc046820711f2))))))) (q (q (q (q (q (q (w 0x100c0d18cc90072 0x1cd459883eb07ae 0x31c0ce83b7031e 0x26629d80988347) (w 0xe0429d8097165d 0x6641db81a30e86 0x25c03e8036812f 0x14ec19381a3074e)) (q (w 0x331c0cc83b7033a 0x32ec22284b8806f 0x66407b88f9006e 0xeca01bc0c7033a) (w 0x4a452e409780fa 0x1b7436883df0333 0x6660cc885c833b 0x57a0d1c7bf0f3e))) (q (q (w 0xf5c19d815f8076 0x128422941a787d6 0x9c15a81a68353 0x31c29d84e50c5a) (w 0x12845f241a7937e 0x6d40c483b2836b 0x2401c8381069a 0x14cc0b441b58326)) (q (w 0x240c48b8b00b2 0x62601c810f0326 0x5a6025805502d1 0x10140c984bf0311) (w 0x2cc45db83eb07ae 0x23c1d94189836a 0x69c24e82a5003e 0x6d402b8936836b)))) (q (q (q (w 0xa9424e801f011e 0x69c49c81b5834e 0x24842248722838f 0x72616382d50bd2) (w 0xb740ce86390345 0x7240b4816f037a 0x12c02a81c7011a 0xe41ec80d906ce)) (q (w 0x2edc01b82a50312 0x6d40c783eb080a 0x1efa02ac0c7034e 0x19c10384010006) (w 0xeec04c4067811a 0x69c0da80550133 0xe04250809880ab 0x100202ac1a700aa))) (q (q (w 0x1a43e4850704de 0x17a04cc01d0b12 0x275c1a38621155a 0x106c04c84f90a0e) (w 0x2342f586610832 0x1f4047804f02f6 0xe41ec832700c2 0xdd400e8381067e)) (q (w 0xe3c5c5404f8702 0xd341af847906ba 0x128401c804f0326 0x13c29d83dc809f) (w 0x12840c7801d0b1a 0x154063803701b2 0x17e0de8948809f 0xe44047c1ad003d))))) (q (q (q (q (w 0x23a01fc01d007e 0x1cb2047c3911996 0x169c49b805300be 0x17e03e849d003e) (w 0x207c47b8a650331 0x1f420183d90b4e 0x5a63d388f68133 0x17c2d382830131)) (q (w 0x23c29d84030072 0x101459889ab0b12 0xfac19d807d007e 0xfe1938bb707ae) (w 0x17e5db8b311469 0xdc204cc3731929 0x20cc0cc80670842 0x9b403488ef1116))) (q (q (w 0x198420c821b0b12 0xf7c2f485eb1242 0xe942a1801d011a 0xf419f829507b2) (w 0xf601c8b8b07e2 0x19e1c883af011d 0x17c03385a70079 0xfac1eb8403007e)) (q (w 0xdc06c804f1662 0x154063802f01fa 0xdc1938014806f 0xde0638055005e) (w 0xdc06381a90201 0x240af403d8a76 0x404013802f005a 0xfac19d83d7006e)))) (q (q (q (w 0x1f22013c0c7007a 0x12c00d402d90be 0x6e03e809706f2 0x1be438285d90ded) (w 0x10942cf85bb0272 0x7dc013402f832a 0xde01c8b90804f 0x13741cf87db0055)) (q (w 0x16443e8402b81ce 0xc7c18e844a807b 0x12e1e287d8807f 0x13e08f82030e35) (w 0x13f402ac5890fd5 0x1f4401e8787062e 0x19e23c871a80bf 0x1f601e83910f0d))) (q (q (w 0x145428b84510fdd 0x184406b800510ee 0x1e8410385030d36 0xc8418e824d00fa) (w 0x1edc197832b065a 0x1dac01e87870072 0x1f8a047c7eb0fbe 0x16243f5808f0a56)) (q (w 0x1f4424d805f00ce 0x1f3202fc49b188a 0x17c02540678ece 0x2ac4033c7e300ce) (w 0x19e5288066811f 0x8d437c80df0451 0x1f3418e831b0ed6 0x1f4403385430942)))))) (q (q (q (q (q (w 0x1edc0478739033e 0x1f6401e87870072 0x16243e8405f80be 0x138a033c52b0fd6) (w 0x1024256408f89de 0x19c02587e2812f 0xb6426d84d88203 0x4e601e878700be)) (q (w 0x1f6409688f50e71 0x1a6432b83c50756 0xc6c18b87df13b2 0xf43c38321063a) (w 0x402096c0670fc6 0x4e409687ef01c6 0x17c01e878705b2 0x3fc01382ac81c7))) (q (q (w 0xf43c387cd0502 0x2543f740ff81c6 0x1f6439c819f01fe 0x38c3e68215094a) (w 0xe43db87d100fa 0xb0c033805f0faa 0x1f4402a803d0f0e 0x1f618b84fc80ab)) (q (w 0x38e01e85430f0d 0x19c401f83f30e71 0xc7410385030d32 0x1f5402a87a10642) (w 0x1f7a07fc53b00be 0x38c3b580ff00fa 0x1e1c3e885890fd6 0x1fba071c7cd007a)))) (q (q (q (w 0x46c4ec851509ba 0x1f8c190831d0fbe 0x7fc15040ff80ce 0x1edc04089370fde) (w 0x19cc2ef81290072 0x19c3f183c50fb2 0x19bc32a8cfb0ed6 0x1e8402f87d5007e)) (q (w 0xc7418d80e300aa 0x38a08dc03d0f0e 0x12e03387e30096 0x12c08d804f0e71) (w 0x79417e80fe809f 0x1b540dc8a110ef2 0x25dc2c483c90fd6 0x1f4402784490cde))) (q (q (w 0x46c39c804b093e 0xe418f8319063a 0x1f5402a803d0f0e 0x19c3f180e300be) (w 0x250c1e486d48097 0x62c63780fb0c9a 0x1c6c08f849f035e 0xfc39c831f0892)) (q (w 0x1841d586531242 0x19c3f180e30096 0x17c3ea831d0636 0xf43c380550f42) (w 0x1f4201ec0e30202 0x284a01ec03d0b1a 0x12b419d83870342 0x1b342e484ff0516))))) (q (q (q (q (w 0xec0f783170a6a 0x7ca01fc0090016 0xfc29a83171876 0x13fc28c81788097) (w 0x13e26f8317086e 0x42488c23010d 0x3c12b823104fa 0x127406084df009e)) (q (w 0xc5c29a81f30096 0xfe01f803b0912 0x284c12b85090a19 0x3c128404b85b2) (w 0xc5c29a849d0096 0x284401d803f03da 0x3c1f584368077 0xcf41a38387007f))) (q (q (w 0xc5c29a8b770a0e 0x3062025c03b0646 0x2ddc20f8507146a 0xce401d83230a6a) (w 0x12e18b804b091e 0x13e191834714a9 0xec02acc1708e9 0x316c19b805480bf)) (q (w 0xec18b8535009e 0x28d462d404f892a 0x13c19d8409091e 0x284a027c3170a6a) (w 0xc42a381a1047a 0xd3c268800916d6 0xce401d85350972 0x45419d84c5146a)))) (q (q (q (w 0x123c025804f0a12 0x17c018c3170812 0xb64007821280ab 0x8c41458ab309fe) (w 0xd6c262854f095a 0xc5c29a8337153a 0x13c28481150076 0x152018c0310096)) (q (w 0xc629a8031123e 0xfc2e48029042d 0x113c0b2403b8062 0xfe16b84b5093e) (w 0xfc156859100c5 0x31c051803b0206 0x171c24783eb07d2 0x10dc24d82d7046e))) (q (q (w 0xfe17782788077 0xf6c11f865111a1 0x13e2c4801c8097 0x4ec27f40558f92) (w 0x135c140813f026e 0x116c59c814c80bf 0x19e4ea817680c7 0xe4043c5910065)) (q (w 0x1cec45186fa8147 0x29600980a4818f 0x38e00380450ee1 0x2af207fc6c51931) (w 0x8c20d85910a96 0x1dc42a68897094a 0x144a080c023093e 0x21bc2d0410385de)))))))) (q (q (q (q (q (q (w 0x16fc017882f072a 0x94c211808d19fa 0x2b1c565824103f6 0xb0c2548039052a) (w 0x1294088402f85c2 0x19fc2db84b11162 0xbc31886350d7a 0x165417089830d5e)) (q (w 0x12a4095804508ce 0x22c1ca402f8072 0xa542d68983005e 0x133c00e85890bbe) (w 0x16dc10e81fb0b6a 0xc24233867b0d7a 0x943418637060e 0x1162548039002e))) (q (q (w 0x11447b8cdb0f5d 0x16d42b5852711c6 0xe400b802508ce 0x1af434186370952) (w 0xf6423240458cf6 0x12943d2836b0886 0xb843d6809511ee 0x94233801d008a)) (q (w 0x23042548039002e 0x58429440458cf2 0x22e21f82dd0a22 0x1354119854f02fd) (w 0xc24471824109b2 0x11416c83290116 0x10fc2e386830c6e 0x12a401c8017004a)))) (q (q (q (w 0x1bfc2148330808b 0x12a461488090b26 0xbc04a408b807a 0xd5414a85ad0116) (w 0x6541e58111094a 0x12c4615841b0a96 0xe400b8025008a 0x10a012c4670952)) (q (w 0xf9c232402f8936 0x1e5c406817f0b1a 0x7ec1ca40438476 0x18dc2ef8309060e) (w 0x20342c6848c808b 0x232045c23b0f2e 0x13542714111992a 0xf42ea4115898e))) (q (q (w 0x4b601e8a608237 0x190a09cc03d0c81 0xf42e5413b807a 0x57e01e8572829b) (w 0x34ba0b0c03d1a45 0xf42ec416f807a 0x27e01e809e82ef 0x9c20bcc03d044d)) (q (w 0xb74294403d807a 0x17e02f851c8313 0x72041c0830039 0x127c0b2418b85de) (w 0x5e01c801682cb 0x12a0c7cc07072d 0x14bc14b404b8072 0x67624f836e832b))))) (q (q (q (q (w 0x4320d0c2eb04f5 0x14e403d410d8a7e 0x1ed445d87ac80f7 0x14aa0d1c79f0f5e) (w 0xf1442186b50b1a 0x69e161801d1006 0x210c0d4cd0319b5 0x2e540d387b5078a)) (q (w 0x20b425088030fe2 0x293a0d3c6b50936 0x8aa0d6c1cf079a 0x2cc2035c24b00d6) (w 0x6d625784651036 0x43c3f884d70205 0x129a0e3c03902e6 0x9c2e481a702ca))) (q (q (w 0xa3c17782ff0a16 0xa0401c84d9055a 0x31415641c982e6 0x724062c28109ae) (w 0x8cc58c88488393 0xb74081870f17d2 0x135c15680c501ea 0x1f2c14087f109b2)) (q (w 0x20b40d382d90072 0x7243a781cd893e 0x1c4c52881e6839f 0xb6c0ff820d011a) (w 0x78c46782dd028a 0x123426c84d7018a 0xa040e4874f039e 0x233a062c0390f96)))) (q (q (q (w 0x123426b81cd120e 0x71c3a781930502 0xe423840c5818a 0x127c47c41c7803a) (w 0x127c2c4845c8393 0x2cdc13741cd803a 0x16241d6803100ce 0x171c00481cd00e6)) (q (w 0x7c4636801d0936 0xb840e48d330252 0x23dc06081c70d6a 0x1bd2033c49b04da) (w 0x71e3d287350522 0x28f4259828902d5 0x24c4619821f096e 0x19c24f849b01d2))) (q (q (w 0x24b445880cc80cf 0x5940f88066819b 0x116400e80390b1a 0x3a61b6844080cf) (w 0x65c413868b0e11 0x1f9439483e5033e 0x1dca0b5c7c50e92 0x67c39a40d381a6)) (q (w 0x67c3e541978f3e 0x120c46d41c98e9e 0xf3c01e41cd91ba 0x216410e85b6807b) (w 0x17a435e8a6303c2 0x2c9422641cf82f6 0xb1417f41d38482 0xc5c55941e184fa)))))) (q (q (q (q (q (w 0xdf435341e78a6a 0x7c643e871883df 0x20b20cbc1970f55 0x11743e441c98392) (w 0x743e984ea83e7 0xe404a41f78046 0x80e20d84ae83f7 0x30aa083cc2b020e)) (q (w 0x41c212841b03ee 0x80c61541079312 0x106c0fb4107820e 0x6da0fbc58d00e6) (w 0xc1c181862f01fe 0x144c15f81ff05ba 0x13040b287bd00be 0x8dc3f9803900ce))) (q (q (w 0x8c408801d100a 0x7dc26f849d0936 0x93c0cc40ff820e 0x7dc1b4840f0062) (w 0x1274400849f0292 0x666083849b103e 0x304424849f03f5 0xb0c24d8427103e)) (q (w 0x52406f8199112a 0x41c24f80ff084e 0x19c081816481ff 0x8c00e87d30072) (w 0x7dc10180fe8293 0x7dc20d84af0492 0x66601c889481ff 0x109c083849f03e6)))) (q (q (q (w 0x12ba083c0ff000e 0x106c08381b783ee 0x3fc1128006820f 0x106c0db40ff820e) (w 0xbcc28940ff81fe 0x6de06c852c820f 0x9440981070e41 0x8dc3e984590606)) (q (w 0x7de039801d100a 0x1ad40fdc4610a81 0x23dc14c89830e5a 0x7dc039858904da) (w 0x314083872c8407 0xe42c4826d012a 0x116416c83290586 0x7dc03988f90406))) (q (q (w 0x2c9416f8308820f 0x118c09d81390bae 0x19e425883bd0782 0x2ec209dc2bb0c5e) (w 0x1e40c384ff054e 0x326437382f70982 0x4ec43486c500d6 0x12942e3808d04de)) (q (w 0x2e441d87611066 0x12342fc80090e5a 0x61a035c5430fda 0xa9c39683c70356) (w 0x3244b8804109fe 0x17e4004806b0606 0x120413685c7091a 0x16243f688f7094a))))) (w 0x74c1fe81388013 0xc2c08284b1077a 0x10631785e50cf2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16712032370),(1,2312459641489936854962546992660494),(2,36271648783038509220282407),(3,704545),(4,185596004011833455531396238807128641808176214607921177),(11,123160269086784),(13,524949145873950733104911097995),(14,1523798),(15,123160269013145),(16,123707273224246),(17,1491030),(18,579423342752194431077464154203),(19,14161666199),(20,124259780747378),(21,9335174020762168082528),(22,5801383230797404846343258486087702),(23,1013430325701976209),(24,129207717544050),(25,12214255649),(27,15033966688),(28,1581239),(29,1017937225810944114),(30,14315182362938596630619),(31,102814874550419),(32,37635707815585481138634273861592206118503783276566),(33,131956093378672),(34,71946777714161043026866710741162213408),(37,8191178614880561406016),(39,1523833),(40,1032479775902164654429017956383),(42,136352328269888),(45,309519467786282299260091490318),(47,842273747042017394),(49,549711876443371380334518304906),(50,55),(51,123710024900743),(52,16644177936),(56,16712081584),(57,2031731),(61,8855495606857878519947),(62,136904969740402),(64,16980385967),(65,86322065752150),(67,12214525985),(69,131952066846832),(70,1425454),(71,139104932995186),(72,539798078636118969273008988295),(73,932332544376094855),(74,58034269075629479643529248),(75,1099002568523849842),(76,1022433126172188786),(79,15052993577442018517068),(80,76473450493254741932916850),(81,12952723489),(82,1008913531800895521),(83,123709554942097),(84,102816619552882),(85,616559730283776518244101374091),(86,942113),(88,1008911880117485601),(90,4503170349046203111111335348674607),(91,1071984269831291080),(94,16644276257),(95,453120210480749292626196684832),(96,16980386015),(97,139103321694361),(98,1135009922716500082),(99,878307491057958945),(101,34156139369243294849949728),(102,326709956585003488761982289980815722135566),(103,1008911880251703329),(105,6936682921528952758412),(106,136353267212366),(107,11142342363015744405542),(109,13023964301730452537376),(110,100066162573335),(112,8265145753852393496721),(113,9187487477631648940065),(115,1139547609687883890),(116,13355924648407215857675),(118,86745039536134485736423450),(119,1121528813534781646),(121,1581171),(127,14966521945),(128,122607761612889),(129,7158178974345475440754),(131,614085665143596793667248726048),(133,343043510197258061073494111458073199894560),(134,7637825841062141542546),(135,864778000343646241),(136,12282380334),(137,1302643),(138,1139547606869139570),(139,8302007720652993462429),(140,107212048310351),(141,1841990940500246534),(142,1121528814340161742),(144,136353267449969),(145,6125535305539846938154099674529826),(146,309512515282083773737479692314),(147,113261912186958),(149,123160269160512),(150,1012721393541430119660534218762),(151,343044507442738779007729504566237886537760),(153,1139513522008613021),(156,1824012830304206920),(161,986388934446801043),(164,123710024335446),(165,986391134678147211),(166,1751918947952836614),(167,73752518646206060045762674),(168,139103321718941),(169,1121512869139595417),(170,80273610948723),(171,8191178615430451511443),(172,70730462486697256642904178),(173,41875428490876228158385511650449162254),(174,747788326878469900157426458666),(175,4427745561524495286344),(176,14942425704640249831496),(177,136903090692231),(178,1013432524591038578),(179,1135012671697158205),(180,777501306705948911337808035866),(181,8855437060061581410337),(182,554663635604325655665584472097),(183,15053106169082507141192),(184,123709823868961),(186,264946673867810079443064709137),(187,2535581007247792759326507889188896),(188,1010265462141132823407404638240),(190,14508844018487257410486286),(191,16644964464),(192,1117024657037074511),(193,67706930159792552986853409),(194,61149599567608199656958045518241062959),(196,842273745967923261),(197,12684861526),(199,139104932937921),(202,1121528813534691528),(203,8265006138415519318049),(204,16644579415),(206,1013419880341561501),(208,1139542661751332978),(209,41875550224943700084874300167228350496),(211,138553432170620),(212,1121528811387052215),(214,41875428490870181241535359303859560462),(218,136903828889714),(219,102816619053079),(221,8191228167670803456138),(223,1008911879848075288),(227,5801279234161443785724697627803695),(228,9298167925029865488417),(230,9335052420823920361630),(231,4561052310175672571901300630257953891300851726),(237,16107069552),(238,23757471843),(239,102816619511955),(240,136903291723890),(242,9187491980682326179997),(243,1058473467996127346),(244,67708074128147698697773199),(247,67103463585864089290883211),(248,864776900563828769),(249,9150449838560012861473),(250,747786512751789650465547075598),(251,74961629045849217573855318),(253,139098757939293),(254,911160140858078901958414270498),(256,124258102993071),(258,11585037196439035723823),(260,240188176272914189469111025689),(261,75262347674063152295305270),(264,1103510017045618802),(266,131956496654414),(272,1523827),(279,747778050492341194612722188326),(283,124259444605014),(284,16712007794),(287,8191178614880561406087),(290,100617059295385),(292,16644243480),(298,12282355763),(302,94905288935630121780789279),(305,16712081603),(310,16644784218),(311,9150639005139001606187),(314,12282282099),(315,12282388594),(319,2312459641489936854962547059843086),(320,102816619585650),(322,1098981675721973874),(323,14094409842),(328,86441406191734919298015257),(329,12282355735),(332,37782510941182860168790047),(333,1008911880117420065),(335,14508844018487257410486289),(337,129758144053362),(338,86871620378763),(340,8265069173412978876431),(345,1080977172749623354),(347,8634004010904221769771),(348,453113559839192391425502478367),(350,940910601039015841510602686524),(352,6369256037378551627566080588136495),(354,16712114290),(356,2031811),(360,8855364983772758269967),(361,2031772),(364,1017933375104016498),(369,76473745668180419538337980),(374,130874263591455040272064534),(380,12885844032),(384,16711753881),(385,16644923619),(386,8117414163180929843339),(390,1139527816330846322),(395,15772442738),(416,15705333875),(417,134705409581170),(418,16644595799),(423,113263121064070),(425,1914073277308387342),(432,5903647236803349577862),(434,1278067),(443,134705409843314),(447,12282290222),(449,136904768757913),(452,70730351792736862400528588),(453,139104933027954),(456,122058341539954),(458,6368958896100940945218756199923752),(460,12550856879),(461,70730351792736862601855090),(464,6899906522572792053874),(465,1139531114798792861),(467,120410819158130),(470,1116976276310319127),(472,864778000343892001),(474,981871590654828571),(476,1139547610090717298),(488,136352327688256),(490,130872971697813208642609166),(493,8191178614880561422481),(496,23878019120503932116525078),(497,9298212957725321977899),(501,119860996235410),(503,136905641074802),(507,8228121655819296432294),(508,123709756252313),(515,1121530462668038296),(518,9335174004269494018162),(533,8043465012764586795031),(534,12550856727),(546,123709890478110),(547,16644276339),(552,1139547610761887858),(556,12550856839),(559,70730536269184798213693594),(568,136352327458880),(569,1013431426891710658),(570,15772303474),(571,8855491110951476633678),(574,1080977172481187927),(575,131955221250145),(576,16644685902),(585,41875225666782005104206695762565955729),(587,76170628670473784838586524),(599,16711876722),(609,14206428078128464511811598),(610,9298240006266491060338),(612,2312459641490674747247342876098591),(623,1597554),(625,139104932921458),(628,136903292051570),(630,76473745632143924662911090),(632,16174882992),(635,1957934),(636,139104932790386),(637,139103992995954),(638,136904365760626),(642,139104932946034),(647,1017933924591100018),(649,58639839069354975934070898),(653,86441553765684210439553055),(656,9335174021863693779058),(658,9335137989766931824828),(659,16376160370),(660,846779546565034098),(661,16712081522),(662,102816619348082),(664,9187528010579662258230),(667,1139547611030438076),(672,139102986150002),(673,12282355826),(676,9298244511517399384267),(678,1491059),(680,123709756268701),(682,9335137998562622144669),(684,15100985497),(694,1121528814138826838),(706,16712081457),(717,109411771653779054783848495),(718,1134986279256989775),(720,12987070831177367224352),(735,8855491099955487432747),(747,1842027226129039394),(751,3547451),(752,76473450376141908490027165),(755,1053955572166959210),(759,986376289995858059),(765,12282150958),(770,12281298967),(774,3481903),(775,1008911879848984609),(780,106115422740633),(782,8191178615430451437703),(783,3383611),(784,1080969473349263407),(798,127558516924591),(799,123709823377553),(808,999886538987937931),(820,12802603372845937917984),(837,8302034738949739716753),(841,12215091287),(848,1080944184179867760),(855,75264524164654729448087584),(858,16913465468),(861,9298240005718076661856),(862,3416445),(864,8377184878184582828580199610146858),(866,3383659),(867,684626315781464088),(873,8191142586083274047633),(880,8191340768109532520587),(905,19647258394225192691089440),(928,8265123235304366096417),(930,131955220938838),(947,1794255),(952,123157516910679),(953,56825306493165181198278796),(954,1008911880251736097),(955,8265069192108837552161),(1035,8191178614880561479833),(1050,16980345011),(1064,1117015866715603057),(1065,1117024664017289336),(1067,3383583),(1068,19647258394216945615552526),(1070,10551947470165694996502),(1074,8264979067335235330075),(1076,3383599),(1081,34154552733070276633559054),(1082,13577312604388730609711),(1091,11806425149669892284448),(1095,10551947470165694996494),(1096,86441775180659589822799886),(1097,8191178615430451503246),(1098,16644489303),(1099,2031798),(1100,70425832635282603967086726),(1101,8634085138376321482785),(1102,864778000343957537),(1106,19647258443765338347929626),(1109,97022716900882642953830431),(1123,3416379),(1124,2580767),(1126,896306371543924372040243961903),(1129,1008886590141939808),(1131,1139534415615557826),(1135,86441406191725022686732313),(1137,96721223730091791860858912),(1138,12215107614),(1142,1139532216458084546),(1143,16644833376),(1147,16644522042),(1148,16644292638),(1156,29319845722916825407553568),(1162,1053945679448522926),(1166,19647258394225192422604814),(1176,12685074598),(1178,127556637876399),(1179,100617059385486),(1185,1013397337668722827),(1189,23878683284360327426474001),(1190,3481969),(1191,15200680102428179562528),(1193,10588994084000791658528),(1194,2974017),(1195,1634842402890383392),(1204,19647258394225192691040270),(1216,3416427),(1217,29319845736439718850330655),(1224,14020088508102268911676),(1227,864770300876283968),(1235,60452194623461913275760774),(1239,8191075032088930558091),(1259,1135044011470176477),(1267,12765709902292852490266),(1275,5866758253904959512715),(1277,106115422724249),(1288,1925342),(1289,71939757254709658328088714),(1302,16175161566),(1303,136905573965977),(1320,1974494),(1321,9335151511563212128460),(1323,1818831),(1329,123617277192009961460531234),(1333,626472924366164548418442690754),(1337,1121530462869053618),(1343,14020088509751939129436),(1355,136905574064281),(1364,138554640253129),(1366,995415927595483293),(1367,76171182144862937690120394),(1374,1080977172481187894),(1377,12953297049),(1381,11806479192865622065184),(1382,16980582632),(1385,102816619405466),(1393,136905573990601),(1395,927841588461051958),(1411,1080987069697146934),(1412,1080963972637253686),(1413,819734303528837174),(1426,14905419607257471377442),(1432,119861331779730),(1435,71939720181062681064751242),(1439,119861331779735),(1453,71939720181062681064857742),(1455,12282355862),(1464,130872971751863002314694698),(1468,837748703112060986),(1469,927843787484307514),(1470,1080977173152276544),(1471,1080987069697228864),(1472,1080943082923106383),(1474,927828394320977935),(1477,1008911880251637793),(1478,1080987069696950302),(1479,123152886317135),(1482,16912924796),(1486,7600923336362504347663),(1491,927828394321518622),(1492,927847086019190848),(1493,824256600088977543),(1496,1071980969953902726),(1505,1080983771161567322),(1507,27381350499),(1521,131956429406352),(1524,1135030266030686301),(1533,8781704123664945242278),(1545,13355929156955920621615),(1555,1121520013012099225),(1564,1071953480082833547),(1570,1818799),(1571,123709756276893),(1580,16175055023),(1594,999899733328912531),(1597,8191178615430451511449),(1608,128658095661235),(1610,12282380463),(1612,13355924648408021327914),(1617,15101190319),(1626,12550856854),(1632,12550856870),(1635,10604142622),(1637,1843407),(1645,16712106225),(1648,8633913996085943459883),(1652,225322920576877649162462814222),(1656,13825368142),(1662,11806425149670160719904),(1664,1621361843598065703),(1668,23878056036510077672480790),(1674,109412398870107956040917039),(1686,131947905597519),(1689,12282175623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2535828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b142cd85150aa9 0xc342f083510082 0xbec3b088330fda 0x150c04683c51082) (w 0x822020c83b01fe 0x1cb4020841503f6 0x162427d883b06d6 0x23dc252848104da)) (q (w 0x41c01c812b0012 0x10607f807303ee 0x10442480db0b41 0x9b447b812b0012) (w 0xe403980ff0b12 0x1cb2004c10703ee 0xc0c01280c50266 0xb64140858904da))) (q (q (w 0x1cc0fb81070012 0x171c05081808013 0x9625088010fda 0x13c447689310a49) (w 0x130c0be81e30482 0x150c046826f00ee 0x128440080250fda 0x2044251874d01be)) (q (w 0x24250807310a6 0x19e42eb8178804b 0x216442b8243048e 0xb8406f807711be) (w 0x1ae2a1808c8083 0x1ecc01281a70082 0x1d84419807301fe 0x128440080390f92)))) (q (q (q (w 0x204400484a30e9a 0x2865928858804b 0x2e614083a30e59 0x58409f81890141) (w 0xf0433c84b10e5a 0x23403b88df10ae 0x9405c81a70152 0x1f24400874d01be)) (q (w 0x3fc40888330ec2 0x128c250803900e6 0x62c29440258012 0x740048721027e) (w 0x23bc012858900e6 0x5c0d288ee8013 0xc2004c8970012 0x5e004849b00e6))) (q (q (w 0x7fc16e89571931 0x56402f85130982 0x1ef415f8587046e 0x1fcc405803900ce) (w 0x204400e87d3100a 0x127c24d80070046 0x5c2c68025893a 0x7b41fb405f8012)) (q (w 0x132415c808d0482 0x40c3d940a185c2 0x20ec40f84df0142 0x1e6c033879b1092) (w 0x127440080c10936 0x127c0ac87c90e9a 0x127c02f81f30b22 0x6640048017004a))))) (q (q (q (q (w 0x16240048017004a 0x9240048017004a 0x2341268d088013 0x20346608c9503c6) (w 0x8c139856d002f 0x47400b4025803a 0x129c13980250682 0x8c0b985c7074a)) (q (w 0x20c5694017803a 0x5c3f9816306ca 0x740118009087e 0x3bc2d5405f8b1a) (w 0x6a4011408389de 0x34b42c687d3003a 0x1fcc403858d0012 0x17c40284a10936))) (q (q (w 0x32d4011405f8b1a 0xbe402f80d9003a 0x40c390405f8b1a 0x240a484a702c6) (w 0x1f4c00e802302e6 0x2a41f0808c8143 0x78c07e81df03fe 0x5cc22c8cc1055a)) (q (w 0x1fcc011801d0502 0x740db80a10942 0x22050c05f0046 0x104c0d640b9836a) (w 0x29ca062c17302b6 0x32616284fd04ee 0x20bc02040db8012 0x1061e287af0eba)))) (q (q (q (w 0x36a077c12f0119 0xbec20640fd80be 0x252083c789020b 0x2e5204ac1730532) (w 0x1e4438a8095020e 0x25600485910f1e 0x2c22083c02102c9 0x1e2c3c8800919b6)) (q (w 0x164408380950942 0x2402f82c50142 0x44c663405f81fa 0x6d4472409580be) (w 0x25402f80a18012 0x24064802281fb 0x1e4466d8abc8257 0x24097c2c50b22))) (q (q (w 0x3f424f80b90256 0x36c47240b9812a 0x25402f80b90946 0x25425080a08173) (w 0x17e02f80b9094a 0x3240434095815a 0x25402f8009000e 0x1a0c17688e480bf)) (q (w 0x85a04acbe90962 0x70c133810d060a 0xc441898037012a 0x102c274828703c2) (w 0x101c0c7843d07fe 0x149c27984ef09aa 0xb1411c8001012e 0x129c2c68009095e)))))) (q (q (q (q (q (w 0x3fc01c802301ba 0x3cc02f403780be 0xe42988238812b 0xe401180090b22) (w 0x254250805f0013 0x12940044037806e 0x2601b805f0226 0x8c2c880210e29)) (q (w 0x2402f80390043 0x17c01c8023010e 0x7c0f682748013 0x219440a40378012) (w 0xde01b854c80bf 0x1a8201fc137007d 0x10b401240438086 0x1ef43f9873f00e6))) (q (q (w 0xdc24e849f003a 0x47403940258b1a 0xd0401b849d0b8e 0x10b400e4025804a) (w 0x163466382f9002e 0xdc24f849b00e6 0x153401b8025042a 0x150c00bc0f3015a)) (q (w 0xde349801c804b 0x21e004801f004a 0x7a04ac0170a55 0x72050c009004a) (w 0x28605080b9912a 0x6f40f4801b166d 0x134c26a8bfb04d2 0x421980970b4a)))) (q (q (q (w 0x2542e384af058a 0x2400f8017094e 0x5c04380a109be 0x21e56180088037) (w 0x6c0438039006d 0x2e412280088037 0xde004801f0036 0x59c3b889090e31)) (q (w 0x14dc24980e317d2 0x27dc1f58109050e 0x21459b8b5b001e 0x2fec12082690362) (w 0x10cc2d2809709aa 0xb1400080950202 0x5c2e38025095e 0x6c00e8009003e))) (q (q (w 0x11f400e4001806e 0xa3459f8360810b 0x24418984af050e 0x40d980e1010e) (w 0x7c00b801b006e 0x5c05440018012 0x7c00088970037 0x7541b040378012)) (q (w 0x2424120823d0112 0xa1406884d505ba 0x2cc42d28be90016 0xb140d080270836) (w 0x171c2748029095e 0x25438c810f0002 0x7c01b8017094e 0x5c097400b8012))))) (q (q (q (q (w 0x41cc84a50046 0xdc0058009003e 0xfc59884ae8017 0xdc005801709d2) (w 0x6c3b8400b8002 0x201c0008009003e 0xb1401b400b8016 0x2c0008017029e)) (q (w 0x6c4fd80088037 0x2c30c80010016 0x282000c0090002 0x128400f8025025e) (w 0x400b8009003a 0x6e2c8801c8017 0x14b2013c0170741 0x52c5d5802701e2))) (q (q (w 0x2400f80170502 0x2c44b80278002 0x8c2c88b0a8053 0x82a01bc00b004e) (w 0x8c004801f0b22 0xa40058037004e 0x8c00084a1024e 0x8c3b8800b004e)) (q (w 0x2e2000c00b004e 0x132441d400b804a 0x1624240826d11ee 0x126c018801d093a) (w 0x23414a80170002 0x424f88f90016 0x41a005c01d112a 0xca40a9401f8b22)))) (q (q (q (w 0x12fc01d84870916 0x5940e0800b0872 0x2e0008009002e 0x400480390ab1) (w 0x8a005c00b004f 0xca40814029803e 0x424d806705b2 0x2c0148037802e)) (q (w 0x9c00b800102ca 0x5c01480008017 0x105c1a98622804f 0xb841b5800302d2) (w 0x23dc35a883b0252 0x1c00b858904da 0x4060849b0016 0x15414a808d00ee))) (q (q (w 0x5c000849b0062 0x12742408027004a 0x84401d40038002 0x10e454b8383097e) (w 0x5c00480270006 0xe00581930002 0x5940018037003d 0x5c000800b000e)) (q (w 0x424f88f90007 0x127c0018444802f 0x2400b8439097e 0x28c00581930002) (w 0x3164000c00b000e 0x260008a508007 0x17a4463825504b9 0x72005c29310ba))))))) (q (q (q (q (q (q (w 0x4508401781d6 0x960e28150803f 0x5fa013c00114ad 0x462240298012) (w 0xa40278850806f 0x2c04086b48077 0x1c9a01fc8f70076 0xafc1f187070186)) (q (w 0x221c41d8acb19d2 0x234264824d00ee 0xa442b862f007e 0xa54039803b0062) (w 0x181442e402991ee 0xa647b80290a36 0x120201dc1750119 0xa644b826d0052))) (q (q (w 0x7f40ff85150545 0x238c44382df0246 0x215c4a6860d0c5e 0xfe12682950bda) (w 0x14c02480d30549 0x22449b8b5f166e 0x5cc0f683d30dce 0x238c39682dd0a76)) (q (w 0x1263f688570c5e 0x9bc1268123110d 0x238c16f8049011a 0x17b442b860d0c5e) (w 0x1fb43b08833052a 0x1b40a6803c8093 0x74046898301ca 0x224406c801916be)))) (q (q (q (w 0x1d844158049005a 0xa40bf88f71066 0x13c00f81730012 0x328c01d86e68033) (w 0xb84424872d004a 0x3645af826e805b 0x215c30f885d059a 0x20ec01688e30c5e)) (q (w 0x23dc02781290fda 0x2400c803102fe 0x66136802900e6 0xa626584cd0a89) (w 0x6602a8019112d 0x1a43f6868b03e5 0x43c003858911de 0x40cd819f02e6))) (q (q (w 0x1c238801900e6 0x42e440198032 0xee1d38474805b 0x23201ec47902e1) (w 0x15c59b40498402 0x4e40e74053926e 0x104420e84ab013e 0x19e004885280af)) (q (w 0x13c03387670031 0x19e01b808c809f 0x1a60eb80d70eb9 0xeb2036c0010971) (w 0x9bc0be872d07f2 0x5fc2c48077049a 0xdc046801d0902 0x2400c804f003e))))) (q (q (q (q (w 0x311c223405580aa 0x15402780190326 0x20401e810e8103 0x5cc00c804f00aa) (w 0x45164019804e 0x13e000816a807b 0xb8400588ab11c5 0x1fdc40a882d104e)) (q (w 0x1ca202ac7ab0fb6 0x744c184610a82 0x11842a0871e8103 0x2041e2801d1306) (w 0x2092040cbc30566 0x209c28d84c9007e 0x1d6c41187f7102a 0x23404082950f56))) (q (q (w 0xe2c2938595006e 0x21400d8790807f 0xb4402d401b807e 0x5cc421800b011a) (w 0x238c02886308017 0xf143e7880305c2 0x1545e182b30016 0x6400482210036)) (q (w 0xa7433489e68017 0x3b4448885d0752 0xfe09483c51086 0x4a4076801710b9) (w 0x2f0c159803f1006 0x24110801b157a 0x1e4200bc00b0032 0x205402f882d024a)))) (q (q (q (w 0x6c00580170f56 0x2e00c80090442 0x47200bc54908a9 0xf400c852f0682) (w 0x6e15980190a56 0x116a01ec4830e51 0x2ab4394403f955e 0x5e000801680a3)) (q (w 0x5c05b837719b5 0x14bc277808f13ae 0x1f40478aa900fa 0xabc02680aa802f) (w 0x45422d80631702 0x99441a839d0a82 0xe6c53583c5087a 0x1f40b984ed11da))) (q (q (w 0x400c803709f2 0x294c1e2803c80ab 0x1f41c58055066e 0xf14028403d8032) (w 0x409e81ee80a3 0x2bc01a809d00ab 0x10438481bd0166 0x91c02e83c100ae)) (q (w 0x252c4b486e30482 0x210c2df872905c2 0x1dc0b9875d105e 0xcf41e2838d011a) (w 0x7401b80510736 0x6400b803d00fa 0x4005801b0442 0x24242088858806b)))))) (q (q (q (q (q (w 0x10c1708c390482 0x3252020c3c51086 0x14c59b813d08be 0x118424c804100c2) (w 0x40f6853d003a 0x10404c83888083 0xcdc31e89350696 0x10600084f30672)) (q (w 0x1a0c1de80570961 0x25a41238243008a 0x20bc42185bf05c2 0x10e1e280770eba) (w 0x3a409688c90729 0x90c0ee80450d36 0x5844b48687048e 0x210c2df816f05c2))) (q (q (w 0x1dc3ae882f106e 0x10404683c50086 0x5c01e803506a2 0x7414a801900fa) (w 0x5e005801b0442 0x73410084c501dd 0x4c192833304c6 0xca400683230022)) (q (w 0x9044a7400d8002 0x65426080710d82 0x1184554800105c2 0x200c04686af040e) (w 0x1f43fd808f18b2 0x120c38f40358002 0x2b3427380ca807b 0x39c22882dd0a2a)))) (q (q (q (w 0xf601b808d007a 0xf3c237846d02bd 0x18c435e82bd0b66 0x200c170847711c6) (w 0x5c01a87fd007a 0x6c110800d00fa 0x2c00c859502e6 0x81c2c28968801b)) (q (w 0x20b404682e10552 0x20940b9808f0006 0xb74171400380fa 0x934103896909c6) (w 0xe2c01b808d0552 0x5e3ed807d104a 0xfec1e183bf02bd 0x18c435e89910b66))) (q (q (w 0x20b435d82e111c6 0x20940018827002e 0x1eac2ca817300fa 0x3411087f70fb6) (w 0x2c1a001c00b0032 0x74004800b8b22 0xfbc517400d8006 0x6e08d8bc6802f)) (q (w 0x2c1a01ac001007d 0x1940008a510072 0x425e4037804e 0xfe000845a807b) (w 0x642020c00108ad 0x40c640438002 0x1460008156808b 0x31d2029c001092d))))) (q (q (q (q (w 0x436040578002 0x17600081e480b7 0x194202fc0010375 0x430e40638002) (w 0x20600089ae80e3 0xf6a042c00118f5 0x440b40878002 0x23e00083908113)) (q (w 0x8fa048c0010da5 0x444940958002 0x26600080b4812f 0x1b82025c0010095) (w 0x10e401e40018002 0x27e08c87ce813b 0x26a050c1eb0119 0x88c509409b8446))) (q (q (w 0x2a611181f48147 0x232055c2231229 0x1ec04640918122 0x23611181e680f7) (w 0xde01c8021006d 0x71402e40af96fe 0x2d60d7805c8167 0xd205bc03716f9)) (q (w 0x23201ac385028e 0x28c1bd833d09e6 0x141429a803b006a 0x1a201ac4df062e) (w 0xb940fe403b83b2 0x223c21540698a2e 0x18c392408d82f6 0x12051c60f11a6)))) (q (q (q (w 0x11ac234871306ae 0x145c4c882070196 0x93439787230e4e 0x2be01380ae8173) (w 0x1cca001c0031719 0x19401b8785001a 0xc057400d804e 0xe0138037001a)) (q (w 0x11fa006c027016d 0x3d404840af804e 0x9c15b87a48123 0x306013871e816f) (w 0x30e01383c50901 0x1ae110806b015d 0x5dc40181050181 0x1fe43e7801f0ff6))) (q (q (w 0x3411080270f4a 0x361e280c300d6 0x1a82035c02717c5 0x1ac394809500c6) (w 0x19400687970116 0x3647780038006 0x93456589551199 0xb84015882c80d7)) (q (w 0x1f441280bf05ba 0x1f044138067001a 0x88400187910f56 0x2ea2001c065006e) (w 0x2dea006c027006e 0xf24364402b804e 0x17bc03880148117 0x1c6204ac1b90286)))))))) (q (q (q (q (q (q (w 0x23e2057c9970096 0x1eea061c0370032 0x225c0138037015e 0x9416940af8186) (w 0x162441d806b0d6a 0x25400e848104da 0x2bc47b8897004e 0x7c00180670186)) (q (w 0x960bf80270242 0x215c3a3851b1031 0x33f4452862f040e 0xdc38c406b849a) (w 0x2be46f86ea812b 0x1c7c057844500d9 0x25467e862f10ae 0x9c01b84f902ce))) (q (q (w 0x940338221003a 0x39c0b340c98006 0x6a065c03705ba 0x814452805b0176) (w 0x1d1c0378075040e 0x71c01d80af0152 0x215c434861f0e3e 0x2541268cfd0c5e)) (q (w 0x32421a84730196 0x7401380b3005e 0x94033802100fa 0x74200dc2210006) (w 0x1b423c84730602 0xc0128037007a 0x37c14f402f8036 0x9c05b86fd0db2)))) (q (q (q (w 0x1b1a01ecb790077 0x39c2ce405b91be 0x18bc4718acb05ba 0xec01e805b10ae) (w 0x10e42398ba700b7 0x1884006802f086a 0x7401380370036 0x19c010822100fa)) (q (w 0x27200dc003004a 0x9fc3e1402f8396 0x1e7c39b8b9d0f7e 0x1b60138065006e) (w 0xdc0b388d70195 0x71c1da806a80df 0x1bc67e862f10ae 0xbc06484350182))) (q (q (w 0x1b400e80270166 0x94010807d0036 0xbe03382210006 0x1ae017808b0181) (w 0x1d618081c1022d 0x93401e89530119 0x1cf201ec027170a 0x1ac03a803d019a)) (q (w 0x7403284f90216 0x1f400d806d049a 0x88400180250042 0x9c033802f170a) (w 0x1d60138ba680d7 0x16c01e88d70189 0x10d421c80750076 0x9340178b8500d6))))) (q (q (q (q (w 0x7403e801b00da 0x9c03380210442 0x1ca200dc0250006 0x252c371802f8166) (w 0x13e42df884305c2 0x94001822100fa 0xdc3e280650f2e 0x6c03387fd0f5e)) (q (w 0xbc0ae403b804e 0x1f42f685bf0c1a 0x74384858d0522 0x1e5c01280030872) (w 0x1ff401b87c500ca 0x9c00d80670e92 0x194573401b8076 0x11cc31f402f804e))) (q (q (w 0x6a01dc0a7086a 0x2e201ec003014e 0x1c6467e86310d7a 0x1bc23088d70346) (w 0xc401e84350c7e 0xdc05980670076 0xc012859500ca 0xbc01ec2210036)) (q (w 0xac05f85e6805f 0xbc02dc07d001a 0x154401384f902ce 0x6c001802500ce) (w 0xbe01e80370442 0x1b3c01a8ce11295 0x19401b87850f16 0x1bc033803d004e)))) (q (q (q (w 0x6c2a8802f086a 0x16c00180250442 0x19c017843500de 0xc01280270aa2) (w 0xbe01e82210036 0xc01280b50035 0x1af405c802a806b 0xae0b38cfd0c62)) (q (w 0x19427c800d006a 0x9403380370b2a 0xf4110802f0062 0x136c49840358006) (w 0x148401688d701ce 0xb40ce802a805b 0xd42178435001a 0xbc01880670042))) (q (q (w 0x19401b8221007a 0x6c01285950006 0x3405a8728801b 0xe00180250036) (w 0xb843f8400d8592 0x163405f801b8772 0x3400e801f0fc2 0x1ee43d187e50092)) (q (w 0xca419383230f12 0xe03280370006 0x3604380630029 0x2f200ec0ad0005) (w 0x30c0c98071001a 0x3603280030066 0x5fc00680270241 0x3dc05082b0801b)))))) (q (q (q (q (q (w 0x17404e889c804b 0x2e2c02e83b08057 0xc0068193006e 0x5403d8c90805b) (w 0x4440128bb101e2 0x9c27b837f0bf6 0xc0198037019e 0x2b8c556402580ca)) (q (w 0x1dcc0b682c10212 0x81408f82dd05c2 0x304c34d85df059e 0x4140e484c10686) (w 0x226c10380cf0eea 0xbe1358037032e 0x233436286a30309 0x138402a84e70e82))) (q (q (w 0xc0400b834f067a 0x3c400a8059005e 0x1ddc0cb82b10556 0x145c6998025004e) (w 0x4140e4801f1136 0xb40278775003a 0x340328033019e 0x29fa00bc003006e)) (q (w 0x10ec23085a90ad6 0x4f4000803f09e6 0x1d041b3850f0306 0x345446685010982) (w 0x8bc30589810d7a 0x81c28b801703c6 0x65c699801f1136 0x72401280270eee)))) (q (q (q (w 0x13c3ba801d020a 0x340328033019e 0xdc0158003006e 0x6001800d0326) (w 0x25c02b804d0029 0x6940514017810a 0x6fc05880870096 0x760c98071002e)) (q (w 0x183c044813100bd 0x64c01b801d0536 0x169200ec0650066 0x14c4d340259132) (w 0x20402380250716 0xec02b801500f2 0x2b4038801700ba 0x7403280330326))) (q (q (w 0x56001800d0002 0x34000805d0039 0x309c0f880030326 0x34000801d002a) (w 0x60018193006e 0x1cec063809d0031 0xc0c98037014a 0xd14003400d8002)) (q (w 0x6a00ac0030002 0x182c46382cb0b1a 0x1840f1826b045a 0x26415882ad023e) (w 0x3d40488085012e 0x4c00883270652 0x11e402040118f72 0x2dc434d4013826a))))) (q (q (q (q (w 0x1f841708207119a 0x16341dc80310fe2 0x4c3eb8049049a 0xc9419183270652) (w 0x1bec0d287db0f9e 0x3404f80150022 0xcc3d187e5004e 0x1ee40c9800700ca)) (q (w 0x1c740008003006e 0xbc4000c0090002 0x1e0a280008007 0x2006c1410001) (w 0x2ac000401184e6 0x604780008027 0x76c678858d171d 0x24740348872802b))) (q (q (w 0xc0094017849a 0xe417c40038022 0x298c2d940118a9a 0x7e400286910ade) (w 0x21d41e183bf1a02 0x1d5c002c517002e 0x1b0c014880b1026 0x9342c683d50d56)) (q (w 0x165414a80770022 0x19c2a6801f0006 0xe41e8401199e2 0x2122009c54d0022) (w 0x1d844198003000a 0x161c35586c31076 0x93414a807707aa 0x19c2a6801301aa)))) (q (q (q (w 0x331c0ed8011003e 0xe05680270012 0x1600480270029 0x10a008c07f0089) (w 0x1d12009c1b90136 0xd0400ac0830b1a 0x5544a18073002f 0x660018005003e)) (q (w 0x3c02880f90025 0xc033854d0032 0x332c002400f800a 0x42007c00f0027) (w 0x7c00b40118372 0x1cc07d80930022 0xc002800f0a9a 0x15340388154801f))) (q (w 0x3400380050372 0xd0400a8003001e 0x40098073003e 0x2400580228003) (w 0x1380010042 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h14 h40 h59 h90 h92 h95 h107 h115 h125 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2535828 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4112,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1025,(R u98 Z2148 98),Z3500⟩,⟨Z332,Z1274,Z2364,Z3763⟩,⟨(R Z564 u107 107),Z1620,(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨Z754,Z1893,(R u90 Z3004 90),Z4033⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1100,Z2228,Z3591⟩,⟨Z380,(R u59 Z1357 59),(R u127 Z2422 127),Z3823⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2782,(R (R Z3950 u14 14) u107 107)⟩,⟨Z794,(R u98 Z1949 98),Z3111,Z4051⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,Z2294,Z3639⟩,⟨(R u65 Z441 65),(R Z1418 u26 26),Z2488,Z3878⟩,⟨Z656,Z1751,Z2859,Z3971⟩,⟨Z816,(R u40 Z2016 40),(R (R Z3225 u125 125) u128 128),Z4070⟩⟩,⟨⟨Z300,Z1228,Z2329,Z3719⟩,⟨Z522,Z1504,(R (R u115 Z2644 115) u123 123),Z3913⟩,⟨Z713,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2076,Z3341,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u98 Z2157 98),Z3536⟩,⟨Z336,(R u90 (R u82 Z1322 82) 90),Z2369,Z3774⟩,⟨Z595,(R (R Z1630 u31 31) u64 64),Z2736,Z3936⟩,⟨Z772,Z1901,(R u63 (R u59 Z3024 59) 63),Z4037⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),Z2236,Z3602⟩,⟨Z391,(R (R Z1388 u92 92) u95 95),Z2435,Z3830⟩,⟨Z634,(R u98 (R u65 Z1695 65) 98),(R (R Z2804 u86 86) u114 114),(R Z3957 u14 14)⟩,⟨Z804,(R u40 Z1962 40),(R (R Z3121 u92 92) u123 123),Z4055⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1189,(R (R Z2302 u47 47) u61 61),Z3651⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R Z3896 u14 14)⟩,⟨Z663,Z1779,(R (R Z2906 u104 104) u128 128),Z3977⟩,⟨Z820,(R u40 Z2021 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4077⟩⟩,⟨⟨Z309,(R (R Z1234 u84 84) u86 86),Z2335,Z3733⟩,⟨Z530,(R u90 Z1527 90),Z2664,Z3917⟩,⟨Z719,Z1860,(R (R Z2964 u123 123) u125 125),Z4019⟩,⟨(R Z941 u51 51),Z2109,Z3462,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4122 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1065,(R u59 Z2180 59),Z3543⟩,⟨Z343,(R u90 (R u82 Z1334 82) 90),Z2375,Z3800⟩,⟨Z606,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2750 u125 125),(R Z3940 u14 14)⟩,⟨(R Z776 u95 95),(R u34 Z1910 34),(R u63 (R u59 Z3037 59) 63),Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,Z2262,Z3615⟩,⟨(R Z404 u104 104),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3854⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),(R u127 Z2840 127),Z3963⟩,⟨Z808,(R Z2005 u104 104),(R (R Z3198 u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u65 Z233 65),Z1196,Z2315,Z3680⟩,⟨(R u90 Z488 90),Z1481,(R u115 Z2621 115),Z3902⟩,⟨Z669,Z1799,(R (R Z2911 u104 104) u128 128),Z3981⟩,⟨Z824,(R u40 Z2029 40),Z3323,(R Z4081 u107 107)⟩⟩,⟨⟨Z317,(R Z1259 u26 26),(R Z2351 u14 14),Z3739⟩,⟨Z541,(R u90 Z1533 90),(R u115 Z2679 115),Z3922⟩,⟨Z723,Z1875,Z2977,(R Z4023 u107 107)⟩,⟨(R u115 Z963 115),Z2117,Z3467,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R Z2192 u47 47),Z3575⟩,⟨Z347,Z1349,Z2381,Z3808⟩,⟨(R Z615 u92 92),Z1659,Z2757,(R Z3946 u14 14)⟩,⟨Z784,(R u34 Z1923 34),(R u59 Z3074 59),Z4047⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4159,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1178,Z2268,Z3632⟩,⟨(R u1 Z420 1),Z1401,(R (R Z2482 u104 104) u128 128),Z3868⟩,⟨Z651,(R u98 Z1736 98),(R u127 Z2847 127),Z3967⟩,⟨Z812,(R Z2009 u104 104),Z3220,Z4066⟩⟩,⟨⟨Z275,Z1202,(R Z2325 u125 125),Z3690⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R u115 Z2630 115),Z3906⟩,⟨Z701,(R u98 Z1827 98),Z2946,Z3997⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3333,Z4085⟩⟩,⟨⟨Z328,(R u90 Z1267 90),Z2359,Z3758⟩,⟨Z550,Z1542,Z2700,Z3926⟩,⟨(R (R Z748 u31 31) u47 47),Z1882,(R u90 Z2995 90),Z4029⟩,⟨(R u18 Z974 18),(R u34 Z2131 34),Z3493,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4113,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R u98 Z2151 98),Z3505⟩,⟨Z333,Z1277,Z2365,Z3764⟩,⟨Z565,Z1623,(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨Z757,Z1894,(R u90 Z3007 90),Z4034⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4133,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2229,Z3594⟩,⟨Z382,(R u59 Z1361 59),(R u127 Z2424 127),Z3826⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),Z2787,(R Z3951 u14 14)⟩,⟨Z795,(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),Z4052⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4164,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1184,(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨(R u65 Z443 65),Z1447,(R Z2512 u51 51),Z3879⟩,⟨Z657,Z1764,(R u40 Z2875 40),Z3972⟩,⟨Z817,(R u40 Z2017 40),(R (R Z3226 u125 125) u128 128),Z4074⟩⟩,⟨⟨Z302,(R (R Z1229 u84 84) u86 86),Z2330,Z3721⟩,⟨Z524,Z1509,(R (R u115 Z2645 115) u123 123),Z3914⟩,⟨Z715,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨Z917,Z2077,Z3424,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4119 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u98 Z2158 98),Z3538⟩,⟨Z340,(R u90 (R u82 Z1323 82) 90),Z2370,Z3793⟩,⟨Z598,(R (R Z1631 u31 31) u64 64),Z2745,Z3937⟩,⟨(R Z773 u95 95),Z1903,(R u63 (R u59 Z3025 59) 63),Z4038⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),Z2242,Z3603⟩,⟨Z400,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u40 Z2446 40),Z3832⟩,⟨Z637,(R u34 Z1714 34),(R (R Z2805 u86 86) u114 114),(R Z3958 u14 14)⟩,⟨Z805,(R (R Z1984 u47 47) u55 55),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z227 65),Z1190,Z2303,Z3661⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨Z664,(R u115 Z1782 115),(R Z2907 u128 128),Z3978⟩,⟨Z821,(R u40 Z2025 40),Z3317,Z4078⟩⟩,⟨⟨Z310,Z1235,Z2337,Z3735⟩,⟨Z531,Z1529,Z2665,(R Z3918 u14 14)⟩,⟨Z720,Z1866,Z2965,Z4020⟩,⟨Z960,(R Z2112 u107 107),Z3463,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4123 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1070 u81 81) u86 86),(R u59 Z2184 59),Z3553⟩,⟨Z344,(R (R u90 Z1337 90) u92 92),Z2376,Z3801⟩,⟨(R Z612 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2752 u125 125),(R Z3943 u14 14)⟩,⟨Z777,(R u40 (R u34 Z1916 34) 40),(R u59 (R Z3042 u51 51) 59),Z4042⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,Z1158,Z2265,Z3617⟩,⟨(R Z405 u104 104),(R (R Z1393 u95 95) u123 123),Z2462,Z3855⟩,⟨Z647,(R u98 Z1731 98),(R u127 Z2841 127),Z3964⟩,⟨Z809,(R Z2006 u104 104),(R (R Z3199 u61 61) u64 64),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1197,Z2320,Z3682⟩,⟨(R u90 Z497 90),(R Z1494 u95 95),(R u115 Z2623 115),Z3903⟩,⟨Z670,(R u40 (R u34 Z1800 34) 40),Z2912,Z3983⟩,⟨Z825,(R u40 Z2031 40),Z3325,(R Z4082 u107 107)⟩⟩,⟨⟨Z318,(R u90 Z1262 90),Z2356,Z3741⟩,⟨Z543,Z1536,(R u115 Z2681 115),Z3923⟩,⟨Z724,Z1877,(R Z2989 u26 26),Z4024⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2119 34),Z3488,(R Z4103 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4129,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2223,Z3582⟩,⟨Z349,(R u59 Z1350 59),(R u127 Z2411 127),Z3809⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1663 1) 34),Z2762,(R Z3947 u14 14)⟩,⟨Z785,(R u98 Z1936 98),(R u59 Z3075 59),Z4048⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4160,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1179 u95 95),Z2269,Z3633⟩,⟨(R u1 Z423 1),Z1411,(R (R Z2485 u104 104) u128 128),Z3873⟩,⟨Z652,(R u98 Z1739 98),(R u127 (R u115 Z2849 115) 127),Z3968⟩,⟨Z813,Z2010,Z3221,Z4067⟩⟩,⟨⟨Z277,Z1216,(R Z2326 u125 125),Z3694⟩,⟨Z517,(R (R Z1499 u95 95) u125 125),(R u115 Z2633 115),(R Z3907 u107 107)⟩,⟨Z702,(R u98 Z1828 98),Z2947,Z3999⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,Z3335,Z4086⟩⟩,⟨⟨Z329,(R u90 Z1268 90),Z2361,Z3759⟩,⟨Z555,(R u90 Z1545 90),Z2710,Z3927⟩,⟨(R (R Z749 u31 31) u47 47),Z1886,Z2997,Z4030⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3495,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4114 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1037,(R u98 Z2152 98),Z3524⟩,⟨Z334,Z1280,Z2367,Z3765⟩,⟨Z588,(R (R Z1628 u31 31) u64 64),Z2732,Z3932⟩,⟨Z765,Z1898,(R u90 Z3010 90),Z4035⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,Z2230,Z3595⟩,⟨Z385,(R Z1362 u31 31),(R u127 Z2428 127),Z3827⟩,⟨Z632,(R u98 (R u65 Z1692 65) 98),Z2793,(R Z3952 u14 14)⟩,⟨Z796,Z1958,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4053⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨(R u65 Z446 65),Z1453,(R u115 Z2525 115),Z3881⟩,⟨Z658,(R Z1769 u51 51),(R (R Z2881 u55 55) u64 64),Z3973⟩,⟨Z818,(R u40 Z2019 40),(R (R Z3227 u125 125) u128 128),Z4075⟩⟩,⟨⟨Z305,(R (R Z1230 u84 84) u86 86),Z2331,Z3724⟩,⟨Z525,Z1515,(R (R u115 Z2646 115) u123 123),Z3915⟩,⟨Z717,(R Z1850 u104 104),(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨Z922,Z2088,Z3432,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1063,(R u98 Z2160 98),Z3540⟩,⟨Z341,(R u90 (R u82 Z1331 82) 90),Z2371,Z3794⟩,⟨Z600,Z1646,(R Z2747 u125 125),Z3938⟩,⟨(R Z774 u95 95),Z1905,(R u63 (R u59 Z3030 59) 63),(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u31 31) u55 55),Z2247,Z3613⟩,⟨(R Z401 u104 104),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u40 Z2450 40),Z3847⟩,⟨Z638,(R u34 Z1715 34),(R u127 Z2834 127),(R Z3959 u14 14)⟩,⟨Z806,Z1995,Z3177,Z4060⟩⟩,⟨⟨(R u65 Z231 65),Z1191,Z2306,Z3668⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z665,(R u115 Z1791 115),(R (R Z2909 u104 104) u128 128),Z3979⟩,⟨Z822,(R u40 Z2026 40),Z3318,Z4079⟩⟩,⟨⟨Z314,Z1247,Z2341,Z3737⟩,⟨Z536,Z1530,(R Z2671 u51 51),Z3919⟩,⟨Z721,Z1868,Z2966,Z4021⟩,⟨(R u115 Z961 115),(R Z2114 u107 107),Z3464,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4124,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R Z1072 u81 81) u86 86),(R u59 Z2186 59),Z3560⟩,⟨Z345,Z1341,Z2377,Z3803⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),Z2753,(R Z3944 u14 14)⟩,⟨Z782,(R u40 (R u34 Z1917 34) 40),Z3071,Z4045⟩⟩,⟨⟨⟨Z172,Z4151,Z172,Z172⟩,Z1161,Z2266,Z3618⟩,⟨Z406,Z1399,Z2465,Z3861⟩,⟨Z648,(R u98 Z1732 98),(R u127 (R u115 Z2843 115) 127),Z3965⟩,⟨Z810,(R Z2007 u104 104),(R (R Z3200 u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z238 65),Z1199,(R Z2323 u125 125),Z3684⟩,⟨Z498,(R (R Z1495 u95 95) u125 125),(R u115 Z2624 115),Z3904⟩,⟨Z698,(R u40 (R u34 Z1810 34) 40),(R u59 Z2914 59),Z3985⟩,⟨Z827,(R u40 Z2033 40),Z3327,Z4083⟩⟩,⟨⟨Z319,(R u90 Z1264 90),Z2357,Z3745⟩,⟨Z544,(R u90 Z1538 90),Z2690,Z3924⟩,⟨Z735,Z1880,Z2992,Z4025⟩,⟨(R u18 Z971 18),(R u34 Z2122 34),Z3489,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2224,Z3586⟩,⟨Z352,(R u59 Z1351 59),(R u127 Z2416 127),Z3813⟩,⟨(R Z617 u92 92),(R u34 (R u1 Z1666 1) 34),Z2778,(R Z3948 u14 14)⟩,⟨Z786,(R u98 Z1937 98),(R u59 Z3080 59),Z4049⟩⟩,⟨⟨⟨Z194,Z4161,Z194,Z194⟩,(R Z1180 u95 95),(R Z2271 u107 107),Z3635⟩,⟨(R u1 Z424 1),Z1412,(R (R Z2486 u104 104) u128 128),Z3874⟩,⟨Z653,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 (R u115 Z2850 115) 127),Z3969⟩,⟨Z814,(R u40 Z2013 40),Z3223,(R Z4068 u107 107)⟩⟩,⟨⟨Z288,Z1217,(R Z2327 u125 125),Z3697⟩,⟨Z518,Z1500,(R (R u115 Z2641 115) u123 123),Z3908⟩,⟨Z704,(R u98 Z1829 98),Z2948,Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),Z2068,Z3337,Z4089⟩⟩,⟨⟨Z330,(R u90 Z1271 90),Z2362,Z3761⟩,⟨(R Z560 u107 107),(R Z1550 u86 86),(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨(R (R Z750 u31 31) u47 47),Z1887,(R u90 Z2998 90),Z4031⟩,⟨(R u18 Z985 18),(R u34 Z2135 34),Z3496,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4115 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u98 Z2154 98),Z3527⟩,⟨Z335,(R u90 (R u82 Z1319 82) 90),Z2368,Z3773⟩,⟨Z593,(R (R Z1629 u31 31) u64 64),Z2733,Z3935⟩,⟨(R Z771 u95 95),Z1900,(R u63 (R u59 Z3019 59) 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1150 u31 31),Z2233,Z3596⟩,⟨Z387,Z1381,(R Z2430 u107 107),Z3829⟩,⟨Z633,(R u98 (R u65 Z1694 65) 98),(R (R Z2802 u86 86) u114 114),(R Z3956 u14 14)⟩,⟨Z797,(R u40 Z1959 40),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R (R Z2300 u47 47) u61 61),Z3649⟩,⟨(R u65 Z447 65),Z1455,(R (R Z2539 u81 81) u114 114),Z3895⟩,⟨Z659,(R u115 Z1778 115),Z2898,Z3976⟩,⟨Z819,(R u40 Z2020 40),(R u127 Z3260 127),Z4076⟩⟩,⟨⟨Z308,(R (R Z1231 u84 84) u86 86),Z2332,Z3730⟩,⟨Z529,(R (R Z1525 u14 14) u26 26),Z2647,Z3916⟩,⟨Z718,Z1852,(R Z2962 u123 123),Z4018⟩,⟨Z934,Z2096,Z3460,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4121 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u59 Z2173 59),Z3542⟩,⟨Z342,(R u90 (R u82 Z1332 82) 90),Z2374,Z3799⟩,⟨Z604,(R (R Z1653 u92 92) u95 95),(R Z2748 u125 125),Z3939⟩,⟨(R Z775 u95 95),(R u40 (R u34 Z1906 34) 40),(R u63 (R u59 Z3031 59) 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1155 u31 31) u55 55),Z2261,Z3614⟩,⟨(R Z403 u104 104),(R (R Z1391 u92 92) u123 123),(R u40 Z2453 40),Z3848⟩,⟨Z645,(R u34 Z1716 34),(R u127 (R u115 Z2837 115) 127),(R Z3960 u14 14)⟩,⟨Z807,Z2002,Z3197,Z4061⟩⟩,⟨⟨(R u65 Z232 65),Z1192,Z2313,Z3670⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z666,(R Z1794 u107 107),(R (R Z2910 u104 104) u128 128),Z3980⟩,⟨Z823,(R u40 Z2028 40),Z3319,Z4080⟩⟩,⟨⟨Z316,Z1248,Z2343,Z3738⟩,⟨Z539,(R u90 Z1532 90),(R u115 Z2678 115),Z3920⟩,⟨Z722,Z1874,Z2971,Z4022⟩,⟨(R u115 Z962 115),(R Z2116 u107 107),Z3465,Z4101⟩⟩⟩,⟨⟨⟨⟨Z88,Z4125,Z88,Z88⟩,(R (R Z1074 u81 81) u86 86),(R u59 Z2190 59),Z3572⟩,⟨Z346,(R u59 Z1345 59),Z2380,Z3806⟩,⟨(R Z614 u92 92),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2755,(R Z3945 u14 14)⟩,⟨Z783,(R u34 Z1922 34),(R u59 Z3073 59),Z4046⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,(R Z1177 u95 95),Z2267,Z3619⟩,⟨(R u1 Z417 1),Z1400,Z2468,Z3866⟩,⟨Z650,(R u98 Z1735 98),(R u127 Z2846 127),Z3966⟩,⟨Z811,(R Z2008 u104 104),(R (R Z3201 u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z239 65),Z1200,Z2324,Z3686⟩,⟨(R Z507 u66 66),(R (R Z1496 u95 95) u125 125),(R u115 Z2627 115),Z3905⟩,⟨Z700,(R u40 (R u34 Z1811 34) 40),(R u59 Z2915 59),(R Z3995 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2034 40),Z3328,Z4084⟩⟩,⟨⟨Z320,(R u90 Z1265 90),Z2358,Z3756⟩,⟨Z546,(R u90 Z1539 90),(R (R Z2699 u84 84) u114 114),Z3925⟩,⟨(R (R Z747 u31 31) u47 47),Z1881,Z2994,Z4026⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3491,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2227,Z3589⟩,⟨Z353,(R u59 Z1356 59),(R u127 Z2418 127),Z3816⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2781,(R Z3949 u14 14)⟩,⟨Z787,(R u98 Z1948 98),(R u59 Z3081 59),Z4050⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4162,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1181 u95 95),Z2276,Z3637⟩,⟨(R u1 Z426 1),Z1413,(R (R Z2487 u104 104) u128 128),Z3875⟩,⟨Z654,Z1746,(R u127 Z2852 127),(R Z3970 u107 107)⟩,⟨Z815,(R u40 Z2014 40),(R (R Z3224 u125 125) u128 128),Z4069⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1218,(R Z2328 u125 125),Z3716⟩,⟨Z519,Z1502,(R (R u115 Z2642 115) u123 123),Z3909⟩,⟨Z706,(R u98 Z1839 98),Z2958,Z4011⟩,⟨(R u18 Z890 18),Z2070,Z3339,Z4093⟩⟩,⟨⟨Z331,Z1273,Z2363,Z3762⟩,⟨(R Z562 u107 107),Z1606,(R (R Z2722 u55 55) u61 61),(R Z3929 u107 107)⟩,⟨Z751,Z1892,Z3003,Z4032⟩,⟨Z1023,(R u98 Z2145 98),Z3498,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
