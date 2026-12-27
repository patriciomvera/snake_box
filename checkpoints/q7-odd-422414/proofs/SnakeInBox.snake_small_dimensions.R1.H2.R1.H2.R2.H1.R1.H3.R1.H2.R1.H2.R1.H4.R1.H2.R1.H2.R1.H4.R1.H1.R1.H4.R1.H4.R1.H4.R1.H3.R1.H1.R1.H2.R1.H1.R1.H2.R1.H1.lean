import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1466419) (lf 68725987057749) (lf 105563317338136)) (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 1941613) (lf 15369420854)) (node (lf 10478164998020038606868) (lf 963880284776317062) (lf 16980549869) (lf 16644874360)) (node (lf 7046832169) (lf 133605361344659) (lf 3293509) (lf 7046832169))) (node (node (lf 4765048839) (lf 8929061901273685835922) (lf 1585320401323098192) (lf 13087506460)) (node (lf 87421443301511) (lf 68723839311931) (lf 7584194665) (lf 12885819456)) (node (lf 12953313437) (lf 129207314784459) (lf 3195139) (lf 12953313437)) (node (lf 129205167022219) (lf 1761367) (lf 3539291) (lf 129205167022219))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 860261) (lf 15369224222)) (node (lf 1253401) (lf 35738222010417) (lf 133605831098546) (lf 14362001486)) (node (lf 1008911880117485712) (lf 14832738507) (lf 3490079) (lf 1008911880117485712)) (node (lf 15906250925) (lf 66526426882073) (lf 3424627) (lf 15906250925))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 1908841) (lf 1335408)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 2039929) (lf 123159932829786)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 3506487) (lf 1026919682631073954)) (node (lf 35737416622125) (lf 50033349713947) (lf 3539325) (lf 35737416622125)))) (node (node (node (lf 1597575) (lf 133602945179827) (lf 68725987057693) (lf 119856968712216)) (node (lf 17044108140563) (lf 103916399648939) (lf 130307900154029) (lf 12482887738)) (node (lf 14832607389) (lf 7047028807) (lf 16980484285) (lf 136354877866086)) (node (lf 12416589993) (lf 1744981) (lf 3244369) (lf 12416589993))) (node (node (lf 11208417415) (lf 3825639445) (lf 193520556769360) (lf 128653330300956)) (node (lf 118207768879239) (lf 68723839311901) (lf 7584161841) (lf 1597518)) (node (lf 15100797081) (lf 1053962173263995074) (lf 3350935) (lf 15100797081)) (node (lf 3288703019) (lf 1540278906820018198) (lf 3440993) (lf 3288703019))) (node (node (lf 86321394720907) (lf 101717107957911) (lf 1908965) (lf 12215148598)) (node (lf 32437673631771) (lf 175926222979120) (lf 112434528969722038816768052) (lf 1876046)) (node (lf 1368227) (lf 5436465227) (lf 3227941) (lf 1368227)) (node (lf 3288719403) (lf 53332287234073) (lf 3342709) (lf 3288719403))) (node (node (lf 711647915559436422) (lf 35737953542169) (lf 136904835915945) (lf 105564793733166)) (node (lf 120409073885339) (lf 1679561) (lf 1693419987324829752) (lf 14630649946)) (node (lf 96218610196615) (lf 63228026216531) (lf 3440955) (lf 96218610196615)) (node (lf 35737416605713) (lf 1558295504352788506) (lf 100065222246416) (lf 35737416605713)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 123709890977949) (lf 10201464856)) (node (lf 47832447000599) (lf 103366643826858) (lf 925775) (lf 136351925076026)) (node (lf 157232243359758) (lf 15638012103) (lf 2072801) (lf 16241279088)) (node (lf 90068884478223274941366282) (lf 7852433429) (lf 3408215) (lf 90068884478223274941366282))) (node (node (lf 1138699) (lf 12685058227) (lf 1843417) (lf 10940039198)) (node (lf 118209782145171) (lf 139101174472891) (lf 1666395641519816754) (lf 1876163)) (node (lf 10537345169) (lf 5436448843) (lf 3383707) (lf 10537345169)) (node (lf 3288702989) (lf 118761685926038) (lf 3162467) (lf 3288702989))) (node (node (lf 43432789811215) (lf 101167352135846) (lf 128108608643271) (lf 1335374)) (node (lf 50031738724379) (lf 1581233) (lf 136905641320661) (lf 16241279054)) (node (lf 434221) (lf 5302214671) (lf 3211559) (lf 434221)) (node (lf 97318524477583) (lf 123709622509769) (lf 3449251) (lf 97318524477583))) (node (node (lf 5570224147) (lf 106115288719541) (lf 7315742795) (lf 128654538260526)) (node (lf 120407194820747) (lf 1876173) (lf 16712016057) (lf 128657893703776)) (node (lf 127005875364007) (lf 133605092925651) (lf 3375425) (lf 127005875364007)) (node (lf 62126769446929) (lf 120960977551514) (lf 123154966773776) (lf 62126769446929)))) (node (node (node (lf 1543626759) (lf 6863008549520194945170) (lf 121510733389981) (lf 10940022812)) (node (lf 47832446984199) (lf 1548349) (lf 876591) (lf 119859653066816)) (node (lf 87421577519247) (lf 50033081294923) (lf 1843393) (lf 87421577519247)) (node (lf 129205167038635) (lf 14832836821) (lf 3359067) (lf 129205167038635))) (node (node (lf 5033517067) (lf 12685058197) (lf 8634112179769926238370) (lf 13087522846)) (node (lf 118209782145159) (lf 139100906021037) (lf 133605898215603) (lf 1597552)) (node (lf 15101075613) (lf 6241787981) (lf 3522845) (lf 15101075613)) (node (lf 11879686315) (lf 53332287348821) (lf 3244397) (lf 11879686315))) (node (node (lf 43432789794823) (lf 1515577) (lf 127558852821190) (lf 1876131)) (node (lf 50031738740763) (lf 1630403) (lf 134706483601589) (lf 15369683030)) (node (lf 1482915) (lf 53331750412361) (lf 3211569) (lf 1482915)) (node (lf 96768768688270) (lf 119311441666201) (lf 3219847) (lf 96768768688270))) (node (node (lf 14161207443) (lf 101717107875993) (lf 129758144512202) (lf 13087719478)) (node (lf 6862900449933387776138) (lf 43435608825863) (lf 1711436585663037532) (lf 917605)) (node (lf 8486322021408760414342) (lf 133604958691475) (lf 3522881) (lf 8486322021408760414342)) (node (lf 106114751783081) (lf 53332555817037) (lf 86871619387416) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 53332555767837) (lf 13087473688)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 110016382146554406048989228) (lf 12214730806)) (node (lf 10478164998020038606860) (lf 1035937878814244998) (lf 16980549853) (lf 16913309820)) (node (lf 11879653543) (lf 8043744303020015894674) (lf 3342661) (lf 11879653543))) (node (node (lf 10134610055) (lf 1482805) (lf 1585320401323098192) (lf 10469621788)) (node (lf 100615985504407) (lf 68723570860077) (lf 7584194641) (lf 136352327729216)) (node (lf 15100797085) (lf 120410282221707) (lf 3227907) (lf 15100797085)) (node (lf 6862972516324592599178) (lf 1540279456911474758) (lf 3318163) (lf 6862972516324592599178))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 893029) (lf 10604118046)) (node (lf 14563877013) (lf 1441187618913452080) (lf 2007157) (lf 14630469710)) (node (lf 319523) (lf 15906480331) (lf 3522847) (lf 319523)) (node (lf 15906349229) (lf 66526963769429) (lf 3506547) (lf 15906349229))) (node (node (lf 96217938927759) (lf 66524816023607) (lf 66528037642343) (lf 16241680498)) (node (lf 120407060603027) (lf 1646787) (lf 1693419988130267224) (lf 14630559834)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 3522871) (lf 1368103)) (node (lf 35737416622097) (lf 1558296054712647754) (lf 3383707) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 102816485367955) (lf 123709890978005) (lf 123155503644696)) (node (lf 17044108140551) (lf 103916399583387) (lf 1135037413527748780) (lf 117660227125306)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 16980353213) (lf 15704391786)) (node (lf 15637815465) (lf 7852433491) (lf 3162451) (lf 15637815465))) (node (node (lf 13355901063) (lf 7852204085) (lf 1585320401323098192) (lf 10469900316)) (node (lf 118209782161559) (lf 106115557187765) (lf 7583965233) (lf 14362894422)) (node (lf 12953313425) (lf 981896882577490058) (lf 3449251) (lf 12953313425)) (node (lf 4094009387) (lf 119311441649815) (lf 3490145) (lf 4094009387))) (node (node (lf 1171471) (lf 101717107859607) (lf 1941733) (lf 12886237248)) (node (lf 50029859676187) (lf 12953559217) (lf 112434676543674628493180980) (lf 15435874382)) (node (lf 1400995) (lf 5436465223) (lf 3309861) (lf 1400995)) (node (lf 26941189316623) (lf 66526963769369) (lf 3252619) (lf 26941189316623))) (node (node (lf 783705509597364358) (lf 35737953443865) (lf 1049465172316979368) (lf 13087653934)) (node (lf 102815008776339) (lf 1745097) (lf 16712114409) (lf 136354072559706)) (node (lf 127005338443943) (lf 63227757748243) (lf 3506491) (lf 127005338443943)) (node (lf 62126769446957) (lf 121510733439179) (lf 105562780467216) (lf 62126769446957)))) (node (node (node (lf 1597587) (lf 133603213631667) (lf 139103053766869) (lf 136349643374616)) (node (lf 30238650327059) (lf 103366643826842) (lf 925743) (lf 138550948364346)) (node (lf 157232243326990) (lf 13490512009) (lf 2072769) (lf 16643981424)) (node (lf 102816082665643) (lf 14564368595) (lf 3424599) (lf 102816082665643))) (node (node (lf 1006739467) (lf 16443154611) (lf 1859683) (lf 100066161770526)) (node (lf 100615985488007) (lf 103916399665309) (lf 1666395641519685682) (lf 15436636262)) (node (lf 12953297049) (lf 6241755211) (lf 3244303) (lf 12953297049)) (node (lf 7315267629) (lf 118761685827734) (lf 3309923) (lf 7315267629))) (node (node (lf 25840603750411) (lf 101167352135830) (lf 128108608643239) (lf 14362632278)) (node (lf 32437673615379) (lf 614467) (lf 136905641320629) (lf 16643981390)) (node (lf 10773348927599370633250) (lf 5302181903) (lf 3309863) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 136904298930391) (lf 3506553) (lf 96218744414351))) (node (node (lf 12013707411) (lf 101717107974297) (lf 7181262891) (lf 11677859886)) (node (lf 120409073901723) (lf 1026937276964864194) (lf 16711884985) (lf 15033303136)) (node (lf 127005338427527) (lf 118211795902611) (lf 3408193) (lf 127005338427527)) (node (lf 91882494582086001678942224) (lf 120410617757850) (lf 9664593936) (lf 91882494582086001678942224)))) (node (node (node (lf 2617368583) (lf 8929061901273753084066) (lf 139103053766813) (lf 100066027552796)) (node (lf 87421443301523) (lf 35738222026805) (lf 843855) (lf 123158187999296)) (node (lf 87421510402190) (lf 58829979639883) (lf 138555109933248) (lf 87421510402190)) (node (lf 102816082649227) (lf 16443449557) (lf 3391835) (lf 102816082649227))) (node (node (lf 10403045515) (lf 16443220149) (lf 8929260084949279064226) (lf 10603839518)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 134156727894226) (lf 16241942642)) (node (lf 12953264273) (lf 7315529805) (lf 3359007) (lf 12953264273)) (node (lf 12684992683) (lf 53332287348809) (lf 3309933) (lf 12684992683))) (node (node (lf 43433863667727) (lf 35737953558581) (lf 127558852821158) (lf 15436374118)) (node (lf 87421711769747) (lf 1663171) (lf 136905641074869) (lf 126458199326806)) (node (lf 1417385) (lf 62128917192783) (lf 3359031) (lf 1417385)) (node (lf 96768768655502) (lf 136903762043033) (lf 3375485) (lf 96768768655502))) (node (node (lf 12013756563) (lf 136901614297257) (lf 129758144512170) (lf 12214452278)) (node (lf 8043492070650799079562) (lf 127008023060679) (lf 1711436585663037500) (lf 1876080)) (node (lf 3288670247) (lf 133605361377491) (lf 3547567) (lf 3288670247)) (node (lf 97318524493969) (lf 68725987057755) (lf 10939990040) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 68725987057741) (lf 10201186328)) (node (lf 117110136348821) (lf 1414163272302936090) (lf 139104127639757) (lf 136351656640566)) (node (lf 12684861589) (lf 1646665) (lf 16980549821) (lf 128658296356966)) (node (lf 12416524455) (lf 8929188018558074372242) (lf 3342667) (lf 12416524455))) (node (node (lf 11208351879) (lf 7852171315) (lf 193520556802136) (lf 119857237147676)) (node (lf 118208171548823) (lf 68723570860061) (lf 7584194609) (lf 138551351017536)) (node (lf 10671562897) (lf 129206375243915) (lf 3293443) (lf 10671562897)) (node (lf 8633913990596238000266) (lf 1540279456911474710) (lf 3375457) (lf 8633913990596238000266))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 958565) (lf 136350046027806)) (node (lf 7969822186296669536392) (lf 175926223011896) (lf 68727597867123) (lf 15033172046)) (node (lf 352291) (lf 13758980237) (lf 3178789) (lf 352291)) (node (lf 15906218125) (lf 53332287332377) (lf 3539315) (lf 15906218125))) (node (node (lf 96217938911371) (lf 66524279136297) (lf 108807456308923179341512744) (lf 16644333688)) (node (lf 102814874558603) (lf 1679555) (lf 1693419988130267192) (lf 15369715802)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3359035) (lf 88859811084653856798556166)) (node (lf 62126769446959) (lf 1558296054712647706) (lf 83572547584016) (lf 62126769446959)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 123709890977997) (lf 15369175064)) (node (lf 30238650343447) (lf 102816351084699) (lf 925803) (lf 123157785346106)) (node (lf 1302559) (lf 7047094345) (lf 139104664395965) (lf 136355146301546)) (node (lf 15637881001) (lf 7852466261) (lf 3342675) (lf 15637881001))) (node (node (lf 13356032135) (lf 7852236853) (lf 15101305049) (lf 136349911810076)) (node (lf 100615985488019) (lf 106115557187757) (lf 1990771) (lf 14631329882)) (node (lf 15100797073) (lf 1053954476615417994) (lf 3514795) (lf 15100797073)) (node (lf 7315234859) (lf 118211661586583) (lf 3514795) (lf 7315234859))) (node (node (lf 17043571204107) (lf 100617327796375) (lf 2007269) (lf 1597603)) (node (lf 32437539397643) (lf 1581245) (lf 112434676557187076642734132) (lf 15704342606)) (node (lf 1466531) (lf 5436465167) (lf 3326245) (lf 1466531)) (node (lf 3288719375) (lf 136903762043093) (lf 3375481) (lf 3288719375))) (node (node (lf 1204243) (lf 66524816023593) (lf 1117020815994978472) (lf 11677581358)) (node (lf 120407194820755) (lf 1876169) (lf 16712114393) (lf 138553095848026)) (node (lf 127005875314855) (lf 102158438002440724053245970) (lf 3522875) (lf 127005875314855)) (node (lf 35737416572945) (lf 120960977617098) (lf 9664315408) (lf 35737416572945)))) (node (node (node (lf 873787397950750854) (lf 133602945163411) (lf 121510733455517) (lf 138548666662936)) (node (lf 30238650327047) (lf 103366643761306) (lf 876647) (lf 13087801408)) (node (lf 1288046537603203086) (lf 15638143177) (lf 2040033) (lf 16912449648)) (node (lf 96218878664843) (lf 14832804051) (lf 3490135) (lf 96218878664843))) (node (node (lf 5033287691) (lf 12685090997) (lf 106993846205060452603936802) (lf 102265185058846)) (node (lf 118208171532423) (lf 139100906021045) (lf 1666395090623021106) (lf 15705071722)) (node (lf 15100780697) (lf 7315497035) (lf 3391773) (lf 15100780697)) (node (lf 7315365933) (lf 118211594469526) (lf 3342691) (lf 7315365933))) (node (node (lf 43432789794827) (lf 101167352037526) (lf 128108608413863) (lf 14631067738)) (node (lf 32437673615371) (lf 680003) (lf 139104664576213) (lf 16912449614)) (node (lf 1384611) (lf 12322785372643846045710) (lf 3244331) (lf 1384611)) (node (lf 792729753094504590) (lf 123709622509721) (lf 3539321) (lf 792729753094504590))) (node (node (lf 10403111059) (lf 136901614297269) (lf 130307900137643) (lf 102266795671606)) (node (lf 120409073868947) (lf 1630279) (lf 136904835801273) (lf 136354475212896)) (node (lf 127005875298439) (lf 133605361361107) (lf 3440961) (lf 127005875298439)) (node (lf 106114751783085) (lf 1810525) (lf 136349106503696) (lf 106114751783085)))) (node (node (node (lf 4764852231) (lf 8929043885775664726162) (lf 9298167940976408625308) (lf 102265050841116)) (node (lf 100615582834835) (lf 35738222026797) (lf 843823) (lf 15369502784)) (node (lf 10671595673) (lf 50033081278475) (lf 3162371) (lf 10671595673)) (node (lf 129205167055019) (lf 16443482325) (lf 3440987) (lf 129205167055019))) (node (node (lf 11476787339) (lf 9002857885867424759956) (lf 8929278099347788546210) (lf 119857371365406)) (node (lf 7895918115861830975622) (lf 9298023808193998979228) (lf 134156727894194) (lf 16644595832)) (node (lf 15100747921) (lf 5436448781) (lf 3408159) (lf 15100747921)) (node (lf 15906218155) (lf 66526963769431) (lf 3359091) (lf 15906218155))) (node (node (lf 81605370723237347941498886) (lf 66524279136309) (lf 127558852591782) (lf 15704809578)) (node (lf 102815008792731) (lf 1728707) (lf 9298262528114529304756) (lf 14362214486)) (node (lf 1482921) (lf 53331750412305) (lf 3408183) (lf 1482921)) (node (lf 96218677297294) (lf 136903761928345) (lf 3391869) (lf 96218677297294))) (node (node (lf 14161240211) (lf 136901614297241) (lf 129758144315562) (lf 119858981978166)) (node (lf 8043618171440365453450) (lf 118210990497927) (lf 1711436585662906428) (lf 16242221170)) (node (lf 3825541159) (lf 120410953375891) (lf 3178821) (lf 3825541159)) (node (lf 106114751783057) (lf 53332555816989) (lf 100065759117336) (lf 106114751783057))))) (node (node (node (node (lf 1335431) (lf 100617462112403) (lf 53332555702301) (lf 117657945423896)) (node (lf 1237015) (lf 1414162721943142426) (lf 139104127639725) (lf 105565599039546)) (node (lf 12684861581) (lf 5436416071) (lf 16980484317) (lf 15435956326)) (node (lf 15637749927) (lf 8929206032956583854226) (lf 3359055) (lf 15637749927))) (node (node (lf 13355835527) (lf 4094107701) (lf 193520556802128) (lf 123155772080156)) (node (lf 100615582834823) (lf 68723839311925) (lf 7584161873) (lf 639043)) (node (lf 12953313433) (lf 129207314768011) (lf 3326211) (lf 12953313433)) (node (lf 1417261) (lf 1540279456911376406) (lf 3408225) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 1876195) (lf 138549069316126)) (node (lf 1269787) (lf 175926223011888) (lf 66528306159669) (lf 827470)) (node (lf 811043) (lf 15906611405) (lf 3195173) (lf 811043)) (node (lf 1433647) (lf 66526963769417) (lf 3309941) (lf 1433647))) (node (node (lf 96217938911367) (lf 66524279136281) (lf 136904835915977) (lf 16912769148)) (node (lf 120407060603019) (lf 1745091) (lf 1693419988130136120) (lf 128657491050586)) (node (lf 100617059377319) (lf 63227757764691) (lf 3391803) (lf 100617059377319)) (node (lf 62125695688721) (lf 1558296054712582170) (lf 95667175669776) (lf 62125695688721)))) (node (node (node (lf 1597579) (lf 133602810945683) (lf 139103322218715) (lf 126454038577176)) (node (lf 47830836387863) (lf 846779546229620890) (lf 925799) (lf 12483166266)) (node (lf 157232243359766) (lf 14564270279) (lf 2072825) (lf 138554169589866)) (node (lf 1400875) (lf 5973385237) (lf 3359063) (lf 1400875))) (node (node (lf 110511187435657) (lf 12416622771) (lf 1843421) (lf 138548935098396)) (node (lf 118208171532435) (lf 106115557187741) (lf 64329148424243) (lf 15033983072)) (node (lf 15101075615) (lf 1679437) (lf 3547567) (lf 15101075615)) (node (lf 4094042157) (lf 118761685926086) (lf 3539297) (lf 4094042157))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 1892455) (lf 639011)) (node (lf 50029725442059) (lf 1581241) (lf 139104933028083) (lf 917582)) (node (lf 1859747) (lf 5302214727) (lf 3162407) (lf 1859747)) (node (lf 3154468879) (lf 119311441764505) (lf 3424633) (lf 3154468879))) (node (node (lf 1543675923) (lf 66524816023577) (lf 1925227) (lf 126455514972206)) (node (lf 102815008776331) (lf 1745101) (lf 16712016089) (lf 15369764960)) (node (lf 100617059360903) (lf 120410953392339) (lf 3350935) (lf 100617059360903)) (node (lf 62126769446953) (lf 120960977617050) (lf 119856431841296) (lf 62126769446953)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 139103053766861) (lf 86871887822876)) (node (lf 47832447049751) (lf 102816283967642) (lf 876623) (lf 12885540928)) (node (lf 10671579279) (lf 1663051) (lf 2040001) (lf 138555109113976)) (node (lf 129204361732267) (lf 16443416787) (lf 3539287) (lf 129204361732267))) (node (node (lf 2885902347) (lf 16443187381) (lf 133606435250403) (lf 105563719991326)) (node (lf 118209782210711) (lf 103916399599773) (lf 134706483716275) (lf 917571)) (node (lf 15100780689) (lf 5167996941) (lf 3490077) (lf 15100780689)) (node (lf 7315234829) (lf 1777753) (lf 3211625) (lf 7315234829))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 127008828350631) (lf 15033720928)) (node (lf 50029859659787) (lf 811075) (lf 139104664576181) (lf 123159664394326)) (node (lf 1417379) (lf 53331750412365) (lf 3326251) (lf 1417379)) (node (lf 96768768688294) (lf 136903762043081) (lf 3187075) (lf 96768768688294))) (node (node (lf 12013723795) (lf 106115288719529) (lf 129207851638955) (lf 105565330604086)) (node (lf 120409073868939) (lf 47834058006599) (lf 1121530463204868280) (lf 138553498501216)) (node (lf 6715398561535624495238) (lf 120410819158163) (lf 3506497) (lf 6715398561535624495238)) (node (lf 97318524526737) (lf 53332555817045) (lf 138548129792016) (lf 97318524526737)))) (node (node (node (lf 2617434119) (lf 8929061900174174208146) (lf 1843297) (lf 105563585773596)) (node (lf 118207768879251) (lf 35738222026781) (lf 647215) (lf 128655746220096)) (node (lf 10671595665) (lf 99740291179273090748661770) (lf 3187075) (lf 10671595665)) (node (lf 129204361715851) (lf 9003002018649834406036) (lf 3490139) (lf 129204361715851))) (node (node (lf 13624270987) (lf 1499191) (lf 827491) (lf 123155906297886)) (node (lf 7896026202252887867526) (lf 1581121) (lf 134156727763122) (lf 16913031292)) (node (lf 15101075609) (lf 7315496973) (lf 3440927) (lf 15101075609)) (node (lf 12685025453) (lf 53332287348761) (lf 3391859) (lf 12685025453))) (node (node (lf 96216999387275) (lf 35737953558569) (lf 127008761233574) (lf 917539)) (node (lf 120407194837147) (lf 1859779) (lf 9298276040562678857908) (lf 136353804124246)) (node (lf 1482925) (lf 62127843434513) (lf 3424567) (lf 1482925)) (node (lf 1450033) (lf 9150593986187708924056) (lf 3416479) (lf 1450033))) (node (node (lf 14161436819) (lf 9150449853405299277976) (lf 129207784521898) (lf 123157516910646)) (node (lf 1286173) (lf 127008023044231) (lf 1711436585126035516) (lf 16643981413)) (node (lf 3825606697) (lf 133605092909203) (lf 3227973) (lf 3825606697)) (node (lf 864788446778294416) (lf 68725718605853) (lf 102264782405656) (lf 864788446778294416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x79e0f381f10cd1 0x79c2f381e50bd5 0x1c4c24886d283cf 0x123c24886ca8bcf) (w 0x1c1c249866e8bd7 0x123c24e86728cd3 0x178c29d46698cd2 0x43c38cc5710cdf)) (q (w 0x43c38c82c68e37 0x1bcc1e586108e3b 0x364087471f8e26 0x1c8e03a82928e43) (w 0x15da2bcc52f0af1 0x1c962a082c90a5a 0x15d4393c5d10b9d 0x1cae21b84588e53))) (q (q (w 0x16a21ecc3d905e5 0x173e2e7872d8ba2 0x1692397c4e70852 0x178c2e647318cde) (w 0x1cd62f185a48e67 0x159239bc7310851 0x1ce62d285658bc6 0x54c2c085a30a95)) (q (w 0x43a39ec2e10e77 0x1ccc2ad473f8e6e 0x1d0612c82528e67 0x94a3a1c18708d9) (w 0x150a3a2c09d042a 0x6740ee45438a5e 0x1d2606382948e8f 0x18aa3a5c1e50591)))) (q (q (q (w 0x18aa3a6c6e907fa 0xd84214474f853e 0x1d4e05483b28ea3 0x1d5624684950e0d) (w 0x4423abc0ed07dd 0x634128475981b2 0x11723adc16d08ba 0x85c00a475d82e6)) (q (w 0x2dc08d475f829a 0x1d8e13182408ec3 0x86211bc23709bd 0x15942b84765845e) (w 0x44a3b4c2810ecf 0x5c422d476b8a7e 0x133e26784be8edb 0x1dbe16387190225))) (q (q (w 0x1dc62ee85df0b4d 0x194c00a4773884e 0x14c42ed47758d56 0x16ae2d685aa8eef) (w 0x1dee21387798aee 0x14ea295c52b0abd 0x1cc4213453b8eee 0x17742ef85728efb)) (q (w 0x16662f185988eff 0x14b42b547818b4a 0x1e162ef85668f07 0x1e0c2cf47878a7a) (w 0x1ab432a80148f07 0x1ab62cc85da8cab 0x523c4c77b058d 0x52333c6670d7e))))) (q (q (q (q (w 0x52325c6950c96 0xf6232bc6570d5e 0xdec1d743d9879e 0x1afe3bc82c68d5f) (w 0x3e6007801301f1 0xfb232cc6590029 0x156a3c5c2db05ba 0x1ca4273478d8bc6)) (q (w 0x1e463c685708f1f 0x15823c9c2010505 0x150412287958a5a 0x1e662e885928f2f) (w 0x1e761d3879b8a7e 0x17342c7c5e30b1d 0x1e86295853e8f3f 0x1e8e2a08795048d))) (q (q (w 0x192633c86490029 0x95a33cc19503b1 0x105c17947a582e2 0x1ea62c785a48f4f) (w 0x15023d5c5df0bb9 0x98c37a452d8a5a 0x5822a0c67f0d36 0xb82329c6d90ca6)) (q (w 0x124431d467f8afa 0x124434b46d98c86 0x14a42a647ad8d42 0x8a439d452982a6) (w 0x113425e422985c2 0xa4c02082908a9b 0x5240a682568e77 0x1ec60ce81d68f5f)))) (q (q (q (w 0x3bc3d9c0650235 0xb6416e83b48f6b 0x1ee60ce847c8f6f 0x161a3ddc43708f5) (w 0x177c2cd45878bc6 0x1efe21b84c08f7b 0x1daa3e0c36907c9 0x44a2afc55f0ba2)) (q (w 0x5c422e476b8f3a 0x1f160b881dc8f87 0x1f1e150829f0c5d 0x1f2616c82df08bd) (w 0x523e5c7250225 0x523d7c7b70f5e 0x12ea328c6a90ca2 0x7623e6c447089a))) (q (q (w 0xdcc1d847cf8336 0x123c38543cf879e 0x1264339448f892a 0x123433844998e16) (w 0x10f224cc4990926 0x19c6007804308fa 0x189c37b83ff0dc1 0x6ec0e1847c8def)) (q (w 0x17062e885c08fa3 0x178c2de45d18ad2 0x1f4e3bf82c48bc7 0x16f23eac77f09f9) (w 0x173c21545bd8eee 0x8bc11a82928eef 0xb143b382828faf 0x1f6e2eb851c8fb3)))))) (q (q (q (q (q (w 0x19123eec3cb09cd 0x177c2df47df898a 0x1f7e3ef86468b7f 0x2127c201049d) (w 0x10aa28ec51f0a3a 0x156c121442b8796 0x1314259451f8a62 0x91439984e88a63)) (q (w 0x76c0dc81a48e67 0x52c0ee41a583ba 0x184a0d2c1a50292 0xa123f0c26104c6) (w 0x3cc1f747e38ece 0x14be297856c8fcb 0x1ddc2b6c2670fb9 0x111c21d47778796))) (q (q (w 0x15942ed443b829e 0x104021847e8fbb 0xf401f847e8fcf 0x1fae0ce81d88fd3) (w 0x1e9a3f6c2630c6d 0x3d41f744138826 0x6ec0df81d88f4f 0x1fc60c181d88fdf)) (q (w 0xfca3f9c2030505 0x162a3fac2db05ba 0x1b522c5c57d0bae 0x118427447f7898a) (w 0x19cc0f185f28ff3 0x99c35141e783ce 0x1fee1bd83f28d47 0xbca216c42d0761)))) (q (q (q (w 0xa9430f440d881a 0x1ffe1cc82f28ffb 0xfba216c42d07dd 0x57c0ff48018682) (w 0xbcc1cc83ee9007 0x159c2ef8590900b 0x16461e084e68acf 0x67c0ee4807898a)) (q (w 0x180c2fd80149013 0x43ed857c8bf7 0x55400a457d85c2 0x180e109825682ab) (w 0xa0a3edc213052d 0x111c21c480b8a5e 0x203618783008873 0xec235fc6bf0849))) (q (q (w 0xc841f8480f86f6 0xf643a94417882e 0x204e1ce84ba9023 0xe9240ac37507de) (w 0x1cc421248178f36 0xfca40dc10f1033 0x23c08748019002 0x207e10984c0903b)) (q (w 0x14f2410c4570875 0x10dc25d48238bbe 0x209e3c38284904b 0x90a1e9c3d30761) (w 0xaa4162455f8abe 0x1e3e3c782c49053 0xe9c415c7a90851 0x166e411859a905b))))) (q (q (q (q (w 0xc6e18d80cb07cd 0xd7439bc7370221 0x324087482380a2 0x23c1df879c905f) (w 0xdbc1954831903a 0xf9a419c2db05e6 0x1fc40ee483587f6 0x146428882bc8fe3)) (q (w 0xf943c08424906f 0x149c2b785848f03 0x11e241cc001063e 0x1244339483b890a) (w 0x1e563ca85948ce7 0x90a41ec2990529 0x2106087883f8f42 0x164e2c9872d0849))) (q (q (w 0x1cb61d2879b0225 0x25c3cec79d021d 0x12602480469087 0x1092422c3590851) (w 0x17762ee85df0b4e 0x116a2c1c58305c1 0x1cd42ad4847805a 0x1cd63bf84fe8ab7)) (q (w 0x16523b8c77109f1 0xc0c1d745958b5a 0x158e2bd85628eff 0x21261d7802b0761) (w 0x1dfa425c2a50505 0xd6c213477f9092 0x109c3988110909b 0x1dce3b984fe8e63)))) (q (q (q (w 0x171a427c097021d 0xb8426585810b46 0x21460c482548997 0x11fa429c07904a5) (w 0x5b422d4855862e 0x12f242cc46910af 0xb8242dc4d30412 0xb4180457f8afe)) (q (w 0x117a42ec45908b6 0x11aa3a1c4590e86 0x1604170446b830e 0x130411984de8b03) (w 0x9bc162485f8976 0x218e2e784e290c3 0x167a170c58b05c1 0x25c121458b8b5a))) (q (q (w 0x219615082808b3f 0x13f2433c7290589 0x9bc3c748698fba 0x21b6028811090d7) (w 0x208221dc2df0875 0x53c21c482185b2 0x87e0a6821e8873 0xe0a0bbc14902ed)) (q (w 0x113426e438385ba 0x10f60a7843c89bb 0x872180c2d90601 0xb741c3421d829a) (w 0x68e0a581a2870f 0xe12195c2db0655 0x5240bc438585ba 0x8860a6822082f3))))))) (q (q (q (q (q (q (w 0x86a181c2d90605 0x53410c421b829a 0x8de22682368433 0xcb226fc44d09bd) (w 0xb6c194432d85b6 0x11b6224846c8653 0x1d92245c44b0915 0xafc0f34765829a)) (q (w 0x203616c880c83cf 0x11920c8c1450321 0xb4c18f44658882 0x133622284cc863f) (w 0x120a264c4450991 0xb541b644838886 0x5960a1816486db 0xf3a0a3c1470869))) (q (q (w 0x19440443cf813e 0xb4e1698838886b 0x2338c14f0ce1 0x149c00045258a4a) (w 0x148629080008a4f 0x54a000c5230001 0x151c0a945238a8a 0x151e2a481528a8b)) (q (w 0x14d20a9c54b02a5 0x16b429b45358bbe 0x14e62bd85388a6f 0x153a2a4c5d70b61) (w 0x1764290454b8bae 0x15162ec85448a43 0x151a000c5cb0001 0x172c2bf45478b96)))) (q (q (q (w 0x14962d185248a9f 0x155a2bdc5a30b01 0x15bc29345578ade 0x5260a480148a4f) (w 0x520acc1590029 0x52c00a414f829e 0x5360a680148297 0x520abc1570029)) (q (w 0x196c00a456f8c62 0x160633180148aff 0x522d1c6610029 0x199400a45ad8c32) (w 0x5632e80148b63 0x582003c00702c1 0x440b0400d801a 0x58632681608023))) (q (q (w 0x51e21f82d7028d 0x10e216bc6b10cb1 0x111c21e443985be 0x53e16f814e887b) (w 0x15ba0b0c6b102c1 0x1acc2bf443f8c72 0x15fe35d85808adf 0x16b22c0c6b90b45)) (q (w 0x1af42d845a38c42 0x5635a80148b5b 0xe0a2d8c0410ce1 0x172e03f814d05fe) (w 0x1d922ebc0d11095 0x1c0a645d98492 0xa7c16245df801a 0xe0c03f84bc8c33))))) (q (q (q (q (w 0x18c62cd81108c43 0x18e6273879f0749 0x204a326c0cb109d 0xe5c2604659872a) (w 0x166c1f4465b897a 0x2cc056814e8cbb 0xc6e1ff831a8cc3 0x14ee27f853b0221)) (q (w 0x198e164872909d1 0x1d02332c365097d 0xbfc1da46718402 0x18e604886388d63) (w 0xf922cdc59b07c9 0x1ad627e85d7095e 0x122a35dc2031081 0x1ca623f86bd837a))) (q (q (w 0x5223a0c0910749 0x99c31c4765804a 0x202604783a48c73 0x204e241857b0b75) (w 0x14408941b5836a 0x15142db84649073 0x20a41ff87d488cb 0x212e19a82d28b6f)) (q (w 0x1ad61ff80d10d69 0x21be06583ff07c9 0xed22cec5c10b39 0x16ac2144871804e) (w 0xb841b648738aee 0xebc03c838685c3 0x16e424148758766 0x21de17d84588b73)))) (q (q (q (w 0x217a3a9c2ff0ea5 0x10dc23c4879886e 0x13541b884ba90f7 0x21f617d845c89ab) (w 0xfc243fc4d70979 0x220e0738881864e 0x13f2358c0b90d61 0x1de421245dd8bba)) (q (w 0x154c0b24779858a 0x117c188845a910b 0x22261588294910f 0xeca445c4090849) (w 0x8c410e488d85fe 0x43a447c297052a 0x83425e48918efa 0x39414a489389ae))) (q (q (w 0x20244bc1a1112b 0x1f41c240838106 0x664245489987e2 0xa5244dc47f08f2) (w 0xfc244ec2ad0332 0x84c128489f865a 0x106420a82f29143 0x11fc1a386bc882b)) (q (w 0x15540c8441988f2 0x2d444645558a8e 0x228e05a83b28d7b 0x229620482a50ee5) (w 0x116c22c802d02ed 0x954117821e914f 0x2cc0ba88a984ae 0xbec1eb83b29157)))))) (q (q (q (q (q (w 0xf5c1e682f2915b 0x122402081a2879b 0x21da457c47908fe 0x2e4446487788ce) (w 0x20ae41583a49163 0xb1244cc89907d9 0x38c1f748b38542 0x22de15082c6916b)) (q (w 0x87241dc3211075 0x22e6148829500f6 0x137245dc21104ad 0x1f4c27e423b8476) (w 0x22f61c084c08fa7 0xfb245fc08d021d 0xa4a460c3470686 0x188425d48c38426))) (q (q (w 0x1ad615286b48c43 0x1562462c1bd0345 0x1d020f9c1f30a8a 0x96427b4559877e) (w 0x231e20a83f08e83 0x131427184a109f1 0x169c2d487ab0e4e 0x12a416444218842)) (q (w 0x128c3b844a989d2 0x10862628421084a 0x10922d3c4c509f9 0x7bc29445cf8b9e) (w 0x173c2b6477183d6 0x12be25782428adb 0x13222e7c0970225 0x1ffa464c57b0b8e)))) (q (q (q (w 0x118422e48cb8682 0x8b41c688c8919b 0xdfc05883b09193 0x134626884ba919f) (w 0x232627f88c909f1 0xa5a468c37f0761 0x18c41f248d3842e 0x19b6339866c91ab)) (q (w 0x10a2339c4a309fd 0xddc1f748d7877a 0x236e1c9838691b3 0x1d0a46ec18308b9) (w 0x10a246fc459062a 0xda41d2486390c6 0xe8e1b483a291c3 0xa4a471c4c50f1d))) (q (q (w 0x1e0c14248e58ebe 0x239e046855e8f07 0x177218dc6310635 0x62c23645dd8812) (w 0x3441f24631862a 0x23ae21b874291d3 0x140426f815f0915 0xa403c81488a03)) (q (w 0x19ce339842691db 0x19ec477c4910d05 0x23ce0cd829491e3 0x6c419e838f0451) (w 0x6c6081810102fe 0x1a12114c3d50765 0x67414b438f84de 0xfec3bd88b68d0b))))) (q (q (q (q (w 0x23de21b847e91eb 0x1d4247cc1fd03b5 0x1cd445b47518b56 0x23ee0d082968e6b) (w 0x23f61e5826f0ef1 0x23fe06980d50a4d 0xa9c162822b09f9 0xa843f188b68457)) (q (w 0x117c23b81dc854f 0x9a4162490182e6 0x8c414b49038536 0x1922483c295120b) (w 0x24263408011001a 0x2422485c3fd0f01 0xe4c25d4909800e 0x1840ed439b8736))) (q (q (w 0x243e06c8822921b 0xe6a488c19d0529 0x205c3904913886e 0x5e40ee481786d2) (w 0xfec21241798fe2 0x20862568820922b 0xfb2206c3990819 0x1daa1f6c3f100fa)) (q (w 0x834148476b811e 0x11ec1a1832a841b 0x242248cc47f122f 0x85c14946818d02) (w 0x79423186629213 0x21ec21b872888c7 0x246e0b581d68e53 0x247615682ab0d01)))) (q (q (q (w 0x247e14a807b0521 0x13da490c41307dd 0x23b41d949238986 0x58c3994925875e) (w 0x1cce22c845f08c2 0xb1a402c8011009 0x8c415e47e38fc6 0xeca494c1bf124f)) (q (w 0x1dc0a648db91b6 0x12ec11982189257 0xc3c181492d8982 0xdf4497c3b50762) (w 0x24ce1bd84c09263 0xdec25d82330981 0x24d410c84c0926b 0x66c447493586f6))) (q (q (w 0x24e60b88254926f 0x24ee0a5814903b9 0x116422f818702ed 0x24fe1a3848a927b) (w 0x231623f88c508f1 0xbca4a0c31508b9 0x120423e494385f6 0x80c1204945862e)) (q (w 0xc5418883b2928f 0x15c43c682409293 0x8ee286823a9297 0x7160de81c5008d) (w 0x1436012802708bd 0xed41d882fb1009 0xbec1d948058f6e 0xdcc1cc83b0929b)))))))) (q (q (q (q (q (q (q (w 0x2cc056877486e7 0x2546015845e929f 0x254e001800b017d 0x95412880b31255) (w 0x255e1ca838492ab 0x11fa4acc079097d 0xe924adc47b0686 0x324311495d812e)) (q (w 0x18aa4afc6890c76 0x258634786430192 0x258e37984910d89 0x15fa4b2c0970abd) (w 0x15fe37e800d000e 0x259e0fc81f5000d 0x25a60fc81f50bbd 0x1c0a5814903ad))) (q (q (w 0x170a4b5c161001a 0xec3b2496d8b56 0xa523b2c1d903ae 0x247c3b2496f81de) (w 0x25ae008896a92e3 0x10fa4b8c9710529 0x443208007001a 0x4432546418c82)) (q (w 0x192e34e8007001a 0x8de25e865b046d 0x1a7604d80eb0235 0x25ce032806702b1) (w 0x117a4bac8870601 0x10dc22d4977886e 0x25ee11a829092f3 0x25f60c4818503ad)))) (q (q (q (w 0xe0a4bfc2b91171 0x20041964981872a 0x65c0d2432d87e6 0x121c23d498383ba) (w 0xa524c3c197130b 0x25ea4c4c1930fde 0x6140ea497b845e 0xd8436741d58312)) (q (w 0xff4317498b86ba 0xf2c304498d87f6 0x19c08d498f8dd6 0x1eba05ac0b51323) (w 0x5bc12b4993816e 0x45e08b8294932b 0x263431284090dd9 0x1fde3fb86d08c4b))) (q (q (w 0x24622c9c59311c1 0x67423f4919833a 0x19962618664931b 0x76a37bc6250ded) (w 0x24324cbc50d02e6 0xa40ed416982d2 0x266e49589998046 0x11e24cec25504a2)) (q (w 0x11b24cfc47b008a 0x13d40c689a1862a 0xc54187872a9347 0x269e234845a934b) (w 0x65c4d4c46d114d 0x141c149ab82b6 0xf0431c49ad8602 0x26be27882548c73))))) (q (q (q (q (w 0x26c61de83c10c15 0x26c430983bf0de9 0x1b5c1e586068c27 0x184e30986df0c0f) (w 0x1b5e30283bf0d81 0x13ea36fc7af0ee9 0xc443bf45bd8b7a 0xf40eb477f875e)) (q (w 0x94403b821e807b 0xf40ed421f84aa 0x62c0c381da807b 0xa540cd892a9367) (w 0xfbc37b49b58526 0x155c2c249b787ea 0x161614f87888aaf 0x10f21e8c3d10819))) (q (q (w 0xb74476440d85be 0x8ee1ce823a887b 0x253a235c44908d5 0x26c430348ed816e) (w 0x232e16d88ca8c0f 0x26522efc0110bbd 0x111c2d8494f8172 0x172e16e85ca8b63)) (q (w 0x217a408c0091021 0xb54170485f8f9a 0xb8600288aa85ab 0x11e423d80450655) (w 0x177e0b085de9157 0x17249bc00b126d 0x12f2000c0010a66 0x21c202ec65b09be)))) (q (q (q (w 0x5bc45444df8046 0x21c61fa83ee8a67 0x1cac21b88470601 0x1b541ae85f6908f) (w 0xc0e18183b2932b 0x95a4d8c02304a9 0x1d924dcc0ad042a 0x221c23649bb8082)) (q (w 0x13142ee49bd88b6 0x1140d145dd854a 0x5224dfc47b08f2 0x24ea4aac95502de) (w 0x1b124e0c0ad0166 0x169a1afc5f106be 0x256c24549c3854a 0x4449d49c588f6))) (q (q (w 0x3400885ac938f 0x117a4e4c701000e 0x23b43db497592ea 0x1a23bac0090eea) (w 0x272e0ed803d0046 0x13f24e6c0750175 0x1a2356c86f0d5a 0xaac4b549cf8076)) (q (w 0x131438149d1855a 0x15fa381c7010dfa 0x442d68667098a 0x15fe3818007001a) (w 0x1c0068011029d 0x8142ef45ad888e 0x1c0e00881488ccf 0x1c421cbc39709b9)))))) (q (q (q (q (q (w 0x25c24e9c715098a 0xb9444d49d5833a 0x149a172c2df05b6 0xadc14a408b8116) (w 0x77244dc2970cce 0x1d414b49d780c2 0x2284014825293b3 0xec21f49db8426)) (q (w 0x1edc18787fe93bb 0x23823ffc3b1076a 0xec3e249df8782 0x278e17f845c93c3) (w 0x13724d8c0251361 0x7724f2c213040a 0x8c4ee49e782de 0x27140e0847a93bb))) (q (q (w 0x27ae058825293d3 0x21c24f6c17104a1 0x199427e487186ca 0x7e448d466587ca) (w 0x27be07a876483f3 0x24e24f8c19d03f1 0x80c12149f3816e 0x16f62de84b093eb)) (q (w 0x25ee4bd897d0b59 0x27de13a827b0b59 0x183400680110bf5 0x247a2fdc60d000e) (w 0x1c0a549f98326 0x1c32849fb8022 0x27f63648011001a 0xa424ffc20704a1)))) (q (q (q (w 0x1ea421142b18562 0x280604883bf11c2 0x3400880070cad 0x1ffc1f746578dde) (w 0x1aba377c37b1002 0x1dfa18ac311062a 0x232c32c86af08a2 0x1fd43fd831505e6)) (q (w 0xc561bd83ef1002 0x22fa228c0970489 0x25c3d146598192 0x1fee49583b08eff) (w 0x2612231c26f08c5 0x79416348cb8332 0x280e13082c4930b 0x281610a895904a5))) (q (q (w 0x52a4acc92b12b1 0x44a503c09f0152 0x13c3e54a0980b6 0xffc35641e383c6) (w 0x84c25f46ad8552 0x1fc03b83b09417 0x1e0e3c183e6941b 0x120a507c7f10cd9)) (q (w 0x10042bd4a118b76 0x101420085829427 0x285624886c08803 0x211250bc32708fd) (w 0x10145094845878e 0x5d405382549427 0x286e256821e9433 0x5920bdc17b02c9))))) (q (q (q (q (w 0x26cc4de401f803e 0x9742944a1d88b6 0x9c495425d84ca 0x26cc01e893904a2) (w 0x117c4de818b031a 0x762132c76d02e2 0x1fa63f48529833e 0x12c233cc05f0cf1)) (q (w 0x14344ba496d92da 0x285650a86dc943f 0xb3616682d112e1 0x10dc4d3c16b134d) (w 0x151e2a385b89443 0x16e6260865b0705 0x1992511c163048d 0x76a332c7ab0f7a))) (q (q (w 0x284c0a94a258096 0x147604a851c944f 0x1bc00c830b0af9 0x13f419e80330722) (w 0x4440878425084e 0x16ac2ed81030202 0x15ac2b285370a5a 0xa9406484090506)) (q (w 0xd843bd82c88067 0x280a1b0c1f1067b 0xe4645f866f0ae2 0x133229bc3fd11d1) (w 0x152c291438b8716 0x15c42b287f2899b 0x16bc29787f28afb 0x1476049851c91d3)))) (q (q (q (w 0x12d2161c7690585 0x17240a384b10716 0x364332438b8b6a 0x8dc12945c987f6) (w 0x199621b8974846f 0x172606c87930b91 0x7060dc81c108f9 0x1e4e025818f0f89)) (q (w 0x24e4128803d1335 0xf44ce499b82e2 0x215e0c68856933b 0x21fa017c02f0189) (w 0x85445e4a038412 0x28a60b3821e917b 0x1c3638684970da5 0x123e3aa848f0e09))) (q (q (w 0x1a7a382c2630589 0x186a34fc697092e 0xadc340461b84c6 0xda425947558566) (w 0x15bc24a80148967 0x28ae24f866c892b 0x1dba44ac19b1129 0x1e842284a2d8096)) (q (w 0x28be3a885768f43 0x72c518c1db0cd9 0x72e0ef804b02c6 0x19b2519c7650cd9) (w 0x7b41644a3583ae 0x213a51cc25f146f 0x147a51dc097107e 0x11f228fc571012e))))))) (q (q (q (q (q (q (w 0x262433644898912 0xa544938296947b 0xd342144927833a 0x275e0ce89d6947f) (w 0xbdc1dd83591059 0x14fc2958a229483 0x290e1de84249447 0x123624b848d0d9d)) (q (w 0x262c2f6835b0be5 0x206e065881a9317 0x1172522c4910de5 0xd743614a4788d2) (w 0x2926212842907f6 0x1b3a525c1f703b1 0x293e24f8a4d8926 0x1b34528c4910e15))) (q (q (w 0x294e527866c8d9b 0xe3e3f0838f0bf9 0x17f63f086a30c01 0x76a300c7c50cd9) (w 0x27ea351c16710a2 0x12ca3f0c161001a 0xff440c44b38b7e 0xad432b48198c9a)) (q (w 0xbd446649fb8572 0x206e1fe881a919b 0x173a37ec7cd0df9 0xc9c23e47cd8f36) (w 0x295e0a4825094ab 0x17be2fb83fb0bdd 0x17de31582a90e29 0x1ba252cc03b01f5)))) (q (q (q (w 0x160a52dc62b0196 0x100e29384070806 0x15c414281c9058d 0x72629e866f0f0a) (w 0x101e1de82630ef1 0xa1210fc16d043d 0x73c1534779839e 0x3640e48759039a)) (q (w 0x110427141c98542 0xcec0da41cf888a 0x11620dac4f909fa 0x3ea153c2df05b2) (w 0x177a19dc003000a 0x10dc24c4a5d8466 0x38c32846698cd2 0x53452b4a5f81ce))) (q (q (w 0x98c1de84e894af 0x3c009856e94c3 0xadc15986408adf 0x186e30d862c8c83) (w 0x18b633d82630da5 0x1a0634082631391 0x3400380110b01 0x1be435b873c94c7)) (q (w 0x6e43f0473d8cbe 0x299606481108373 0x299e2ef80110b71 0x1952534c4910d1d) (w 0x1956008800d000e 0x298a535c08f1035 0xf2c3694a638df6 0x1b9432a4a6d8c0a))))) (q (q (q (q (w 0x17d41e585e48cab 0x10942138a6d06ba 0x23dc0de887a8bcb 0x1b961fd86d48beb) (w 0xf2e30a83cb0e2d 0x10a421283fb1329 0x1c54204862a932b 0x17941fd83ca94df)) (q (w 0x8c30143cb932a 0x1bb44c78a48932b 0xf2e2f283cb0bde 0x179634980d90dd9) (w 0x17be05880b9029d 0x116210fc15d043d 0x1c38146ed8892 0xf7a381c00d02c2))) (q (q (w 0xf7e1d883b5061e 0xeae01583ab1019 0x5b44c7c18b08b5 0xc8420c88989493) (w 0xefc36e4a7185de 0x4644ee4a738c22 0xc5622483148233 0x1dd233cc1f70cf1)) (q (w 0x1dc3914775801e 0x256600289588e47 0x151a409c4431025 0x1fd446344438886) (w 0x46603a81188a8f 0x25623bac0130ee9 0xbbc44f48c78026 0xe161968385072a)))) (q (q (q (w 0x1c4c36e89d30b21 0x9c46d43958c22 0x6f43f044df89be 0x227e068890a837b) (w 0x271246dc1ad0501 0x59c3d841c38386 0x242e108814c8f63 0x1a324acc1711379)) (q (w 0x1b3a345c68b077a 0x17ae2f587070936 0xb960ce82e512e1 0x1b6e36d83c10c1d) (w 0x266a4eec9590cd9 0x19b453ac1710f92 0x1c5424886d494ef 0x28a60ae8a2894f3))) (q (q (w 0xa9453dc0c90505 0x1bc424b86c494fb 0x270e1ff89c28de3 0x29fe2c084910ca1) (w 0x195a540c18f0501 0x194e32989c9077a 0x1c4c36e83bd0de5 0x9de13b896a8caf)) (q (w 0x26d2345c68b0d21 0x266405e801300ea 0x2a0e0c987e0817b 0x266a4f5c21513d5) (w 0x294c0b887c905a2 0x52c4e242d18bd6 0xb3e16782d0950b 0xb4612b807f1151)))))) (q (q (q (q (q (w 0x52a543c0630281 0xa4e14a82930422 0x168e07580dd0b45 0xedc1de83b11429) (w 0x3b447687ae9513 0x23b60cf8a168f5f 0xa5a50bc0b11175 0x12a2545c19d0422)) (q (w 0x16bc2d485790e4e 0x12ac25386628953 0xfba254c4a90852 0xaec14946638836) (w 0x2a3e09885f2951b 0xc0a548c0650ec1 0x24bc1c382eb0726 0x9b61368a368607))) (q (q (w 0xe4e0cf89e90fd1 0xa4a3f4c49b0c09 0x1fc42948f391e6 0xc3c18980c490a7) (w 0xc4e0ef8764818b 0x1ebe1d080f10f5d 0x28de03d807d0981 0x1c26384849b0da5)) (q (w 0x15ac16286710505 0x4a430246718aee 0x7740c48a829527 0x1426f4a8383b6) (w 0x2a560cd829689bf 0x2a5e10a837f0981 0x2a6616e82d9075d 0x9fa46cc0ed11b1)))) (q (q (q (w 0x53452b82570146 0x2a6e0ac81550292 0x237a498c0b11261 0xb643a146ed8dda) (w 0x53c16b8a9b05c6 0x237e1be87a685af 0x12d242bc857043d 0x23422e8c7f30ba2)) (q (w 0x55c54248d1815e 0x5240aa89bc950b 0x1d5e1c087569537 0x1f4e15484c50fa5) (w 0x2202542c14f1509 0x2a644a1488181e2 0x29a434446af8d5e 0x29a60b189469287))) (q (q (w 0x2a7607580ef0b01 0xb7c16e80131259 0x17f62fe867685bb 0x2942540c2011501) (w 0x3641f24a51891a 0x1b9c24b86c2953f 0xd743be886c8dcf 0x1b5424b870e9543)) (q (w 0x1b3624686cc9547 0x2a9637484910d85 0x17222ecc0770bb1 0x124438a45c98f0a) (w 0x1b0c1ad86e8954f 0xbf617e88109553 0xec449680770981 0x1e5e3cb810e9023))))) (q (q (q (q (w 0x1a8205dc1330175 0x124437d474f8e9e 0x1f0c3364aab8d92 0x2ab61c782c88f87) (w 0x2abe311886f0c75 0x1c2c3218a5b0635 0x239644a88e48637 0x1d72486c1731219)) (q (w 0x5ac5234ab185fe 0xbfc0b9845e948f 0x3840a582909567 0x225644a88e50ebe) (w 0xb140ef829912e1 0x2ad60cf85ee91cb 0x46a472c8e50591 0xa643b74a87950e))) (q (q (w 0x1fde3fb86d2956f 0x175e4e187dd0bad 0x1cc61a883490e61 0x1694088834d084d) (w 0xf9c2d085990a86 0x2c40a547318e62 0x1f623eec257129e 0x24e412b82590402)) (q (w 0x8c0ee47d982e2 0x253e108824d029a 0x19b24e1c02313cd 0x134c53349e783b2) (w 0x1e6c1d446218c42 0x19ec4b2863a8f37 0x3e43fa49658d82 0x1b0c1b48aae94cf)))) (q (q (q (w 0x137a557c6c10daa 0x266c33644df8046 0x2614162825903be 0x65c206499b858e) (w 0x7dc48681d712ea 0xec411983969573 0x28a2119c50f04a6 0x8cc27b43978312)) (q (w 0x23ee07788fa8467 0x27624ddc00b1375 0x1e419649d98422 0x1e7c2c84abb81ea) (w 0x32262c9df098a 0x1e7e0cd89890fe2 0x7624efc17108bd 0x32451d4abd9252))) (q (q (w 0x1e541d34abf8406 0x3400389c69583 0x271e101868e801b 0x1936065865d0c99) (w 0x19b21c7c38f0bf9 0x1d1c33645fd8eda 0x1aae54c86aa9587 0x2172562c00b0655)) (q (w 0x104c46c485d854e 0x1864313441385e6 0x22a234dc69b0d1a 0x239246cc0050166) (w 0x18b434b48e5833a 0x20261e08808958f 0x1812564c1350c09 0x155c0c84acb827e))))))))) (q (q (q (q (q (q (q (q (w 0x6ac01c8333063e 0xa1c1418a9f07d2 0x17142e1852f0b16 0x17aa0c8c0d9096a) (w 0x292a18fc6cd086e 0x6745294333832e 0x170e4f6866c8aaf 0x25c2525c8e50cd9)) (q (w 0x7d60c982ad03ea 0xab60b5898f1235 0xf9a10ec07f0439 0x604232497187fa) (w 0x1d9407580688303 0x25aa232c1d91376 0x160a4b5c2b70566 0x23824c7c3b90776))) (q (q (w 0x1ea61df84290f52 0x17aa470c0d112e1 0x24e42f5497182e2 0x25f40df8a629377) (w 0x25c454fc23503ae 0x23ca566c9bb0336 0xc35c81dd0076 0x2b364b8819b159a)) (q (w 0x25a44ce81f504ed 0x1bec4b882050422 0x1d2443642778d72 0x77c16485710cde) (w 0x1b3c12c81d7153e 0x1842f980670c86 0x26ec10289711506 0x2b3410885810df6)))) (q (q (q (w 0x1b3213bc2770d42 0x95c13b8749833a 0x9e4531427792e2 0x2a7454a427384e6) (w 0x9dc05680b30b02 0x26ee01d8296933b 0x1daa0eac19b03aa 0x1f7417a86dd0782)) (q (w 0x2a0c4be845d0096 0x267432181d5091e 0x298c0c4818d0f62 0x92412586fb0d72) (w 0x1c4c139861104ee 0x13a4466848e83ab 0x163c3938747074e 0x1f2c2b885750096))) (q (q (w 0xf0405e81df0592 0x190c38980870dba 0x17c0ff40bd8c22 0x66c3b5c03d03ba) (w 0x27043ee80bc8f63 0x92c12c86b903ba 0x2f23eec2770492 0x8c2c08a17015a)) (q (w 0x92c12c87b10fba 0x8d40ae827304ee 0x2f60ea82710d42 0x2f413a827b14c5) (w 0x75638d82c4817b 0x2f40c98a9f0521 0x2f613b824b0492 0x7744e1803b0b01))))) (q (q (q (q (w 0x1c74350427184ee 0x1d9400681df0556 0xa6437d86b90fde 0x160401d80c70c86) (w 0xa5c138816702de 0x9dc4ec8087133a 0x1a843b7864284e3 0x12c0ef896900ca)) (q (w 0x9340ee81d7129e 0x1ae414c8271040a 0x9dc4ec80870df6 0x77401d894e840b) (w 0xa4414a8271849a 0x81613b86b9040a 0x6742068265091d 0x207a37dc6b9040a))) (q (q (w 0x22840b8843d0872 0x2f437d819b033a 0x1602102c20504ee 0x160221cc0b10172) (w 0x9dc0ce89d91386 0x9344ce443d8d9a 0x66c03281dd04ee 0x2adc47946fb887a)) (q (w 0x9c4350804b03be 0x94428b81dd03ae 0x2f413b80870d72 0x10f40cd8003040a) (w 0x26ea05ec6fb0c86 0x9dc126843d0336 0x1f3c21e471d817a 0x31c38d471d8e3a)))) (q (q (q (w 0x1c740ef8297058e 0x10f40cd80870532 0x2f413b824d0c86 0x66c14886fb0d42) (w 0x2f413b824d087a 0x20ba05ec2050a2e 0xa843c14205810e 0x1c3c1ff862884ef)) (q (w 0x1ba406c868e887b 0x1bee3c38a7c8c53 0x27d232cc2030cb2 0xf0404883a70f2a) (w 0x27d43c888b28e1f 0x1c761a983a68e37 0x19b2368c4910da1 0xf04231476583ba))) (q (q (w 0x7640c1874688c7 0x37414a41d9833a 0x10ec48c40dd8576 0x6740fd805f1236) (w 0x1ec52c478383b2 0x1f7613088e68f9f 0x19b23f7c1a112dd 0x79451848cd833a)) (q (w 0xbbc24541e583be 0xeac27b847d13ca 0x269c5238469081a 0x924109815b0bd6) (w 0x1ec201fc03f0336 0x934479803d037e 0xec011803f001e 0x2634335403f859e)))))) (q (q (q (q (q (w 0x53c2278495093a 0x1f242b743ab85b6 0x8440a6824d0756 0xc6e18d86e88757) (w 0x1d1c206845f091d 0x9341098a4f0cda 0xeac01582491362 0xeae3a386cc8493)) (q (w 0xb1a23eca730de5 0x77224ac6a10bee 0x924126819b007e 0xd7c379403f8a1e) (w 0xfc52942499316 0xd7e2c986e8807f 0xd6e23e835b0dad 0x18ac321805b0635))) (q (q (w 0x1f8218dc6cf0e2a 0x260a24ec1850fae 0x5c44ba80030a1a 0xefc04883a68adf) (w 0x1bee37d882e8cd7 0x95222ac45508d5 0x127412b403f807e 0x6ec10988c7140a)) (q (w 0x282c03e88c30fb6 0xb4015860288d7 0x960128994805b 0x9ec36584630da5) (w 0x1f5c0dd89fd0eb6 0x207406387db1186 0x19b43a585710cde 0x1b0431d86cd0e8e)))) (q (q (q (w 0x29c05c80b30c0a 0x96401682130c06 0x1a5c367802513b6 0x5d42f5402d859e) (w 0x2934336402d805a 0xc4c336446382e2 0x19bc2b88985058e 0x31c077863b021e)) (q (w 0x84c4ec82970ca2 0x21c16786970d52 0x118e23185ea8627 0x1b2e39d87230ca1) (w 0x130c36083c10f1d 0x1b24328846b0162 0x1b2c14c82cf0d2e 0x1b32235c6d30426))) (q (q (w 0x9ec302846b0342 0xc4c0dd89fd04f2 0x9643658299046a 0x1b3c23186031142) (w 0x1532016c02d0426 0x1f6c0dd849d0b5a 0x230c11a81850426 0x616109825304ae)) (q (w 0x221a0ddc15f12fd 0xfc128423582e6 0x9e6391811a807f 0x168a0dec44b0379) (w 0x14498431381de 0x118e54c89248897 0x2aea17ec2e905f9 0x20ec538446b8016))))) (q (q (q (q (w 0x360b0800c8a9b 0x6020b0c1450aa9 0x99c38741818882 0x9c614682708883) (w 0xbf22aac0ef0f3d 0x1942aa42fd85da 0x168e17a83a88aab 0x16b2050c0a11321)) (q (w 0x2a52360c2b9056a 0x1fb431946c981ee 0x1b2e3c887628c67 0x189a387c1df1449) (w 0xc4422a462781a2 0x11562ec84be8623 0x1a422ecc0cb0e61 0x2252391c5ff04de))) (q (q (w 0x364344473b8576 0x23f23a5c63b0d86 0x85c260475b87fa 0x60c428478f86fe) (w 0x1400580688307 0x18ce31986448f23 0x1a0c35082630e25 0x1ec609986108f3f)) (q (w 0x22ca3ebc4910e25 0xa841c847ed84c6 0x190c02d86ce90a3 0x18741548692912b) (w 0x1b94361461d8f8e 0xfc44ab83f28dcb 0x1cd615087348f8f 0x6f623c81bd08fd)))) (q (q (q (w 0x1e5612387950751 0x12d4450c2010f49 0x230e25684330876 0x1072463c5130e29) (w 0xf6c1d848e7823a 0x1dae0cf876a91e7 0x109421483590801 0xdc0d4816091fb)) (q (w 0x1912492c2830502 0x6c2498c5f904de 0x80c2eb41b18616 0x1b463688710929f) (w 0x1c4614a87cf0521 0x1a5a2cdc59b021d 0x279a3e7c623053e 0x19b24abc04b00b6))) (q (q (w 0x9f450c496983b2 0xe9c1a5842892df 0x19bc2d2853f0f32 0x109c0d8842492ff) (w 0x15c42d282c7058a 0xa7c29e866f0a6a 0xb7c16d847e8363 0x12bc1d242db833a)) (q (w 0x28da23fc58f0f1a 0x118c44344af886e 0x261621b82fb134a 0xb9c32d839b0ff5) (w 0x21a414242e786e2 0xe6e3af8684850b 0x1bb2106c2ab0419 0xbca3fdc45909de))))))) (q (q (q (q (q (q (w 0x19b2434c913134a 0x105445a475d8eba 0x13c401f48b586ee 0x17cc0278642931b) (w 0x18a440e8610809f 0x1c6439049918c86 0x1429949959166 0x191c2f2881c8a67)) (q (w 0x1e40c245e58c2a 0x84c40f85b900fa 0x16e6303886a8427 0x233a303c4910c45) (w 0xa02279c9eb09e6 0x181c315481f8aca 0x200e0ae880290d7 0xc18989070aa9))) (q (q (w 0x10c14a43138336 0x10e3dd88f70a12 0x2852284c4970c45 0x83c260499d9092) (w 0x140c42f49a58702 0xe0440a84bb07de 0xd242134503946e 0x217e01489508693)) (q (w 0x254628681731439 0x63622d818d1379 0x26724ddc3bd0951 0x7724cec3b7077a) (w 0x5bc08d8257051a 0x29c299428d80ce 0x70e0e1847a9383 0x129625284ab0ee5)))) (q (q (q (w 0x26d42aa819b1209 0x13b627688248957 0xb8222ac45509ed 0x277c4ba802b051a) (w 0x19c0a6477382e2 0x1a1454584350e8e 0x53c03381a4920b 0x131613784c4834b)) (q (w 0x10dc25787e701f9 0x26d616589d081fb 0x6740e189e905c9 0x22fc133883e8387) (w 0x8c3a342e5811a 0x99c122483f8052 0x29f43c38a64917f 0x274613e82529387))) (q (q (w 0x1e921cfc4db073d 0x28c49c44db845e 0x27660b888ba8147 0x275a46ec18b11b9) (w 0x6fc4bd49d782e6 0x5c40eb89ed0522 0x277e16787ac93b7 0x187a3b5c15f0ed5)) (q (w 0x124430849e581a2 0x1fa430749e78c0a 0x1fa610089ec8c1f 0x1b4241fc83f0cd9) (w 0x27a617a897792ee 0x19fa13bc3fb04ed 0x1b4233fc3f707f2 0x172436849339266))))) (q (q (q (q (w 0x17a4028867a8b93 0x18ec39b86c48bd3 0x1844048868293d7 0x108e1fa8422940b) (w 0x1bcc502874d06bd 0x282e04689e686bf 0xfba226c44d14b9 0x13043684a17881e)) (q (w 0xa9e15386b28983 0x26fa267c4cf0da1 0xda432646b3838e 0xa5415c89c88c9b) (w 0x234c3684a1d920e 0x2896544842491a7 0x150c2c7871d0b9d 0x1c7604b85af0b4a))) (q (q (w 0x19b2526c0871271 0x288c2e74a598d0a 0x288e04b804b143e 0x29760fd81f70019) (w 0x19ec34486590c45 0x18ee31d86d50c0a 0x299606c82a10505 0x136643c84d91049)) (q (w 0x5fc101825b1249 0xd4c1a6882c94e3 0xefc416c97f0226 0x1df441c4a83811e) (w 0x17c024435d86ba 0x1df63dd86d08093 0x1b421bdc37b0da1 0x83c36842098412)))) (q (q (q (w 0x134e26986d0841f 0x1b4226bc4d70da1 0x12ec36844bd897a 0x12fe25f86d08977) (w 0x137221bc4370da1 0x1d7c36844dd895a 0x1036256840c8ebf 0x1b4225bc4b70da1)) (q (w 0x12b41c344b98972 0xdc61b886d0870f 0x1b421bac3750da1 0xe04368437986f2) (w 0xdfe1bf86d08703 0x86a110c4ad0441 0x85c368421b895a 0x85610a86d0842f))) (q (q (w 0x10ea2d8c4ad0b61 0x2054368443b895a 0x180e30186d08f77 0x21d240ac8790da1) (w 0x13543684875895a 0x1cae39586d089ab 0x1b4232dc65b0da1 0x12b4170487990f6)) (q (w 0x21ee256889885c3 0x1b4244cc8cf0da1 0x244c36848cf91d6 0x244e49a86d091d7) (w 0x1b42454c4ad1151 0x12b449b47298e52 0x8ee256823a926b 0x1b42484c9090da1)))))) (q (q (q (q (q (w 0x211c368405d80ba 0x24de25689d2908f 0x1b422bfc4ad0afd 0x24b4368487f90fe) (w 0xc5618a86d0925b 0x1b42377c6ef0da1 0x280c36848939126 0x216e42d86d093a7)) (q (w 0x1b4247bc8f70da1 0x1d143684237846e 0x280e51086d08e8b 0x22e2334c6690da1) (w 0x17d436848b9895a 0xe5625683948beb 0x1532412c8250da1 0x12b410f454d895a))) (q (q (w 0x28862568a28843f 0x1b42514ca970da1 0x12b426f48bd917a 0xb4625682d089bf) (w 0x215a181c4ad0605 0x28dc3684857895a 0x204640886d0946f 0x1b42357c6af0da1)) (q (w 0x234436842dd85ba 0x1fde25687f691a3 0x23623abc7570da1 0x1f6c36848d9895a) (w 0xe5e25683968fb7 0x8ca1c2c4ad0709 0x18843684233895a 0x2a562568ab88c43)))) (q (q (q (w 0x1b423c1c4ad0f05 0xb4368497992f2 0x6160c286d0805b 0x1b42447c4ad111d) (w 0x12b40dd4025804a 0x134626886d08377 0x1b423e3c4ad0f8d 0x1e3c368473b8e76)) (q (w 0x10e02186d08f1f 0x1b424c2c9850da1 0x2694368420d841a 0x12be25786d0934b) (w 0x1b42434c8690da1 0x12b429940fd81fa 0x115622a86d08a67 0x27023b9c4ad0ee5))) (q (q (w 0xe6c36849c1895a 0xb9e17386d08737 0x872407c80f0da1 0x13cc368421d895a) (w 0x84e10986d0895b 0x1b42279c5030da1 0x26e436844ed89da 0x199633286d08a07)) (q (w 0x1b423dfc7bf0da1 0x1364368431f863e 0x1b460d482c689b3 0xba4dcc74f0d1d) (w 0x19c1d5402f87ba 0xeac0b985ea8757 0x1af43188ab08757 0x53c15881c287bb))))) (q (q (q (q (w 0x67407580ef029a 0x10ec1cd42b185b6 0x111c2d6855513e2 0xac448382db03ea) (w 0x22240e18a97833a 0x1b341d5819d0562 0x222624b86508563 0x3cc48c8a99802a)) (q (w 0x3bc1d580eb029e 0x22261d5888881e7 0x67416d888f0735 0x3cc1d58889002a) (w 0x142c20e4015847e 0x424400842d06e6 0x21cc379437391be 0x75c0ef82c70492))) (q (q (w 0xec441083b70862 0x1eb41b98919076a 0x46c03182b10922 0xa5c10e891f0532) (w 0x2bc0798907047e 0x374435442d802a 0x77c35f86e507fa 0x10c41db81d70d8a)) (q (w 0x10ec1da83b108ae 0x1a5c1b989190d86 0x247c14c82b1085a 0x241c11f8297043a) (w 0x1b3400a80af01e6 0x30c0a043738e92 0x8e408288370762 0x24241bf81930102)))) (q (q (q (w 0xac41b988d3042e 0x54057811b00c6 0x98c3e9401581e6 0x30e4c986488103) (w 0x23c44ec8a8b091d 0xeac00a80c3015e 0x1bf425540c381e6 0x1ed400783ab06f6)) (q (w 0x3cc0618a91126a 0x16b40218392820b 0x1940ec81791312 0x10e0cd8907126a) (w 0x41418982f10651 0x3fc1d58a910086 0x3cc14a8107008e 0x2af4061819b00ca))) (q (q (w 0xa5414b80650562 0x10e07980c30336 0x192c32a875b0bf5 0x1fc4255870113f6) (w 0xae4287883710d6 0x41414c80430e76 0xeac49a8295120e 0x1940cd800f0562)) (q (w 0x1ed405280f31522 0xdf440240438186 0x1b8c538404781da 0xd941be848d0a6e) (w 0x30e1ed83b111a2 0x125c538837f1029 0x1c0431686ff0e1a 0x166416282630186)))))))) (q (q (q (q (q (q (q (w 0x16bc2d285790a5e 0x1ecc0a440c3879e 0x27d205ac0b50f6e 0x25d2079c5710f1a) (w 0x1e8c08a40ff881a 0x7ec03181da820b 0x9643e5410782d6 0x5e60e188a6822b)) (q (w 0x18620cdc4370385 0x279434c42178afa 0x109c31386e08473 0x15dc2b285ab0fe6) (w 0x34447442b18ae2 0x1a6c34c861f084e 0x1baa158c2b1058a 0x8e430d826301a2))) (q (q (w 0x109c2d7852f0fe6 0x8e611f82b10a82 0xac6131886709c9 0x7e121801f0481) (w 0x14a2120c30f1281 0x5640ae817712e6 0x28dc03b86ee82ef 0x6d2178c9131266)) (q (w 0x109c212884d078a 0x32187c5a50bb6 0x112442e43139366 0x124453142ed85da) (w 0x11b4153432993fa 0x3bc49a42a785c6 0x1a3c44f862a86e7 0xeae0a7897486f7)))) (q (q (q (w 0x772176c44705d9 0x1b121e7c06702e6 0x103450f442d8dae 0x25ec0758954888f) (w 0x10340ce8905086a 0x5c43e4850f04ca 0x6741e783aa8893 0x26f44a8815489cb)) (q (w 0x5563e484e5081a 0x2a1c180897b0189 0x24ac03986c111ba 0x1a1448881d701ba) (w 0x3ac4ba840d033a 0x144c3e48155000a 0x143c288844906e6 0x12a453140c58cda))) (q (q (w 0x27ec329864b0d02 0x144448f8907143a 0x37607585130a1e 0x192c53184a91391) (w 0x184c1c782b513f6 0x3740e9869d04f2 0x144c287851101d6 0x374153814881bb)) (q (w 0x143c062816b02e6 0x19b42248373089e 0x247c0e98278818b 0x10944b140dd81d6) (w 0x2a620aac5770b56 0x3ac54c42798416 0x1ed40938952854f 0x3741e78a84856b))))) (q (q (q (q (w 0x1b340ce82db0e8e 0x1126153811a86e7 0xad406282cb06e5 0x37405f42cb859e) (w 0xad40ed81730892 0xdce09387eb059e 0x189432a8a010bf5 0xaac48e812b1316)) (q (w 0x11ac1b986f1055e 0x5ac093812f017e 0x28540ed81730892 0xb2c3f582cf056a) (w 0x27c436640bf818a 0x103215ac2ab0652 0x74c08b42cb952e 0xad403382cb12ea))) (q (q (w 0x137427b40bf817e 0x2034180851b05d6 0x16b40c588dd0246 0x3ac4bd8907124e) (w 0x19c4ba840d029e 0x2fc06281d700ca 0x45c0ce80fe822f 0x9e414740ff80ce)) (q (w 0xb6c4ea4117854e 0x74c0328067022e 0x1194493411783a2 0xffc284418b85b6) (w 0x241a13ccaa3087a 0x45c4b5818b054e 0x74c0e882ed0e06 0x19403180ff02d6)))) (q (q (q (w 0x3fe05f80c500ce 0x52208bc7eb0d99 0x23ec49383cf01d6 0x1a5434f819d0e8e) (w 0x24ec16d82a68317 0x3ac077828b079e 0x1b24235838483a3 0x1eac2d382790dce)) (q (w 0x1c3455182c70ae6 0x45c0ef818b0d0a 0x46c14c82b30462 0x16e4306411783a2) (w 0x192c2bf89c9001a 0x62c0ec86cc8317 0x45c15e8123023a 0xf3c0a441178532))) (q (q (w 0xb6c3a387ef01ba 0x45c36680dd833a 0x2fe06280bf01fe 0x37438181d1120d) (w 0x1b340ce874703b2 0x31633680ff05da 0x37630e87fd0d49 0x14ca07fc2631375)) (q (w 0xf6c11941178172 0x1e2a0c5c0ab04fa 0x197207cc0f90822 0x1a1a0e8c72101b2) (w 0x19b206ec0dd0c3a 0xfac4c042319202 0xb3c00180ba8467 0xbbc190887a8177)))))) (q (q (q (q (q (w 0xa2e55582f284f3 0x20ca147caab07b1 0x2aac3a142a79556 0xb2e5558814856b) (w 0x1a008caab0021 0x2aac1e640079556 0xbb6555841485b7 0x177a179caab119d)) (q (w 0x2aac49043299556 0xe16555880486e7 0x199a1e6caab12cd 0x2aac44d43d99556) (w 0x105655587fe87d7 0x1f8221ecaab0ddd 0x2aac2a344499556 0x11ae55586ae88cb))) (q (q (w 0x1882006caab0019 0x2aac2aa44dd9556 0x104e555841289cb 0x6e2284caab12d5) (w 0x2aac38141b99556 0x1276555849c8a53 0x26d229bcaab10d1 0x2aac25545419556)) (q (w 0x151e55588b48957 0x13622aacaab14b9 0x2aac02344d99556 0xbc655582f0808f) (w 0xc4a1e8caab07a1 0x24445f43139556 0x22cc53888b68aff 0x14a44de45a78542)))) (q (q (q (w 0x143c44988cb055a 0x66e21b819b033a 0xab635b84910d4d 0x16e619387e707e1) (w 0x29ea2efc43704c9 0xa9c1f745fb853e 0x225c14942a78642 0xb2438781128527)) (q (w 0x2282306c5790a86 0xe0c1654613810e 0x1fec179846305d6 0xc4bb84370a2a) (w 0x1ca230dc511000a 0xe4c23682e90656 0x1cac0c385150a22 0x186c21b893d12ee))) (q (q (w 0xbcc17582ca8c3b 0x130422684870a2a 0x1cac0c384370976 0xbca226c77d12ee) (w 0x12f2243c2eb0a2a 0xecc233824d0a02 0x113424383830516 0x10dc3be895b0a6e)) (q (w 0x3c30e872b12ee 0xba4394444d8016 0x216c4e9846d090f 0x10dc2268045037a) (w 0x18744bb872b030e 0x57c288805c889b 0x84c0a481a3042a 0x1bb4236846305c6))))) (q (q (q (q (w 0x186c3958187086e 0x11344bb861d02e2 0x245c47b41498a2a 0x52621b844d0292) (w 0xe0c28885150595 0xa2c17d832b0016 0xb6421b895b11ee 0x11b442341878292)) (q (w 0xc020d1c48b02b6 0x23dc1b8832b0006 0x61c175814912b6 0x5e44964213886e) (w 0xec44de846d049a 0x1df424581a302b6 0x52416c895b0a6e 0x10dc0c3865b05d6))) (q (q (w 0x23dc56282130a2a 0x5e6288843712b6 0x61e3a584910c51 0x562109c2550431) (w 0x26b402e82ff06fe 0xba428a82cb0b96 0x52416c84371156 0x5e443c80450a22)) (q (w 0x11417788aa808b 0xbbc3944045886e 0x5e402284750a22 0x57410488a68707) (w 0x5b410c444d886e 0x10dc4bc844d037a 0x6340ae821282db 0x10dc0b6831108da)))) (q (q (q (w 0x8dc0ae89a882db 0xe4c0d0816d00ba 0xeb417f837f0296 0x10dc28a82cb135a) (w 0x11d4288814905b2 0x1761c18179008a 0x11423a8511090d 0x3ea022c05d02f2)) (q (w 0x35c088405d946e 0x224045405580aa 0x241c2aa4089855a 0x442045c04b12ae) (w 0x2f434740d78e4a 0xb1c138883c8293 0x9642b8825104aa 0x77c08880d70cde))) (q (q (w 0x6743a381d70096 0x5760b887c913be 0x13a427384c70301 0x1194190828a82db) (w 0x1ac40ba824106de 0xdbc14541799162 0x2624483800c8343 0x52a109c19d03b2)) (q (w 0x209c087421986fe 0x906501866c846f 0x132a128c0d9046d 0xc4615683f907ee) (w 0x1edc407883b0a6d 0x14dc4a64383886e 0x862226c7b70516 0x8663db83b1111a))))))) (q (q (q (q (q (q (w 0x261439584ef05e5 0xbce001888d05fe 0x26ac4df816b0891 0x16ac1fe8a2488c7) (w 0x138c43185d31552 0x42c43589630bce 0x118c4bc84610a0a 0x209410780730986)) (q (w 0xdfc3c78a290982 0x8640a583b7146e 0xd1419283410a1e 0xba44ad848510f2) (w 0x13541c1844d008a 0x42e17984370f6e 0x2c1bf82e70595 0x1fb434742e7886e))) (q (q (w 0x1c5435086830e26 0x11341b883b0864b 0x294a1a0c7b70a6e 0xb9c0a58345833e) (w 0xd044ad82f30f6e 0xd144ad4371886e 0x13b21a2c4370682 0xd140a5821906fe)) (q (w 0x256c17987b706e2 0x42e08584370682 0xc2c1dc84c90369 0x1eac2d28427122a) (w 0xab41fd853d0cde 0x6d609b85f28297 0x86626c84d71049 0x10a2185c1250491)))) (q (q (q (w 0x1c7436c4341877e 0x27fc50d43458852 0x12c063821286e3 0x1bca1c1c5cf109e) (w 0xefe1fa840f1486 0x25da1fec94910f9 0x1d34212444d85fe 0xbcc014844c88c3)) (q (w 0xbce09d82488053 0x66615b81991171 0x7660ec87830f21 0x1c5432185f70a75) (w 0xcfe19f8442889b 0x1134221c1030456 0x1eac29a85f70cbe 0x1c54414817f0a7a))) (q (q (w 0x19bc2b884950c56 0x6cc15f86430222 0x19bc2b88495089a 0x6ce32182bf0222) (w 0xd40db85251421 0x13fc0388019066a 0x43c43783e70206 0x19bc2cc85350f56)) (q (w 0xab41ff85710ae6 0xf9c038884a836f 0x110a038c3ff10de 0x16842cc85390bb6) (w 0xb4a038c3ff00e2 0x4041f3806f066e 0x176c29c85990206 0xffc03884ff0bc2))))) (q (q (q (q (w 0x8ac19f84fe80df 0x14f429a87ab0206 0x15c029806f021e 0x1fac33681e100b6) (w 0x20a424a817f03be 0xffc0d9804b036e 0xafc32f87150bee 0x1ba4315864308de)) (q (w 0x15e3d2866c80a7 0x1be35089b90721 0x190c0378659118d 0x1b3a037c68f0c56) (w 0x4f42f9807190da 0x29f4379856b0a5a 0x197c28987150066 0x80c31586430df2))) (q (q (w 0x38c03786110d1e 0xab406380ed01ea 0x1b74479879e8203 0x14b42b8884f0c32) (w 0x1a842fd856b0aca 0x31c03786110202 0x3b4321807d00ea 0x1a3c10180e30c56)) (q (w 0x1b32076c68301ea 0x3b2080c5eb095e 0x17ac03d80750f4a 0x1bca076c10114a6) (w 0xf5c1e887130ada 0x17aa080c3f5076e 0xe74145810108d6 0x1dc30884bf0986)))) (q (q (q (w 0x2004009843d013e 0x40e1c080ed07de 0x1b3441284eb0e55 0xe9c17a817f8bd6) (w 0x29cc21285a50b1e 0x3b41f783f5140a 0x1a0c08186dd0702 0xbac28788e683c3)) (q (w 0xfbc400817f0602 0x7843418103000a 0x5fe1c080ed0de6 0x25840d885170d41) (w 0xfd437c865f0c56 0x4c415686f30d1e 0x8ae1c080ed07de 0x8ac427813112c1))) (q (q (w 0x8ae08186dd0c86 0x8ac2f9835d0d9d 0x7840bf8643012e 0x3b41f783f50de6) (w 0x1a0c08186dd0702 0x198c4dc41038a2a 0x1a0c3508325080e 0x1c4c52185af0af2)) (q (w 0x40c18f84f282ff 0x40c18f88bc8207 0x130434286688207 0x40c00980050ebe) (w 0xcb400580ed0702 0x40e00580ed0702 0x18aa0f0c31f0975 0x2a0c308422b8266)))))) (q (q (q (q (q (w 0x17aa169c6f30dba 0x1a3c4dc89610fb2 0x260a175c2cf0d42 0xc0600585eb02e2) (w 0x298c139821f0bd5 0xbac09887910602 0x1400580131256 0x87e52982070206)) (q (w 0x25d40ef847703ad 0xfd42f5858502e2 0x1ac1f983ef065a 0x49431586f30492) (w 0x87c08e811b0252 0x24ac07682cf0d42 0x1fc002800b0026 0x143c0bf421f8d1e))) (q (q (w 0x2492175c3ef07ea 0x125c2d781ed0a5e 0xbac53784270b0a 0x1a844dc86f30492) (w 0x1a3c37c81270252 0x18ac2f981c70d9e 0x1bcc1fa8aa085d7 0x270c38a8a1707de)) (q (w 0xbac321896100a2 0x17cc367868f0c56 0x7a40f68a2685d7 0xa843b78a4106ba) (w 0x1a84379809700a2 0x4cc09a86430e2a 0x17cc175811d0cc6 0x1a3c07686f90cbe)))) (q (q (q (w 0xbae15686830d9e 0x80409886fb0c55 0x4ec0bf43018c86 0xfbc01786f307ea) (w 0xc0438a8373027a 0xbac0928643012e 0x24ac039820101da 0x1fc002800b0026)) (q (w 0x8bc11186830d1e 0x87c52981030436 0x285c379402f8dba 0x16ac2e6842b072a) (w 0x90c1a585610f1a 0x145c38982670882 0x1b3c34783ef07ea 0x1092039c6110dba))) (q (q (w 0x18ac20886f308fa 0x16ac2b883f50c32 0x90c2b0878d07de 0x281403986a104c2) (w 0x1fc10080ed0d06 0x184436e81030d1e 0x5544594073805e 0x143c28a871508fa)) (q (w 0xfd423b897d04fe 0xfcc1f7897504b2 0x29442f5893902e2 0x3b416786a10d9e) (w 0x1400580131256 0x81c017868f00fe 0x17aa017ca5300e6 0x2c009892b070a))))) (q (q (q (q (w 0xbc039c07f000a 0x155c196402f81da 0x556076807f0016 0x294c23d89f10875) (w 0x2274531848b02aa 0xcb4400820b0206 0x556076807f0016 0x13dc12c894b0589)) (q (w 0x114c28a841d0732 0x2040eb871302c6 0xfd4100862b1252 0xa6435087150d06) (w 0x24440e181090876 0x1e9c0818a531002 0xbc0aa832d0422 0x155c076800b00fe))) (q (q (w 0x3b403f800b065a 0x142c4884081805e 0xcb43d3808114a6 0xbc076807f0016) (w 0x294424f8a588103 0x55649b87128213 0x1c6a0bfc9610365 0x1ba103c261011a)) (q (w 0x27c20a406f92c2 0x294c48886cc8417 0x3b4084421b81da 0x22c2f941098d9e) (w 0x10cc511408b80a2 0x1b342df82130962 0x22c2e7853d0bd6 0x190c3678a4f0cda)))) (q (q (q (w 0x1cc34187e50dba 0x242c14484c30476 0x424100807f0102 0x2c00980050436) (w 0xbc040c10301da 0x17ac52780568117 0x86e3d285ea8213 0x87e529809d0116)) (q (w 0x175450b85150729 0x5c44f682590c1a 0x1a8430886dd011e 0x17ac3d28079059e) (w 0x1b3c076849f0cda 0x87c04586430206 0x17ec09f86a0811f 0x18ac417853d0f0a))) (q (q (w 0x20434781350c86 0x17cc02887dc843f 0x1b3c09c81370d42 0x184403786830406) (w 0x1a0c1018097043e 0x40c040868f011e 0x1b3a047c6dd0c86 0x173a10fc64305a6)) (q (w 0x96c0e589250f0e 0x22cc15088b702fa 0x88e37c850f0e2a 0xfbc13c83770515) (w 0x17ea117c01305da 0x12c2121c82f0f0e 0x1c6c2f182591246 0x143c11187150ae2)))))))))) (q (q (q (q (q (q (w 0x90c315822f08ce 0x25d421985170d42 0x3b400283b70cae 0x40c040868f0406) (w 0x12342f586dd012e 0x88e0b18a4f0d9a 0xd2c1a687cd074d 0x88c117c097068a)) (q (w 0x1bcc36e86430d9e 0x108c1f74223811e 0xe941d383650696 0x1a842d387148487) (w 0x90c32b85170a1e 0x16542d587850ae2 0x91c2b0855d0f1a 0x25c2468a4f0446))) (q (q (w 0x1b3c07686f90406 0x1bcc36e86430d1e 0x88e0818081011e 0x88c341809d0211) (w 0x22e045808f043e 0xebc1eb81550201 0x1bc33182ed05f6 0x82c21c86110d06)) (q (w 0x17ac1f78801070a 0x2c009808b06fa 0x1be040810301da 0x21c50280470db9) (w 0x1c7a045c5eb00de 0x6bc182816d0246 0x1c4c5568413058a 0x1c6c38a850f082e)))) (q (q (q (w 0x1b34076865f0026 0x173403786cf0936 0x1e342b886190c56 0x40c060808b13ea) (w 0x204347868304c2 0x3060798618811f 0x1614213873914e1 0x1be43cf850f14de)) (q (w 0x3ce31586830d42 0x109c06683bb0805 0x15942d587f30852 0x3042b885770132) (w 0x1bcc12480f30c32 0x4a431589b90dba 0x26c092811d008e 0x1b4341808f0c22))) (q (q (w 0x20434786f90cbe 0x293c24685eb0206 0x23e15686a100de 0x204056802f0211) (w 0x90c36e402f80de 0x4bc02386f308fa 0x16ac2ca86cf01da 0x1a3c04589f50ac2)) (q (w 0x1c4c30882670102 0x1bc2f5808f0a2e 0x33601786830206 0xfbc36e83bf0729) (w 0x17340668079015e 0x27d42b0878d0b56 0x3b4308808b04ce 0x1a0c040868f0206))))) (q (q (q (q (w 0xbc04785170e26 0x23c093807980de 0x109a040c06f005e 0x474379874d0492) (w 0x22e0408129024a 0x2382047c1290de5 0x199434781d310aa 0x1c1c366839b086e)) (q (w 0x4a431586f30936 0x14367811b023a 0x204374800b0026 0x169452985990136) (w 0xf8c1a786ce819b 0x4a408e86f30e9a 0x166406683690752 0x1ba404585a50b1e))) (q (q (w 0xe8a045c6dd0102 0xd3c18c8527131e 0xda43e083e3019e 0x1694066858f0b32) (w 0x1bcc124874d084e 0x1b3c08e81290c56 0x1b740458099024a 0x1ba437c865f00da)) (q (w 0x22e15686830102 0x30c085850f0471 0x109c2c286cd0bd6 0x18ac37982490e9a) (w 0x1a3c08e874f0252 0x2040e38043024a 0x1a0c04d81270d42 0x202a045ca530116)))) (q (q (q (w 0x16bc4dc80d10402 0x109c05e81490436 0x18ac3a6824900d6 0x474092811b0de6) (w 0x14093808b0252 0x26c04086e90016 0x10942d586708117 0x1a84347874d1512)) (q (w 0x23c38982cf1372 0x1ec063809b13a2 0x2040028a9d00fa 0x23a04cc08b01b6) (w 0x22c06d80810e9a 0x17ac07e86cc811f 0x16ac1a488e08137 0x30e3f9856b0b16))) (q (q (w 0x1b3c09389b90136 0x1a0c04781290de6 0x36c347862b0132 0x1404580c7153a) (w 0x140a045c0810dd2 0x8043df408f82e2 0x15640b18365048e 0x184436e8665140a)) (q (w 0x163c2d785630d06 0x2bc08540998b4a 0x184404c83408137 0x11404d86f30dba) (w 0x22c04080050d9a 0x15fc3894099811e 0x165c25e856309a6 0x58c006866b041e)))))) (q (q (q (w 0x18c19981070dba 0x9241a5809b12ea 0x1436786cd063e 0x23c341808b0c22) (w 0x1b3204cc41f0132 0x26437980cd808a 0x26652985eb0102 0x28142f188c30ee5)) (q (w 0xd043d485a5010e 0x17ac336811f0492 0x107c1b48611149e 0x1ba404580990dba) (w 0x24dc31c40cf8102 0x36e28a85110e26 0x33e06781230de5 0x21c076c2110211))) (q (q (w 0x1d342c9837b06be 0x22c09686f308fa 0x1ba404c86dd06d2 0x502079c0cf0102) (w 0x1b7423e835f059e 0x1aa07ec08b0102 0x26e406885eb0fb2 0x1a8408d80ed0d1e)) (q (w 0x2c00282cf015a 0x3cc31580810dd2 0x984060406b819e 0x2b409786a0815b) (w 0xda406d40ad8d06 0x33c07e806b0d06 0x184404c86dd01e6 0x1ae04086e90116))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,98967590600839),(6,810744151738220686),(8,98967590600851),(10,7932942221043364347959),(15,767611684168065468537604784168),(18,842273745229897842),(20,1058472920454586482),(22,102816619053134),(23,120408805367920),(25,2535548817783202240660741470543901),(30,96768768655499),(31,1121499123901980838),(33,118210050777247),(34,1058472921126355058),(35,8523382168580378509459),(36,61057211016662830317445259),(39,711647913478316047),(41,5111749117832042038499277854482458),(42,1288079526508879883),(43,1040432131183132718),(46,68312352300297199169912946),(53,963857741767663728),(55,120407127646320),(56,1288091068159705105),(57,986406527907872915),(60,120406724993136),(64,14698045552),(65,63475173277808086433841299),(68,15089589791725851959306),(69,87421443268720),(71,8523220017003560591474),(76,87421040345200),(77,8671010164365583343730),(80,788217356300263559),(81,8523224525002308313241),(86,4563992819054970309062253516890134),(90,64986219916900675764797586),(93,7121154867514808877195),(94,102816619552880),(95,5030609574688195330716653394485294),(96,34759015656393339046174742),(97,19109620060948193090785364833103749146),(98,69823362131476081516896302),(102,127008694288498),(103,963857741968990320),(107,2398328957551734112270),(110,1135012671697158205),(121,963857741297885296),(124,8302021228702559617179),(126,554661820997967003620930904176),(127,4464621025927757307959),(129,120406389178480),(130,16624574865262352122691598),(132,12282380438),(133,1058472920454709362),(138,6825588067638672801806),(139,7932937721842857205875),(140,85222285762590),(163,194620672491619),(164,100617058910266),(165,4148329271855542747257631058510855112529469492),(166,873796743799586950),(167,124804368777350),(169,14905419600110310195234),(170,1135043453391888496),(171,873793445264703622),(172,873797843311214726),(174,71032915140395265203363866),(176,262473513392659557448776220682),(178,10847144907794660253702),(180,792729753027223687),(182,511804786755282129721090455014657052999714),(187,4766846632606188583719929528860806),(188,4766938251352913992966193431134343),(189,10847144909444330348550),(191,5111627781573160871687258135601166),(192,277330306866150144393750085666),(193,100617193595030),(194,842273745968218226),(195,981886983951605787),(197,9187523502030688821363),(198,1117019716349010086),(200,19109802617489906538005272892369387551),(204,71031291804397131225342067),(205,1058472918575865970),(208,8080642294216836841666),(209,5111781310017232317781654738894962),(210,579424551788798115483334361226),(216,47688082829932397457944366957449158682),(217,5111558456324874640076766598873102),(218,123705595133968),(219,436943330585811472800078864689168600219663),(220,98967926169768),(221,9334894774494520754291),(222,1058470170803470504),(224,129206173704365),(225,1135036313881764015),(226,8744666513181148037259),(228,4612095881731566329887),(229,3288653839),(231,206716307021912),(232,3357676757270472679446),(234,2398346976348290105366),(236,581897711821168232914108964979),(240,16376283250),(241,2398328957001978265617),(242,747675611052908593),(243,95667175825457),(249,2271877479334687806636249575604240),(250,873804443132747949),(252,1040437628540108969),(258,1288112510515535901),(259,37783174906860529969782809),(260,100617462112370),(262,869297544567799922),(265,1058448728514576526),(266,100617327632498),(267,284745856294081232964065402906),(268,9150643533480057020530),(269,100617260753046),(270,950359589014364275),(271,1008923974879608944),(272,837769598262722675),(276,1013428126947156118),(277,106113140654108),(279,47756148939492753320370207),(280,71032915212461103364759598),(281,995413179554685074),(282,1040455772226838663),(283,2213875024314985824278),(285,134705007009907),(288,9187537021624724111406),(292,15033565265),(295,828762947891413043),(296,3357577669831192469526),(302,123617129618052973334986786),(306,9150625516331694743727),(310,1441218405574451217),(312,58639802157850232190361751),(313,833266547921461360),(315,309514329630111447007919161370),(322,37783211921946417352228890),(325,116561924391106),(326,6899906538517120073863),(327,977399330331181209),(329,581890458303198084178522620038),(339,581898317464849823625718743178),(342,67),(344,4464634540573453680695),(346,1117019716349132998),(353,19647258443769736931442730),(357,76171477279255118197964914),(358,873804443132747946),(359,1581239),(360,7785363769252576936051),(361,8265105198912536961055),(362,282280555275775397087943393298),(363,614088082036005331642054951046),(365,1121515618656944322),(366,107214867447922),(368,8523233532200489115763),(370,4464359791307088150553),(371,623996741871657929922768322674),(374,995415927595483293),(376,8338914727845095194738),(377,123158255575121),(382,118210990121095),(385,69521278376613707965841523),(389,123155973873745),(391,560806112226162714636802317919660936806425),(392,2515308503280075556285756197109812),(393,1049437680969285774),(394,1049459124130234482),(397,76170960693819724731908143),(399,1859698),(402,96723363845181756778397808),(404,98968060395688),(405,119860459298954),(406,1053962723422060682),(413,981871590655615111),(414,34155733486830477442940945),(429,8265105198911530410065),(430,3579082724898160951313),(432,4169401060404111015953),(438,12470512451469814947858),(440,6863017558367844589683),(442,120410819158130),(444,117112149532786),(445,56220806500687744691011666),(447,118211661160562),(448,120410684416114),(449,86446866914429972905386015),(450,8523382168583801094294),(451,981901281160478835),(453,8276139231400080858977336694308914),(455,1116998272919207993),(457,1135036313881665675),(459,6863013051470286495859),(463,75263749811297729922900116),(465,12618090910408166268998),(469,8523359623643334262918),(485,106394770402113081545195617),(486,869293696008708231),(487,1040427732599824519),(489,1121520016703504534),(492,842273747646120104),(494,74961924180240301053698183),(495,74961665925842512922214550),(501,6899906535768945041562),(502,120960977551507),(510,1040449724912812182),(512,123315045737123898500644930),(518,15705333875),(524,1135036313882042570),(528,37783396492999085485949016),(534,1008923974476439630),(538,1058442130840871051),(539,129208120270962),(540,968374535333167216),(541,15436898419),(543,711649014735487006),(544,36574249186331140179812377),(547,8634116675668878155891),(548,98967590625448),(549,1035948325248360595),(552,11437373169657520111647),(554,616567892599378012461369319538),(560,12987489698379715059800),(562,986399382491603098),(566,136355079848104),(574,1008923974476628057),(575,1022573837773095336522956595222),(577,13429734148749316948012),(580,1058458625931321514),(581,138554371571884),(582,107),(583,1917158),(588,1917102),(590,6899915544067912818842),(594,4612194978517769224241),(596,4464621025927824416824),(597,480377258981871113386402603142),(598,1121514516997365874),(599,1058472916428152946),(601,15385107038258567241778),(603,134705409581170),(604,124808731189362),(606,134155586650226),(607,134154512908402),(610,309521584070549423609721593878),(614,10884029392041627942946),(615,1139547609016713330),(616,1121520566325100658),(621,8523229028602338467990),(622,616562451916671906465533198450),(623,981902925864427635),(626,842272098110136459),(633,1117016967099867250),(644,6973711529761297465501),(646,127008760782983),(654,117570471175457090184601610),(655,11843201539279130345503),(656,14499438098204019736582),(657,14315123789751604543522),(658,14942159955973048975366),(659,15089733908562725388294),(660,98967590600871),(661,3449143),(662,3514655),(663,3547451),(664,13651153631026661179442),(665,6863013050369096867955),(672,869298644482121896),(673,3547423),(674,14499591230488700059682),(675,8080633280969596706963),(676,3187043),(677,3186983),(678,8670987648570161209459),(679,14647165200672710262850),(685,2892087),(687,2066283061724846407694),(689,3547447),(690,3383611),(691,2810171),(695,69823804974938738677637293),(700,3547457),(701,14942313105852063088706),(702,11843327642267988451354),(704,80273610948720),(705,15052993570294320398402),(706,29319845686888028321480733),(707,3383631),(709,3514715),(711,3383639),(712,13872496542762007986201),(714,3514711),(716,3383643),(717,3394610782210705539094),(718,3039579),(719,11437373169657520209951),(721,1540340479806816278),(725,3514721),(726,124806650757288),(728,1062974317032202355),(731,37783211917445566571151389),(732,1058470172011749515),(734,37783212025555599678210098),(735,3416435),(736,3449203),(737,1040432681274720302),(740,1032479775902164654429017956383),(743,1288077325875011598),(744,284755830743754298146871984154),(747,37783396492986988307562525),(748,3579082731498452017181),(750,37783396492990288788676637),(751,74962071826259831153877106),(753,3383667),(754,708177872841491411419981119575),(755,2031736),(756,819734300642762767),(757,230),(759,1022435325195247754),(762,1058472919582482546),(763,1134992875521056829),(765,11584848044704326213661),(766,1044962122311065646),(768,1040432130646196270),(769,842273746773524594),(771,10469908508),(774,130872677081342682534764566),(775,15436283928),(777,1040432130980995095),(788,981886980864598043),(792,136355079987377),(793,9150449851754554531870),(797,623978001565770236149292228686),(800,6973711525362110013470),(805,864790096045736000),(806,34759975013195857113899037),(808,80273610948686),(811,1117015867252408409),(816,1022417731398590602),(817,1139531116342124698),(820,15235137650),(822,1425454),(823,3383583),(824,129361814882671981649944602),(825,114860939934229745460019260),(828,96218878451851),(831,117269494288334069109948482),(834,1058448728716075162),(837,9150593984536695742522),(849,824254950418858126),(853,14497112150),(854,37783211917454912755327005),(857,8707921672960638025775),(858,940939013525403965817992208413),(861,34758794281953104282992662),(862,1040450275608092807),(863,3579082729848245289008),(864,1139535512979595432),(869,11843354666614263267366),(870,234),(872,1441187618913361963),(875,963853889651286094),(876,1294366),(877,8486466127797655748697),(879,6752183951195412414550),(882,1135026959375114318),(891,1135030266030686301),(893,4611951758295274070038),(898,1441218405574606903),(900,16644882552),(904,65893393987035604224016527),(908,2629919),(909,37783174906860530037088278),(910,13023797680640209903647),(911,1117015863091658841),(912,1288079525166702614),(913,9150422813657874776121),(915,3449209),(918,3247018815222519611406),(919,4464634536726706651192),(920,3579082731498452017178),(921,571996609764109550677930729494),(922,4612172457769041354800),(923,3579064711049407315982),(926,33853022344527157685223464),(927,3579064711049407315990),(928,1121530463204868153),(930,828762947018973298),(931,1058448728514674830),(933,981886983951990811),(934,981870488190722141),(935,864776897878794299),(936,1932106369059192849),(937,1040450275608043655),(938,6973711533059362496566),(939,990912325216264306),(940,1288079525166702606),(942,1044962120431624238),(943,7158178972145177116786),(944,968374535870169230),(945,11437526296992653131814),(946,93469629595694),(947,2629947),(948,1445688469694595114),(949,71031476267331519578947723),(950,1044962122311065775),(951,2398346971950243561486),(952,123616834470152191827386402),(953,69823804974937088873193587),(954,107214665932886),(955,36574286124867379909812249),(956,11584825526705987993615),(957,176478126571600),(958,1062978720179241074),(959,10588822941716789379103),(960,3579082731499056414746),(962,3416379),(964,3579082725450198777904),(965,14765744323),(966,3383607),(968,86871284777103),(969,1040432130980929551),(970,26297162157928486757777430),(971,2066283055127776673814),(972,3449175),(973,1292580927314640918),(974,3247018808625449877526),(975,1116998272918880313),(976,10588822942266880737311),(978,1040432131183337622),(981,3416445),(982,1572928),(983,8080642278820653785222),(984,106113409089560),(985,788217356300238987),(988,1062978718233223343),(989,1017933926604423282),(990,3416411),(993,1044962120432017454),(994,1040432130981970062),(995,8080637785666051260531),(996,15503745190),(997,2398328957551734079502),(999,864776895597092923),(1000,129206173802669),(1002,1445724207648047164),(1003,16643981391),(1004,571983612963129057768741756954),(1005,842273747041992818),(1007,9298275992726473170974),(1009,2398346977998698528794),(1011,129207784136843),(1012,1040432681274695731),(1013,1058448728581857422),(1014,11806479223652350386231),(1017,11585073225236054728730),(1018,14698438810),(1019,1135043453391888462),(1020,1693481561116835896),(1024,120410617782426),(1025,105565264421008),(1027,113643639274792352479641625),(1028,12618117929806504124441),(1030,119311374540934),(1032,68312278770055771986509938),(1033,277331515939597768003812868140),(1035,34759975017706603835285526),(1036,29319808829440772280672285),(1037,3579078226246335963158),(1038,1288077324264357913),(1039,1860019635412680746),(1040,124807925784691),(1041,3579064710499651502097),(1045,3579064714901121007638),(1046,3579064714900919279638),(1047,1288061931101593622),(1048,3579060201952221806617),(1050,12765709902292852490266),(1052,1288072926217814033),(1055,1058448726903808046),(1056,2066283061724846440470),(1057,3247018808627060531226),(1058,1585333595798102089),(1060,118761685926023),(1062,1585329197751697487),(1063,1288077325875011610),(1064,37781330205429360616488985),(1065,116010826260627),(1067,8523413677836462268531),(1068,1121523315976364201),(1069,1121520564311597170),(1071,127008760848519),(1072,1441218405574606873),(1074,11585118263981107462186),(1077,1277980),(1078,1288072926217846801),(1079,12765709898993713274909),(1080,120406858768467),(1082,8043753311868605218931),(1083,1121523315976626377),(1087,1139534962686836850),(1088,1058466873409265803),(1089,1058466873409249419),(1090,14905428604010761609222),(1091,127008761258150),(1093,1585335794821431325),(1094,1040450275608019079),(1095,6899902032168378056819),(1096,3579082725447916797974),(1098,86868935172111),(1100,972895729294139506),(1105,972895730300870791),(1106,4612172460518827057181),(1108,6863013045421294633075),(1110,1121523315238314134),(1111,71032730754029767500349595),(1112,1040450275608289415),(1113,1441220604597854264),(1115,1441220604597854256),(1116,6936818044912748806259),(1117,842273746773524627),(1118,1017933924591100018),(1120,130306826453197),(1121,111834013960417611940257874),(1122,8670987639222433071242),(1123,12953026672),(1124,517249969341432039186687935647780430217282),(1126,129205167022126),(1129,842266599142613106),(1130,3394610782210705539086),(1131,1585333595798167632),(1132,6863013045421898522739),(1133,11585046203638290464813),(1134,127006882013353),(1137,37783396492985339442855992),(1138,96722736412686121257410616),(1141,1058472920589443186),(1142,1058470171944280203),(1143,12214460470),(1144,1490998),(1146,37782510941179012280967216),(1148,869290946491195534),(1150,1010265462141132823407404638274),(1151,123615100291544634567647238),(1153,1441187618846318617),(1155,102816485294234),(1157,7158178974346951868550),(1158,1040428282691068039),(1159,29319808829436374502596625),(1160,1058449279075868826),(1162,1585335794821455960),(1164,8670987648018593210506),(1165,1040428282691272873),(1172,9298023808193931911324),(1173,873796744135131270),(1174,8338874179505261527154),(1175,1035946125889290374),(1176,9150296712868308394014),(1177,1017933926738837618),(1178,6899902034917157068915),(1179,1134973634403524720),(1180,1040432681274695830),(1181,7158124910807975280774),(1183,138554371711148),(1185,1523770),(1186,129204025663563),(1187,11437499272096421175334),(1189,1445686270402904102),(1191,37783396492986988307603485),(1192,1117019716348928135),(1193,963870386017198219),(1196,9150625516330956480680),(1197,129207784546474),(1198,12617969311018801094687),(1199,837756402579128347),(1200,837756402579406875),(1201,1835104),(1202,64684246675837116960096270),(1204,1058448728111824942),(1206,1589834447854518322),(1207,1121523313090437255),(1208,12282355879),(1210,1040455773099180166),(1211,1058472919313989746),(1212,1058473471284396146),(1214,101716571013289),(1215,10588867995857488306198),(1217,6862977020473640075402),(1219,1139539913509036205),(1222,1121524412870746278),(1223,123314123386405015691821122),(1224,86446239720618525666967639),(1226,37782289463144991978414102),(1227,1040455770549117063),(1228,96768768532615),(1229,96722588838731328396992572),(1230,945830146903646297),(1231,129758144512139),(1232,136355079987368),(1233,15638143161),(1234,1017933924456882290),(1235,1121523315976298665),(1239,1121524412602171542),(1240,101167351849095),(1243,9298167934925336166493),(1244,864793393506418749),(1246,1117019716348870822),(1247,8707921672960638042284),(1248,6863013050369298194547),(1250,1135036313881641130),(1251,837732760126152755),(1253,6494042135150621548688),(1254,6715326496793754263686),(1255,711653962940539014),(1259,8671010148973494280327),(1260,8523238035801190350995),(1261,69823841746828046554751146),(1262,9150625516330956423214),(1263,1499200),(1264,8523220017004298854539),(1265,1044962121572728967),(1267,1245208),(1268,1058472917166080071),(1269,67705675465907278910275598),(1270,1040432681274720431),(1271,66195846802871445708161179),(1273,8523364137141049614495),(1274,11437499272096421175318),(1275,1121521114201645228),(1276,846779546028318867),(1278,98967590600782),(1282,819738702582046743),(1283,7932973744041330139274),(1284,1288072927291629590),(1285,83566574952471),(1286,118761685672083),(1287,93469830922286),(1289,122408351372412926619615298),(1290,1753174),(1292,1040432681274515591),(1293,6863017558368784269427),(1295,1040455773099180175),(1296,6863017558368448749683),(1301,1425487),(1302,5276061572045281157142),(1303,1445717609303179281),(1304,96768164479022),(1305,7158129427602614665262),(1306,96768433111086),(1308,1441187618577784849),(1309,3209985700644520189978),(1310,842268248410013742),(1311,1585320401054588943),(1312,436896997912944662),(1313,1585333595798208599),(1314,15033172047),(1315,1121523314097250473),(1316,1040455771018895529),(1317,96722736412686113875361838),(1318,1040432681274695703),(1319,47),(1320,1917007),(1321,174),(1322,1062978719373934731),(1323,7158165463545855164550),(1324,1058448728715903022),(1325,981870488190181403),(1327,986374640459890766),(1328,113643491624268673533354039),(1330,94905288935630121780789279),(1331,986395533261389980),(1332,11437733490063571353655),(1333,29319808829440770670043161),(1334,1116976276981882958),(1335,1134992875521319005),(1336,427413762655321143917864083924467887513646),(1338,1040432681274704047),(1339,1040432681274703918),(1340,2064508),(1343,9799024774),(1344,1414228700761129019),(1346,9298217465724473000070),(1348,945838393240854617),(1350,626456299680560257235109888134),(1351,86321931354128),(1353,123705729073176),(1354,69823362077433436214272115),(1357,74961924229789240857280646),(1358,842260551895662704),(1362,1785946),(1363,16912449615),(1367,856730677555863145197710762062),(1368,1044962121572802695),(1369,1040455773166362759),(1370,71032767692543465094471831),(1375,34759827313132582266462237),(1376,1400667868462891030),(1377,1058448727910498350),(1379,1116998272918601785),(1380,123705594855448),(1381,123708010774552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b611f80910159 0x1a0a06dc5110e29 0x2a7434780ad0212 0x3f4035807500f6) (w 0x1b74067862b01e6 0x2640458611000a 0xf840b0828680d7 0x230c0f681e9063a)) (q (w 0x178c48182c906aa 0x16942bc852f0b0e 0x1bcc12484290b5e 0x1b3c16786a10df2) (w 0x2b62f9866d0292 0x144431585d70e29 0x2b41e981230e26 0x18c1db82f50eda))) (q (q (w 0xed412c89a30096 0x52449c87610762 0x19b4100807b00fe 0x293c2f5848d0212) (w 0x22c30880810dd2 0x1ee03580af0132 0x26e413080d1042d 0x4bc09186a10c56)) (q (w 0x184404086e90d1e 0x2c00a80990116 0x19b403d868300d6 0xa9446340ad949e) (w 0x1d3406880c31372 0x30e34786e90c56 0x33e1fd877b1165 0x28e400f81e90999)))) (q (q (q (w 0x16bc2bc85630592 0x1c7c3978429098e 0x33c38a850f0e26 0x1a842f9824904c2) (w 0x1bcc0618121023e 0x543478203015a 0x1b3c527849b0cda 0x1ba437c865f0016)) (q (w 0x26404586110102 0x5603d868300d6 0x1ae38287190b9d 0x214203dc0cd0bd5) (w 0x1ea045c68f0c52 0x1c432140ad8102 0x19c429681b5002a 0xb3c350800b0872))) (q (q (w 0x20400a86430c52 0x4d44c840718d1e 0x190c31486710a5a 0x1a3c1508081002a) (w 0x1c436e82cf0d42 0xb3c350868f0542 0x15c436881608187 0xe4239826b04d2)) (q (w 0x7540e886110cde 0x21c04e810f04a2 0x1c436e83690186 0xa840e480ad0df2) (w 0x1a3c00a86430c52 0x20437482cf0d42 0x145426287128073 0x1ba4043809d0c22))))) (q (q (q (q (w 0x2b404082cf0d42 0xadc24e829680e3 0x126414988bb04a6 0x8440708013000a) (w 0xe405e80710187 0x1b7421c80c280e3 0x2c01c80bd00e2 0x140708a8c8073)) (q (w 0x35a038c00b0026 0x190c33681e7009e 0xe601c80da809f 0x30e50686850d99) (w 0x30a066c3830cd9 0x10c438a808b01c2 0x78c33680810a22 0x4e4350861104c2))) (q (q (w 0xe434181351416 0x5432181370be6 0x1a3c31486ba8117 0x190c41c86ce8187) (w 0x103422f40ed802a 0x2394247816305ea 0x1e642b884510752 0x3b429f866f0a56)) (q (w 0x30c0f1866d0026 0x4dc2f9826106d2 0x1a0c50581390d42 0x5432180ad0072) (w 0x4d430880810dd2 0x184201cc08b0dba 0x1ee4385408b827e 0x3b618b848108e2)))) (q (q (q (w 0x3ce49b85150e25 0xf9c34780ed09f2 0x144438a83ff0d6a 0x1ef43c2862b0dd2) (w 0x296c087853d0f56 0x5432180810072 0x4f450540ed94a6 0x3f600a864301da)) (q (w 0xec41b2886f01b5 0x17cc436853d0f7a 0x18ac37486cf01fa 0x21c040803914b6) (w 0x282c04b86dd07aa 0x3b600a864301da 0x2f4029831b0cd9 0x1a84040864314b6))) (q (q (w 0x24ba029c015059e 0x22cc3ec825910a6 0x6cc44a81b70cda 0x190c52d865f000a) (w 0xb3c35085f7002a 0x204374871507fe 0x125c00584390c56 0xe4029868f0d9e)) (q (w 0x1ab2029c0ed0d06 0x14c36e836901e6 0x190c31586e90e2a 0x1a0c16786a10102) (w 0x144400a803901da 0x14e04b81d48073 0x14a01cc0390159 0x14e35086830f3e)))))) (q (q (q (q (q (w 0x16c01687790d1d 0x4442f587a50cda 0xb142b8866f0aca 0x1a8410a825304b2) (w 0x27400a8643059e 0x1a84098804e815b 0x1d1412c8015059e 0x13e04e82150436)) (q (w 0x61405e866900b9 0x274056804f1372 0xb3c00a80810016 0x1b7423e8a6a809f) (w 0xf7a02ec6110de6 0x16341b68389095a 0x4441f380350112 0x16bc2d285430b32))) (q (q (w 0xedc230881b0f02 0xe841bf80b11132 0x1b4315874d00ba 0x190c04086e90cbe) (w 0x184401c86f3002a 0x1e9424c4035809e 0x12b41ef85eb11d6 0x8541bf80b11132)) (q (w 0xc4202ec04f0072 0x164441884e90612 0x1c9c37c871304de 0x169448a84250a7e) (w 0x143c36e881d0cde 0x1c54038868f1206 0x19bc2b885a5122a 0x17436e847d103a)))) (q (q (q (w 0x1a840278611006a 0x190c04086e9059e 0xd601c86f3002a 0xfec027c50f0e29) (w 0x5440a5405d8dd2 0x11c42dd85c70906 0x20d419888c90af6 0xeec1dc850f0e2a)) (q (w 0x169402e84251122 0x14f433787bd0f56 0x1bcc37486f9109e 0xab427086dd012e) (w 0xd434180390102 0xc4202ec0150c86 0x139c2128915044a 0x19bc18387270b4a))) (q (q (w 0x210c39f8a3b0a7e 0x8aa038c097109e 0x1bcc02e86571032 0x1a0c04086e90072) (w 0x5432186dd006a 0x1be43cf80708113 0x1c204ec7130d06 0x274044861104ce)) (q (w 0x1b7402e87130cae 0x190c04086e90df2 0x1a0c01c86f3002a 0xc34188405d806a) (w 0x13a42128915044a 0x19bc39385a509ce 0x43c39f88410a7e 0x8b4141868e80e3))))) (q (q (q (q (w 0x12fc18882010ebe 0x13a421484c3061a 0x1e1439385a509ce 0x1429e853f0cde) (w 0xdfc37c800b0026 0x1bcc1fd871300ba 0x22604086e90072 0x162402a804d06c5)) (q (w 0xfdc33f854f0a3a 0x2114367409d855a 0x1be432f8429013a 0x78204ec32f0dd2) (w 0x16a439384e70986 0xa3c0448111013a 0xdfc04383b10026 0x1c4c038808d0c22))) (q (q (w 0x20437480390de6 0x1a0c00a86430df2 0x1b3a044c05d006a 0x5432186e90e62) (w 0x27604080390de6 0x2243cf82670f61 0x1bcc040809d0e9a 0xd438986830072)) (q (w 0x27604f83b08113 0xe404483b70e3e 0xf9a044c05d06fe 0x14f416a87bd0662) (w 0xfec087859b1122 0x184438a83c50792 0x21c03b809f099e 0x1be403683b70762)))) (q (q (q (w 0x1bcc00a86430dd2 0x1741bf83a10072 0x13a036c0890102 0x43c33785a5122a) (w 0xf6c04e404f811a 0x224036804f0c22 0xd4341805d06fe 0x5432180810dd2)) (q (w 0x149201ac0390de6 0xab4293404f855a 0x1b6156857a80bb 0x1482044c2ad0b05) (w 0xab447f40ad855a 0x2f615688128163 0x1002076c2ad1425 0xab401940f3855a))) (q (q (w 0x3f6156851c8067 0x2080c2ad131d 0xab447e4001855a 0x42615681b0820f) (w 0xc3a096c2ad0cfd 0x3bc255412f855a 0x17ac0cd86cc827b 0x2ee00580ba8283)) (q (w 0x6620a4c0b30519 0xb3c16b414b82be 0x4f6001813c82a3 0x213a05fc043017d) (w 0x11920b0c0970f36 0x824006418581ce 0x260c351853304ae 0x66e4bb85ea8333))))))) (q (q (q (q (q (q (w 0x22a20d7c02702de 0x6bc002802302de 0x31c0ae86d88047 0x6fc0e182950876) (w 0x19c4be80070a22 0x1841678803004a 0x5bc011819d03ae 0xc0cc40079362)) (q (w 0xe0b780070e8e 0x1a4430685d5100d 0x17fc34985150e46 0x8e50a816f0c6a) (w 0x1f1c384847708bd 0x21c08780c70dd6 0xd9420883ee804b 0x201c40485e50c5e))) (q (q (w 0x126c22f86da82bb 0xa84302847711c6 0x57430486150f8e 0x43c41780c7004a) (w 0x57650a80870e42 0x17e432288070c8d 0x1c9c28a8a1502ba 0x15c42ba866f0b1e)) (q (w 0x8c01580050592 0x2e405381db03be 0x77400180870166 0x5760b780070e8e) (w 0x9bc10089ed0c1d 0x19bc2b280250502 0xa8445b82510ae2 0x9612c8087031e)))) (q (q (q (w 0x9430a826f0e2d 0x8c0ae85151262 0x29c01581dd000a 0xc04380b30172) (w 0x1c3a381db03be 0x66c28889df02de 0xe001816f0056 0x1e14080370505)) (q (w 0x2584011c57d058d 0x9634786a11372 0x67c0e0804903fd 0x98404680c2806f) (w 0x9dc1e989628093 0x1741f4838b06ca 0x80c24d805506a2 0x24c04381110032))) (q (q (w 0x197c0d486cf021e 0x15a42e0858b0dd2 0x1e7c4278a150e0a 0xb1412d82bf047e) (w 0x15ac29685650ae2 0x18a434780230fe6 0x7cc02680fc8033 0x97c12d80190a46)) (q (w 0x44408782c5039a 0x15ac2b2852d0ae2 0x197c37c87f30046 0x109200cc6290d1e) (w 0x163c2d583a510e2 0x181202ac5710aee 0x17b205cc6d304ce 0x10dc49640c380c6))))) (q (q (q (q (w 0x3e607c87f482bb 0x5be3c5841b14cd 0x24320ccc19f14a9 0xf740ed419b83fa) (w 0x19c17f88a309de 0x2bc023419d9562 0x714283893e808f 0x66419380f100ca)) (q (w 0x5cc0ce41a99102 0x67602381a914fe 0x5520d7c4ef0c61 0x1a0a0aac7f70922) (w 0x1cc434b41b1938e 0x1b920dac2a101b2 0x6de55283fb154e 0xb920e2c4db1271))) (q (q (w 0x1d9c38241cd8406 0x3f409641d58fe6 0x5d417f845e81fb 0x78626f8028825b) (w 0x25da0f1c94f0c0d 0xa2a0f3c10b075a 0xc8c23241e985f6 0xf942ce853083fb)) (q (w 0x7740c481b88417 0xe453f418983b6 0xc1c21440398922 0x10140798101074e) (w 0x173c00d824681e7 0x40604b866f0f1a 0x19b20edc203048d 0x64c33641dd83ea)))) (q (q (q (w 0x7441a781608327 0x1bac369836901b2 0x746523866c82c3 0x73a0fac9510cd9) (w 0x36429f80710e4e 0x58c4f440718e42 0x846109866c841f 0x25fc38e8a3f0225)) (q (w 0x8562b7866c8427 0x85e0b2804f0aa5 0x27d410dc2c114e1 0x84e04b82128447) (w 0x8c2b881010161 0xa841018771116e 0x8ae42b8958844b 0x22da116c0ff0dd1))) (q (q (w 0x15e42b1852f0446 0x4e0098a7e8447 0x16020edc09703b5 0x24009402f805e) (w 0x18cc25486428013 0x1a42009c6370c8a 0x24e20b0c09702c2 0x172429e42398312)) (q (w 0x9f405142438542 0x94613e8a748147 0x1b4a129c09711e1 0x20b212bc84d1486) (w 0x3c0044269877a 0x3e3d085ce8013 0x8e20e7c1cf0dfd 0x12c11cc171038a)))))) (q (q (q (q (q (w 0x21c3ec426b810e 0x8e43c888a884ef 0x2ac1688a8884f3 0x299412c87e88157) (w 0x1c8429e8785132a 0x9de06c82a104ee 0x21c04b810b1429 0x19ec3f686d48513)) (q (w 0xa3634b86890da6 0xa3e36980ab14d9 0x7260e482770cd9 0x138a13bc0870389) (w 0x2ac38f42938e4e 0x1f5c24885f3121e 0x195c48740ab82e2 0x28aa156c4910be6))) (q (q (w 0x1cda055c2ad0156 0x5c4147873f04d6 0x644309882a84d7 0x28542198369077a) (w 0x293c336826b04ca 0x92406c80ab0da6 0x2ac35486cd08de 0x2ad43e240ab92c6)) (q (w 0x5b406b426b8472 0xa7412c8a89108a 0x24e416887270b4a 0x10e429f866f0fb2) (w 0x9ac025805f0eb2 0x10340b880d9089e 0x9cc526416d8cbe 0x2a5432b821f105a)))) (q (q (q (w 0x1244389816d142a 0x28ac08681710456 0x9642f7893882db 0xa3c13584a900be) (w 0x9ce20681710da6 0xef40c88613102d 0x12341398a1506d2 0x1b3c0e3822b0866)) (q (w 0x258c0b68a530da6 0x2ae4a18aa50156 0x35c1e381ed0e79 0xfe454780511046) (w 0xa7414d873107ee 0x1240ea86110e9e 0x1f5c06c86830f3e 0x13407e416d8922))) (q (q (w 0x17b40f880d7067a 0x18143e783c70262 0x7340ea84a91082 0x1b4c33d8ac70406) (w 0x5b436786c70c9e 0x258c055894301b2 0x124406d404d954a 0x144436a40ab8392)) (q (w 0x1344a180ab0392 0x184409a874e8157 0x364341804903aa 0x124402680ab1286) (w 0x2b243e740498fae 0x1b4c33d81d5039a 0x2ac4a180d90092 0x1263d68aa5009a))))) (q (q (q (q (w 0x136336831f04c9 0x58c0f340ab893e 0x57403887970cae 0x1a0c3cf86cd0512) (w 0x1ae436786f30156 0xd438986e90d1e 0x12403d80490c52 0x1c611c866c806b)) (q (w 0x1aa4026c4930099 0x124401a40ab8922 0xeb40b1897681b7 0xa2408588110f2e) (w 0x28541db86cd063e 0x19ec56380ff0952 0x36c3a586d30d8a 0x12401a80ab021a))) (q (q (w 0x177a01ac04900f6 0x2852024c1710f92 0xd43d640ab81fe 0x36e0b88278806b) (w 0x3f61ab8405084d 0x1641ac82f906a9 0x51c2d9804f01da 0xfc41b28317096a)) (q (w 0x4c623783f507de 0xe340d683590179 0x1afc27e8735084e 0x16ac14080fd0262) (w 0x15942c385e30f56 0x15dc06380d501a6 0x22dc01185710ae6 0x2f6150820308de)))) (q (q (q (w 0x4c644182a708c9 0x294a09ac2fb05da 0x16040bc82d31382 0x31c4b0841b1106) (w 0xd4040810d02de 0x295c50c861082db 0x964137841b1106 0x15c416382c90e9e)) (q (w 0x22a4043810f0cde 0x5b424f866d02e2 0x204086816f1286 0x266453f416d806a) (w 0x19b40b888a9007a 0x2040b681df093e 0x5b63eb8491006a 0xbfc1db87f908b9))) (q (q (w 0x167c0438a15111a 0x1e34393817313ea 0x15c42ba85810cda 0xb2420d8883149e) (w 0x96040810d004a 0x158c3b18a4f02f5 0x154c0a384b50b8a 0x5c058804f0b6a)) (q (w 0x106c44183650b02 0x35406989610cc6 0x197c237810d018e 0x5a42f940178102) (w 0x11741db89a11046 0x16040b982ff111a 0x2854043841b1106 0x28ec420866d0e9e)))))))) (q (q (q (q (q (q (q (w 0x77c00b849f03aa 0x6c4341879f004a 0x113c3eb80350102 0x5a64a1816d0922) (w 0xdc452b89c10c09 0x28520b6c25904de 0x5e636983bd051e 0x5b450d8a210ed5)) (q (w 0x5c40bc84a904b2 0x4c20bcc6d30d9e 0x22341fe841b14be 0x17ec0b180870c46) (w 0x1e342b2894713ea 0x267452f417b8406 0x16fc25a836507de 0x152c0a3801f0aba))) (q (q (w 0x1f3c291841b0a92 0x1c140f581ef0536 0xedc0bd85710592 0x80c07f84a9142a) (w 0x19b40bc867b158e 0x1b1c32786d3149e 0x4340b781690d9e 0x250c01a846f089e)) (q (w 0x8ac33641698a36 0x5a60b4896282df 0x5ee0b4804914a5 0x285412982690fad) (w 0x10dc01a817b05e2 0x1f8a0c8ca4502d2 0x1f9c18a41ad818e 0x24cc126892b12f2)))) (q (q (q (w 0xa621b810b0052 0x5ec33d82f10155 0x64436986c50d9e 0x2ae01a8169086e) (w 0x1eb20b4c0970e35 0x1e4c14240ab8156 0x12440aa81b30e2a 0x324086849f0cda)) (q (w 0x1f544cd417b90d6 0x5ec36787f70daa 0xfd4208840f01ba 0x1044f0417b806a) (w 0x294c1158003029e 0x250c0bd83f107da 0x2ac08680f908de 0xc01c4041806a))) (q (q (w 0x10419380ab14a6 0x9dc4fe417b806a 0x77c1cb81f70f96 0x1f140eb804b0f22) (w 0xc23b816d029e 0x294c086822b02e2 0x179c020832702f6 0x43401a80ab01f2)) (q (w 0x3240ea88f08007 0x1044207886b01ba 0x7544774041806a 0x5b643580dd0192) (w 0x2a120bdc71b154d 0xf5417f83b106fa 0x5ec0438a0b0452 0x5b4478888304c6))))) (q (q (q (q (w 0x43401a80ab01f2 0xac425084fa82db 0x1b542b982a10f56 0x1b3c33d828d0fee) (w 0x250c020851102da 0x10600185e70156 0x28ec24880170049 0x250c47782630406)) (q (w 0x113c2f38041142a 0x17b200bc0350006 0x15c4164813703e2 0x2afc4fa86230f1a) (w 0x1b3c33d8ac7012e 0x10450a8943002e 0x5ea00bc0ab0006 0x96478809704c6))) (q (q (w 0x19ec56381690da9 0x28544a18017004a 0xe00185e70082 0x102c20c82330595) (w 0x56c4df4017886e 0x5d444389bd0346 0xa44628a850642 0x16e42ef8437117a)) (q (w 0xa445e8511002e 0x43401a80ab01f2 0x572012c003086e 0x10dc3dd8375095e) (w 0x12444b080528053 0x168a020c10d01ba 0x5cc2b889770b1e 0x293c248866d064a)))) (q (q (q (w 0x5c0208883150a 0x144416583650702 0xbc450a82530052 0x3e40018025086e) (w 0x5e055810d006a 0x163c228820f0751 0x2b1c14685710f1a 0xb2c1b280170cf6)) (q (w 0x285412980290a22 0xc21b802505e2 0xe3d680350156 0x5e52182570e25) (w 0x39c1f781fd0341 0x1f640848204804b 0xd615080c90812 0x211404483c3020d))) (q (q (w 0xdc452b404181fa 0x22140ed408982e2 0x3543c68101009e 0x80c16380230ae2) (w 0x63c0638236809f 0x32600186cc8157 0x19b207cc55b0489 0x19b2053c0a70a66)) (q (w 0x27c041406180c2 0x32606485ea8107 0x3f61f3894509fd 0x200c02581151435) (w 0x21c4e5826b03be 0x4340b880db0eda 0x404206876c8203 0x41e12782828203)))))) (q (q (q (q (q (w 0x5fa084c17513c5 0x6ca08ac3f505da 0x41a09bc96114de 0x44429e878509ea) (w 0xbc21c80c71162 0x45409b80250262 0xa84233846f021a 0x9ac33640258e2a)) (q (w 0x114c012804b00b6 0xbe20c83f0804b 0x4b454283270fce 0x286a012c081004a) (w 0x45c27880890ed6 0x17c135410788d2 0x17e08b876d0b02 0x13dc33784c3025d))) (q (q (w 0x1174043824b1412 0xbb41eb82fb115a 0x40208ac46f07ea 0xc1408a405f80be) (w 0x184409b8883030a 0x17c336818b00b6 0x1be438a8581064e 0x424237810d0102)) (q (w 0x4c44af405b8192 0xd4336405f818e 0x25dc01589ae806b 0x143c542817512f2) (w 0x22f442d81bd064e 0x7f2015c43710b2 0x9ec510410181ce 0x24b425783ee8213)))) (q (q (q (w 0x5f40a18216822b 0x4be09c895e825b 0xec41d9836f03d1 0x4de09980b88263) (w 0x27d4069812d048d 0x1b4442412d8406 0xd9c18380210672 0x73c1d38429084a)) (q (w 0xb3c478406d8e5a 0x76c0be806c8273 0x1c9c29587990b4a 0x173c2af853f0cde) (w 0x1582036c203012e 0x35409680010ea2 0x2b04123400181a6 0x181200dc01b003a))) (q (q (w 0x40e6873f05e6 0x434117864f0d9e 0x113c036801b083e 0x293c2f380970406) (w 0x41de85e68003 0x84a000ca150272 0x434486750d16 0x650a82cf083e)) (q (w 0x4fc302812f0399 0x43424f86d30d8a 0x89c0d58544803b 0x2b406a8007050e) (w 0x840be81650aa2 0x73c0ed83a70286 0x1e14393852b0f32 0x157c29e853f06d6))))) (q (q (q (q (w 0x80c04b85cf0e5a 0xfbc208895e800f 0x25741d3836506a6 0x35409685610b2a) (w 0x80c00d810d018e 0x4fc05c401b812e 0x6c3ce884106a6 0x6e0038203012e)) (q (w 0x11042f8813b0c15 0x1b1437a835300a2 0x1e00e80070036 0x6e38983c10115) (w 0x124436983c11595 0x4e400389630036 0x14643464007942a 0x62278001000e))) (q (q (w 0x23b44a884f314fd 0x1b34527831f0cda 0x129c149853e800f 0x6e08689eb0222) (w 0x175447c856314d1 0x107c39784e70492 0x38c0398082803b 0x4cc435402186fa)) (q (w 0x144c36a86050bba 0x23c404685e7000e 0x51c4b64051859e 0x1602020c5b50082) (w 0x208c01885f30336 0x1c5402080b100ba 0x124432f80810df2 0x113c049809500a2)))) (q (q (q (w 0x19b42898155091a 0xb3c4788203149e 0x1942018c5e7000e 0x2e402f802105fa) (w 0x179c086855f0036 0x6e36688830d9e 0x6c02581370039 0x1774210886b07ea)) (q (w 0x144c0aa86cf0daa 0x80c0008a4f0cda 0x179c00382cf11e2 0x13ea00dc031083e) (w 0x1e143d582a311b6 0x44c2af853d04ba 0xd34058873e803b 0x1c54020801d00b2))) (q (q (w 0x6c248865f0df2 0x123422785e70062 0x23c4101851302aa 0x40200dc007059e) (w 0x22340988a7f05d2 0x194200ec3a10d56 0x8400e80bb0152 0x1b54536803310d6)) (q (w 0x144c08686c70c9e 0xedc16788f10406 0x2ec05485808043 0x1c7c019886b003a) (w 0x197c04086f90e2a 0x6c1db80210922 0x4289841f0406 0xb3c478810d000e))))))) (q (q (q (q (q (q (w 0x14644b140019286 0x1b52000c001000f 0x6dc39886cf0842 0x2a9406c85e70a26) (w 0xef40b0401b8002 0x194405d81e2803b 0xd941d88849013e 0x1b3c36a8a6d0416)) (q (w 0x144c0db87310da6 0x6c1db801d142a 0x4e408680d90406 0x6e4a18001154a) (w 0x16bc2a18187109d 0x2a141738a15002e 0x6dc4a882dd0726 0x19b408686cd063e))) (q (q (w 0x6c09c8513149e 0xad2000c001059e 0x5e16f82e305b2 0x258a000c001000d) (w 0x145c000400780f6 0x67433640018bd6 0x1f1a00eca4f0037 0x2e00580f1064e)) (q (w 0x1b62010c37d0139 0x124438f40318002 0x99c30a403394da 0xcc2f3872f0bba) (w 0x250c28b815510d6 0x92409081270a26 0xc64b180310256 0x2440b180b901f1)))) (q (q (q (w 0x28544ba83cb13ce 0x2544542809b09e6 0x1244249866d0726 0x2a0425e4041886e) (w 0x16bc261877d0a5e 0x229444587770902 0x29bc38f8713054a 0x10434786110e2a)) (q (w 0xb74124886b086e 0x49c09581210bd6 0xc400082cf0db2 0x1b344b185170a26) (w 0xc60a78a9a8003 0x19b2020c1670cd9 0x65c3364051833e 0x1760b9866c80b3))) (q (q (w 0x19b202fc0670cd9 0x194336406782e2 0x18e031866c80cb 0x19b2036c1d30cd9) (w 0x7ec336407382d6 0x20e0fb866c80f7 0x19b2045c1950cd9 0x71c457408d886a)) (q (w 0x25649d866c8127 0x19b204ec9350cd9 0x246c336409f879a 0x2b64be866c8153) (w 0x19b2058c9190cd9 0x27cc336403d807a 0x2ee4fc866c8173 0x19b206ac9ef0cd9))))) (q (q (q (q (w 0x19e433640f1859a 0x4063d9866c81f3 0x19b2086c8ed0cd9 0x269c33641218726) (w 0x4ae559866c824f 0x19b2096cab10cd9 0x2444336400d801a 0x4ce272866c825f)) (q (w 0x19b209bca950cd9 0x261c336413b8a12 0x50e138866c827f 0x19b20a3c7eb0cd9) (w 0x8d433640a18142 0x5862a0866c82b7 0x19b20b2c9970cd9 0x69433641678ee6))) (q (q (w 0x4f609e866c82d3 0x19b20b5c1c30cd9 0x275c33641498292 0x5c64ec866c82db) (w 0x19b20b9c9db0cd9 0x2d4336417592e2 0x5ee189866c816b 0x19b20bec3cf0cd9)) (q (w 0x2fc33640438086 0x5fe0ec866c817f 0x19b2047c08f0cd9 0x28c33641418282) (w 0x6160d4866c8147 0x19b20c3c1890cd9 0x664336418983f2 0x6460e2866c8317)))) (q (q (q (w 0x19b201bc0370cd9 0x94433640c38186 0x41e083866c832b 0x19b206dc0db0cd9) (w 0x272c33641098212 0x226044866c832f 0x19b20bcc1790cd9 0x1243364117822e)) (q (w 0x146400081388093 0x8e25280228003 0x173c0ed81cb116d 0x1594296852b0ae2) (w 0x1c6a09cc56b0ad2 0xb120ccc2610122 0xef4009419b8a3e 0x1baa009c6450c7e))) (q (q (w 0x1b620cec6e1045a 0x67e00085eb0006 0x17c09681af1461 0x61401886bd00ba) (w 0xcc4b14047808e 0x7c14e84cc8067 0x15e42b1826d10c2 0x16bc32f85f30c22)) (q (w 0x10a42548445098e 0xe3c01985e70e5e 0x8fc08f8249023a 0x7e4b18203089e) (w 0xa7c068c0d103a9 0x2a9400f85e710d6 0x250c0cf80470f5a 0x281200fc5eb0002)))))) (q (q (q (q (q (w 0x20423f85810142 0x235c07f872f0b4a 0x258c2f38263077a 0x4c06f811f0492) (w 0x17ac001823f0f5a 0x21c08d40a18002 0x754060805f018e 0x2043a7862b0b02)) (q (w 0x258c2f3826301fe 0x1eb4009800b0142 0xc11f8943142a 0x602050c0010bd6) (w 0xe8c530829d05ee 0x163c39387050592 0x16942d484c70af2 0x92446b872f0b5e))) (q (q (w 0x3fc32f86cf023e 0x258c2f38263077a 0x2840ce8013089e 0xc4a18a150f5a) (w 0x4e11f85eb0002 0x179c1de80ff06f5 0x6741b4801312c6 0x450a87ad0142)) (q (w 0x4c00b801e8027 0x253c53c40138bd6 0x48c4358aa50bce 0x67c02385111286) (w 0x7e00985eb002e 0x188c06080911525 0x63c3b4404784c6 0xe43a7817d0e0a)))) (q (q (q (w 0x48c2f380470922 0x2e1018a150016 0x12443a780d10c55 0x48c2f38aa5008e) (w 0x67c4a187ad0016 0x285400980010bd6 0x77c161400b803e 0x4e3b28a31031e)) (q (w 0x254a005ca4f0015 0x1f9c0ff8101024a 0x21fc03f814d02ee 0x25d403985290432) (w 0x7e21b81f5027e 0x21c21b80330e65 0x5741d680a5071e 0x400186d90136))) (q (q (w 0x17ac005810b047e 0x1b64288801f0bce 0x17ac16e80010006 0xe527800b047e) (w 0x146c01884f30089 0x293c21b812103ea 0x17ac005823f05ba 0x143c001c0010006)) (q (w 0x151c248863a8017 0x2a145038079015e 0xb6c095828b0262 0xea200fc00910ee) (w 0xa6417a82810ace 0x8f4286823106ca 0x2141108a85073e 0x13ac278828b0a8e))))) (q (q (q (q (w 0xfba019c00908ce 0x2543ca80e306ca 0x58c036805d05ea 0xca01cc45b08b2) (w 0x2c11f803909de 0x63c00185eb0012 0x219434b40338406 0x2042ae84910f0a)) (q (w 0x56c0b18a8503b6 0x21ac01982ed110e 0x2400080970df6 0x250c1018a79031e) (w 0xd6a019c00b0bd6 0x16ac44584270616 0x21ac14084090ad6 0x1eb201cc00101ba))) (q (q (w 0xe408e89e70332 0x63c00080330db2 0x258c11f801f142a 0xc4a1820314f2) (w 0x49c224800b0bd6 0x122c3598479133e 0x17ac0058003138a 0x24c0958a7e803f)) (q (w 0xbc20c83ed0fce 0x17ac00f83210a9a 0x1d4c0a7401f8016 0x81c4f380338042) (w 0x250c00d86d90f5a 0x7c000818b14f2 0xc16d800b0916 0x11652785eb0012)))) (q (q (q (w 0x86c37c84910d8d 0x97c0a280d3009e 0x4e40cd82810fe6 0x11e150820308de) (w 0x12940be80151509 0x924204818f0b0a 0x474092886b0072 0x11c36c819913ce)) (q (w 0x250c3d682030542 0x40c5896314f2 0x17ac004800b089e 0x11e5278039942a) (w 0x116005848b008a 0x81c4f383db0065 0x29e44a187ad0db2 0x17ac00180010036))) (q (q (w 0x7c0c580470016 0x80c15085d08067 0x31c53c89430f5a 0x23041a3836507e2) (w 0x10cc00580010066 0x293c0228321003e 0x6406c8022803f 0x1eb436c81b7036a)) (q (w 0x4552896314f2 0x66005894308de 0x4c16281631295 0x49403189e704c2) (w 0x14bc37c821a8027 0x33c47a85af094a 0xa840098249084e 0x2a944b18a79036e))))))))) (q (q (q (q (q (q (q (w 0x250c00c82030f5a 0x4e005846f0002 0x1d0200cca4f003e 0x65c261871b08a6) (w 0x4c42de80f9010e 0x10cc0e084890902 0x55c08683270316 0x279c1ed80210ea6)) (q (w 0x16400d86d9040e 0x1eb415082030012 0x644a18a79149e 0x42f580030016) (w 0x178407986728037 0x88c11285970b5e 0x25c24886c70c9e 0x80c150819b04b6))) (q (q (w 0x7cc076835c803f 0x1b3c05e81531482 0x97c00f865f0df2 0x11bc04b819b04b6) (w 0x229200fc2a10406 0x49443584810492 0x7c36c811d0072 0x28540cc81a713ce)) (q (w 0x1eb44b18a790036 0x2c00c844f1286 0x2e52780010bd6 0x14540058a4f0025) (w 0xde4268400b8006 0x256c055802e8027 0x129408140198642 0xfd43be84810e6a)))) (q (q (q (w 0x2694008811500b2 0xa2c0ad8a850702 0x258c53c82a10032 0xb7421b8029021a) (w 0xa244a187ad0482 0x2c001850f0db2 0x66000823f0bd6 0x2a9453c82430e41)) (q (w 0x43d68019000e 0x250c14480030a1e 0x293c2f5800b0db2 0x660d6811a800f) (w 0x5f442f81e5031e 0x10b200dc05d00be 0x107425286bf023a 0xe043ab880107ea))) (q (q (w 0x124400d8a85095e 0xa844b184370242 0x77c00c401b94f2 0x5f40b2885f031e) (w 0xd0c3be401980be 0x13742fa80590656 0x26c04c80130036 0x29e41508019150a)) (q (w 0x90409089430f5a 0xb7421b850f0002 0x2c11f85eb0006 0xc28a8a4f000e) (w 0x128c2c240038d9a 0xa8420484a50e6a 0xe00188f0800f 0x1440dc82750111))))) (q (q (q (q (w 0x1f2408486011462 0x10340b7400b80ce 0x406486d88027 0xa00dc50f0033) (w 0x4d43e1401f93be 0x408b810714be 0xca2010c0670f92 0x36c02b8191026e)) (q (w 0x29c36b402380ce 0x12c063800b00aa 0x8c0438113021e 0x15c43378021142a) (w 0x1244003899b10d6 0x19c3e482a10212 0x250c36c81c9154a 0x9402d40078bd6))) (q (q (w 0xda010c6cf0002 0x25bc04480e7064e 0x8410f819504fa 0x197c37c803510d6) (w 0x19c55287c9000e 0x1b644b185eb0392 0x42400f8a791286 0x6c00080190006)) (q (w 0x7240158aa4800f 0x29e44a186d90bd6 0x24001851b003e 0x293c000801b000e) (w 0x12440bc40078d9a 0x19c00988a9002a 0xe842f580b70eea 0x5c0bc401b8002)))) (q (q (q (w 0x7c00085eb0922 0x59c2f540178006 0xb842f54021881a 0x540ba808d0b02) (w 0xc00d8021002e 0xd8200bc01f000e 0x2e40db80c304b2 0x17ac00e84910016)) (q (w 0x143c00f8007022e 0x266a00dc0170006 0xa8421680c3145e 0xb84051800b0d52) (w 0x250c2f5849114f2 0x7c003850f0036 0x2d2005c003002e 0x5e05b844b0f5e))) (q (q (w 0xc0a005c00b0d99 0x2dc4548067002e 0x2342064017822e 0x19c17081670b02) (w 0x2c00a80170bd6 0x293c4b180070006 0x17c03286de8017 0x2dc2f5808f00e2)) (q (w 0x1c00583a10006 0xc02486cc802f 0x3200dc00b0bd6 0x90410a885b143e) (w 0x53200ec067086e 0x1c402b805f00ca 0x115440681d0803f 0x12e425b81b902f6)))))) (q (q (q (q (q (w 0x22c4fb85c30412 0x5a4032803d0c02 0x7400f80b312ea 0x17ac033808f0f92) (w 0x1c00b80030036 0x250a003ca4f0016 0x3744cd8571103e 0x9fc056818f0a22)) (q (w 0x15c0c881290402 0x4c04680890cc2 0x19c00088d902de 0xc2f5812313be) (w 0x17ac02680070032 0x23436640018006 0x5400f80b302a2 0x6400180670002))) (q (q (w 0x145400340018bd6 0x60048a4f0002 0xacc00040038556 0x2e4668000800f) (w 0x2009c0f70001 0x3a4000401781ea 0x6e07780008033 0x200ec0e50001)) (q (w 0xabc000401f81d6 0x8e07080008043 0x2012c2910001 0xaec0004029852a) (w 0xbe14b80008057 0x2019c1930001 0xadc00040358572 0xe63018000806f)))) (q (q (q (w 0x201ec8d30001 0x2c40004045813a 0x1265618000808f 0x2026ca3d0001) (w 0xfac000404f87b2 0x15605d800080a3 0x202bc0d50001 0x1904000405981e2)) (q (w 0x1c63ed800080b7 0x2039c8b90001 0x29640004079825e 0x206099800080ff) (w 0x2042c13b0001 0x25a400040898eaa 0x23652580008117 0x2048c1dd0001))) (q (q (w 0xb400040938286 0x2563608000805b 0x204cc1470001 0x223c000403f807e) (w 0x2760dd80008137 0x2050c7110001 0x58400040a3841a 0x29e09e8000814b)) (q (w 0x2055c16b0001 0x52400040ad931a 0x2c641f8000815f 0x2059c16d0001) (w 0x5cc00040b582e2 0x2e64838000816f 0x2021c0430001 0x31400040bb817e))))) (q (q (q (q (w 0x2fe4858000817b 0x2060c2110001 0x52c00040c3819a 0x3260bf8000818b) (w 0x32000c1410001 0x3605c804d141e 0x10613d8041007d 0xb1c33b884f0c6d)) (q (w 0x11a026c5790a86 0x8c0ac40478fce 0x9d401f40cd803a 0x104019806d0892) (w 0x4401a805480db 0x156131808c806b 0x1fc02f8065017d 0x200c15e405f8182))) (q (q (w 0x44442785e880cb 0x1ec041804e811b 0x20e03f86cc809f 0x2fe01b80070a51) (w 0x42067c00b0d99 0x62405c809b0122 0x34e06780d18bd6 0xd4054807b0f21)) (q (w 0x26c05c80c10bd6 0x32c34c4035819e 0x3560358097020a 0x23c206cc42f07dd) (w 0x36436c8a1501aa 0x58c22b83b50a36 0x3140df886b146a 0x12c2f382010022)))) (q (q (q (w 0x87403c82990182 0x2ac04d80770172 0x20c06780d3006a 0x1ec05440118bd6) (w 0x140348011006b 0x17ac06080450136 0x4600086cd019e 0x192a041c1890149)) (q (w 0x25c0ef8765145a 0x21405f805b000e 0x1e14c8089006e 0x191c3ef85b70c2d) (w 0xde31b86330c7a 0x1ca007c263001d 0x740ac8a850056 0xc42f5401d8046))) (q (q (w 0x8e0088013002e 0x144c04e88dd03fd 0x9c059801100ae 0x17ac067805d0eca) (w 0x2374236405b8046 0x2c402e83fd0eba 0x194001809e810b 0x5542584065837e)) (q (w 0x2854046853d0b7e 0x19401282010db2 0x16c0558433010a 0x2cc02e8765004e) (w 0x17ac00c80570046 0x8e0678011018e 0x2a403d89cf0115 0x1eb4365805480af))))))) (q (q (q (q (q (q (w 0x58c02ac8f10bce 0x284100804900b7 0x11c2898095004a 0x33c02b801d0046) (w 0x16b2032c5eb0022 0x1eb2001c0910006 0x19bc2b888f10e0a 0x1d9402585e70222)) (q (w 0x1d403e83b480f7 0xed41ea89cc80eb 0x122c177838710ea 0x28cc07d81bf0b62) (w 0x146c03d882100ea 0x15c0018037018e 0x33c00e80470bd6 0x19401182990022))) (q (q (w 0x23c400787ac80fb 0x3e50a804b0bce 0x1342d08491155d 0x58c007809903be) (w 0x1f450a805300f6 0x31c14c8003006e 0x15c00e8023008e 0x1942f58011019e)) (q (w 0x58c02c80548007 0x9405082010092 0x8c067801d0006 0x200c03940038022) (w 0x1eb2007c5130056 0x8447886d900d6 0x55425940218532 0x1b64088853d154a)))) (q (q (q (w 0x3c01080250402 0x12c2f381e1142a 0x17419d8a330eca 0x8c00180050166) (w 0x33c00880c70bd6 0xca401240038d9a 0x62405180910106 0xc00040058bd6)) (q (w 0x6345248a768007 0x1b62007c06713ba 0x16b40c180870ede 0x277c0148299037e) (w 0x13c40181df0096 0x2c05b82cf146a 0x19c007840d0092 0x1b62008c5eb0006))) (q (q (w 0x24c12a825901ae 0x12c0ef8011018e 0x2c0248a35016e 0x3c03389df081a) (w 0xb2005c5eb0006 0x3c005843714a2 0x2592001c5eb0006 0xe6427b82590922)) (q (w 0x1c09b841d08a6 0x1a405580350652 0xe1411d8a15065a 0x87402583ef1002) (w 0x145403b806f0402 0xbc0228029001a 0x143c06880b90136 0x1e06785eb0006))))) (q (q (q (q (w 0x2352005c77f0185 0x2c33e83690196 0x26c06483288017 0x33c366807f018a) (w 0x2c36c400d800e 0x58c41083b5142a 0x12c49486f7146a 0x874495851510d6)) (q (w 0x30403c80450402 0x143c28b80ab00fe 0x3400380cf0006 0x1e06780b90d9a) (w 0x1cc0ab85170579 0x143c00c80170026 0x5c00981588017 0x1934552400b8016))) (q (q (w 0x1d450a86d911e2 0x28d451983171042 0x16b443581bf0fa2 0x2ac00e807300ae) (w 0x1c00585eb0a1e 0x363668003019e 0x15cc2cc87ab01f9 0x1b3c25282c70ae2)) (q (w 0x29e44b185d90552 0x31c3d686d9154a 0x145c28a886b0dee 0x3406686cd0a1e) (w 0x33c00180070016 0x200c0df8072800f 0x9c0e8851703fe 0x1743b28a3500c2)))) (q (q (q (w 0x17ac00180cf000e 0x14449440078002 0x2e167807f00f2 0x2c20680ad0bf9) (w 0x1c42878041146a 0xfc13a818700da 0x1c2f5800300ce 0x9c05687c28017)) (q (w 0x35c08c80b5087e 0x277c00580c70076 0x28d40ef804b04b2 0xfc13a818700da) (w 0x17ac00380670006 0x33c06880048007 0x1e05d8000800b 0x2e00185eb0066))) (q (q (w 0x6fc100805b1469 0x10c05e807300fe 0x17ac00180050016 0x20401840058d9a) (w 0x2c0be8005007a 0x1a002c0030bd6 0xc2f5800502be 0xcc0be8156800b)) (q (w 0xc00f801b0bd6 0x17ac00280070017 0x1e28b80058006 0x1eb44b184a50f11) (w 0x5412489b714f2 0x145414c821d00c6 0x1fc06280c10136 0x57c019850f00e6)))))) (q (q (w 0x143668043017a 0x10c05e800b000e 0x600085eb0006 0x2c300805f088d) (w 0xc02180bd0066 0x162f5800100ce 0xe405780a70755 0x40338005011e)) (w 0x293c2f580030086 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1235,Z2341,Z3925⟩,⟨Z455,(R (R Z1469 u31 31) u61 61),Z2753,Z4043⟩,⟨(R Z694 u16 16),(R Z1794 u103 103),(R u128 Z3214 128),Z4150⟩,⟨(R u18 Z983 18),Z2109,Z3639,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z104 1),Z1287,(R (R Z2456 u47 47) u64 64),Z3948⟩,⟨Z543,Z1504,(R u55 Z2860 55),(R Z4075 u120 120)⟩,⟨(R u80 Z806 80),Z1886,Z3319,(R u80 Z806 80)⟩,⟨Z1069,Z2170,Z3741,Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3974⟩,⟨Z565,Z1617,(R (R Z2964 u123 123) u125 125),(R Z4103 u103 103)⟩,⟨(R u80 Z829 80),(R u98 Z1936 98),Z3465,(R u80 Z829 80)⟩,⟨(R u82 Z1115 82),Z2233,Z3837,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,Z1400,Z2647,(R Z4010 u120 120)⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z3071,Z4124⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3578,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1184,Z2294,Z3879,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1265,Z2345,Z3930⟩,⟨Z513,Z1478,Z2789,(R Z4053 u103 103)⟩,⟨(R u80 Z713 80),(R u34 Z1802 34),(R u128 Z3218 128),Z4156⟩,⟨(R u82 Z1007 82),Z2117,Z3691,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1302 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3956⟩,⟨Z547,Z1516,(R u55 Z2866 55),(R Z4080 u103 103)⟩,⟨(R u80 Z810 80),(R Z1899 u103 103),Z3328,(R u80 Z810 80)⟩,⟨(R u18 Z1077 18),(R (R Z2196 u47 47) u59 59),Z3760,(R u18 Z1077 18)⟩⟩,⟨⟨Z275,Z1370,(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨Z621,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2989,(R Z4107 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u55 Z1961 55),Z3491,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u55 Z1133 55),Z2241,Z3849,(R u55 Z1133 55)⟩⟩,⟨⟨(R Z348 u103 103),Z1406,Z2682,Z4019⟩,⟨Z654,(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),(R Z4129 u120 120)⟩,⟨Z949,Z2076,Z3593,Z949⟩,⟨Z1196,(R (R Z2302 u47 47) u61 61),Z3901,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,Z2359,(R Z3936 u120 120)⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),(R u63 (R u55 Z2814 55) 63),Z4063⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1828 98),(R u128 (R u127 Z3293 127) 128),(R Z4162 u120 120)⟩,⟨Z1046,(R u34 Z2137 34),Z3718,Z1046⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R u128 (R u80 Z2480 80) 128),Z3962⟩,⟨Z554,Z1530,(R (R Z2934 u59 59) u61 61),Z4090⟩,⟨(R u80 Z814 80),(R u34 Z1906 34),Z3341,(R u80 Z814 80)⟩,⟨(R u18 Z1088 18),(R (R Z2219 u111 111) u123 123),Z3765,(R u18 Z1088 18)⟩⟩,⟨⟨Z309,(R (R Z1389 u95 95) u123 123),Z2623,(R Z3994 u103 103)⟩,⟨Z628,(R u128 (R u80 Z1652 80) 128),Z2994,(R Z4111 u103 103)⟩,⟨(R u18 Z894 18),(R u55 Z1974 55),Z3500,(R u18 Z894 18)⟩,⟨Z1161,Z2254,Z3861,Z1161⟩⟩,⟨⟨(R u1 Z421 1),Z1421,(R u55 Z2703 55),Z4029⟩,⟨Z659,(R u98 Z1740 98),(R u128 Z3115 128),Z4136⟩,⟨Z961,Z2093,Z3614,Z961⟩,⟨Z1202,(R (R Z2326 u111 111) u125 125),Z3909,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1282,Z2364,Z3942⟩,⟨Z532,Z1500,(R u63 (R u55 Z2821 55) 63),Z4069⟩,⟨Z761,Z1854,(R u128 (R u127 Z3300 127) 128),Z761⟩,⟨Z1058,(R u98 Z2154 98),Z3733,Z1058⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1331 82),Z2537,Z3968⟩,⟨Z558,Z1535,Z2958,(R Z4096 u120 120)⟩,⟨(R u80 Z819 80),(R u34 Z1916 34),Z3458,(R u80 Z819 80)⟩,⟨(R u82 Z1103 82),Z2224,Z3813,(R u82 Z1103 82)⟩⟩,⟨⟨Z318,Z1394,(R (R Z2641 u119 119) u123 123),Z4004⟩,⟨Z634,(R u98 (R u65 Z1689 65) 98),Z3001,Z4117⟩,⟨(R u82 Z903 82),Z2016,Z3546,(R u82 Z903 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z3868,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z447 65),Z1428,(R (R Z2747 u119 119) u125 125),Z4037⟩,⟨Z665,Z1753,(R (R Z3198 u61 61) u64 64),(R Z4145 u120 120)⟩,⟨Z967,Z2100,Z3619,Z967⟩,⟨Z1213,Z2331,Z3919,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,Z2342,Z3927⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2776,(R Z4046 u120 120)⟩,⟨(R Z695 u16 16),(R Z1795 u103 103),(R u128 Z3215 128),Z4152⟩,⟨(R u82 Z997 82),Z2112,Z3641,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1288,(R (R Z2457 u16 16) u47 47),(R Z3949 u103 103)⟩,⟨Z544,Z1509,(R u55 Z2862 55),Z4077⟩,⟨(R u80 Z807 80),Z1887,Z3321,(R u80 Z807 80)⟩,⟨Z1070,(R (R Z2191 u47 47) u59 59),Z3756,Z1070⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),(R Z3977 u120 120)⟩,⟨(R u80 Z604 80),(R (R Z1628 u31 31) u64 64),Z2965,(R Z4104 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3467,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),Z2235,Z3840,(R u82 Z1120 82)⟩⟩,⟨⟨Z334,Z1401,Z2652,Z4012⟩,⟨Z651,(R u98 Z1730 98),(R (R Z3092 u59 59) u64 64),Z4125⟩,⟨Z917,Z2034,Z3579,Z917⟩,⟨Z1190,(R (R Z2297 u47 47) u61 61),Z3881,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1267,Z2356,Z3931⟩,⟨Z517,Z1481,(R Z2805 u120 120),Z4054⟩,⟨Z722,(R u34 Z1810 34),(R u128 Z3219 128),(R Z4158 u120 120)⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3697,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R (R Z2461 u16 16) u64 64),(R Z3957 u120 120)⟩,⟨Z548,Z1527,(R u55 Z2869 55),Z4082⟩,⟨(R u80 Z811 80),(R Z1900 u103 103),Z3333,(R u80 Z811 80)⟩,⟨(R u18 Z1081 18),Z2205,Z3762,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1375,(R u98 (R u82 Z2586 82) 98),Z3988⟩,⟨Z622,(R u80 Z1646 80),Z2990,(R Z4108 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u55 Z1964 55),Z3495,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1135,Z2242,Z3854,Z1135⟩⟩,⟨⟨(R Z349 u103 103),Z1411,(R Z2696 u120 120),Z4021⟩,⟨Z656,(R u98 Z1736 98),(R u128 Z3108 128),Z4131⟩,⟨Z950,Z2080,Z3595,Z950⟩,⟨Z1197,Z2307,Z3903,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1274,Z2361,Z3938⟩,⟨Z524,(R (R Z1496 u95 95) u125 125),(R u63 (R u55 Z2815 55) 63),Z4064⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1829 98),(R u128 (R u127 Z3294 127) 128),(R Z4163 u120 120)⟩,⟨Z1051,(R u98 Z2145 98),Z3719,Z1051⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1323 82),Z2488,Z3964⟩,⟨Z555,Z1532,(R (R Z2935 u59 59) u61 61),Z4092⟩,⟨(R u80 Z815 80),(R u34 Z1910 34),Z3385,(R u80 Z815 80)⟩,⟨(R u18 Z1089 18),(R (R Z2221 u111 111) u123 123),Z3773,(R u18 Z1089 18)⟩⟩,⟨⟨Z314,(R (R Z1390 u95 95) u123 123),Z2624,Z3996⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2995,(R Z4112 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 Z1977 55),Z3505,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,Z2255,Z3863,Z1167⟩⟩,⟨⟨(R u65 Z440 65),Z1423,(R u55 Z2716 55),(R Z4030 u120 120)⟩,⟨Z660,(R u98 (R Z1745 u66 66) 98),(R u128 Z3116 128),(R Z4137 u120 120)⟩,⟨Z962,Z2094,Z3615,Z962⟩,⟨Z1205,(R (R Z2328 u111 111) u125 125),(R Z3914 u120 120),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1283,Z2365,Z3944⟩,⟨Z539,Z1501,(R u63 (R u55 Z2823 55) 63),Z4070⟩,⟨(R (R Z776 u95 95) u111 111),Z1866,(R u128 (R Z3316 u120 120) 128),(R (R Z776 u95 95) u111 111)⟩,⟨Z1063,(R u98 Z2157 98),Z3735,Z1063⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z2538,(R Z3969 u103 103)⟩,⟨Z559,Z1536,(R (R Z2959 u123 123) u125 125),Z4098⟩,⟨(R u80 Z820 80),(R u34 Z1917 34),Z3460,(R u80 Z820 80)⟩,⟨(R u82 Z1107 82),Z2228,Z3816,(R u82 Z1107 82)⟩⟩,⟨⟨Z320,Z1395,(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),Z3007,Z4118⟩,⟨(R u82 Z906 82),Z2019,Z3572,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2259,Z3873,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),Z1429,(R (R Z2748 u119 119) u125 125),(R Z4038 u103 103)⟩,⟨Z666,Z1780,(R (R Z3199 u61 61) u64 64),(R Z4146 u120 120)⟩,⟨(R u18 Z971 18),Z2102,Z3620,(R u18 Z971 18)⟩,⟨Z1214,Z2332,Z3921,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,Z2343,(R Z3928 u103 103)⟩,⟨Z504,(R (R Z1471 u31 31) u61 61),Z2787,Z4048⟩,⟨(R u80 Z709 80),Z1799,(R u128 Z3216 128),Z4153⟩,⟨(R u82 Z998 82),Z2114,Z3670,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1297 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3951⟩,⟨Z545,Z1510,(R u55 Z2863 55),Z4078⟩,⟨(R u80 Z808 80),Z1888,Z3325,(R u80 Z808 80)⟩,⟨Z1074,(R (R Z2193 u47 47) u59 59),Z3758,Z1074⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3979⟩,⟨Z615,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2966,(R Z4105 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z3488,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),Z2236,Z3841,(R u82 Z1121 82)⟩⟩,⟨⟨Z340,Z1403,Z2670,Z4014⟩,⟨Z652,(R u98 Z1731 98),(R (R Z3093 u59 59) u64 64),Z4126⟩,⟨Z940,Z2064,Z3589,Z940⟩,⟨Z1191,(R (R Z2299 u47 47) u61 61),Z3895,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,Z2357,Z3933⟩,⟨Z518,Z1490,(R u63 (R u55 Z2808 55) 63),Z4056⟩,⟨Z724,(R u34 Z1811 34),Z3222,Z4160⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),Z3706,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),(R u80 Z2474 80),Z3959⟩,⟨Z550,Z1528,Z2912,Z4084⟩,⟨(R u80 Z812 80),(R Z1901 u103 103),Z3337,(R u80 Z812 80)⟩,⟨(R u18 Z1083 18),Z2211,Z3763,(R u18 Z1083 18)⟩⟩,⟨⟨Z302,Z1381,(R u98 (R u82 Z2587 82) 98),Z3992⟩,⟨Z626,(R u128 (R u80 Z1648 80) 128),Z2991,(R Z4109 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u55 Z1968 55),Z3496,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u55 Z1139 55),Z2252,Z3858,(R u55 Z1139 55)⟩⟩,⟨⟨Z406,Z1412,(R Z2699 u120 120),(R Z4022 u103 103)⟩,⟨Z657,(R u98 Z1737 98),(R u128 Z3109 128),Z4132⟩,⟨Z952,Z2088,Z3596,Z952⟩,⟨Z1199,(R (R Z2323 u111 111) u125 125),(R Z3906 u103 103),Z1199⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1277,Z2362,Z3939⟩,⟨Z529,(R (R Z1497 u95 95) u125 125),(R u63 (R u55 Z2817 55) 63),Z4066⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1839 98),(R u128 (R u127 Z3296 127) 128),(R Z4164 u120 120)⟩,⟨Z1052,(R u98 Z2148 98),Z3722,Z1052⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),Z2511,Z3965⟩,⟨Z556,Z1533,(R (R Z2938 u59 59) u61 61),Z4094⟩,⟨(R u80 Z816 80),(R u34 Z1911 34),Z3452,(R u80 Z816 80)⟩,⟨(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3774,(R u18 Z1094 18)⟩⟩,⟨⟨Z315,(R (R Z1392 u95 95) u123 123),Z2630,Z3998⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2997,(R Z4113 u103 103)⟩,⟨(R u82 Z901 82),(R Z1980 u47 47),Z3521,(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),Z2256,Z3864,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1424,Z2736,Z4034⟩,⟨Z663,Z1746,Z3117,Z4139⟩,⟨Z963,Z2096,Z3616,Z963⟩,⟨Z1210,Z2329,Z3916,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1285,Z2381,Z3945⟩,⟨Z541,Z1502,(R u63 (R u55 Z2824 55) 63),Z4072⟩,⟨(R u80 Z804 80),Z1867,Z3317,(R u80 Z804 80)⟩,⟨Z1064,(R u98 Z2160 98),Z3737,Z1064⟩⟩,⟨⟨(R u65 Z232 65),Z1337,Z2539,Z3971⟩,⟨Z560,Z1552,(R (R Z2960 u123 123) u125 125),Z4100⟩,⟨(R u80 Z821 80),(R u34 Z1918 34),Z3462,(R u80 Z821 80)⟩,⟨(R u82 Z1109 82),Z2229,Z3833,(R u82 Z1109 82)⟩⟩,⟨⟨Z323,Z1398,(R (R Z2645 u119 119) u123 123),Z4008⟩,⟨Z647,(R u98 (R u65 Z1694 65) 98),Z3016,(R Z4120 u120 120)⟩,⟨(R u82 Z907 82),Z2020,Z3574,(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2269,Z3874,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z450 65),Z1430,(R (R Z2750 u119 119) u125 125),Z4040⟩,⟨Z669,Z1781,(R (R Z3200 u61 61) u64 64),Z4148⟩,⟨(R u18 Z972 18),Z2103,Z3632,(R u18 Z972 18)⟩,⟨Z1216,Z2333,Z3923,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1264,Z2344,Z3929⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),Z2788,Z4050⟩,⟨(R u80 Z711 80),(R u34 Z1800 34),(R u128 Z3217 128),(R Z4154 u120 120)⟩,⟨(R u82 Z1000 82),Z2115,Z3680,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1299 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3952⟩,⟨Z546,Z1513,(R u55 Z2865 55),(R Z4079 u103 103)⟩,⟨(R u80 Z809 80),Z1898,Z3327,(R u80 Z809 80)⟩,⟨Z1076,(R (R Z2195 u47 47) u59 59),Z3759,Z1076⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3980⟩,⟨Z618,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2969,(R Z4106 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z3489,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,Z2240,Z3848,Z1129⟩⟩,⟨⟨Z343,Z1404,Z2681,Z4016⟩,⟨Z653,(R u98 Z1732 98),(R (R Z3094 u59 59) u64 64),Z4128⟩,⟨Z948,Z2067,Z3591,Z948⟩,⟨Z1192,(R (R Z2300 u47 47) u61 61),Z3900,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1271,Z2358,Z3934⟩,⟨Z519,(R Z1494 u95 95),(R u63 (R u55 Z2811 55) 63),(R Z4061 u120 120)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1827 98),(R u128 (R u127 Z3291 127) 128),Z4161⟩,⟨Z1023,(R u34 Z2132 34),Z3716,Z1023⟩⟩,⟨⟨Z185,(R u82 Z1316 82),(R u128 (R u80 Z2477 80) 128),Z3960⟩,⟨Z551,Z1529,Z2922,Z4086⟩,⟨(R u80 Z813 80),Z1905,Z3339,(R u80 Z813 80)⟩,⟨(R u18 Z1087 18),(R (R Z2217 u111 111) u123 123),Z3764,(R u18 Z1087 18)⟩⟩,⟨⟨Z308,(R Z1388 u95 95),Z2594,(R Z3993 u103 103)⟩,⟨Z627,(R u128 (R u80 Z1651 80) 128),Z2992,(R (R Z4110 u103 103) u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u55 Z1970 55),Z3498,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u55 Z1145 55),Z2253,Z3860,(R u55 Z1145 55)⟩⟩,⟨⟨(R u1 Z408 1),Z1413,Z2700,Z4028⟩,⟨Z658,(R u98 Z1739 98),(R u128 Z3114 128),Z4134⟩,⟨Z960,Z2091,Z3613,Z960⟩,⟨Z1200,(R (R Z2325 u111 111) u125 125),Z3908,Z1200⟩⟩⟩,⟨⟨⟨Z88,Z1280,Z2363,Z3940⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R u63 (R u55 Z2820 55) 63),(R Z4067 u103 103)⟩,⟨(R u80 Z752 80),Z1852,(R u128 (R u127 Z3297 127) 128),Z4167⟩,⟨Z1053,(R u98 Z2151 98),Z3724,Z1053⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),Z2525,Z3966⟩,⟨Z557,Z1534,Z2947,(R Z4095 u120 120)⟩,⟨(R u80 Z818 80),(R u34 Z1912 34),Z3456,(R u80 Z818 80)⟩,⟨(R u18 Z1095 18),Z2223,Z3794,(R u18 Z1095 18)⟩⟩,⟨⟨Z317,(R (R Z1393 u95 95) u123 123),Z2636,Z4000⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2998,Z4115⟩,⟨(R u82 Z902 82),Z2013,Z3525,(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2257,Z3866,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z446 65),Z1425,Z2745,Z4035⟩,⟨Z664,Z1751,(R Z3121 u123 123),Z4140⟩,⟨Z964,Z2097,Z3618,Z964⟩,⟨Z1211,Z2330,Z3917,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1286,Z2435,Z3946⟩,⟨Z542,Z1503,(R u63 (R u55 Z2826 55) 63),Z4074⟩,⟨(R u80 Z805 80),Z1875,Z3318,(R u80 Z805 80)⟩,⟨Z1065,Z2166,Z3739,Z1065⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u34 (R u18 Z2551 18) 34),Z3972⟩,⟨Z562,Z1606,(R (R Z2961 u123 123) u125 125),Z4102⟩,⟨(R u80 Z822 80),(R u34 Z1924 34),Z3463,(R u80 Z822 80)⟩,⟨(R u82 Z1113 82),Z2230,Z3835,(R u82 Z1113 82)⟩⟩,⟨⟨Z329,Z1399,(R (R Z2646 u119 119) u123 123),(R Z4009 u120 120)⟩,⟨Z648,(R u98 (R u65 Z1695 65) 98),Z3017,Z4122⟩,⟨(R u82 Z910 82),Z2021,Z3575,(R u82 Z910 82)⟩,⟨Z1182,Z2275,Z3875,Z1182⟩⟩,⟨⟨(R u65 Z452 65),Z1446,(R (R Z2752 u119 119) u125 125),Z4041⟩,⟨Z671,Z1792,(R (R Z3201 u61 61) u64 64),Z4149⟩,⟨(R u18 Z981 18),Z2106,Z3635,(R u18 Z981 18)⟩,⟨(R Z1234 u120 120),Z2339,Z3924,(R Z1234 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
