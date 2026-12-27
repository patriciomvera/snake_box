import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128653464518686) (lf 548871) (lf 548871)) (lf 11342766217) (lf 12175256454401242972170) (lf 134156727894194)) (node (node (lf 25839664226315) (lf 12482797626) (lf 25839664226315) (lf 25839664226315)) (lf 35737416622121) (lf 14698586323) (lf 3350935)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 12349530290) (lf 53332555817045) (lf 3260741)) (node (lf 157232243326990) (lf 139100906021021) (lf 59930565173291) (lf 95667175669776))) (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 1679437) (lf 9298262528114529304756)) (node (node (lf 113811198697611) (lf 119859653066816) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 14564368595) (lf 3375385)) (node (node (lf 32437673631771) (lf 16644874360) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 139103053652125) (lf 3490139)) (node (lf 105563720745112) (lf 106115557171377) (lf 68727060930667) (lf 86871619387416))) (node (node (node (lf 900803498022609030) (lf 100067235512366) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288702989) (lf 131405666967751) (lf 136905641238745)) (node (node (lf 114910844559497) (lf 1597541) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 14899937478) (lf 3326245)) (node (node (lf 102814874558603) (lf 138554706460786) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001642) (lf 1585320401323098192) (lf 3342697)) (node (lf 1384611) (lf 1679555) (lf 9298240007367613317292) (lf 133051108442136))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 26941189349391) (lf 12396644407632368042000) (lf 139104664395965)) (node (node (lf 945853788618653843) (lf 1687653) (lf 945853788618653843) (lf 945853788618653843)) (lf 12685058227) (lf 51133398212635) (lf 3359035)) (node (lf 51131384569883) (lf 68723839311931) (lf 13208337187768711561254) (lf 3342709)) (node (lf 96218610196615) (lf 7047094345) (lf 132507057856721) (lf 133051376877596)))) (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 113813212455051) (lf 68727597867123)) (node (node (lf 9961448974183116652550) (lf 12483035194) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 62126769446959) (lf 14698569875) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 16107044960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1515577) (lf 68725718605853) (lf 3162443)) (node (lf 122056462254222) (lf 139101174472861) (lf 1630362445917274154) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 7315628109) (lf 991287)) (node (node (lf 113811198828687) (lf 12885737536) (lf 113811198828687) (lf 113811198828687)) (lf 106114751733905) (lf 14832836821) (lf 3391773)) (node (node (lf 32437673615379) (lf 16107044966) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297241) (lf 1135028616763637916) (lf 3408225)) (node (lf 319523) (lf 106115490054320) (lf 139104396091627) (lf 102264782405656))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (lf 11879686315) (lf 8781650092566125297862) (lf 136905574121656)) (node (node (lf 1543675923) (lf 15704342595) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 53332287234073) (lf 3309867)) (node (lf 102815008776331) (lf 103916399648939) (lf 1089996469384528034) (lf 3506539)) (node (lf 1482921) (lf 1876169) (lf 16040943823) (lf 95667980976156))) (node (node (node (lf 9887797121271134789642) (lf 13825916982) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899384334) (lf 132505178595529) (lf 139104597278908)) (node (node (lf 29139004497941) (lf 16107815024) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 1558296054712582170) (lf 3522875)) (node (lf 10478164998020038606860) (lf 68723839311925) (lf 62129454243881) (lf 3187075)) (node (lf 783718705347707014) (lf 14564270279) (lf 1085498367919587504) (lf 95668115193886)))) (node (node (node (node (lf 1597579) (lf 12482723875) (lf 1597579) (lf 1597579)) (lf 58827026571307) (lf 120410416439435) (lf 136905641320661)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 1744981) (lf 3244301)) (node (node (lf 14563877013) (lf 835685) (lf 14563877013) (lf 14563877013)) (lf 35737953542169) (lf 53332555702301) (lf 3277139)) (node (lf 10671562897) (lf 9298023808194401697964) (lf 131407411962059) (lf 15369109520))) (node (node (node (lf 891803995215036551) (lf 16107044899) (lf 891803995215036551) (lf 891803995215036551)) (lf 8633859947400709554314) (lf 15906480331) (lf 2039929)) (node (node (lf 7600842271574581174410) (lf 136352327729216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7084346957107568115856) (lf 16443416725) (lf 3408159)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 14967070879) (lf 3514795)) (node (lf 1368227) (lf 680003) (lf 139104127639725) (lf 13825671192))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 8781650092566125265038) (lf 2072701)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 14564368537) (lf 3457327)) (node (lf 120409073868939) (lf 103366643826842) (lf 958565) (lf 3375473)) (node (lf 1876149) (lf 1026937276964864194) (lf 1974385) (lf 10469531676))) (node (node (node (lf 95118293049483) (lf 15369420854) (lf 95118293049483) (lf 95118293049483)) (lf 131403384971431) (lf 132505178546321) (lf 1949918)) (node (node (lf 117108525703317) (lf 14630518874) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 121510733373595) (lf 3408193)) (node (lf 12684861589) (lf 106115557187765) (lf 136905372803241) (lf 3416479)) (node (lf 3825541159) (lf 15638077641) (lf 1990771) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 8043708269824413548682) (lf 139104933028053)) (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 6241853525) (lf 3522833)) (node (node (lf 119309428007049) (lf 16108003440) (lf 119309428007049) (lf 119309428007049)) (lf 106115288719541) (lf 139103053766861) (lf 3277145)) (node (lf 12953297049) (lf 1441187618913452080) (lf 1071986469458493610) (lf 133050571571216))) (node (node (node (lf 92918464454791) (lf 16643981347) (lf 92918464454791) (lf 92918464454791)) (lf 3288703019) (lf 15906611405) (lf 8121032761)) (node (node (lf 10035389090457605750796) (lf 14630469699) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92487031301390908245950482) (lf 14967005383) (lf 3178789)) (node (node (lf 102815008792731) (lf 133057014022256) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 53332555800657) (lf 3539303)) (node (lf 368681) (lf 1728707) (lf 132507057627309) (lf 15369175064))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 53331750395921) (lf 1711436585662906428)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 136903762026649) (lf 3309875)) (node (lf 8043618172539944263818) (lf 1548349) (lf 2007269) (lf 3506545)) (node (lf 56628540203047) (lf 13490512007) (lf 1657386792259289136) (lf 15369207836))) (node (node (node (lf 112711552966797) (lf 133053121708086) (lf 112711552966797) (lf 112711552966797)) (lf 1071953480082833550) (lf 1080978823225868432) (lf 3227907)) (node (node (lf 17044108140563) (lf 128657491050586) (lf 17044108140563) (lf 17044108140563)) (lf 11437233557518980268054) (lf 999920078253801626) (lf 3522881)) (node (lf 1302559) (lf 103916399665309) (lf 1080992018976014504) (lf 83572547584016)) (node (lf 3825541129) (lf 8560262142083443769480) (lf 134706483716275) (lf 10603986974))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951999451166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 12175328511995280900106) (lf 134156727763122)) (node (node (lf 25840603766799) (lf 13087752250) (lf 25840603766799) (lf 25840603766799)) (lf 26941189333009) (lf 16309199059) (lf 3416479)) (node (node (lf 48929945346057) (lf 1876064) (lf 48929945346057) (lf 48929945346057)) (lf 101167352135846) (lf 53332555817037) (lf 3293509)) (node (lf 10671579279) (lf 139101174472885) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 129204227498123) (lf 5436448843) (lf 9298276040562678857908)) (node (node (lf 96217938911367) (lf 12885688384) (lf 96217938911367) (lf 96217938911367)) (lf 106114751766673) (lf 14832804051) (lf 3424537)) (node (node (lf 50029859676187) (lf 16912449637) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184567) (lf 1135028616763703500) (lf 3539291)) (node (lf 105563720745104) (lf 12953559225) (lf 62129722712141) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 131405532717255) (lf 136905641238713)) (node (node (lf 14027202705) (lf 1876163) (lf 14027202705) (lf 14027202705)) (lf 133603213615283) (lf 14899888326) (lf 3162407)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272303001626) (lf 1859683) (lf 3359083)) (node (lf 1417379) (lf 1745091) (lf 16175194347) (lf 136349643374616))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (lf 11142049619144025096206) (lf 12396716465226405969936) (lf 139104127525053)) (node (node (lf 1220629) (lf 1876174) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 1558296054712647754) (lf 3391803)) (node (lf 10478020865789331144716) (lf 68723570860085) (lf 1908841) (lf 3252619)) (node (lf 100616656707719) (lf 7047159881) (lf 132507057856689) (lf 136349911810076)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (lf 15637881001) (lf 129207314784459) (lf 112434528969722038816768052)) (node (node (lf 87420906365067) (lf 12483076154) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688721) (lf 16309182611) (lf 3383707)) (node (node (lf 10330573028832560988180) (lf 16241279072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35737953558553) (lf 68725987057749) (lf 3211601)) (node (lf 10671595673) (lf 139100905971869) (lf 1630361895557480490) (lf 13825605648))) (node (node (node (lf 11208351879) (lf 835619) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 7315496973) (lf 942183)) (node (node (lf 6420178585566483398790) (lf 128655746220096) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132504104607913) (lf 16443449557) (lf 3490077)) (node (node (lf 50029859659795) (lf 16241279078) (lf 50029859659795) (lf 50029859659795)) (lf 106115288703129) (lf 1135028616360984732) (lf 3440993)) (node (lf 352291) (lf 1597507) (lf 132507057873101) (lf 105563317338136))) (node (node (node (lf 2885787659) (lf 13825851438) (lf 2885787659) (lf 2885787659)) (lf 12684992683) (lf 8191291231262545068174) (lf 136905573990584)) (node (node (lf 1812111379) (lf 15705071722) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 66526963769369) (lf 3359023)) (node (lf 120407194820747) (lf 103916399648923) (lf 827491) (lf 3539307)) (node (lf 1876137) (lf 1745101) (lf 16040943791) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 119858981978166) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 114912858284177) (lf 139104060407996)) (node (node (lf 46732801155093) (lf 16242032754) (lf 46732801155093) (lf 46732801155093)) (lf 12685058197) (lf 1558295504352788506) (lf 3277117)) (node (lf 12684861595) (lf 68723839311917) (lf 66528037642313) (lf 3219847)) (node (lf 819747502366670982) (lf 15638012103) (lf 1085498367919390896) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 12483584058) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 129206509461643) (lf 136905641320629)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 5973385299) (lf 3326221)) (node (node (lf 119309428007061) (lf 1876070) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 68725987057693) (lf 3342675)) (node (lf 12953313433) (lf 9298010295745849426076) (lf 131407411962027) (lf 9664512016))) (node (node (node (lf 9740205152083120300038) (lf 16107462768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 8633913990596238000266) (lf 13758980237) (lf 8121131097)) (node (node (lf 7600842271574581174406) (lf 138551351017536) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8855234388183685070992) (lf 14967054547) (lf 3473695)) (node (node (lf 85232590957988797898440714) (lf 133056611369066) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136902151184553) (lf 1827023) (lf 3539297)) (node (lf 1400995) (lf 811075) (lf 130307900154029) (lf 119856968712216))) (node (node (node (lf 10403029131) (lf 15369355310) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 8781650092016033906830) (lf 68726792364093)) (node (node (lf 5570224147) (lf 16241942642) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 16711885001) (lf 3506479)) (node (lf 6862900449933387776138) (lf 103366643761306) (lf 1876195) (lf 3408241)) (node (lf 1026919682631073954) (lf 1630279) (lf 1657386792527921232) (lf 13825703964))) (node (node (node (lf 95118293082253) (lf 12214648886) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 941365585509941392) (lf 3162371)) (node (node (lf 954862087250813074) (lf 14630559834) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655847) (lf 999920078253867210) (lf 3440961)) (node (lf 12684861581) (lf 106115557187757) (lf 132506789159081) (lf 3506557)) (node (lf 2751782921) (lf 15638143177) (lf 7852679219) (lf 13087522846)))) (node (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 96218878664843) (lf 8634004080183119200394) (lf 139104933028021)) (node (node (lf 113811198713999) (lf 12885450816) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 7852466261) (lf 3277077)) (node (node (lf 972878684850651272) (lf 16241279077) (lf 972878684850651272) (lf 972878684850651272)) (lf 101717107974297) (lf 121510733389981) (lf 3359067)) (node (lf 12953297041) (lf 175926223011896) (lf 1062978719843958954) (lf 136349106503696))) (node (node (node (lf 110512261111943) (lf 16644333688) (lf 110512261111943) (lf 110512261111943)) (lf 4094009387) (lf 14832738445) (lf 8120901689)) (node (node (lf 10035389090457605750792) (lf 14631329882) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92487031319405306755432466) (lf 122060287918278) (lf 3195173)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405299277976) (lf 193520556802136) (lf 3178857)) (node (lf 434217) (lf 1859779) (lf 139104127393965) (lf 10201382936))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 136903761928345) (lf 3326259)) (node (lf 8043618171440365453450) (lf 35738222026805) (lf 7047274595) (lf 3539313)) (node (lf 56628003266567) (lf 13893165191) (lf 132507192107185) (lf 10469818396))) (node (node (node (lf 918828891648401546) (lf 136351656640566) (lf 918828891648401546) (lf 918828891648401546)) (lf 1071952929991475342) (lf 1728595) (lf 3260675)) (node (node (lf 17044108140551) (lf 131956025983066) (lf 17044108140551) (lf 17044108140551)) (lf 101717107957927) (lf 990912328639266970) (lf 3547567)) (node (lf 17044242358287) (lf 139100906021045) (lf 1117020815994978472) (lf 85771570872336)) (node (lf 7046897705) (lf 1663051) (lf 134706483585203) (lf 10604027934))))) (node (node (node (node (node (lf 1138823) (lf 133051511095326) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 120410416455883) (lf 133605831098546)) (node (node (lf 25840603750411) (lf 13825949754) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688745) (lf 133604958691475) (lf 3482023)) (node (node (lf 48932092846103) (lf 835680) (lf 48932092846103) (lf 48932092846103)) (lf 12349530278) (lf 68725987057755) (lf 3342661)) (node (lf 14966579355) (lf 106115557073053) (lf 1630362445917470794) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 1335392) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 7315529805) (lf 991347)) (node (node (lf 113810124955783) (lf 12885729344) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607917) (lf 16443416787) (lf 3522841)) (node (node (lf 50029725442067) (lf 16913309820) (lf 50029725442067) (lf 50029725442067)) (lf 101717107875993) (lf 995415378645057692) (lf 3318163)) (node (lf 105563720712336) (lf 12953559217) (lf 62129722712109) (lf 10939990040))) (node (node (node (lf 900812294652559497) (lf 105564793733166) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315365933) (lf 113813078204559) (lf 136905641107641)) (node (node (lf 7674638247921714299016) (lf 835651) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602810945683) (lf 1777753) (lf 3309863)) (node (lf 102815008776339) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 1482915) (lf 1679561) (lf 16175194319) (lf 138548666662936))) (node (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417126) (lf 132505178595533) (lf 139104597410012)) (node (node (lf 15944596496403) (lf 1687654) (lf 15944596496403) (lf 15944596496403)) (lf 16443154611) (lf 12765561280206010400794) (lf 3473723)) (node (lf 10478164980977407000588) (lf 68723570860077) (lf 66528037642343) (lf 3424633)) (node (lf 100617059360903) (lf 5973286921) (lf 132506789224625) (lf 138548935098396)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 120410282221707) (lf 112434676543674628493180980)) (node (node (lf 96216999387275) (lf 15369453626) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446957) (lf 133605361344659) (lf 3211529)) (node (node (lf 10330573028832560971784) (lf 16643981408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 66524816023607) (lf 53332555767837) (lf 3342673)) (node (lf 10671595665) (lf 139100905906333) (lf 131407546245291) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 1335398) (lf 13355835527) (lf 13355835527)) (lf 6862972516324592599178) (lf 14027432139) (lf 942135)) (node (node (lf 7600770206283894702214) (lf 131954281152576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030800529) (lf 14564368533) (lf 3522845)) (node (node (lf 32437673615371) (lf 16643981414) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184565) (lf 1827035) (lf 3473761)) (node (lf 417827) (lf 581699) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 8781587041621250719886) (lf 1121530463204868280)) (node (node (lf 5570207763) (lf 16107044931) (lf 5570207763) (lf 5570207763)) (lf 133603213598867) (lf 12691900403601361141784) (lf 3408175)) (node (lf 120409073901723) (lf 102816351084699) (lf 860261) (lf 3309933)) (node (lf 1482925) (lf 1876173) (lf 16040714415) (lf 102265050841116))) (node (node (node (lf 95117487743115) (lf 12214599734) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 132505178595473) (lf 1139544861982818492)) (node (node (lf 10182981059645284720658) (lf 16644685944) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 121510733439179) (lf 3350935)) (node (lf 14832345243) (lf 68723839311901) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 819750800901554310) (lf 13490512009) (lf 1085498367650955440) (lf 102265185058846)))) (node (node (node (node (lf 1597587) (lf 12885426211) (lf 1597587) (lf 1597587)) (lf 58827026554891) (lf 129207314768011) (lf 139104664576213)) (node (node (lf 113809185431687) (lf 133053390143546) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 7852433491) (lf 3162383)) (node (node (lf 12416393353) (lf 15705350250) (lf 12416393353) (lf 12416393353)) (lf 66524816023577) (lf 139103053766869) (lf 3178841)) (node (lf 12953313425) (lf 9298023808193998979228) (lf 1071986469458690250) (lf 128652524994576))) (node (node (node (lf 9740205152083657170950) (lf 16241279011) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8633913991695749628042) (lf 14832771277) (lf 8121131065)) (node (node (lf 1187857) (lf 1687619) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 14564352199) (lf 3490079)) (node (node (lf 87421711769747) (lf 136355146301546) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184537) (lf 1826975) (lf 3162467)) (node (lf 1466531) (lf 1630403) (lf 139104396091597) (lf 10201333784))) (node (node (node (lf 11476770955) (lf 11677777966) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 1712209) (lf 1711436585663037532)) (node (node (lf 3422773267) (lf 16643981379) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 14564270233) (lf 3522863)) (node (lf 8043492070650799079562) (lf 846779546229620890) (lf 1908965) (lf 3457393)) (node (lf 1368103) (lf 1468213065706651654) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (lf 1071953480082866342) (lf 1080978823360118928) (lf 3187075)) (node (node (lf 954862087519248530) (lf 15369715802) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655831) (lf 8191345281055680184474) (lf 3473729)) (node (lf 14832607389) (lf 106115557187741) (lf 136904835670185) (lf 3539325)) (node (lf 7046766631) (lf 14564270217) (lf 7718199347) (lf 13825720350)))) (node (node (node (node (lf 2617319431) (lf 1687587) (lf 2617319431) (lf 2617319431)) (lf 129204361732267) (lf 8634058123378647646346) (lf 9298276040563618513076)) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (lf 106114751783057) (lf 5973385237) (lf 3162391)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 139103053766813) (lf 3391835)) (node (lf 12953264273) (lf 175926223011888) (lf 1071985919098699946) (lf 138548129792016))) (node (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 15906480269) (lf 66527500640313)) (node (node (lf 14026940559) (lf 786499) (lf 14026940559) (lf 14026940559)) (lf 102816619602099) (lf 14899937490) (lf 3260709)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 193520556802128) (lf 3211625)) (node (lf 434221) (lf 696397) (lf 8855504637150434525356) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 53331750363153) (lf 139104664527069)) (node (node (lf 14161240211) (lf 14631419994) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 1117012018828214424) (lf 3359031)) (node (lf 8043618172539877081226) (lf 35738222026797) (lf 7047274535) (lf 3178869)) (node (lf 88859811120682653817520134) (lf 927851487757353094) (lf 132507192074449) (lf 128653330300956))) (node (node (node (lf 918828892453732493) (lf 138550679928886) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 50033483997203) (lf 3293443)) (node (node (lf 30238650343447) (lf 133055537627226) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135846) (lf 999919527894007962) (lf 3178821)) (node (lf 157232243359766) (lf 103916399599773) (lf 1925227) (lf 86871082516496)) (node (lf 11879653543) (lf 58829979623499) (lf 133605898215603) (lf 15369224222))))) (node (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 129206509478091) (lf 2007157)) (node (node (lf 25840603750407) (lf 119859250413626) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622097) (lf 16309248211) (lf 3514795)) (node (node (lf 48932092846101) (lf 15704342624) (lf 48932092846101) (lf 48932092846101)) (lf 12282380454) (lf 53332555816989) (lf 3211591)) (node (lf 14966579343) (lf 139101174472877) (lf 1630362445917470762) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 1335397) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 5436448781) (lf 991335)) (node (node (lf 113811198697607) (lf 15369502784) (lf 113811198697607) (lf 113811198697607)) (lf 132503030833297) (lf 14295916693) (lf 3277083)) (node (node (lf 50031738724379) (lf 15704342630) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 1135028616763703452) (lf 3375457)) (node (lf 105563586494608) (lf 12953526449) (lf 110016382146554406048989228) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 131405532684431) (lf 136905574121688)) (node (node (lf 1204243) (lf 1597542) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 53332287332377) (lf 3244331)) (node (lf 120407194820755) (lf 1414162721943142426) (lf 1053967672365564066) (lf 3457387)) (node (lf 1417385) (lf 1745097) (lf 16175194287) (lf 86871887822876))) (node (node (node (lf 9887797121270329483274) (lf 13087719478) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899417102) (lf 114912858316945) (lf 139104597409980)) (node (node (lf 46730922074131) (lf 15705161834) (lf 46730922074131) (lf 46730922074131)) (lf 12685090997) (lf 1558296054712647706) (lf 3506491)) (node (lf 10478164998020038606868) (lf 68723570860061) (lf 62129454243913) (lf 3449251)) (node (lf 819750800968704162) (lf 14027399367) (lf 1085498367919587536) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 129207314800843) (lf 139104933028083)) (node (node (lf 113809185431691) (lf 12483084346) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446953) (lf 8929206032956583854226) (lf 3293449)) (node (node (lf 12416393365) (lf 16912449632) (lf 12416393365) (lf 12416393365)) (lf 66524279136281) (lf 68725987057741) (lf 3162451)) (node (lf 12953313437) (lf 7084401006900703232156) (lf 130307900334251) (lf 9664462864))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 14832738507) (lf 843831)) (node (node (lf 7600842263877932630150) (lf 133053792796736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132504104607889) (lf 16443482325) (lf 3359007)) (node (node (lf 50029859659787) (lf 16912449638) (lf 50029859659787) (lf 50029859659787)) (lf 136901614280857) (lf 14967070927) (lf 3490145)) (node (lf 811043) (lf 614467) (lf 139104127639757) (lf 13087473688))) (node (node (node (lf 2885804043) (lf 11677728814) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 8781650092566125297806) (lf 136904768684216)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 16711885013) (lf 3440943)) (node (lf 120409073868947) (lf 103366643826858) (lf 893029) (lf 3285391)) (node (lf 1876141) (lf 1876181) (lf 1080995317913600174) (lf 105563585773596))) (node (node (node (lf 112709673787531) (lf 12214640694) (lf 112709673787531) (lf 112709673787531)) (lf 96218744414351) (lf 132505178579089) (lf 1958111)) (node (node (lf 86321931657363) (lf 16913121404) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759956) (lf 121510733439131) (lf 3375425)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 136905372803273) (lf 3391869)) (node (lf 1384489) (lf 14564335817) (lf 1085497268139327664) (lf 105563719991326)))) (node (node (node (node (lf 873787397950750854) (lf 12886237248) (lf 873787397950750854) (lf 873787397950750854)) (lf 90068884532266470469812234) (lf 8634058124478226456770) (lf 139104664576181)) (node (node (lf 96217938927759) (lf 136351925076026) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849709) (lf 5704933397) (lf 3490065)) (node (node (lf 14564139161) (lf 16107044965) (lf 14564139161) (lf 14564139161)) (lf 94300641405253634983526424) (lf 121510733455517) (lf 3211609)) (node (lf 10537345169) (lf 1581121) (lf 1071986469458690218) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 16241680498) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 15906513101) (lf 8121032793)) (node (node (lf 26939175854093) (lf 1687747) (lf 26939175854093) (lf 26939175854093)) (lf 63225878437907) (lf 14967054535) (lf 3522847)) (node (node (lf 87421711769739) (lf 138554169589866) (lf 87421711769739) (lf 87421711769739)) (lf 136901614182553) (lf 14966972575) (lf 3359079)) (node (lf 1859747) (lf 1663171) (lf 139104396091565) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 62128917192781) (lf 1711436585663037500)) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 16711884953) (lf 3162419)) (node (lf 8043618172539944263826) (lf 102816283967642) (lf 1941733) (lf 3482023)) (node (lf 56628003282983) (lf 13893181639) (lf 1657386792527724592) (lf 10469769244))) (node (node (node (lf 112711552868493) (lf 131953610063926) (lf 112711552868493) (lf 112711552868493)) (lf 1071953480082866318) (lf 1080978823360086160) (lf 3195139)) (node (node (lf 954862087519273109) (lf 14630568026) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691307031) (lf 999920078253867162) (lf 3506497)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 1117024664621449384) (lf 3383707)) (node (lf 3825606697) (lf 15638012041) (lf 134706483716307) (lf 119857371365406)))) (node (node (node (node (lf 1543626759) (lf 1687715) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 8634058124478159274122) (lf 9150688575524852891828)) (node (node (lf 113810124955787) (lf 13825998912) (lf 113810124955787) (lf 113810124955787)) (lf 132504104607919) (lf 7852433429) (lf 3277079)) (node (node (lf 17044376608787) (lf 16643981413) (lf 17044376608787) (lf 17044376608787)) (lf 106115288719529) (lf 139103053717661) (lf 3473755)) (node (lf 86871888822416) (lf 175926222979120) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 110512261177481) (lf 16912769148) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 8707854109071898132620) (lf 13872496542763149099064)) (node (node (lf 11879456905) (lf 1597536) (lf 11879456905) (lf 11879456905)) (lf 100617462112403) (lf 14497235142) (lf 3309861)) (node (node (lf 120407060603027) (lf 136355683172466) (lf 120407060603027) (lf 120407060603027)) (lf 33539064422427) (lf 193520556769360) (lf 3309929)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 131951596797976))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 62128917192721) (lf 139104664527037)) (node (node (lf 14161436819) (lf 1687648) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 1794139) (lf 3211577)) (node (lf 51129237069837) (lf 35738222026781) (lf 6913024039) (lf 3309941)) (node (lf 100617059377319) (lf 5973352521) (lf 132507192074417) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 26941189365777) (lf 12470512450370236071954) (lf 3326211)) (node (node (lf 10256632912558071889926) (lf 136354072559706) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101167352135846) (lf 1810525) (lf 3195205)) (node (lf 157232243359758) (lf 139100906021037) (lf 59930565173323) (lf 10939924496)) (node (lf 12416524455) (lf 58829979607051) (lf 134156727894226) (lf 10604036126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213a4a2c4870975 0x21124a3c78f0516 0x1e1a4a4c28b0522 0x25264a487810512) (w 0x24ec4a5c6271251 0x253e1f783d0929b 0x254622983e7089d 0x21ea4a9c9490bb1)) (q (w 0x1ddc39b49558c5e 0x255e3bb86ae8e6f 0x132c3dd49598dde 0x25763bb86ee92b7) (w 0x1efa4afc9590739 0x258649d89090996 0x225c4b1c13102f9 0x1eea4b2c8ff100e))) (q (q (w 0x189c48649678c4e 0x119c2274969920a 0x1be24b6c09b12d7 0x25c61cf896f8d12) (w 0x256e496895b1209 0x1ad41cf86870ded 0x25d608e835092e7 0x22223b2c7670ec9)) (q (w 0xfbc26e49778262 0x135626a83d092f3 0x223a4bdc7770d95 0x1c9a4bec8f70262) (w 0x189c4aa497f92ae 0x2606313893a92ab 0x21ca4c1c627100d 0x25564aa892d0c52)))) (q (q (q (w 0x1b824c2c97f0a7d 0x117c3c946e18eee 0x117c3be49879252 0x1c9435f49899006) (w 0xefc4c5c1bf0e06 0x263e0ff8300931b 0x24124c8c98502f9 0x257436549938c4e)) (q (w 0x265e20784f2932b 0x249a4ccc3090601 0x267649a899b8c4e 0x253a4cfc48709e5) (w 0x268e22889a1885a 0xf424d2c7770ea1 0xf424d3c46708d6 0x1a2435b49a9887e))) (q (q (w 0x1a5e39886968d6f 0x89c13d49ab8eb2 0x4741078352935b 0x1abc365817f04ce) (w 0x25ec3a846af8d16 0x26c6144839e935f 0x26ce47d85070fbd 0x26d636887570d65)) (q (w 0x26de4478627112d 0x22a24dcc45f0a7d 0x26f645889bb8c4e 0x114a4dfc13102fd) (w 0x15944a949a39346 0x2706109826692a7 0xe7c29f863d0bb1 0x18f637787270ea2))))) (q (q (q (q (w 0x270e0da82cd002d 0x1b5a4e2c62711ed 0x6fc15c86b90ed2 0x271e17486228daf) (w 0x13024e4c0270085 0x7a24e5c3e707de 0x11941e849cd805e 0x16624e7c3e707ba)) (q (w 0x16b44e8c27700ba 0x5fa4e9c21d052e 0xd644ba49d5936a 0x1bbc359839b02fe) (w 0x1b2c368868b0d0a 0x1b2e16f82ce8d17 0x25d6125824f0ccd 0x179a4ebc6e10ddd))) (q (q (w 0x1b4413449d98b52 0x60435989db8d0a 0x277e26b864e93bb 0x6024f0c60f0c05) (w 0x22624f1c39d12b2 0x74a4f2c8b306ea 0xe0443f432b8656 0x1ca24f2c9e50712)) (q (w 0x14f44f3c76f0ee2 0x27ae398872e93d3 0x27be29e89ed8dee 0x25fc29e49f1873a) (w 0x1dbc3b886f093e7 0x1a1c397853c93eb 0x1a1c37b839c93ef 0x50c00b49f98e5e)))) (q (q (q (w 0x1ddc38d49fb827e 0x1b9a4fec7270e37 0x1dc437149ff8d0e 0x1c82501c6b11403) (w 0x208c00b49ff93fe 0x1c6c3b648239176 0x20fc46d8016940b 0x227440b8016940f)) (q (w 0x209445f8016902f 0x220c4098016904b 0x1a6c3a786bc9027 0xcaa076c0ed037e) (w 0x101427c432b8662 0x134426a43318a32 0x1a6e34286d089ab 0x55a368c9db0de9))) (q (q (w 0x21120abc159001a 0x54a0acc89f0b9a 0x5a422c011002a 0xee427948299052) (w 0x1ddc36e49db876e 0x282615a83428dbb 0x282e2ab85590cc9 0x1be42ec86890eb5)) (q (w 0x23b431488688df3 0x219c4078016941b 0x1b5634486d4901f 0x1dba507c51907a1) (w 0x1a1c35a4a118ee2 0x1ad626b864a8d0f 0xc02509c20303a5 0x1bf41df4a158652)))))) (q (q (q (q (q (w 0x6cc0da834e942f 0x155c2ac86669433 0xcae50c832b1437 0x20fe492883f03a5) (w 0x1a060df86810d81 0x1b061df82d91315 0x284a492c60f0c95 0x192c32785590c26)) (q (w 0x1564300498b8362 0xd3a50cc5531427 0x1c9a50ec35100be 0x12f250fc26912f6) (w 0x27c40b4a218912 0x6c40da83069447 0x289e04e8188944b 0x288c44f4a298292))) (q (q (w 0xed41dc84c29447 0x28b611385989457 0x28be05485370311 0xea2518c5cd0ce1) (w 0x279c2a04a33853e 0x28d630786008a83 0x1c7251bc6d10739 0xf5c2284a398ee2)) (q (w 0x28f630786469477 0x1144224805d0155 0x28fe20884f28157 0x29061b0835f0fc9) (w 0x290e447835f0fb5 0x5a522c9730301 0x5a523c80b1092 0x29265158a25944a)))) (q (q (q (w 0x207e45b881f002d 0x23c2525c2e301e9 0x17fa526c7d70246 0x17b2527c5530ab2) (w 0x16e42f34a51939e 0x7a2529c3d1139e 0xfc42bd41e98362 0x1f6a52ac5eb0bd2)) (q (w 0x295e44787ff0242 0x29661b882bd069d 0x296e2aa85590c91 0x17b252ec2c70601) (w 0x11e252fc3ef07e6 0x114422983ef085a 0x2986342875488f3 0x1f5c487850911e1))) (q (q (w 0x92c12c859894c7 0x155c21b85c094cb 0x1dde3bb874294cf 0x29a61b382130689) (w 0xe7a535c287073d 0x26943a14a6d8da2 0x16fa4d2c5870baa 0x82c2f685e9086e)) (q (w 0x25743a14a6f8396 0x25761ed80308e87 0x16fa538c9f50735 0xb9c1a84a738aae) (w 0x275c1a14a7585be 0x1da43394a778736 0x6fc00186b914f3 0x29f6108821514f7))))) (q (q (q (q (w 0xe7253fc21304d5 0xbf24cac267132a 0x19cc0014a81856a 0x28443a946738cea) (w 0x2a0e12482328ceb 0x2a1637187710d99 0x2a1e185830d0f85 0x79a544c9d70689)) (q (w 0xe4c1d441e78362 0x724546c2ab1517 0x84c42e4a8f838e 0x11a41e84a91912e) (w 0x1a2634486e89527 0x15260db85530a91 0xd0c374c6e10ed9 0x17c030859c952b))) (q (q (w 0x2a662cf8656952f 0x17a42f583f108e5 0x16c02e859c9537 0xc36186839e953b) (w 0x1492342c6850de9 0x1a143aa4a9f895e 0x283a550c39f0d0b 0x2a8e2798a0f8a2a)) (q (w 0x1d1a552c4ab0c3d 0x2aa63728aa78eae 0x2aae125825104ed 0x19a2556c1fd04ed) (w 0x2aa41a24aaf8706 0x1dc43a24aa98b12 0xd6437183448e8b 0x1a241a046838d06)))) (q (q (q (w 0x26be4d782668dc7 0x13f2558c4af0cd5 0x1c3a559c3b70772 0x1c22387c6fd0ed2) (w 0x100437e87098ed2 0x2a45234401877e 0xa1c3cb4ab5814a 0x97c1448ab790b2)) (q (w 0x2ade4a48ab69573 0x22c255dc5a10cb5 0xf5c260430f861e 0x2afe24384fc957b) (w 0x7a2560c5a10bad 0xf5c1e84ac3931e 0x2b1e1b387ce958b 0xf42564c02f0985))) (q (q (w 0x272c25e8acb8952 0x17342274acd886a 0xbc2254acf8152 0x2945114ad18056) (w 0x10141e84a23913e 0x17ac103857a95a7 0xf6c2614ad58bce 0x2b660e3833a95af)) (q (w 0xf4256dc21310fd 0xba43104add8946 0x191a56fc6470c9e 0x193a570c5630c0e) (w 0xb7c19c4ae38ac6 0x192c105857895cb 0x2a42294ae78c8e 0x7fc0f44ae98b9a))))))) (q (q (q (q (q (q (w 0x2bb6561830695d7 0x1e963d787a5002d 0xefc0018a790df9 0x29e62e585468dfb) (w 0x2bbe33082ed0c45 0xc1a0e0c1c1002d 0xb241ab4af18592 0x2bd61b9835295e7)) (q (w 0xd0a57bc4ab0cc9 0xa1c4254af98d12 0x2bee55b85c50f16 0xf422a3c5530a8d) (w 0x14ea01fc1cb007e 0xf2c29449f993f2 0x1cc43ac45278a4e 0x2bf624384bc8a53))) (q (q (w 0x17fa57fc4d50981 0x103c2244b01895e 0x134c3234b038b92 0x82c32545758aea) (w 0xfa425e4b058c8e 0x20c3c14b078986 0x217a585c8411613 0x10ec0624b0d8cd2)) (q (w 0x25fc29d443b886a 0x13da588c17d161f 0x1812589c4fd085e 0xafc1804b158592) (w 0x2c663b886b0962f 0xd1258dca0302fd 0x9643324b1d9406 0x13cc030841a963f)))) (q (q (q (w 0xdb41cd4b2189ee 0xb942fd861e9647 0x16fe21c85be964b 0x1612593c2ab0bd1) (w 0xfb40214b298b42 0x2cae10483ed8052 0x16fa38ecb190e39 0x16fe2f685e704aa)) (q (w 0x1d1e3a387570e3d 0x297c2f485b907a1 0xb94176834e9633 0x26164c2817e965b) (w 0x13a2597c12102f9 0x2ab413d4b318a0a 0xac0554aad8b9a 0x1642274b3388a2))) (q (q (w 0x27f429d4b3580c2 0x1cba59cc4e7166f 0xb2430045298a52 0x159c22d85d28e5f) (w 0x2cf61158af29677 0x217459fc62710a9 0x2d0e0fe81e89683 0x14ea5a2c62710b9)) (q (w 0x1dbc3b88b478e52 0x2d2628286550edf 0x141c42f83810f91 0x13fc2828b0d0a0a) (w 0x1c1638283be961b 0x196a5a5c4ff0a75 0x115429e4b4d93ea 0x191a5a7c44f0e4e))))) (q (q (q (q (w 0x1ba432d4b518bc2 0x54442183670686 0x47415a80db002e 0x202c42489fb0f92) (w 0x27ee22a84489017 0xd0a5a9c2df0c95 0x131425e4b5586ce 0x1f240c687e896af)) (q (w 0x27a64f4865a96b3 0x1d543ab872d0a79 0x1d5e10283048eab 0x2d6e30982c10c01) (w 0x14ea5aec6071691 0x19d432a4b5f8e4e 0x35c2734b618ba6 0x2d96307866496c7))) (q (q (w 0xd1a5b3c5c90ce1 0xbc25f4b698262 0x2db6194830496d7 0x19625b7c2030af1) (w 0xb043014b718c0e 0x2dbc1824b738c26 0x2dde09884e896eb 0x13ca381c703077d)) (q (w 0xb943114b798816 0xc125bdc5ff0c0a 0x170c3384b7d9592 0x2d4e5a9860296ff) (w 0xefa5c0c52d0ce1 0x1cc4390470f8e1e 0x2e0e25484f28e43 0x14f25c2c15109f9)))) (q (q (q (w 0x4742734b8789fe 0xd24125822c9713 0x2e3637486589717 0xe7a5c7c02f060d) (w 0xc8c3254b918616 0x15261dd85489727 0x292a4e4c2011391 0x6dc2a34a4b81b2)) (q (w 0xb460da82d08a8f 0x187a0f6c1b103d9 0x1564310461f8ab2 0x123e1dc848e8c43) (w 0x8ba116c1b30459 0x6cc119422f8366 0x8c60d982308467 0x7aa20cc3b70831))) (q (q (w 0xed41ee41eb8362 0x18762ac861c87bb 0x271a167c1b5059d 0x156431149c78ab2) (w 0x8d60d982348c47 0x16f220ec3b70839 0xedc20d45bd8aae 0x105e1db84168837)) (q (w 0x268220fc3b7083d 0x15542bb49a1876e 0x15e62aa85788aef 0x15ea2e0c5570b81) (w 0x14bc198457b8aaa 0x1b2e0da86ca8663 0x2b3a55fc52d157d 0xe5c55b4acf8a6e)))))) (q (q (q (q (q (w 0x2ad604f8ab4956f 0x2a0a552c5591549 0x14dc5744a838366 0x29e60db8a7895d3) (w 0x2bba592c5591649 0x6d45c54aef895e 0x27360d889cc9717 0x100a306c5510c19)) (q (w 0x6ac10b4403875e 0x15b62a6856c842f 0xaea305c5510c15 0x6b415c42bb835a) (w 0x169e2a785a68573 0x77223fc3b108fd 0xeb41ea41dd8352 0x6be0d78544875b))) (q (q (w 0x2b5a1eac52f147d 0x17344b645458a66 0x28fe1cb8afa92db 0x274a4cbc52f132d) (w 0xed44e749d38b8e 0x2b5e29a84c0939f 0x2b320d6c1ad0dad 0x6ac53e46d79456)) (q (w 0x29461da8a5094fb 0xa529c1cf14a5 0x19fc001467d8cfa 0x19de33b80028cff) (w 0xa33cc6790005 0x1ae40df40038cf6 0x1ae635d81be8cf7 0x6fa35dc6bd037d)))) (q (q (q (w 0x1bfc1df41bf8d7e 0xefe38083be8d7b 0x1a8a354c7710d51 0x1cc435546a38ece) (w 0x1a6637d86988d57 0x1ab2352c6fb0d49 0x1da439a46ad8df6 0x1a563b486948d7f)) (q (w 0x1b0a34ec7690d39 0x1dac33b46c38ed2 0x1ae63b586b88cef 0x19e235ec76b0d79) (w 0x1d3c00146798ec6 0x1aee3a786ba8007 0x1a3a1dfc74f077d 0x1c9433e468f8e4a))) (q (q (w 0x1bee39287028cfb 0x1b6a349c6ed0d25 0x1bb433f46db8dda 0x6c60d880168cff) (w 0x5a0e2c1c5002d 0x6cc00b41b7836e 0x6d60da80168367 0x5a0e1c1c3002d)) (q (w 0x209c00b46ed9032 0x1c063f380168dff 0x5a381c82d002d 0x20cc00b4725906e) (w 0x1cd641d80168e63 0x5a3a7c82f002d 0x240e940178efe 0x3e00781d28013))))) (q (q (q (q (w 0x74a009c01303a5 0xecc0d741d39036 0x230c41441af8a96 0x1d8e1dd85468a97) (w 0x2c923b3c55314f1 0x15645774769894a 0x6de1dd81b68ed7 0x1bfa376c3ab0dd9)) (q (w 0x230c0e946ff9182 0x1c063f9870083a7 0x1c92381c8c70e05 0x233c398472591a6) (w 0x1cd646b87348e63 0x5a3a7c8cb0e9d 0xddc19540178f12 0x1dc61da8a528657))) (q (q (w 0x195a3bfc12716a9 0x6d23c4c3430dd2 0xe6a3f3c00f0012 0x10e42f5481986be) (w 0x209e02f82309037 0x552414c00715d9 0x8c2416c35100be 0x20be1ab83510496)) (q (w 0x5fa419c00d01ba 0x75418248378e3a 0x23062518b009077 0x230e30084a50c09) (w 0x1144224805d0839 0x17b412a8a729197 0x1c742754a538bce 0x19a412c85bc94f3)))) (q (q (q (w 0x2bbe1b58680959b 0x180a57dca610bad 0x19d432b4b018c46 0x19d658d83448caf) (w 0x3c0098009148d 0x2c9623d86029637 0x1c0ad4b55856a 0x2e5e1658300972b)) (q (w 0x19aa5ccc2b51331 0x18ac42a4b9b86ee 0xe043344b9d90b6 0x167412785c0973f) (w 0xac0d84ba18b2a 0x2e9615a83009747 0x2e9e2d386fb0e99 0x1a243bf4ba9848a))) (q (q (w 0x2b343324bab8e46 0x18643324acd8c32 0x2e862078ba0975b 0x192a5d7c47b0979) (w 0xe7a5d8c3090c0e 0x142427346f98df2 0x37c4144bb38246 0x2ed601684c29053)) (q (w 0x2c6a5dbc9eb0a7d 0x1c3c23f4b1b90a6 0x2ee629a84bc8e1f 0x2eee28f852107a1) (w 0x19c257bc4a915ed 0x168432a4bbd8966 0x17ac1f885e8977f 0x2f0e4f5853a9783)))))))) (q (q (q (q (q (q (q (w 0x17fa5e2c2c10601 0x18025e3c6150906 0x2f2e1608bc98c2e 0x2bf24ecc5c313b1) (w 0x1a043a04bcd8a5a 0x2f3e3b786588e83 0xe6c5e8c9ed0a75 0x2f56525811a97a7)) (q (w 0x2f5e1ab837f0461 0xc025ecc37706a5 0xd7c4fc4bdb938e 0x2f7e289853a97bb) (w 0x27625f0c9f302f9 0x3825f1c3ef07e6 0x36c1804be581de 0x180c08e8a0897cf))) (q (q (w 0x167c2f74be989ee 0x20ce06f883297d7 0x16742ca82210b81 0xdcc110835297db) (w 0x1ac451c8bb297df 0x2fce16482fe97e3 0xf425fac3090735 0xea228bc51b0a2e)) (q (w 0xd9c4f44bf78646 0x16d433249e98a26 0xc1416f82d097f3 0x13143254bfb860e) (w 0x2ffe25089a097fb 0xf42600c56f07a1 0xf42601c4d3099e 0x253a26cc4db09b2)))) (q (q (q (w 0xe6a26dc4a9086a 0x253e1b086591762 0x19aa5d8c6210c95 0x602602c5b114ca) (w 0xe6a081c0bb0206 0x4fc27b4c0786c2 0x302e1b0839c9813 0x303630d831d0c91)) (q (w 0x303e2d8837f0cd5 0x174a608c2c7060d 0x1cb4530865515c2 0x192a570c7291422) (w 0xe343354c13863a 0x18643234c158b62 0x3066193864e982f 0x188260dc9ff09cd))) (q (q (w 0x27da60ec5790392 0xe3458d49f788aa 0x16ec3354b1b8716 0x30861b089f8983f) (w 0x304a611c3eb097d 0x29c432c4c138c26 0xb24110834e94e3 0x309e2468604984b)) (q (w 0x30a62dc82a70bdd 0x1f22615c2c90601 0x13fc28386691636 0x30b62e786709637) (w 0x13ca617c0fd02f9 0x2d92618c4390862 0x30c46014c338a32 0xf4261ac4870a5a))))) (q (q (q (q (w 0xb241a84c37886a 0x184c16186029873 0x300c61a8c329877 0x199c1c085249867) (w 0x199a61ac60f16ca 0xdcc1d44c3d8b6e 0x31060bd84e6987f 0x2d66098812716b1)) (q (w 0xf42621cb671095 0x93c1164c458b56 0x31261ed84c0988f 0x312e1e3861915cd) (w 0x291a626c4a507a1 0x100a627c095011e 0x7a2201ca170e12 0x16c433347098ae2))) (q (q (w 0x16b415385ea98a3 0x12bc252899698a7 0x2b3656683d098ab 0x2eb65078bad07a1) (w 0x113a62bc5290bad 0x182432c4c5980b6 0x31761e3852498b7 0xe7c146828f0d01)) (q (w 0x318616981ac98bf 0xea42b1827d0ba9 0x2ad40c44c638c92 0x4743f4c1310fd2) (w 0xb2442688431672 0x210423d84870916 0x151c31785ff0c02 0x1954303884910aa)))) (q (q (q (w 0x215c2d087291422 0x182a55ac85f1096 0x14ea3afc6fb0ebe 0x2e744278c43156a) (w 0x1fa44214ab590b2 0x18bc08e88410592 0x121c245884d09ce 0x151c2ff860108f6)) (q (w 0x2124393871b10aa 0x2ad4621860f1096 0x213c29d8b9d10ba 0x2ad62178aca8fd3) (w 0x196a3f4cb3f0fd1 0x126c3af4c4386d6 0x195422b82dd85ba 0x16845708b3b0cb6))) (q (q (w 0x211c42885c910ae 0x1cb4530885d098a 0x212c33887291422 0x215442f88590be2) (w 0x31964278b9d0fd2 0x113a633c3eb0891 0x313c5238c698826 0x122c25e4c6b8b92)) (q (w 0x3124635878098db 0x31ae29e845508be 0x31be24186110bfd 0x113c22884091589) (w 0x31243c08a47189e 0x212429e845508be 0xb7432a4ac590a6 0x2b0c57842dd8cb6)))))) (q (q (q (q (q (w 0x210c1ed8ac38592 0x139c1fd8b590896 0x313c25e847b09c6 0x202c55f484398da) (w 0x121c1ed84430c0a 0x1c6c421884d128a 0x115c3c082dd0eda 0x14f422a83df08be)) (q (w 0x151c2d08c6f158a 0x21046368c6b10ae 0x211c42888490c5e 0x217426288590be2) (w 0x53c27e478190aa 0x31943c0480b891a 0x2e74427884b10be 0xfac26047818fd2))) (q (q (w 0x191c4298ae71083 0x13145ce87810c1e 0x25aa3c0c85d0fd2 0x2cfc3c047e9880e) (w 0x210e2e286708f03 0x11223c0c7811096 0x11945494851880e 0x11a42b78a5290af)) (q (w 0xf4242cc5c507a2 0x25ae2d48be315ee 0x180a549c2e1059d 0x10bc56e4ac5858a) (w 0x1e04299884a95bb 0x130c22284f48f03 0x15145234af78a5e 0x121c1ea84f7027e)))) (q (q (q (w 0x14bc28987c909fe 0x14144268b9d1096 0x217e427878110be 0x123a523c48d1811) (w 0x62c26e4b3f8942 0x2d063078b4096b3 0x212c5f1c5330ce1 0xc9c5ba86489813)) (q (w 0xb3c2de83c5168a 0x18041c5838d0916 0x19a458d8b0d0bfe 0x2e7427f88530cca) (w 0x1e0428387c910be 0x21544248547109e 0x2e745a0885e8f93 0x30242e485c50f92))) (q (q (w 0x130a3e4c84d1096 0x151c5e384dd07ae 0x13cc4cb840509aa 0x21245e684871866) (w 0x2e743c084ff10a6 0x212c3e4852f10be 0x1e0629786708a8f 0x26e43e4c5290bb1)) (q (w 0x122c25d484988be 0x27fc1a2484d87ae 0x121c1eb84ba909f 0x2156199864e90a7) (w 0x188242fc2550ccd 0x2c6e3248b0d8956 0x2d0622f8c571371 0x1ea3e4c7c90a7d))))) (q (q (q (q (w 0x49c273407b8866 0x2dd62b185d8968b 0x3b25cec5051841 0x41c24e82d9019a) (w 0x59c27381f70482 0x1c6c1cd839d02d2 0x1ccc393896f0d5a 0x127436040cd86be)) (q (w 0x59c0fb8241084e 0x83c13340ed82d2 0x9061b687ca820f 0x1224261844509f9) (w 0x111618a887a85b3 0x1b0643c862b10e5 0x21ee28289ef1815 0x268a604c3670cb5))) (q (q (w 0x15141ed84c10942 0x2d365a68c0a9347 0x2f4a610c6851581 0x1962627c4cb062a) (w 0xb6e1b4839b05b6 0x31961b08a891815 0x31ae095812f0cf9 0x139629e89fd09c9)) (q (w 0xe6a5eec50717b9 0x203a638c35b0622 0x31ce4388013001e 0x31ca63ac5071671) (w 0x12842ff4c738012 0x31e61e88c778956 0x9da63dc38106a5 0x7ac13d4c7d852e)))) (q (q (q (w 0xb843344aad955a 0x9e4541827a98ff 0x5240a2880e9507 0x165c21884189903) (w 0x21c46394c838b3a 0x3216166835098e7 0x219c40789c3184d 0xb0c3098600990f)) (q (w 0xd4c06d834e9913 0x323612885ea9917 0x5fa647c12714d1 0x8240224c918246) (w 0x1ba455d41198232 0x112a104c36714d2 0x1142649c3db012a 0x13da64ac3db012a))) (q (q (w 0x150455d4c97941e 0x3074573454188be 0x167c2eb4adf95be 0x71c14b8a54983b) (w 0x2b0410989ae9933 0x326e2168472935f 0xe52544ca890739 0x13021cac25105c2)) (q (w 0x128c61b4c9d967e 0xb3a61bc4fd09f2 0x327e30285ff05ca 0x1302650c05f1505) (w 0x1514574845117fe 0xfa41ee4ae987b6 0x328e26184bd17ff 0x1812652c4870c09))))))) (q (q (q (q (q (q (w 0x329e24385ff05ca 0x1812654c23b14f5 0x32ae2438ca7059e 0x30861488c211815) (w 0x32b60d981b104f5 0x2ba62e680a915d1 0x173422780631559 0x32c65428344995f)) (q (w 0x2f92659cb67120d 0x12842604be58916 0xd0265ac3db0a8a 0x311c2ca4a85950a) (w 0xf9c61b4c478b3a 0x162a229c453089e 0xb441804cb7954e 0x2fec0f481c903fe))) (q (q (w 0x76c0eb8a7a9973 0x32ee21c852483b7 0xd2c65ec6690cce 0x144c1044cbf8c02) (w 0x330e14587849983 0x158c30386570ba9 0x248232bc64f0c96 0x1b541324cc594b6)) (q (w 0x33261728666998f 0x30fa5c8c2891721 0xfcc4204ccb854a 0x2e0e2c88b829083) (w 0x333633c869100cd 0x192667c3670fbd 0x2ffa668c24f04b6 0x2ffe26184bd005a)))) (q (q (q (w 0x102c27c84390b35 0x335612c85c099a7 0x335e65c802b17f5 0x12f2542ca8504d5) (w 0xa1c6054cd989ba 0x4ec28e84f899b7 0x2f5e5eb835099bb 0x9941a081d51501)) (q (w 0x1802540c6d50d12 0x7f45454cdf8ec6 0x297c6224a8b838e 0x4940728166988b) (w 0x3386307872e824b 0xb842cd8349059d 0x16bc3328667085e 0x13b41a4859a99c7))) (q (q (w 0x300a276c6650cce 0x37c6718ce58772 0x339e30786010bfe 0x155c16784ed1869) (w 0x338c63b8ce703a2 0x183c30085ff01be 0x16c41bf866689db 0x1b2c16f85550fce)) (q (w 0x13b43258b050c8e 0x18042ff83b901be 0x10c42ce44ed8c1e 0x20c3c54ce38b2e) (w 0x135c0d04ce78fea 0x33ae317886299d3 0x18bc4724ced9152 0x2412678c86919df))))) (q (q (q (q (w 0x24a2679c86d0c5e 0x244a67ac8770c5e 0x33e64388cf78c5e 0x17fa67dc62f10d1) (w 0x4843e94cfd890e 0x1f7a67fc8850fea 0x340644988030242 0x2a82681c0fd1489)) (q (w 0x18bc3ff4aa18512 0x21f2683c7eb1a0b 0x227a684c92f0c5e 0xd4a685c5d50512) (w 0x3436671859719aa 0x343e1f783f10c99 0x247400780090e49 0xa6414980089a23))) (q (q (w 0xa641498d109a27 0x3c00488129a2b 0x6c413a4d17911a 0x74c00780090366) (w 0x9d402c8ba29a33 0x4c68b4ba384ee 0x346e6458ba29a2f 0xd4a68cc0131a31)) (q (w 0x347610c8d1b9a36 0x347e27784a3091d 0x1ff4004800f0e01 0x187a690c7fd0026) (w 0x205a691c667095e 0x229c004800f0026 0x349e0f283069a4b 0x34a630088c3138d)))) (q (q (q (w 0x17a42f6843714e5 0x2ee608b8bb894e7 0x34ae1ab824b06a1 0x303a696c2e7069d) (w 0x348e1bf85b11a46 0x382650cca104f5 0x2ac430f4d2f821e 0x10e42e385bc9563)) (q (w 0x25d433486670462 0x16f42e382309a63 0xf2c257866b049e 0x171c64c4d319a62) (w 0x34b616f8d2c9933 0x34ce10281ff04e5 0x23a230ecab10c39 0x141c3f24ab188be))) (q (q (w 0x1d542ec4d358a0a 0x34de08b84c08eab 0xd340d98307005e 0x14d4515805f028a) (w 0x2ee4243815a9a73 0x1c69382d10316 0x1d9c3004bb98636 0x1f8c265879e9a77)) (q (w 0x23fc26587b29a7b 0x15ee420857a9a7f 0x130401884d30231 0x12f432285fe9a83) (w 0x222428387cc9a87 0x351e2dd86669a8b 0x328a6a4c5a90bd1 0xbc64e4d4b8916)))))) (q (q (q (q (q (w 0x2c4c20d4c9d9592 0x28c0c44d4d89fa 0x4626a8c5351a9f 0x172c641411987ea) (w 0x35562828b389aa7 0x6226abc14d06a5 0x2bc0c44d59805a 0x356629a8d589ab7)) (q (w 0xf141e5848f19b1 0x1f54289890099b3 0x170c3b14d5d9a6a 0x358630786669abf) (w 0x354a6b1c4390b79 0x172c4d64d53844e 0x2c963038b24935b 0x180a531cd5d14c5))) (q (q (w 0x19a26aecc8501ba 0x2d026b1c6671ac6 0x283c2924d658996 0x359e2578bbb086a) (w 0x192432583f316dd 0xf1c5b7864e9ad3 0x35ae6b486210956 0x35b620a814309f1)) (q (w 0x761f2801d0069 0xd623a83c508ed 0x9d223ac3cb08e5 0x11de337824f04aa) (w 0x35be15382ad1a41 0xea26b8c5f90a91 0x359c3354d7386ee 0x18ac3ff4d678cce)))) (q (q (q (w 0x35de03081529aeb 0x300a6bcc62b1009 0x35d44024d7b8b6a 0x35fe23883d09afb) (w 0x19a24b8c27d12e1 0x1341a24d818716 0x84c4bd86e104ce 0x360e1098586809b)) (q (w 0xc02105c20b0609 0x103c2274d859a52 0x112c337844c9b0f 0x11362e285ec8897) (w 0x19b26c4c323187d 0x15e26c5cbbb071a 0xc8c3274d8d8b8a 0x364606f82d09b1f))) (q (q (w 0xea26c9c2e50bf6 0x9d26cac293070e 0x172c3384d9780b6 0x32be0508cae9b33) (w 0x9e24e8c22913a1 0x12ac6224d979b2e 0x31163278a730c92 0x6240a481451491)) (q (w 0x36762b88a729b37 0x367e25d83eb0c9d 0x1b0c35e800103b9 0x7d42b6873b0e7a) (w 0xa9463940018a9a 0x10dc2cc473b8556 0xad430382ee886f 0x59c1a1865901c6))))) (q (q (q (q (w 0xd9c3548a011422 0xbbe1af89f081c7 0x347a3b3c3bb0ecd 0x15c03d49f181ba) (w 0x2dbe2aa8b6e80f7 0x28b24a2c52d1289 0x14d40c44a2d8b96 0x33762988cdc9a3f)) (q (w 0x7255ac3b71569 0xee456e401d83e6 0x30a62378c2895bb 0x3252428c5c910a1) (w 0x14cc6494c958a66 0x1f9e00987e69927 0x32d26d0c52f16cd 0x170c6a44cb58a66))) (q (q (w 0x31262998c489a93 0x214a6d1c5331579 0x14cc57448538a66 0x36963378ca295d3) (w 0x2742691c1cd1a45 0x134c6cf49d18b96 0x2bfe0058afe9b3f 0x2dea590c9db1641)) (q (w 0xec43874b7b949e 0x312e1e78c4a8e1f 0x100a3afc5510ebd 0x17345564403875e) (w 0x32be0028cae955b 0x35a261bcab3186d 0x73c6c54d6994b6 0x82e101820a9b17)))) (q (q (q (w 0x2c626cec1c71b39 0x14bc16c4b19839e 0x268e00589a285b3 0x76a229c52f08a5) (w 0x1405941db8352 0x18c20c40b18162 0x2c0a059c5950b2e 0x74c3f34b038a5e)) (q (w 0x2136299884c8fcf 0x36926d1c4d31b45 0xb346ae4da58b9a 0x2e862e48ba09abb) (w 0x3262657c533195d 0x14d46cd4c99839e 0x268e29989a29b37 0x3325dcc0051771))) (q (q (w 0x93c2de40cd824e 0x345e4468d169b4f 0x36a646186230c01 0x36ae002800702a5) (w 0x2e526d6c36d14e1 0x114a5cac189000a 0x117c4364daf881e 0x8ca6d8c1950f06)) (q (w 0x36ce13a8d97049e 0x34646dac3190751 0xc7c18c8d189b6f 0x36ee21684189b73) (w 0xf346dec5570165 0xb426e0c5531b7f 0x1c0f44dc381b6 0x155c2f44dc585a2))))))))) (q (q (q (q (q (q (q (q (w 0xf742604dc78aaa 0xc041728dc29b93 0x35a41824dc38312 0x373602f8ba29b97) (w 0x373e49785651285 0x8b26e8c5310ce1 0x374e2cb859500c6 0x6c23a0c7410ad9)) (q (w 0x375e1828dd583ca 0x19246ecc2e50601 0x165c67185c09bb7 0x3c0098cac9bbb) (w 0xa4c14c81d31a26 0x3c00987349a27 0x2d026efc9210012 0x14d45154de18b42))) (q (q (w 0x379625284bc9bc7 0x379e5d98a050cb1 0x37a61b983711a31 0xd426c4c2a51b11) (w 0x73452c8827904e 0x7a417e4deb86e2 0xb2469442fd800e 0x37be3a3858a9bdb)) (q (w 0x30f26f8c7631b51 0xd3a6f9c5b70c3a 0x1d9c6dc4df5849e 0x26ac05d4db98aa6) (w 0x3c00981b69357 0x1f9a6fbc5530012 0x4c0d84df9857a 0x37f60e9800f1bf7)))) (q (q (q (w 0x18826ffc293187d 0x182449c4e01894a 0x9b41d44609927a 0x1baa52cc37114b2) (w 0xa641d44e038d76 0x552703c3331c0b 0x322e645835300c2 0x319a56fc4af15bd)) (q (w 0x2fb2633c57907e2 0x2fb61dd83b70782 0x19fa704c52f09f9 0xdf46fc4e0b81f6) (w 0x166a706c35706a6 0xaa46fc4e0f8a92 0xb241a74e118546 0x38566fc83009c27))) (q (q (w 0x18743334e1783c6 0x28ac1f48aca9c33 0x348a565c4bd0986 0x386e1b982211c26) (w 0xc1270ec59d0b79 0xfbc3274e1f8056 0xaf431043f187e2 0x16455546218592)) (q (w 0x1672710c34f06ae 0x9542cb4e238b96 0xa2c3be4e259bba 0x38a63a88ac09c4f) (w 0x1962715c9830ffd 0xc02592c4e7164a 0xdcc1b88d21063e 0x14ec4f38c5a9c5b))))) (q (q (q (q (w 0x38be58d8d8e93cf 0xb246be4e318ae2 0x193a716cd071c5a 0x37da586c649161a) (w 0x2afa719c31d064e 0xe6271ac05f00c6 0x4c3d24e378da2 0x1ee400487b9001e)) (q (w 0x20ce41986028f4b 0xc1258fcb1f0cd1 0x38ee1928e3983be 0x38f600980090365) (w 0xc8c18f8df71b51 0x14b429988dc9c7f 0x3c004881e9c83 0x9d2721c8e30026))) (q (q (w 0x391615585c703c2 0x1fd467f80830ce9 0x16d42394e47910a 0x21a2724c5e90bda) (w 0xc140ecc8e503b2 0x39453d4e4b83aa 0x20405b816301d2 0x1b9c34d86ab04d6)) (q (w 0x20613f83450dca 0x16d405bc42d0bdd 0x17ba072cd490836 0x198c50786611a1e) (w 0x49c46e853109f2 0x1ec47258081023a 0x238c3c58e470326 0xd6445a88e1103a)))) (q (q (q (w 0xccc0f783890fa6 0x84c00c800b01ca 0x239c1198e451096 0x390c15585711a92) (w 0xddc44283870706 0x3960f18cf08103 0x624132811d1961 0x3924723866f1c96)) (q (w 0xec01283890102 0x39410680390f16 0x391442588850426 0xddc6a488e70466) (w 0x15c419982ab06b2 0xe1c1c18e43103e 0x192432f85e88073 0x39615583a88103))) (q (q (w 0x3a633385e30c91 0x26fc0b1c1210fa9 0x18ac447441b82fe 0x3a607483a88a63) (w 0x6c431682ff0e75 0x2468882a503a6 0x186c3f38013001e 0x39407485590c1e)) (q (w 0x3442072c3a9054a 0x37dc3f38a350c5a 0xe1c3188cc50026 0x31ca074c0e50706) (w 0x240d880e905fe 0x331400787e70026 0xe0c1c381d30c62 0x370c0f640e981ca)))))) (q (q (q (q (q (w 0x1c0cf8041041a 0xf4423780af09ae 0x215c33785c707e2 0x183c30c8b270bde) (w 0x34324864f0cbe 0xe241bb8007002a 0xaac07285710396 0x183c324404181d2)) (q (w 0x15c44ef819e815f 0x7b6072838901d2 0x2aa2040c5c50101 0x15c4040420d8426) (w 0x20607482ab01ca 0x130a2dac0051945 0x123c2da81c11ab2 0x56a2f1c1cb186e))) (q (q (w 0x249a2dac48f0b6a 0x1cee49986618c56 0x178c2da814b0071 0xfc464d84730782) (w 0x186459385ef0cde 0x7b404086490cbe 0xaac072838906ee 0x3a42b880af0082)) (q (w 0xfc423783d08073 0x39432f86190bde 0x3a42b882ab0396 0x58e09881628103) (w 0x7b607485710c91 0x2c00885c5103d 0x7b432f8081164e 0x15c402080e50072)))) (q (q (q (w 0x18b4639403981d2 0x4c00487250646 0x155c3f38a35001e 0xccc19685b71bee) (w 0xddc1a740418072 0x39631787028103 0xcb4199832318e6 0x18bc63940e98072)) (q (w 0xcb419981ed8646 0xddc33343f18072 0x241f889128b6b 0xe4199832d01d2) (w 0x3a467b800e81d3 0xcb4199832318e6 0x7b448940e98072 0xcb419980e90026))) (q (q (w 0x171c2a340e98072 0x18b4317892a83db 0xc8c2f1c6c107e3 0x3a41c38d610072) (w 0x18bc3dd40418082 0x1b0631788f681d3 0x212e315862d10e5 0x3c00980091049)) (q (w 0x2aa631287c094f7 0x2c9e48586251219 0x30de09381310f8d 0x33de47e862511fd) (w 0x26fa687c1230f99 0x5a6a4c267136a 0x240c53d4017801e 0x4c004870294f7))))) (q (q (q (q (w 0x3442722c913001e 0x20c6a44d118026 0x392e31287e09c8f 0x391a726c083137d) (w 0x1e644028e4f8426 0x2b2c27b4e519266 0x394e29684871626 0x32a272ac5cd1669)) (q (w 0x395e1348265009e 0xe725e4c2c31791 0xc2c1cd4e598512 0x397621e85c09cb7) (w 0x7d62ae81f50ad9 0xb9472fc2e90601 0xa1c0418a449cc3 0x182c36d87609cc7))) (q (q (w 0x2ff215cc2d50572 0x1b6e32c853b0c0e 0x2ff62ac85550c8d 0x2ae655c89491159) (w 0x9d26c1c5a11b05 0x2dea732c34f05f6 0x399e1dd83b90786 0x39a61b9821f1c25)) (q (w 0x379e1b685091bcd 0x39ae19783371c85 0x375a736c2c90c05 0x73456c4e6f94ba) (w 0x39c642784e895b3 0x361e2e4852f1b0d 0x2bba739c08302fd 0x13c10b4aef86d2)))) (q (q (q (w 0x143c28587049ceb 0x99473a82689cef 0x99c01081dc9ceb 0xf8c29f402184ca) (w 0x10022e9c45b0ba6 0x1006282850f0a16 0x1002287c2251c41 0x29844f58abb0ba6)) (q (w 0x1bc437a86f71422 0x82200c5a1073a 0x9da010c67b0d86 0x141429e45d38452) (w 0x388605082768d87 0x29c43b9863b1785 0x18cc5e94e798cb2 0x113a31ace790c6a))) (q (q (w 0x19ca5e9c08f0822 0x101c2cc4e79825a 0x102c2cc4e7b8b56 0x14145384e7d8b56) (w 0x196c2c184e89cff 0x3a061ef870e8b07 0x2c965088a391649 0x3a0e309832d0c95)) (q (w 0x1bf2361c45f0d85 0x32400f86fd87be 0x19642138049093e 0x5fc0be853b0a7a) (w 0x27ac3b6816902ce 0x1b9c37086ab0d0e 0xd9c09085130686 0x4c42828be08093))))))) (q (q (q (q (q (q (w 0xb8416f8a32893f 0x192c1f985789d0b 0x255c3778e5a9d0f 0x141c5a24e89985e) (w 0x3a3609083429d17 0x19a2747c50705dd 0x141c5e14e918c1e 0x10e41e84bc38dce)) (q (w 0x39e2749c5eb14be 0x141432c41298252 0x3a5630c88569cf3 0x19f274bc27d04d1) (w 0xb3a74cc087010a 0xf842b64e9b81be 0x8fc12285d70baa 0x3a7e2e185ea9d3b))) (q (q (w 0x12a47494ea18b52 0x26d64da82669d27 0x3a8e28281311649 0x114a752c5050c69) (w 0x3a9e2ce8a9d00be 0x3a8e0988a091d45 0x3aa637786f10dc2 0x1c5e35e87170999)) (q (w 0x3aae12482550b31 0x168402684010b11 0xe7437787770426 0x3002026c3610512) (w 0x10062f585ed0b72 0x1004237c46f1afd 0x35fe10983409803 0x1d7c0de82d5174e)))) (q (q (q (w 0x196c32c84250936 0x1bc41ef86e11422 0xe7443d8b9d0dde 0x31820dec50506c2) (w 0xb561a2834101aa 0x35aa3afc2a70349 0x199a5d3cd6905ca 0x2eea756c2e905ce)) (q (w 0x24940578e9107e6 0x303430d8e869d5f 0x3a1e30d8d62981b 0x309a758c5091649) (w 0x156c2ea4c278596 0x3ad641d826a9d67 0x270275bc55d04d1 0x3932658c2131962))) (q (q (w 0x17a2587c505161e 0x91c6664c45988a 0x3e407d842b0096 0x2cbc0b483450cb6) (w 0x1adc35686891422 0x4841b387330e52 0x91e19183008097 0xc32215c0270235)) (q (w 0x754131430d850e 0x4741a98305041e 0x1adc1ce817f06b2 0xc1a131c96f0daa) (w 0x4c004800f0362 0xd4a666cdf903a6 0x18ac4964eb9849e 0x1ac450886da9d77))))) (q (q (q (q (w 0x17b236dc9570e4e 0x13145af4ebd8ae2 0x380e701836e9d7f 0x278a760c45f1279) (w 0x16cc2cc4ec38106 0x3b162b88c448b67 0x16ca763c42107a1 0xa1c7614ec98442)) (q (w 0x3b161558ec49d87 0x2bd2558cab10f15 0x2c4257acc3f0492 0x21c6354b118246) (w 0x5d40b683509d97 0x3b3e5b783049d9b 0x3b4629d850511b9 0x11b42b882ad0bd9))) (q (q (w 0x3b5604682769da7 0x111654384450f4d 0xc3e543830f0f55 0x9e2543c6251241) (w 0x38f276bc1df0eae 0x199a71ec1d3001e 0xcbc3254ed98aae 0xcdc08d4edb8c36)) (q (w 0x2c146fb403d807a 0x55276ec60f146a 0x27e276fc013001e 0xdec53d4ee18512) (w 0xbcc1344ee386fe 0x1a142ea4ee594d6 0xa9c15687e69dcf 0x98c1848a6a9dd3)))) (q (q (q (w 0x3332131c28712de 0x37d2775c3250636 0x39843334df586fe 0x3bac1804e6186f6) (w 0x2c462838b109dd7 0x18d2776ca4f1239 0x209c1a74eef86da 0x344648e8d10904f)) (q (w 0x19bc6fb8e3d0b2d 0x3ae61bf8eb89de3 0xbfa57dcafb0d65 0x240078ef38362) (w 0xb2475c8e189deb 0x3ae650d83510fce 0xf3c505c5251415 0xdfc75c4ef7879a))) (q (q (w 0x17ac2bc4eb9838e 0x3bee2998cf09df3 0x3bf649e850511f5 0x3bfe3ce85050f19) (w 0x9a2258c4b11495 0x3c06377897b05ee 0x3c0e3ef836d1279 0x1e4a4f6c9ed1361)) (q (w 0x12fa782c7830c5e 0x18a443e4f0787ba 0x1abc3774f099286 0x38f476f83568d5f) (w 0x1abe357839e9e17 0x1436288850d0e09 0x7a2288c9570c79 0x80c26b80f10856)))))) (q (q (q (q (q (w 0x3c619489df060a 0x123c215c9cd097d 0xb24182820301e2 0xc0426b89df0346) (w 0xca452e85350a5a 0xdc0f440f19df6 0xc1410184b10236 0xc0426b89df0c96)) (q (w 0x3bec19480f1032e 0xd6431d86ae806f 0x98c3998ed10c6a 0x1fd447782870a0a) (w 0x14b4476878b1c82 0x9aa078c53519ce 0x1a2c107826383aa 0x18f61648e1315e2))) (q (q (w 0x3c64b480f10a8d 0x18941848c2b11d5 0x1e2c3fa82870d5e 0x151c29a8ce711da) (w 0xb244cc863c8d17 0x3c41c0868a8c7b 0x14d40d180371df6 0x37d477540f18a66)) (q (w 0xdc07889bc8d17 0x1f4c77788ee81e3 0x14b453188df11da 0x92421d8a9e8d5f) (w 0x384c335866700fe 0x3bac08a837f0c7a 0x23ac16483010d16 0x151c47687f50c4a)))) (q (q (q (w 0x14b40cb8ef70a6a 0x3bec01b85330d5e 0x14cc44f80f1032e 0x237409387d2806f) (w 0x45610382b081e3 0x9a421dc3091075 0x14cc442463d94d6 0x1a6c3778ee48d17)) (q (w 0x26fc14386b312ae 0x339c4348e410f16 0x3b72357c5350a66 0x80c21549998fce) (w 0x277c32583051b26 0x1abc215c3290602 0x26fa357c54709ae 0x39043c5830d12b2))) (q (q (w 0x14cc673886911da 0xc24182430d8a6a 0x1a6c377863c94bb 0x26fc14386b312ae) (w 0x14cc6738e410f16 0x10ec1cf463d8a6a 0xd84751443b84d2 0x189c3c94edd9402)) (q (w 0x18f41864ee58f36 0xdc2a3868b0d5e 0x18f6317888e861b 0x1b9c1ce82610689) (w 0x109c37e42618dee 0x14f429d849d0192 0x27ac0b3816912c6 0x141c13086ab0d0e))))) (q (q (q (q (w 0x390407887d306be 0x21445a881d11c2 0x3262968533010e 0x35c21385f51d01) (w 0xd0c29e853b0926 0xd7c2838e8b02d2 0x238472080f10fa6 0x255c393852d0a66)) (q (w 0x1ac43548a011472 0x32629680c90836 0x3c63e5862f0fb5 0x59e1cd8b990685) (w 0xdc2a380c91109 0x237c18681970a66 0x10ac3f540c98a66 0x38ac29a84d71a0a))) (q (q (w 0x227c29a80370192 0x7e433d40378a66 0x10945d440c98ce6 0x193a0b4c6550cb2) (w 0x1d6c262853916ea 0x14003815483f3 0x109e4fb86f6861b 0x10ae1cd89b11e05)) (q (w 0x207a24ec7e71e15 0x5a354c151029e 0x1f9a00bc0090026 0x14ac27d46af85ca) (w 0xee41e183b70782 0x14003815c89f7 0x27de1ac825c8dfb 0x192a5ccc13110c1)))) (q (q (q (w 0x15c43274ba98c32 0xe342908c1e9a0b 0x3a061438e4e983f 0x193c777c2030609) (w 0x3bd63f38ef49e17 0x24d2779c1b51de5 0x141ee4f0d9522 0x3c4620c84bf1e1f)) (q (w 0x3baa789c62511d5 0xe346b04eeb8592 0xc6c5e24f158b62 0x2f163378c528637) (w 0x1c22310c6210c95 0x19bc6414c53804e 0x3c5e3b18d849907 0x341a775cc251dd5))) (q (q (w 0xcdc6824f198a6a 0xcbc309864a9a0b 0x239c2d088e89e37 0x2dd63a88b749e3b) (w 0x3c00480130e61 0x3c8628087049e3f 0x3c8e49b850511f1 0x17fc30080df0d95)) (q (w 0x17fc74d86009e4b 0x3ca612c85969e4f 0x1f9a4f2c9e50f9d 0x184c3244f2b86fe) (w 0x2da61098b689e5b 0x37be1098def16ed 0x81c797c2491c79 0x3cce1c38df29e63)))))))) (q (q (q (q (q (q (q (w 0xd441ab83731c79 0x3cde090817e9e6b 0x1e5279cc689068d 0x3cee44888011c9a) (w 0x3cf63fa8e4d0f15 0x3cfe28389f31921 0x3d061c383831bbd 0x3d0e0e683831ac5)) (q (w 0xaac15287e7104d 0x389e71388029e8b 0x1b5435b826902fe 0x3d2617686009e8f) (w 0x250c3f18c8f11fd 0x29a27a5c897126a 0x250c3f188070242 0x324446e4a69912e))) (q (q (w 0x224c10989309e9b 0x22644df88089e9f 0x15542398a529ea3 0x1272529c3c9079a) (w 0x3bdc3f34f538a5a 0x74c0098ef49eab 0x2f565ea83009deb 0x80472483c714be)) (q (w 0x6640ce83050406 0xea41c383831dea 0xdc190866f1b8e 0x2dac0e24a5f99e2) (w 0x1941e184a90946 0x10e403e84170a4a 0xafc17286690cce 0x14b41808157060a)))) (q (q (q (w 0x8bc29683011eaa 0x297c1d282a50556 0x64c05883210332 0x1f601b8cf1033a) (w 0x71639982130dc5 0xb4215fc53f110a 0x46c5ea80d9178e 0x8043b182bf098a)) (q (w 0x3bdc18282b51dea 0x239c558852d0602 0xc840cc819d00fa 0xe1c1ac854719e2) (w 0xaca06cc0370706 0x19aa15fc1c9039a 0x9544f583a5970e 0x7f413482b30da6))) (q (q (w 0x64c673830503aa 0x151c0ce807d1562 0xc8406c83a904fa 0x46a03ec03719e2) (w 0x292c26b830518a6 0x17a45e084730796 0xb8477a82590bd6 0x19bc6e38a151b3a)) (q (w 0xc840ce81990752 0x36603e803719e2 0xe4c0e3825914a9 0x1f406c830105c2) (w 0xea40cc866f1b8e 0x36601b8cf10642 0x1ad2239c66f14a5 0x2252371ca1505ca))))) (q (q (q (q (w 0x280453486251ca2 0x33dc0ea82690d9a 0x1b8c296831b060a 0x64c2a38ce711ce) (w 0xaac2398ef50332 0x67406c827d054a 0x1f401b8cf10642 0x1b8e0ce803681b3)) (q (w 0x1fb440489af1005 0x294e1098a849497 0x7545298cc31125 0x339c1808305056a) (w 0x2264714889294bf 0x7541348a5312f6 0x297c1808305056a 0x5fa529cce71562))) (q (q (w 0x9a4369868719fe 0x9f4525830503aa 0x239c52983590752 0x2ac40cc819319ce) (w 0x151c03e80d90dc6 0x1f601b8cf10642 0xa947a282bd104d 0x3661bb8d731436)) (q (w 0x29cc1b88eef1de9 0x11cc3378c3f0752 0x3bd2371c321033a 0xa941558df91bd6) (w 0x67406c84730dc6 0x1f401b8cf10642 0x4740bf87f481b3 0x37e43698af50d0e)))) (q (q (q (w 0xc140ea81fd04d2 0x6740c98ce70602 0xddc6b98a1b04fa 0xdc67883210a8e) (w 0x14b447b407d80fa 0x23a4145878a88e7 0x292e2968a628dc7 0x1b4c4f58a538a7a)) (q (w 0xc140ea86e304d2 0x6640ce8ce71562 0x36403e81930642 0x237c01b8cf10a8e) (w 0x106c7a687cc80fb 0x199c2178a9e81b3 0x29a626b8d0494bf 0x37dc3378dbf0939))) (q (q (w 0x320c6df8e3c950b 0xc0254fcdf70cde 0x4843bd4b6b85c2 0x2e1e680828b0f0a) (w 0x1ac450083431109 0x1fd467f8ce702fe 0xc0415a819d0332 0x64c2a3832106b2)) (q (w 0x199a5e0c03719e2 0x1abe2d48ef70d5e 0x1f4c7a6877f0fd9 0x280434388dd1ea2) (w 0x1dfe67386cd0da6 0x314e47780490fa5 0x1dfe673877f04d1 0x19aa357c2a50d5d)))))) (q (q (q (q (q (w 0xacc12a8eab14be 0xad40ea877f0d5e 0x151c3378301060a 0x6740cc807d0326) (w 0xc845e083a904fa 0x314a357c03719e2 0x1aba3bfc8b511c2 0xd2418046af8a5a)) (q (w 0x3bd46fb85570b2e 0x297e337837106e6 0x2a141108c8b1d55 0x2e043378301057a) (w 0x6640c98a5f0752 0xc8403e866f0d5e 0x1e32357c03719e2 0x23ea52fc77b1e7e))) (q (q (w 0x14f2542c7df1e7e 0x27ac46e841b1a8a 0xa2c13486d30d0e 0x2ac47158a5f150a) (w 0x7f41824a5f99ce 0x2f04629c3a9150b 0xdc67886af0642 0x326c1e38bd49783)) (q (w 0x338c2f683b709aa 0xea41a48ddd0b3a 0x80c10085491ae6 0xc0418282c903fa) (w 0x6740e581c70cde 0x1abc5e083210332 0xde01b807d19e2 0x358a03ecf3b11f1)))) (q (q (q (w 0xda357c1cd0c2e 0xe0c77a40378a66 0x28740aa4bc1870e 0x2e940244a1d86a2) (w 0x23343ef8893174b 0x326e49e8831122e 0x23cc41088b91749 0x208644387d51202)) (q (w 0x208a074c0e90f4d 0x4e009800f0012 0xef424b806702c9 0xc348871108fe) (w 0xc02033c0850cf2 0x5961d4819f1c22 0xef61d482af033d 0x3c7a24bca1b1de9))) (q (q (w 0x132c47646919232 0x393403347118f62 0x1ccc35b86ad1922 0x3e407d853b1672) (w 0x8dc58885070c4a 0x23b467f8e431c82 0x221440e88b50fa6 0x19e12f80370f62)) (q (w 0x1ab6476862711c9 0x19a433384cf1975 0xaa477a861b1726 0x3bdc1d4819f0546) (w 0x23aa65dc3230a5a 0x2bc661c8e50c56 0x32ec5e083050406 0x14b477b86ad0646))))) (q (q (q (q (w 0x38aa5e0c25f006e 0xc8c3564cbb8646 0x4e47a801299ef 0x66c2db82a51535) (w 0x225a54dc66f183e 0x5b43354c1f8996 0x340641d826899ff 0x2ac41d24d458daa)) (q (w 0xe961c48a9b04aa 0x19a224bc389092d 0x1c4429d4a9b9bb2 0x36fc27f8a9a9b7f) (w 0xdc1598041092e 0x66c39983a504be 0x25821d2c3890752 0x13fc327866b183a))) (q (q (w 0x2ac429f853d098a 0x1d6c1d282ab040e 0x9f46738d450e66 0xdc67b83a90336) (w 0xe965e0838904be 0x40a24bc5651091 0x22a2081c6b70d32 0xe9444f4a9b8c56)) (q (w 0x18ac45743a58a66 0x37e471e80809783 0x5e3c88016983b 0x3cf21d2c5350749) (w 0x14cc72147918a66 0x141429988ee9c53 0x255c3938e498a76 0x3946345819b0f22)))) (q (q (q (w 0x3c7e3e284cb1285 0x394479dc5330e21 0x3946191825f006e 0x19e29980670fe9) (w 0x3cea60fcc1f0f51 0x19c79dc25f006e 0xc8c18c8e5100cf 0x3d1629688869ca3)) (q (w 0x34fa728ce511c81 0x144c3f14f4d8a5a 0x1f4c28988ee9eab 0x1adc3c8868a9eaf) (w 0x1e46724868b8e66 0x14cc34585051b7d 0x97c01b87911e3e 0x1e466738d448d17))) (q (q (w 0x3926299873304fa 0x14ec7acc50511dd 0x91c1728ef49eb7 0x3d765c98a5b054a) (w 0x141449e8d4503f1 0x13147ae8ab10a7a 0x7e613e8ce71eb6 0x39043458e490a66)) (q (w 0x351672883a90336 0x2ff45c98dd91de9 0x34d429d84c51e76 0x23bc40e804a9bb3) (w 0x38c6904e498fa6 0xec472488090f8e 0x1ec44428c3709ce 0x1c9c38d87291a6a))))))) (q (q (q (q (q (q (w 0xa8c7208dd90a66 0xea46a2819f016a 0x38e12f80371ca2 0x13146c7868b1e99) (w 0x3bf26a2c25f006e 0x2ac42978eff1372 0x1e426ecc53f0a76 0x35146ec87330a66)) (q (w 0x9f415482ab040e 0x38e071831f0752 0x1e466df85051e3d 0x97c01b8f5b03f2) (w 0x66c471816483f3 0x97c01b8e4103f2 0x7e629983a901c6 0x3d6a6a2cf551285))) (q (q (w 0xdc72087918f22 0x14cc0fc832304be 0x66c01b816483f3 0x34020b2c25f11c6) (w 0x9f436a816519ce 0x33320b2c5330752 0x377c6f68625123a 0x3c4c4764ccd9bee)) (q (w 0xc8c1a882c91a03 0x4740bf8e2a9c93 0x59419186b71c92 0x339c07181f90e66) (w 0xb247254e498336 0x324408e87e306a2 0x12444e34e4b82fe 0x34043128e6d08fe)))) (q (q (q (w 0x19fc389847b11da 0x1c445888bb301f2 0x23bc3d8881d116a 0x392c04280870fa6) (w 0x3904715825f006e 0x1c9c38d86b71c92 0x7e439981650646 0x1d8c6f640e381c6)) (q (w 0x38a0fccc2502cb 0xc7c62940e38a66 0x211427d40e381c6 0x1fd4296882089f7) (w 0x19fa410c0e3070a 0x1c14042808701a2 0x131c4df8049165e 0x22d444287d30db6))) (q (q (w 0x23bc47087b1103a 0x17ac3fa8c9b08ae 0x14ec29e845507be 0x34d412f80370cde) (w 0xfec53288e69767 0x30dc1a284e90426 0x1c9c344871b110a 0x208469a8bb30e66)) (q (w 0x3bd41c2825104b2 0xd643378a5b16d6 0x2dac071482181c6 0x390c1c2806696d7) (w 0x38c4108b6b00cf 0x279c48e48218a66 0x331439785130996 0x1e946fb85590fb2))))) (q (q (q (q (w 0xdd41b98ef5107e 0x97c01b882106e2 0x19a3ecc0e306b2 0x189468840678a66) (w 0x19c1b98ccc9043 0x38c3ec83190646 0x11541558ebc80cf 0x1f66337853f1bb2)) (q (w 0x83c1098ce311f1 0x221c45d83411806 0x192471785f90a5a 0xc0410182b51b1e) (w 0x7241ac866f060a 0x1a241ba831f0396 0x66c07187d90e66 0x3bbc6c747d980ce))) (q (q (w 0xc7c3ec89e7898a 0x3bbc32447d980ce 0x39e47a84b6b863e 0x1ccc39486b71422) (w 0x2ac47ac853c9767 0x3d6c2628d8f0ae2 0x1f645b586071766 0x19c1ac819b19ce)) (q (w 0x23fa3ecc0e306ea 0x326e2968bb3938a 0xdd43ec868b0fb2 0x1a2e299819b01c6) (w 0x2e9a3eccba70609 0x3b1418283010592 0x72c337852d1176 0x7243458393063e)))) (q (q (q (w 0x33360718067038e 0x34d418f89e70a75 0x279e0338ccd0d16 0x28446ecc65911dd) (w 0x2dac30389e70e52 0x1a2c1ac8ccd1a6a 0x4224f3c0e300ce 0x14cc4f34b6b8066)) (q (w 0x316c61588fc93cf 0x2c9262dc8ff1202 0x1f4c68081230592 0x1ca45088c5b11de) (w 0xdc2968a631b7e 0x38b418f835904be 0x71c0e4868b0726 0x14cc4f380e300ce))) (q (q (w 0x24ec2a0893480cf 0x14d403340e38f36 0x23bc78e865a80cf 0xe94033889e8a83) (w 0x2d6c3f340678a66 0x1f9a1d2cd5f0602 0xa2c6f0468b998a 0x141477f8f2311f6)) (q (w 0x1f9c51a49e78ca2 0x33361918c2a98b7 0x309269ac1cd1e65 0x19046144de186e6) (w 0x367c63784bd07a2 0xf2c59046418ab2 0x67c32086230ed6 0xa941d4838509f6)))))) (q (q (q (q (q (w 0x33f424385590fce 0x2dfc3b183010582 0x271c25584bc8c83 0xc8c614ccfd090e) (w 0x38b65bf87630c82 0x13cc0b68dab1945 0x2df40e14e4989fa 0x1f9c72483b7082a)) (q (w 0xb041658487149e 0x2df61cb80670602 0xc14261802f1945 0x19c12f8c2c9c93) (w 0x38b45be8e4b872e 0x2df61cb80670202 0x145c63b859109e5 0x328c6d583d909ba))) (q (q (w 0x399c72984c3097a 0x173c2438a4f0ce2 0xc8c12f8e2d0ce2 0xf2c2578b208b23) (w 0x16445be49c7938e 0x1646080839700ce 0x5ac0ba848709ed 0x72415583a90726)) (q (w 0x39225bec31f038e 0xe5c033831f090e 0xa2c4d745918b22 0x3124d7c08308be) (w 0x14c02c80430546 0x54c6d5819f09b6 0x2afc279816d09f6 0xedc56944fb890e)))) (q (q (q (w 0x36346c784fb15a7 0x1f9c1658d9f18de 0x329c2438a4f194a 0x110c27944fb8ce2) (w 0x121c63b88c1128a 0x2dec19184fa8887 0x121c33887630886 0x67a4a2cb6709f7)) (q (w 0x7241c983a90552 0x5b42794ca7838e 0x329c5698487157e 0x1d8c2218b7b1b3e) (w 0x121c52786711b42 0x16444a28443863e 0x1646080839700ce 0x2e4c32484d30af1))) (q (q (w 0x258c46e49458646 0x2b4e39986b7110a 0xc044a28d931c91 0xe5c03385c30646) (w 0x97c0f483049b1b 0xea412981769c5b 0x95c1d44e51870a 0x67a75ec2a3018a)) (q (w 0x1f9c75e85231ca2 0x13744bc83c50792 0xc1401780270982 0x36fa013c6fd1c3e) (w 0x38b21e4ca6315a6 0xc0416080f3004e 0x38b612f8aec95a7 0x1c6c06c8c4111b9))))) (q (q (q (q (w 0x36fc39987270d6e 0x244a06cca630792 0x1f9c6ef83c98c4e 0x19c46c686ac9ca3) (w 0x107a6c6c39700ce 0xc1421f81e9000a 0x96467285dd0a4e 0x2e4c324838504ae)) (q (w 0xc041528d930752 0xc8c52d8671074a 0x392212bc6710b9e 0x2b4a12bc2570646) (w 0x23ba1d2c4830916 0x5fc4ab87271da2 0x6d420b8cd1023a 0x25e401883c50bde))) (q (q (w 0x131408c84b509ba 0x240469f8ed08233 0x148c0bb443f8f22 0x6d41ee8071078a) (w 0x16e403c825c8bbb 0x141ec823507a2 0x1adc0bf811d0bba 0x464260843f0e66)) (q (w 0xe140cd8ce70162 0x46615281cf04be 0x2ce206cc10101b1 0x377c28281310996) (w 0x1776009883f1a2e 0x4623c8cf511201 0xbec72880f30af6 0x1d8c1d28d290632)))) (q (q (q (w 0x122c24180d90b9e 0x399c338810108f6 0x19c2c88d8d04ae 0x12f206cc25f072e) (w 0x3643b18b7b18ee 0x164412f8d8d04ae 0x192206cc39700ce 0x392410181199b26)) (q (w 0x19c12bc301060a 0x329a1d2c31f072e 0x10c405b4ad38336 0x1943718b7f082e) (w 0x1b54134826b041e 0x339c058843f0e66 0xea4569817302d6 0x7f4524825f194e))) (q (q (w 0xb2c0ea820303c6 0xe5c0338301060a 0x40406c83a5063e 0x279c76040b78b22) (w 0x36629f853b1dfe 0x1e343c28b690f29 0x1adc34481810106 0x24021d2c0d90e66)) (q (w 0x1e6a20bc8990262 0x132c4b08935135e 0x4041d28c1f1e3e 0x26e44c08986874b) (w 0x1b0c3cd46e38a7e 0x3c7c2658d3f12c2 0x251401349818202 0x32d46c980f31086)))))))))) (q (q (q (q (q (q (w 0xb0418281e90a8a 0x19c12f83010596 0x2dc2c88101072e 0x279e3b18d28804f) (w 0x5da668c4350a45 0x210a694c38500e2 0x2dc6c6c39700ce 0x23ec145878c9d7b)) (q (w 0xd1c0bd813104ce 0x362760c6d50d12 0x84c76049819302 0x1adc03e8ec1936e) (w 0xad41d289810e66 0xe963b185911b0a 0x1f9c2ee847b149d 0x2cac1fa84c08bbb))) (q (q (w 0x31e426040438086 0x28ac220846b08ce 0x23c03680c48883 0x1372021ca490086) (w 0x254260895d07ea 0x110402183db196a 0x19c42ee81cf0546 0xe9478b82cb05f6)) (q (w 0x19c5b38ebd0ec6 0x2dc2c88101072e 0x9e01383230632 0x10e15585c51b39) (w 0x20c3c681310f09 0x192036c18102fa 0x102433884c3088e 0x262c6b48c031b26)))) (q (q (q (w 0x2d9c0e581c70086 0x171453940438022 0x5cc0b58043074a 0x78c0fe8a490752) (w 0xc0418282cb0406 0x2d9c6538ad3045e 0x4041cb806704be 0x9c18f81c7016e)) (q (w 0x10e1e584dc804f 0xc0405bc3191c7d 0x5920b5c2c91bc2 0x59616483010646) (w 0x5ac6f58ccd1be1 0x9e12f80270592 0x377a0b5cb7f1289 0x189c49541739042))) (q (q (w 0x189c3cd422f8c4a 0x1c9c29f86e3130e 0x50c27a42ab92ae 0xc8c6ed8e2e874b) (w 0x13d631588e488cf 0x17942ef8b331985 0xb441708bf7055e 0x97c3848007005e)) (q (w 0x119c5d3839700ce 0xc8c52d8301060a 0x221479e88dc88cf 0x10fc39986b70b23) (w 0x19c5bf45dd8202 0x1ec27c45e5872e 0x36fc08e84ff02ee 0x1b4c34389eb02fe))))) (q (q (q (q (w 0x36d41de827d04d2 0x19c0e682e105c6 0xc140ea8301072e 0x36c6a6407b99ce) (w 0x1ec168800d0912 0x119c1cb80670bba 0x9c2f283010202 0xea41708dc480f7)) (q (w 0xc146c6807b055e 0x1ee013825f0602 0x1c06f88431945 0x3402171cbfb060e) (w 0x13042508b190b8a 0x5cc0178ac9054a 0xb8c51581e90af6 0x19c12f807b0632))) (q (q (w 0x1ee0138467072e 0x247c4a180490fc5 0xb8e44b88d51072 0x2c3c3cd43bd845e) (w 0x8bc44b894311fe 0x13146d083bd0336 0x37c15a84bd1946 0x19c5fd8307000e)) (q (w 0xef60138467072e 0x99444281ab0efd 0x351402587e28bbb 0x225c46a88391286) (w 0x123c6d086ac8e13 0xbc56484c10942 0x97c1de81e9000e 0x9c233839700ce)))) (q (q (q (w 0x1f84289804a877b 0x234444a88351282 0x24ea025c7090c4a 0x250c3cd8935135e) (w 0x9c233822f112e 0x3512384c07b077a 0x24d23bfc53b045e 0x34f40908d450412)) (q (w 0x307c78f84cb12c2 0x2d40cd804b0efe 0x119c03d83bd0e12 0x23fa025c0270202) (w 0x13fc2828d451ada 0x3aec49f407b9286 0xbc65c43bd845e 0x3922233c82917f6))) (q (q (w 0x19c12f8cb91052 0xc7c18281e3072e 0x19c42180270096 0x35ac1de4709872e) (w 0x72418287090396 0x12e025831f004e 0xc8c52d8d891c29 0x12c01383bd0e13)) (q (w 0x24fe15e8dea8eff 0xdd436a8e970751 0x2ac429f819f0e66 0x1f64180437599ce) (w 0x2ec23ecc32314b6 0x38bc2bc83c707e6 0x25161918301057a 0x12c013877f077a)))))) (q (w 0xc7c0e48e308097 0x24a24aec3bd0eff 0x262e49c89818c56 0x72458ccd6b0609) (w 0x257418f81cb1657 0x9e013804b077a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,810742502202146832),(14,1188999232510689289),(16,411078048925814595148352666896638757109794),(19,623980117222848017455126929433),(26,131955422773392),(27,14966702233),(28,1139547611097211064),(30,9187451419145870147729),(31,7822338328240803946633),(32,139104932995265),(33,1117012018358452376),(36,2535548817783202240660741470543901),(38,2535581007247792759327058047754287),(51,1004403328727646255),(54,86446239720610822038478870),(61,623996741871617355742867890269),(62,708172432675303145588157923375),(64,1139516821147631786),(85,4827763193918320733557128191672454),(87,1139547611231748280),(88,927837191354318991),(89,71939794188743398680805580),(91,76171292622637906039029932),(100,16616688727486171559200521059907477510),(102,7159938205905548295122350609023005),(108,7140032174809371055856118278062127),(113,41210936227036732788210365227239931964),(114,80273610948663),(116,12215058456),(118,25942769225122153660684405521167855167062856146970),(120,12215091228),(129,1072082975572320985181528924174),(131,1360181098931675150),(138,8597047526795563597968),(140,9187523499831867146419),(146,85837127803408787347546131),(148,117570471193471488694116358),(171,981886983952629915),(172,131404524945454),(177,981870484633411611),(178,9298253516514879037623),(179,96725650948643093538627610),(180,517249969260297448407461202620828797698114),(181,75264635340586607562907816),(185,1117025760575848616),(214,282280554095039643588122443794),(215,194621209362531),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(222,1393959929388056814236432653625227009948254255),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,13023883234188380749871),(233,107214464712872),(236,113261911859239),(237,2089335797133173826439968242941962),(238,10847144912192706764806),(243,100067236446375),(244,95668787273862),(245,100066833784966),(246,16175194158),(250,1621361843598065703),(252,623996742166612164927531966637),(260,309519165923766777377276010522),(261,15637864617),(262,32644945066126123295170586),(267,10994736881380184383498),(278,837765199746654346),(279,1982585),(280,1053937981860438154),(281,1053944578930204810),(282,1053944579064422538),(288,6715317473095985897526),(291,136902151168178),(299,75263823553223183335612585),(304,129357461045743320324849679),(305,1360178899841269774),(341,10589548122967930314840),(348,36272091640008663909163026),(349,11289920815357093109778),(351,1080963428250927248),(359,837769598330101906),(360,1089973376486105234),(362,52174511276858908223245567086349860904),(364,986402128183582863),(365,14020966716625669070901),(366,517249969341432039186687935647780430217282),(369,623996740063539188497021026335),(375,29319845686888028321480733),(382,6789226075725136986259),(390,981871590655615111),(391,1116998270905163831),(397,133602945179801),(405,9334921798841869369497),(408,1139531116141191322),(442,2676369848565436294794850944921439724521250854),(458,9298023808193931911324),(466,67103500542408132071235723),(470,179225227747334),(478,2031858),(479,14794739153262386675778),(484,1876089),(490,990912328639307915),(494,113263121064070),(502,109412682498185),(504,1982519),(512,5050916750347700426100897631043757),(513,32040223946946570214768650),(523,9298140900131283918875),(524,981897982156300426),(525,10552519480646496935950),(526,1053962173263995018),(527,1053962173398212746),(531,176485642805340),(533,96723363809133160428929071),(539,8781708639910902710442),(541,96725208226785323703984142),(543,106394770402113085169139809),(544,601711100823150020881322467473),(545,343045005659915150307631334147033000034456),(546,1116992773347090489),(549,936862535504150670),(550,1085495067505451184),(553,589328375552165305186285469838),(563,8929174500610688868526),(567,8892357580805304238225),(569,14966112346),(570,959381633421082768),(571,1067475718978773158),(572,594283158134581366046397169806),(575,1522279351851835410),(583,1089990970819895442),(587,36574175471427284732608529),(590,564566551271195428713596698780),(591,37782510941179011878084630),(600,134702188167317),(618,1026940025743884441),(620,9187505488733100589209),(621,1026942225639678146),(626,29319845736436971480891418),(630,9335174031210683580598),(634,1687667),(637,2810224688359927781941093095185190096215457944),(646,123314123386407213708361757),(647,8781492450084345192587),(648,86744892178375570572714032),(651,8412710713539151020189),(659,138553297944732),(660,3023201),(664,12483190842),(672,114857251103395488465649724),(674,14094557319),(675,1425454),(676,1982691),(677,125903880405126),(694,13282196222757367775272),(698,136905573867689),(699,136355549880488),(700,131957033337000),(701,136355080028328),(705,7708172341677700124820318760296474),(712,86446239810705911780081711),(723,13429734148749316948012),(729,8781708637711677890730),(730,1139544861982597307),(734,1080994218401956012),(735,623994626362167588914137374928),(736,1135039063399170220),(745,8781708621766947094667),(750,411102974100997827912297123022581337997343),(753,1982646),(754,8892389095555589742639),(772,9298249016208954138736),(773,13724918087124272185396),(774,13724936101522781667380),(782,9150688575525389566132),(783,1117027414004367540),(784,623997043402050974995499638963),(785,1135043461982617780),(794,4612231007314788229180),(798,12482723895),(800,23021360656572434663445235732653000027583378866328),(811,616559428347343398083389521968),(816,15704416362),(825,14351864145614343323654),(826,2213875024314985824270),(827,14499438098204019736582),(828,14647012050793696149510),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,1878104952422088730),(834,3023169),(835,3514655),(836,3547451),(837,6789212565475876470904),(839,3318025),(840,1080962878159519856),(841,3350797),(842,3186959),(843,3514641),(844,3547409),(845,3481903),(846,3186967),(849,3449113),(850,3547417),(852,986401580642427014),(853,3514653),(854,2031822),(855,9335147007963584495797),(858,136905573728409),(859,3547423),(860,14499591230488700059682),(861,14794739135668052885538),(862,14499591248083033849922),(863,3187043),(864,14630469687),(865,12987070839973862924305),(869,837771247731761298),(872,1445681871819423758),(874,3547439),(875,1026942775663935697),(877,86749614864629408065093692),(878,3383607),(880,3383611),(881,106394622792091009228144657),(884,3121467),(886,80273610948675),(892,4169432579004432842800),(893,14942313105852063088706),(894,981886983952621703),(895,80273610948709),(896,711649014735487006),(897,80273610948710),(898,15052993570294320398402),(900,9187564022332975931560),(903,34458075586179676921987090),(904,1117005967486885977),(907,297135835857880420980431011864),(909,3383643),(910,2842911),(912,3514715),(914,1089951383434608754),(919,1099011914909311159),(920,1080944184179867760),(922,1116972981198831736),(923,3383655),(925,16242262122),(928,2434149150677748454006948261855266),(929,2974017),(930,3416427),(931,2974043),(935,1053922586415644778),(938,4169432588352093814832),(939,100617193595046),(943,8892195431974849200280),(945,1917155),(946,3449209),(947,16040878255),(948,136355885244595),(949,136355885326525),(951,209463475404888),(952,596759038582064486224026247302),(955,3383659),(959,76171514204273959291510953),(960,15973703887),(964,37783211994004011390222362),(968,86447494243346119557873678),(978,810742502202212376),(996,4169432588351825379376),(1004,9298280542513843937463),(1011,1026919683100868776),(1012,71939757236698009872507022),(1029,8966117539350199099539),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1036,1441187618846343197),(1037,8892402621749313249456),(1039,113259496685702),(1040,1089970077414260857),(1041,981864992377716826),(1042,80273610948704),(1043,8633923006042299809964),(1044,116010759078035),(1046,539798683541831705747122258066),(1047,8633918497494601515146),(1049,73753441168057331587858579),(1051,190767348006926),(1053,12349530151),(1055,1135006073687965820),(1056,15638184137),(1057,16175055055),(1058,878304192523108507),(1060,4169432588351825117201),(1061,1491059),(1062,1094493470600011923),(1063,1562782060006162458),(1064,8670969628123868012742),(1065,1094495120471482569),(1066,1121523865061171369),(1067,8892357580805304344770),(1068,5111783787106199801156788100366530),(1071,1139544858761240749),(1085,37782510941179012280967216),(1120,133605831188693),(1121,133605831123122),(1125,589330189051624734467613622470),(1170,1139547611231617208),(1183,8633945524040772264110),(1186,623997044361407770916698906792),(1187,783705507583754289),(1188,864786795631353905),(1189,16107118704),(1190,16644964464),(1191,940931153109909574209830920251),(1192,8781650092016033931406),(1193,911181903773496907051444265040),(1194,2031798),(1195,3383583),(1196,2629919),(1197,136349643227225),(1199,157784281153584),(1200,1117024659184681049),(1201,1288079525166702614),(1202,86447346669393529881427990),(1203,10201538584),(1204,2031712),(1205,76473450479740094625972418),(1206,8191286726563405881489),(1207,3547457),(1208,238056146214968),(1209,157784281120816),(1210,139104596893867),(1211,837722313356206107),(1212,1117012018828288152),(1213,3383599),(1214,981886980193509403),(1215,2892063),(1216,16107069552),(1217,136350045888542),(1218,3579064711049407315982),(1219,1080943082252017745),(1220,8855148803293056737310),(1221,16242311280),(1222,2028448957264014187371642338213922),(1223,100617260703911),(1224,3579064711049407315990),(1225,991328),(1226,2398346971951317467150),(1227,1058466873409683663),(1228,626472924476817989062301679784),(1229,15704465514),(1230,16644915306),(1231,1094496770007457994),(1232,1026940026280878283),(1233,1071982069532442759),(1234,34156139382775536758947882),(1235,8412670175645416308881),(1236,4787213233618450788608549353701516),(1237,13614057440757258764296),(1238,1058448728514674830),(1239,309519165923789295375412879377),(1240,1441214007528063023),(1241,8855419025868775497821),(1242,1292559484488859662),(1243,16644522042),(1244,1585329197751664657),(1245,12885893184),(1246,16644571200),(1247,1288079525166702606),(1248,11142315338119512449038),(1249,8965991420966902775942),(1250,14630723674),(1251,5111781312435047022993118204641465),(1252,109962371203209),(1253,14899880137),(1254,109413085282471),(1255,8892357580805304279174),(1256,1062978716488294539),(1257,1085496714558021771),(1258,166578092195854),(1259,2629947),(1260,1139543212648366288),(1261,122060556427459),(1262,1771099121151404851214),(1263,136904768422041),(1264,1139547611231568050),(1265,2398346971950243561486),(1266,7084400972808057208860),(1267,9298276039463569662130),(1268,4612172460518827057181),(1269,3514721),(1270,1589832795231289391),(1271,176478126571600),(1272,133055739748507),(1273,157786428899408),(1274,3121473),(1275,8707655931444491026493),(1276,3579082729848245289008),(1277,8781650092016033906769),(1278,2892123),(1279,2842939),(1280,3416379),(1281,2580767),(1282,3121499),(1283,1134987379708313724),(1284,1414228693312036890),(1285,9335083945472697139356),(1286,16644686006),(1287,9335079443522806939842),(1288,3416445),(1289,133606032556210),(1290,136901480038553),(1291,14315123807345938333762),(1292,16309330098),(1293,16980418748),(1294,65893393987040002270527634),(1295,1589797059895279630),(1296,122060489293971),(1297,864778549428609088),(1298,873798942822842502),(1299,999895335215251595),(1300,999901933358801035),(1301,1818819),(1302,1062978718233223343),(1303,113811198828698),(1304,14899863727),(1305,1085473625686343855),(1306,1139547611231699122),(1307,2398346971951317434382),(1308,3416411),(1309,8781650092566125289614),(1310,1139547611231748312),(1311,1076455978117374001),(1312,1134992872366907451),(1313,837755299443515453),(1314,2398328957551734079502),(1315,8966117539901095518355),(1316,999899732389216390),(1317,138553431654493),(1318,981870487116439579),(1319,16309330130),(1320,596759038582136550415133966470),(1321,12987642857603637977168),(1322,74962293218737005824180392),(1323,837756402579324955),(1324,58337570707452373950128295),(1325,16711983288),(1326,12282282041),(1327,337599989247519884344984939726143754723366),(1328,3481969),(1329,138553096110173),(1330,1071985917487980717),(1331,1135039063399211180),(1332,136905372278937),(1333,1441187618644942865),(1334,2398328957552807952398),(1335,623994626362167563072124059817),(1336,4612208486566060326968),(1337,76171219038350535755694252),(1338,102816753819802),(1339,2398346977999235465242),(1340,1292583126337929242),(1341,98967590600800),(1342,2170465435547780508135207559380998),(1343,11142315338119445266446),(1344,1072111691360620170398830813226),(1345,71939720181062681064751242),(1346,101167352127657),(1347,16644874355),(1348,2398346977998698528794),(1349,623980117333645621125616820380),(1350,5111763965556690314089785361506460),(1351,76171218835662161023672476),(1352,9150422825756194070571),(1353,851282596369686674),(1354,1715904447336824858),(1355,1071985919098314891),(1356,1711498158918238268),(1357,12885844032),(1358,1071985919098216587),(1359,581899224122280501407271682186),(1360,1661890389269217327),(1361,626466576841461225469628711106),(1362,1117027414004408500),(1363,3481963),(1364,133051108499480),(1365,1071960626908471438),(1366,7637771797866612899974),(1367,1139544860908855477),(1368,1080977169931051089),(1369,122060489121946),(1370,1026942225639629000),(1371,1080959577744744497),(1372,8855301942176215605295),(1373,14020088508102268911676),(1374,122060287893705),(1375,133605361270938),(1376,13577366650333239574576),(1377,1094477526070575238),(1378,1099011913835520147),(1379,7084252354570109820987),(1380,122059884912775),(1381,1026942775663935692),(1382,5132066196407620016681475903127746),(1383,936862535503962271),(1384,8191291231262544814215),(1385,623980117333645615077564547217),(1386,74962293218737005824442568),(1387,14497136799),(1388,1116998273120706712),(1389,7084387452663326171179),(1390,1026942225236975816),(1391,5111783788315420822728589188989128),(1392,874060931337305936670510252112),(1393,136903694680169),(1394,7084382990303103352984),(1395,9187577558973133029576),(1396,1026934526239301767),(1397,101716503879814),(1398,100617260744838),(1399,123617277192009961460531234),(1400,133603213631654),(1401,1094477526070542490),(1402,869297544769151130),(1403,8117553796213210562703),(1404,1950091627960090650),(1405,1292595222710714416),(1406,133605562736856),(1407,8412715208892306628743),(1408,76171477315273469722001586),(1409,1058466322915647686),(1410,136905573990569),(1411,14899888329),(1412,6715263390866586460175),(1413,6715398548333900587023),(1414,9298280542513306992820),(1415,309514329630174494103362068497),(1416,3579078226246335963158),(1417,999919527894032538),(1418,1094498968359362743),(1419,101167352160403),(1420,623997044361407790157951066292),(1421,76171514204269013099806900),(1422,1292566082363932698),(1423,139104597278893),(1424,70730351792736862400528588),(1425,1441220604597829661),(1426,1032515441575152628765896966170),(1427,16644980832),(1428,13356005721448725102666),(1429,623997044361407790157951066281),(1430,134702725243050),(1431,1288061931101593622),(1432,12765709902292852490266),(1434,8781650092566124912779),(1435,190771777732696),(1436,3579082731499056414746),(1437,13577312604388663763017),(1438,8966176068551893532811),(1439,1089990971155439762),(1440,4169450602750334599185),(1441,97318457368710),(1442,12765561280206010277917),(1443,228704928890968),(1444,4612208495364301086808),(1445,193528878342232),(1446,37782916774043986845720624),(1447,1020134531648707141862884647004),(1448,9187577559523492823249),(1449,9187577560621595115701),(1450,134156726722611),(1451,14899888217),(1452,9150562458240732618909),(1453,1121529913046130869),(1454,9039467605451239809112),(1455,226505905635416),(1456,37783212016548400826384464),(1457,12765561280203929632787),(1458,1139547611231781084),(1459,15772401871),(1460,94904624852840169098043423),(1461,46528334626506628647457288874960748550),(1462,136901479940249),(1463,131957033336999),(1464,1711502556964552764),(1465,1121529911972389045),(1466,1855611147165237296),(1467,12765561280205473407007),(1468,8670969634721743126733),(1469,9298276039463033012434),(1470,5111768931825285614192876865380521),(1471,16175161566),(1472,1949915),(1473,591806371546135859858295660754),(1474,8191340772507713495179),(1475,4868238866329340970683740094455835),(1476,1558330689396105298),(1477,851278747542053002),(1478,1418702609883824188),(1479,109413689344135),(1480,11806425149669825175577),(1481,1121530462130938039),(1482,67103426606785008896163975),(1483,133603012305043),(1484,6863008500583537827867),(1485,1139540462862344379),(1486,37782510941183410327478320),(1487,1139544860908806301),(1488,76171182131347190535807180),(1489,71938244396500788295458962),(1490,30575955893525769878276199500516417565),(1491,623997044361407790157951033511),(1492,1139547609419653304),(1493,12802603387139589029917),(1494,626472924218563573681246240962),(1495,14899937363),(1497,16644784218),(1498,122059884716167),(1499,235851754438736),(1500,460569614185615187195867635847),(1501,9335079443521531822237),(1502,15973687507),(1503,14020088509751939129436),(1504,133053792706624),(1505,1418687215043280925),(1506,8892389112049942503569),(1507,139104530219221),(1508,1139544311555645621),(1509,1139544311555612853),(1510,16309248216),(1511,4612208489316651565116),(1512,176478126571608),(1513,71939277607841844432085131),(1514,65289816507440175504367752),(1515,76473192009122789901680778),(1516,1139516821147566234),(1517,9298276040561604878514),(1518,29319808829428677921341469),(1519,1585335794821431325),(1520,3579082725447916797974),(1521,1949903),(1522,8965919346878512832659),(1523,101167351947411),(1524,6369280803736230665563365718851643),(1525,1085495067505197165),(1526,9298240007917838819515),(1527,1058452027854921882),(1528,10588994098295986184221),(1529,1094477526137757862),(1530,175934276116540),(1531,1121502422705299632),(1532,1139544862318362829),(1533,1089973376687325330),(1534,16711983320),(1535,122059885232271),(1536,5050916750347700426093199841665169),(1537,1121521666105114818),(1538,9335124487215729164461),(1539,1441220604597854264),(1540,14020088505352482938909),(1541,1441220604597854256),(1542,76473745650139080577949864),(1543,1139539913106481325),(1544,102816619479187),(1545,1121529912375042229),(1546,1139539913106366621),(1547,1139547610493419733),(1548,1121523865061089449),(1549,1418684466264162330),(1550,626466575771405939161515262120),(1551,9150422813660022513722),(1552,37783101309046965024546833),(1553,128107601871049),(1554,8966176069101918019757),(1555,1094498968963309715),(1556,76171477315281167109021881),(1557,133603213639863),(1558,1080992568329224366),(1559,1288059732078313497),(1560,1067475172176052429),(1561,76473745663674071132086466),(1562,626472924476854018960980017339),(1563,711654509138894875),(1564,1094478076094898330),(1565,1121529911972421813),(1566,1139544862318100653),(1567,869297544769175725),(1568,104575478007447634317598735),(1569,14020088505352482988077),(1570,41875732783975197844542025782923755692),(1571,71939757254709658328088714),(1572,14497210503),(1573,1139547611030290645),(1574,9039931532844889342146),(1575,4464548965583463874585),(1576,1139544861915447469),(1577,869298094525046953),(1578,1103511116020621519),(1579,1589832798117167152),(1580,71939277558301698439864459),(1581,626472924476817994559859818664),(1582,995415378108162204),(1583,1012731670370424791560442249250),(1584,282280554205729115229634494482),(1585,911199133549191299056666550380),(1586,4611978784841981575194),(1587,72544330876517609090138280),(1588,71939757236698559762514059),(1589,122407096840658888262115334),(1590,133605562712211),(1591,136905506963669),(1592,1441187618846318617),(1593,819754099772031030),(1594,3579078226249758515226),(1595,133605831155925),(1597,1139513521471725722),(1598,8892402596458196713614),(1599,1139544860908757171),(1600,6899902026121131114550),(1601,71032730835103358228185226),(1602,1094478076094660755),(1603,601707171482019217629267410998),(1604,1121529913046163637),(1605,65893947393870761792094364),(1606,8892402629995650326701),(1607,94905289007702009469853725),(1608,1288079523287638030),(1609,936862535503716487),(1610,1071971074416189575),(1611,626466576841461225469494444186),(1612,1117025214578155693),(1613,16644825178),(1614,8929224050650675036295),(1615,8966135548799832473746),(1616,71939720181062681064857742),(1617,122059885232262),(1618,133605831172274),(1620,16616688737389691836617105506075492358),(1621,8966135553747634798738),(1622,71938244391981243870298246),(1623,936862534161784971),(1624,32340979549718945017839630),(1625,122059683086432),(1626,14295883911),(1627,1914088672081821738),(1628,8929061901823105974406),(1629,869296445190291486),(1630,9335151499467107565724),(1631,5132053817913626334644123978662043),(1632,309519165923789295375412863002),(1634,15369437304),(1635,1950085030084952102),(1636,1139540460714762419),(1637,1085473625619234989),(1638,1121529910831571127),(1639,8855139785649448001595),(1640,1135028616763703505),(1641,71032730830600308289519770),(1642,1135039063399170237),(1643,8929061901823105974415),(1644,74962330040157662057005202),(1645,11806479192865622056977),(1646,1139531115805270173),(1647,134156727959730),(1648,9335174031210079281335),(1649,1071985919098724522),(1650,1121521666105172172),(1651,927828394320977935),(1652,1121515617113063580),(1653,105565330923584),(1654,12886392896),(1655,1687607),(1656,1687734),(1657,1491040),(1658,16107618416),(1659,113262651187383),(1660,1876150),(1661,13825917031),(1662,134156727894235),(1663,1139540460714565787),(1665,19647110851798349423779854),(1666,1121528812863299737),(1667,12215107614),(1668,16912924796),(1669,111228776327857510518947887),(1670,623994324130717185555184304282),(1671,6862891406993494630427),(1672,1089970077414260850),(1673,71939498851661743459262606),(1674,73147133340642768407642226),(1675,837768498281513018),(1676,71939498793112749145948328),(1677,71938244450550581296488618),(1678,71938244450550581296488621),(1679,10671571086),(1680,810742502202261534),(1681,9335169527061300076717),(1682,864790096045736000),(1683,100617260753031),(1684,66498041301226114029617291),(1685,102816283992218),(1686,102816753819818),(1687,7748465774755946111123),(1688,76473376688251951876759690),(1689,833262149740863630),(1690,9335169527061702779053),(1691,122059079753881),(1692,56524108186543937176166553),(1693,9003105614084372316335),(1694,9150287705671201398812),(1695,9150566928848098377817),(1696,616561242252851899208135983239),(1697,9187573047676521562297),(1699,1139544859902181549),(1700,27505239328232134907518990),(1701,1094496769067344006),(1702,70730351788228314701971594),(1703,999895335215251591),(1704,96217939001479),(1705,71032730812578761746538634),(1706,4612122917624928157722),(1707,986391685037899935),(1708,109412078534791),(1709,549707643542602090121444540550),(1710,1099011912359174291),(1711,16175194339),(1712,1139547611231781052),(1713,9335151511563211866284),(1714,36574175493945280184918033),(1715,76473265980763713637466300),(1716,1121530463741477031),(1717,623997044361407790157951041703),(1719,8892141388778314014750),(1720,16443531443),(1721,1139516821147680944),(1722,10604142622),(1723,7490215850328657715346),(1724,133051511005214),(1725,76473745654671820283650242),(1726,16241639454),(1727,11585037196439035723823),(1728,1139544860908757149),(1729,109412398870107956040917039),(1731,1058466322915647630),(1732,9187564022332975931565),(1733,76473561164692741804105885),(1734,8892262994766023368751),(1735,1121523865061171383),(1736,1089987120784113843),(1737,134704335896755),(1738,1139516820946280621),(1739,1071953480082833547),(1740,15772401839),(1741,842273746303697030),(1743,1121518367100444856),(1744,15772377295),(1745,16711803081),(1746,131405733814406),(1747,1080994218401956011),(1748,9298276039463032750258),(1749,837756402579759239),(1750,4612208486566060294173),(1751,589330491504445070058420650126),(1752,7121262955002826727478),(1753,71939831077705953421156518),(1754,869298094457921712),(1755,4827778044664619290737872855204008),(1756,68613661539609205741576364),(1757,981899631557959818),(1758,71939757268233653497479372),(1759,12987624833859011223644),(1760,1071985919300157646),(1761,606663767453115159190724403342),(1762,73146875086226835918618791),(1763,132507124932784),(1764,999917878358114438),(1765,1121530463741477047),(1766,71938244396500787288752267),(1767,1135043453861634153),(1768,15973703839),(1769,71939794188743396533059756),(1770,7158160955549590634634),(1771,7158165463547801387146),(1772,14020660516382839636028),(1773,1121523862913605813),(1774,76171182144862937689718954),(1775,1116991675178483832),(1776,8966176071850697089197),(1777,1597599),(1778,134705074340053),(1779,37783211917454912755327005),(1780,589328374592853540312551121064),(1782,76171477315281164759933111),(1783,264948790484262715057731133471),(1785,76473708765689468830515373),(1786,1139541010403442861),(1787,124806650757288),(1788,8412557571359201657000),(1789,564559297457987292910505246854),(1790,8412526040113757872262),(1791,869297544769167533),(1792,1135041812513841332),(1793,2515266397298923014271456770277404),(1794,869298094524981417),(1795,1121502422705234089),(1796,986403781008244890),(1797,1012654900665982928595003260938),(1798,68915671624569631903293594),(1799,1090000867967975594),(1800,68915893003520062491336849),(1801,1094478076094898346),(1802,8412557571909225906344),(1803,68915671629080378624761991),(1804,9335169527061367193780),(1805,76473708734137883092770989),(1806,594283158688024219005331275946),(1807,101167351849095),(1808,8781582520977380950155),(1809,1058470170803429546),(1810,76171182144862937689759914),(1811,8855148803289835233310),(1812,122607627501736),(1813,16644292638),(1814,100617260417071),(1815,623997044361371742119478616244),(1817,1121521114201645228),(1818,133605361016971),(1819,19647258430254539801411598),(1820,101167352111273),(1821,100617059377305),(1822,1026919682631098536),(1824,1826906),(1825,113261778665640),(1826,98967590600806),(1827,27505239328232134907518993),(1828,999914579823100087),(1829,72544183180951884944646191),(1830,10551947470166701629457),(1831,32342123247851515010080785),(1832,1116991675648278696),(1833,133605965389978),(1834,8191291231260732776587),(1835,3367548648892260790728930442054176270729756678),(1836,1441214007528095791),(1837,1441187618913443865),(1838,1135039063398908045),(1839,134702456807602),(1840,1139540460647669941),(1841,2398328957001978265617),(1842,589316285113278448538756702378),(1843,138555110088899),(1844,8965986917367544127627),(1845,1121509569329463449),(1846,1099011913835569335),(1847,7158178974896976421002),(1848,27808651491857247890653210),(1849,1288055334031802385),(1850,747805852612901954708832616486),(1851,123315045737123898500644930),(1852,14020088509750865256508),(1853,8892402629445827535018),(1854,8892402629446632841386),(1855,37783211944481458322112568),(1856,32342123274879160088256529),(1857,1121529912375124149),(1858,1085473625216540847),(1859,76473745650166568704188588),(1860,2398346975798534291481),(1861,12765583798204147130397),(1862,11584825526706189361181),(1863,29319808793399880902377501),(1864,1139547611231649980),(1865,596759038434531075377449156784),(1866,626472924550663518751311913154),(1868,122406174417886809864421391),(1869,950361788171845811),(1870,911232676665532739478851264552),(1871,1085497268340654256),(1872,1139543212648169648),(1873,8458542304514273450104985848602655),(1874,4612231007314721120316),(1875,4827795386404672322385959475232907),(1876,794830952076878642830650073119),(1877,1071985917487882413),(1878,139104060121269),(1879,626472924476817976968210743453),(1880,1032515441575152628214060523546),(1881,13577312604388663779376),(1882,11142662183460473749518),(1883,11142306355109513519118),(1884,76473708517959602951004314),(1887,226513958740060),(1888,589410270443252854064517921924023608139799),(1889,2398346971400487747601),(1890,41875732783975197696814950256160899241),(1891,1026937276696379469),(1892,8781708637711678005421),(1893,1002758937318736161087940681743),(1894,121508585685149),(1895,1080992017096835255),(1897,9187564047073329619089),(1898,8781442908838840901771),(1899,1071957328373555342),(1900,139104597352636),(1901,1139547609419391129),(1902,1032515439619671655611617468447),(1903,564566551012904980684949651611),(1904,34155733486843122430738479),(1905,1139514622124294240),(1906,16644177936),(1907,1445717610041507888),(1908,8892357563211104788625),(1909,73450914538227447537000601),(1910,15369650290),(1912,71335294353921087464898728),(1913,7158165463545855164550),(1914,8412544060560386654376),(1915,139103590629532),(1916,71939794179726302613209256),(1917,1826998),(1920,11843057419692470886414),(1921,9298239962829606625341),(1922,12214992912),(1923,972892982059008134),(1924,138555109589116),(1925,1121515066820583593),(1926,9150639005139001606187),(1927,113263121064075),(1928,65894427108306317685121224),(1930,9335174031210683146397),(1932,14966767646),(1933,1121529912375025817),(1934,1080992567254818925),(1935,9298275989428407902297),(1936,1010189298781447905144931418178),(1937,9298212975316300472413),(1938,9003105606937009922230),(1939,9003105606937009897652),(1940,8781708649255677567146),(1941,76472970657206052846985384),(1942,1121529913448792245),(1943,1026919682966642856),(1944,1049464069583937707),(1946,68915893003518413156712602),(1947,1288061931101593614),(1948,1950091077600231450),(1951,3579078221848289452046),(1952,9335169500120178032760),(1953,9335151511563211907253),(1954,122608029483066),(1955,1072128615400135867292757213198),(1956,1094498966950027442),(1957,6369300612288459218998474782474287),(1959,8855491099955487432747),(1961,564568062428469947000065081500),(1963,1135020366264803421),(1964,1135020362305347675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x359a025c62b125d 0x16dc15285ef1396 0x1f9c0048aec92bb 0x272c1c3895c9397) (w 0x15ec5158d5f1796 0x1ab24aec6710082 0x19c33885c50082 0x13bc1864b33872e)) (q (w 0x246fd4bb182da 0x9a0e9c00f03a6 0x217c6b14b339666 0x1b6155806c90bf) (w 0x1ab2628c38718a1 0x2ccc7248d931ad2 0xc04182839700ce 0x130c1f484dc98f3))) (q (q (w 0x2f1c3078ca7897a 0x330e3b18cfd090e 0x2b42680c60f1ad1 0x13744bc83c5083a) (w 0x2b4600283db0982 0x15c1e883d70895 0x110404780c500de 0xe240cf44419456)) (q (w 0x8040fe84410752 0x2b4452481e90396 0x1d8c6618bc71a02 0xc141658c7916ce) (w 0x2ccc080825f0602 0x9c1cb80670ce2 0x2bb267bccf718f3 0x223a6a2c30715a2)))) (q (q (q (w 0x3b043994d638c4e 0xaac036853b00fa 0xe24334819b09fe 0x1f9c1e68a0a80db) (w 0x364c0368cbd070e 0x329c2438d45056a 0x33dc5b38763178e 0x31e418c8323063e)) (q (w 0x19c599810104be 0x1c42036c027072e 0x1c4203ec4c5124a 0x1e6a03ec07d0646) (w 0x1a1c0fe8e4d0882 0x1b9c4e4873503d2 0x2f1c5b483d707b6 0xad41658d3f0982))) (q (q (w 0xc146618c1f126a 0x97c4928cc50602 0x2d9c3b184c50ce2 0x11061cb806700fa) (w 0x35141e88d931a8d 0x12f45e383d7090e 0x235c7a08ddf0982 0x1104191831f1242)) (q (w 0x1f45b387631796 0x97c03684c50996 0x9c080839700ce 0x5ac17282d080db) (w 0x95c72488290602 0x30b41cb806704be 0xef41cb806704be 0x5ae19183bc80fb))))) (q (q (q (q (w 0x1c168407d80fa 0xc1410181e90602 0x95e6c7864b0c36 0x1f60368b3300f9) (w 0x1f84220cbc31afd 0x23da4e4c89511fa 0x18ac44787db0882 0xd641c4873b1392)) (q (w 0x7a419881fd17ee 0x364c168854501b6 0xad46b48c030c36 0x2d9c18083051456) (w 0xe5c0338a5b04ae 0xef2220c3bd04be 0x97c22084c504ae 0x2a946f2861e8883))) (q (q (w 0x1f40b584408c3f 0x1b6599802700da 0x2f2c71e831f1855 0x286c2e78de10b26) (w 0x97c03ec3771c26 0x11061cb80670ce2 0x1cee5cd8bb10365 0x2c5412783b91052)) (q (w 0x11045b387630462 0xb24709835100be 0x2ccc1cb806704be 0x1106013806d06ee) (w 0xc1470881d506e9 0xc8c5fb83758602 0x35ca4e4c3771436 0xdd61bb8a1b06ea)))) (q (q (q (w 0xdd418c831f1839 0x97c33885cf1a46 0xddc50d839700ce 0x5b45f743759392) (w 0x38446fc819f181e 0x2fdc6c782070602 0x27261bb8a1b0646 0xc0418281fd1bf1)) (q (w 0x282e1bb8a1b1ae6 0xef25d8c31f1395 0x131433885cf1392 0xe5c033825f06ea) (w 0x9c0368b330202 0x2eec5cd43758882 0x384412a819f1b46 0x2fdc1808a2b1416))) (q (q (w 0xef41bb8a1b0646 0x404220839700ce 0x9e013837500da 0xdd66c6806d8fea) (w 0x200c7138b410ef9 0xd9c0e2853a8883 0xc043e382b50a26 0x20242d084410336)) (q (w 0xdd440183230fda 0x2d9c40041c5804e 0x9c1cb8067038a 0x110c27d41c580da) (w 0x20143618b670fee 0x17643ac862b13d6 0x2024713877d08be 0x210c4018d8f0ac6)))))) (q (q (q (q (q (w 0x1b40e284c50ffe 0x9c1cb80670202 0x15e46c98d9e86eb 0x210c1ba8ad30602) (w 0x7142628d8f0c96 0x4041cb80670646 0x1b60138e2b00da 0xc120e2cc370685)) (q (w 0xc8c01c83759a02 0x1b401387ff1af2 0x1c22036c0271c56 0x30ac6be44418efe) (w 0x1cea036c02700da 0x2c541a8824f01ba 0xddc1648e691c26 0x9c65d806c8887))) (q (q (w 0x1b60cd879e804f 0x20c4dc828b143d 0x1c2615a804889f7 0x221a39dc2550565) (w 0x106c3e6877f8246 0x18943e149c982fe 0x24ec27d879a943f 0x1ac434183a895a7)) (q (w 0x84c7278e4d04fa 0x20c75a46838262 0x1ef44d787789667 0x26be3d487c50f7e) (w 0x21225a0c62b0f81 0x1ec25e1c4fb0aba 0x9c1cb806716ce 0x7545c385dc983b)))) (q (q (q (w 0xc04182817f056a 0x14fc39986d50d6e 0x17765588ce70332 0x15e425883f70235) (w 0x363c0cc864b0602 0x2dfc5b385dd098a 0x12c660e839700ce 0x71c103839317ed)) (q (w 0x363c60981990962 0x2dfc5b385dd098a 0x12c61cb8067183a 0x1f622eeca5b1631) (w 0xe5c0338b7f0962 0xad4024806c8963 0x1eb43d487c50602 0x12c40ce87b70f46))) (q (q (w 0xa2c2ec406d804e 0x1f0a258c56508be 0x1f66013856592ce 0x130c18283db03d1) (w 0x13ec3c94b199c92 0x75456986271252 0x6643ec4ad3860a 0x17945694b8780da)) (q (w 0x2bf452f4ad380da 0xe5c033830503aa 0xe4c6294a5f898a 0x314e0e48c1d838e) (w 0xe5c0338b6714bd 0x2b4c5c385e500da 0x120c1008bd48bcb 0xef2100c4bd060a))))) (q (q (q (q (w 0x1e7a2f2c06d0bca 0x1eb43d187b7174a 0x1b603687d88f3f 0x1e8e1808dc50609) (w 0x1b62f2819d00d9 0x1a0c3d988430c81 0x26bc3d487bd0ef2 0xe5c033802700da)) (q (w 0x1de434187b316fa 0x1ea41cb8067135e 0x66c013806d0f7a 0x1f143dd879f1682) (w 0x664036c0270f52 0x244402487da8bcb 0x223c497882b118a 0x2c646c9864a8093))) (q (q (w 0x19c320c30109ae 0x1b612f806d072e 0x124036862705c5 0x314c2f28301056a) (w 0x6643d040498bca 0x1902036c049004e 0x1b44c184d70402 0x1e841cb806704be)) (q (w 0x35e402487ff004e 0x1592024c0490ffe 0x124190806d8646 0x1042b24049804e) (w 0x1592100c049004e 0x9c3d787b91d5e 0x179602483890332 0x13144bd8b751b1d)))) (q (q (q (w 0xc140ea84fb04d2 0x1f0450f845f0106 0x66c13e87790bca 0x8043df87a10752) (w 0x9c02483890332 0x13ee013819900da 0x159410083750091 0x18ac3dd4201804e)) (q (w 0x1b401382010f82 0xc841ba406d804e 0x2dfc5b388ed0403 0x23b21bac39700ce) (w 0x19c402085e58b8a 0x2ccc0ce879a8c83 0xad41a386e50d36 0x97c1ba8f0d0602))) (q (q (w 0x80444b87e30242 0xe5c03383210c82 0x19065b388ec86eb 0x12403684fb06e9) (w 0x19c5b388e486eb 0x1e4a341c627072e 0x1b9434d8b33033a 0xc0410982b5068e)) (q (w 0x1a0c4478a57124e 0x189c036832109f6 0xa2c424437586ea 0x2cbc4b187d489f7) (w 0xef426b82568d07 0x12412f82578642 0x8021bac37500da 0x1244c183210072))))))) (q (q (q (q (q (q (w 0x95c1ba87ff00da 0xe612f804900da 0x1f0c3dd8ccd1681 0x30aa024c039004e) (w 0xe4024806d8642 0x110459589448403 0xef401c832114b6 0x259c024c0490402)) (q (w 0xef401c806d004e 0x99a024c0490c62 0x5b45ec406d93aa 0x286c6658e148403) (w 0x27c458c425786ee 0x1cec1248b9b17b2 0x97c61582570566 0x1246b9839700ce))) (q (q (w 0x71c50542578072 0x95e024803904ae 0xbf40aa8da10f61 0x2041a8893f0456) (w 0xa8c1548e110f4a 0x35cc12b819b033a 0xddc50d802704be 0x110a12bc0490072)) (q (w 0x386c55487af0ec6 0xc8c18f87a50f86 0x12412b83190642 0x63c013c039004e) (w 0x387c0ad8d1e8073 0xc1424381e9000a 0x210c024cb971c92 0xe5c033818f04be)))) (q (q (q (w 0x71c5464257804e 0x63c18082c104ae 0x177c3384257804e 0xb941cb80670c92) (w 0x2a3c3d182e10752 0x9c12f818f0602 0x359212bc257077a 0x2b0466742a98b42)) (q (w 0x1f7a159c2131502 0x12217ec77b08be 0x2d9c18082c1183a 0x97c013839700ce) (w 0x16844f440498072 0x151454581e886eb 0x392c1828d691b26 0xe418082c104ae))) (q (q (w 0x38a221c04904be 0xbf428983670c4e 0xa2c15942fd930e 0xace3bd87dd0fbe) (w 0xd9c0718d7f1335 0x1a2453082b30a26 0xbf429f87330e5a 0xace313892e81c7)) (q (w 0xa2c15442fd9286 0x1e144488893112e 0x2eac74542a98f52 0x12f423d84871a7e) (w 0xaa407184c51a7a 0xe5c033844305fa 0xe418082b504ae 0xb841d440498092))))) (q (q (q (q (w 0xef42ee8301057e 0x1e7427d893c81c7 0x95c02480e28553 0x373c154404984be) (w 0x65402440e3927a 0x1260138193004e 0x224449b89e90fb9 0xc1c1658a4884af)) (q (w 0xe5c033825f03d2 0x23ba154c049063e 0x1ca450887d31812 0x2dfc3b18c288887) (w 0x273c4bc84c089f7 0x167c72885ef039e 0x328c21f84430906 0x3ce22eeca630af6))) (q (q (w 0x14f412b87330426 0x295422a811d0b3e 0x17142268d1f1b8e 0xc8418c85dd013e) (w 0x15ec0138b7f074e 0x97c57682b5063e 0xc8c15484fb14c6 0xe41cb80670092)) (q (w 0x95e0248323136e 0x121c0a58a4f1ca5 0x177e5b386ac8bbb 0xd0c31383670fb5) (w 0x36439986891e96 0x189c49a40d981c6 0x3c7c69e89610412 0x347c08e80d912b6)))) (q (q (q (w 0x298c2ef8c2d013e 0xc1c15a89b70bba 0x97c154825703d2 0xc8c013839700ce) (w 0x1241908039063e 0x25e45f5844281b3 0x13042618483110a 0x298c0ad843f1ab2)) (q (w 0x1442184fb0af6 0x2e0c63b40e3800e 0x95e2438afd194e 0xaa63f186270fb5) (w 0x11ec1548e8b1765 0x356439384c30e36 0x19c412b815b087e 0x26dc003800516ce))) (q (q (w 0x33f42a289c68887 0x29461644fb890e 0x1d8c27d815b0312 0x1400380e30886) (w 0x19c12f83a701b2 0xc8c1908027072e 0x65401c8049063e 0x5ac0244039804e)) (q (w 0x2dfc0b240398072 0x36604f81888093 0x2ae2071c25b1cb9 0x17243f4416584be) (w 0xe9e2e48e7a84b7 0x3b5a221c5c51da5 0x10469a44fb8cde 0x177618e8dda8af7)))))) (q (q (q (q (q (w 0x29522efc1cd1d71 0x15343a045ef9b8e 0x1d060e68df28a9b 0x3c2a3bcc2cd1065) (w 0x371c528479f864e 0x6e60dc8e9c8f53 0x3002200c1cf0801 0xc8c71747ad839e)) (q (w 0x1ede52d8d6a8f5f 0x3b123dcca5b174d 0x371c62247bd8082 0x1f6618c8a588f7f) (w 0x1eb23eecdc71d25 0x72c3de47ad854e 0x11d61e384748f7b 0xe402484410779))) (q (q (w 0x6d2024c39700ce 0x387c2e782c7013e 0x347c6f186710602 0x53464e8d9a8883) (w 0x13e466c41838306 0x2fbc70785c10872 0x16c02e81930882 0x347c6f18e1f0362)) (q (w 0xc1418082c70306 0xc0418282bd0f6e 0x292405285ce8883 0x19c41a8805b058e) (w 0x11023f4cd1f06a6 0xe5c033825f02d6 0x1260248039004e 0x2dc191837303f1)))) (q (q (q (w 0xe402482c90602 0x1e34283877a8073 0x2de1278e3c8093 0x125a0fcc12718e9) (w 0x223c44b87850516 0xafc6da44419126 0x27c456542bf8706 0x386433484390fd2)) (q (w 0xddc50d82bf0c3e 0x292456885ce892f 0x17c698814d028a 0xb245788e1306a2) (w 0x6541bb8671092e 0x27f46df44978326 0x1dee69f85071d16 0x27ac37180490a75))) (q (q (w 0x62408e83430dce 0xc145688a49013e 0x17ec65e83590746 0x121c2458d45056a) (w 0x11042e78bc7194e 0x64c0ca818f0ec6 0x19c412f8027092e 0xe41cb8067077a)) (q (w 0x14f422f8ee48093 0x3a2c283871b0e4e 0x12f423d84871a7e 0x131469e8c1f12c2) (w 0x97c24b83bd0092 0x63c01c839700ce 0x1260138193032a 0x386c24bcbb11415))))) (q (q (q (q (w 0x23ea371c3771436 0x23dc3c688ff0962 0x2ffc5ca8ca28963 0xaa474584b08fd3) (w 0x1c9c396871b14c2 0x110655884410a7e 0x110469e877b183d 0xef412b87e908f6)) (q (w 0x1245b386710dc6 0xe5c033825f057e 0x64c0ca818f0072 0x286c24b4049804e) (w 0x25743a0425786ee 0x286c49f8257038e 0x392212bcb7f06ee 0x272a220c3011b22))) (q (q (w 0x110418f83a31db2 0x176c66444978c3e 0xc641c18db50602 0x19c4421857b092e) (w 0x7e4154449784ae 0x1c8a0fcc88511ba 0x34fc745812715f2 0xd640fc8d3d183e)) (q (w 0xc0415a85fb197a 0x121c23d8763178e 0x25742ac8cbc83f3 0x121c0fc831f0746) (w 0x125c5e38843194e 0x2dfc0c9818f0ec6 0xe4013804904ae 0x12612f839700ce)))) (q (q (q (w 0x282c163818315e9 0x19c20fcc3050602 0x347c6ad84c3088e 0x1c00680db01be) (w 0xc8c18081f905a2 0x34040ca8041057e 0x1241918041060a 0xe41cb806704be)) (q (w 0x16844834049804e 0x13cc1658d7683f3 0x17fa12bc60509ee 0x20c64842a98772) (w 0x1e6447e87e1057f 0xdc46884397900a 0x81c3d7437186e6 0xb8c40343a38392))) (q (q (w 0x66c3ed42e3921a 0x125e282853a888f 0x12c6494828b0f25 0x15ee2a3804912d1) (w 0x26322edc2c90779 0x2d1230fc5690ace 0x1b8438d834316aa 0xe1414983a88dc7)) (q (w 0x298c1fd899e8e83 0x1684104820d09fe 0x1fe448383670242 0x3a32106c7d71112) (w 0x20c036477b86ce 0x243c10689088f5f 0x1fa62628bae841b 0x221c3e682bf0f09)))))))) (q (q (q (q (q (q (q (w 0x95c4608b7a857f 0xc7c71c4833890e 0x25862e3867092bb 0x36d24b3c2b516d1) (w 0x173447249838706 0x266e2bd8671131b 0x17344cd862711d9 0x1fb22bdc57b0ce2)) (q (w 0x9b41a742bf857e 0x365a4cdcdf905fe 0x2342e949af83be 0x271e0d98ddc8ba7) (w 0x180c255c4ab194d 0x273e2458c6d0596 0x2cb24eac6270e05 0x37b46d48bf304e2))) (q (q (w 0x399c16487671a76 0x27c61638aec93d3 0x19c416489e915d9 0x95453349e9877a) (w 0x28413b8599089e 0x27f62e582290826 0x287e282876f1cf1 0x13fc24389971945)) (q (w 0x2e74493863511ee 0x2444497804d06c2 0xa244db8627118a 0xef42a3857b1376) (w 0x121c6d24a5193d2 0x18d428288f70ce2 0x29564db83610c4e 0x29663c981910ffd)))) (q (q (q (w 0x29444dd8a550565 0x252c2bd89e9077a 0xd8473f88f694a3 0x26dc313863b0c66) (w 0x12f424389bb0566 0x27a41de8a51098a 0x25c0d349e98af6 0x77c6998bf2812f)) (q (w 0xdfc0a880591dbe 0x894709835706f6 0x15ec4dd4a518592 0x297e56183bc94ab) (w 0x22c02d8c7b034d 0xcc41e8405b8312 0x29744d84a6787ae 0x25644d84a8183aa))) (q (q (w 0x1eec47b831512c6 0x25664db86271c56 0x27b2545c96f1361 0x256c3dd853f062a) (w 0x3a3c3ed49ed8c4e 0x62c313888f11ee 0x25242a38a2313da 0x22a4521839c93db)) (q (w 0x1cb44b78a6112a6 0x13e427f853d0e66 0x252455889ed19ba 0x624045809f00ba) (w 0x3c8202ec00d0af6 0x14fc29d867f08b6 0x115c045c4cb01f2 0x26c437b89eb0a7e))))) (q (q (q (q (w 0x1ffc47b831501f6 0x2314488895b0f76 0x151c4ac86271056 0x17242274949808e) (w 0x1e4a4a9c08f0826 0x65c4c34959832e 0x1ccc31c8a8a93db 0x2a2e144853f0f92)) (q (w 0x2f743ed8a8d93da 0x32c2554c5470512 0x290c493872104c2 0x261c4f6895309ce) (w 0x27b644784550a72 0x18dc31d8aa10bb1 0x27b44724aa18512 0x131425e847b1542))) (q (q (w 0x1ffc47b81311552 0xa244a48627111e 0x1742a3857b1376 0x27e202ec9e914be) (w 0x27b627f851d1486 0x27b427c841111c9 0x299c4724aa98512 0x131425e84c10902)) (q (w 0x26ec31389131552 0x151c4f4857b00ba 0x311a02ec01114be 0x2f92554c40f0b92) (w 0x2ae611789cf0596 0x2f7411784c518d9 0xa2447b8ab90fb6 0x12341de4ab9911e)))) (q (q (q (w 0x2b4614489ed09ee 0x2ae456884c51441 0x297c4f486270e06 0x1762a38a5500ba) (w 0x1f6c09b8a8d1291 0x223c14488f717ba 0x15ec02e89bb0c4e 0x8ba4a4ca5f0a8e)) (q (w 0x25244f684f3090e 0x26ec31380610512 0x151c2bd8a5f00ba 0x306c47b494993d2) (w 0xad43b48cfd068e 0x249c5768cb90426 0x239423d89530ec6 0x11544c38539097a))) (q (q (w 0x223c4a484c51542 0x26ec08e85470c4e 0x342bd8a5f00ba 0x252606d8aec8ed3) (w 0x1da402e86270e06 0x1da60a38a4880bb 0x13a427384950805 0x17602e894a8807)) (q (w 0x1744f6c09d1a3d 0x8942ed835694ab 0x176e34a8a16844b 0x3fc2488101194d) (w 0xc389869f08fe 0x26fc00f80d30cfe 0x1ccc23d86b712c6 0x1a7e098853b1672)))))) (q (q (q (q (q (w 0x1bbc3828c7118bd 0x5f44c8895708b6 0x31c4306863e951b 0x285c4b787650ad6) (w 0x19cc399872b0eba 0x2a3407c80fb0116 0xaaa045c131062a 0x2562155c17d032e)) (q (w 0x189c1cf86391092 0x15ae1488958862b 0x26e422d85db0111 0xc5437b89eb0a7e) (w 0x11c12f801f0ad6 0x176e3138911118a 0x255c377856b0629 0x1eec15585db137e))) (q (q (w 0x141c28087db0116 0x23dc098869f0a06 0x1894023865105e2 0x189c48888c51056) (w 0xaae4898e528117 0x7c04486950cf5 0xa44147828d06b6 0xe7c1cd8963137e)) (q (w 0x139c391896f0d6e 0x15ac37c401f8262 0x7c29c85070fb6 0x18ec4ad8b5708f6) (w 0xaac47b808b0c6e 0x189c715882b1222 0x15ec4dd822f136e 0x2954112804704be)))) (q (q (q (w 0x1eea00fc05d13d2 0x141c1488c4f14b2 0x1f6c52188f717ba 0x15ec4dd89b70c4e) (w 0x261c066853c8113 0x1f6c47b81910a0e 0x20ac488888f12b6 0x52c04489bb0c4e)) (q (w 0x15ec0bc8149026e 0x115472a88e48113 0x244c52883bc8117 0x1762066c1410c4e) (w 0x2e8a112c39f0c72 0x2984112827d131a 0x14fc399872d12de 0x1be42b58156844b))) (q (q (w 0x8bc31b863b090e 0x894262895b097a 0x3344dd86270116 0x1744f4857b0112) (w 0x7c02f800d0022 0x2262418602803f 0x2e5c4e7811301c1 0x8bc165848b18da)) (q (w 0x22e00f86270e06 0x275406e8da50ce1 0x7e045801f00ba 0x252a02ec51d09ed) (w 0x254c3cd408b803e 0x14f4476845508be 0x1bdc49a89eb00f6 0x23544a18c0b009a))))) (q (q (q (q (w 0xd1203dc289123e 0x23b437089531e1a 0x115422f86ef0f36 0x141c09382ef073a) (w 0x225c42e828906be 0x347c04f88ec819b 0x157c66387228227 0x112c1fd8def09d2)) (q (w 0x13fc5dd83d708d6 0x1ac0cb80f302ee 0x393c6a4879b00fe 0x24d47868bc71796) (w 0x24b446b89210ec6 0x22c449d885d0512 0x225c09883bd001a 0x1f8c089880716ce))) (q (q (w 0x22c444b807b019a 0x1ae49d885d0af6 0x1b841a182b515d9 0x1ac1ac839d0dde) (w 0x44c403813111da 0x23fc42e88970512 0x24ec2bd88b114be 0x24841de8e530116)) (q (w 0x3bc4e7406b8116 0x38447f8bdd0fc6 0xb2c2458e53098a 0x1ac39a83bd18da) (w 0x21741448a5f112e 0x22c458893b1242 0x20e434f406b8af6 0x201c47f889711aa)))) (q (q (q (w 0x1c6c2048b4e80f7 0x120c1eb84e707a2 0x131425e84c108f6 0x11c46b892100f6) (w 0x23fc44b88070262 0xd741ad861e81df 0x25bc530839d0bb2 0x44e29f87330e5a)) (q (w 0x22c4768a3100d5 0x8962e585d280d7 0x1c8c42e896f1cb1 0x11ec6d484e714a2) (w 0x24843978b15165a 0xaae70983590592 0xef415586410ec5 0x5443f188ff0a0e))) (q (q (w 0x15ec45881490282 0x17c08e808b1276 0x9f417742ab80d6 0x2b3c2e6845504ee) (w 0x4dc3f180cd11da 0x164030857b1162 0x2da2177c89700be 0x1ac45008a3916c6)) (q (w 0x1c1433f80f912ca 0x116c0cb87c3098e 0x247c46a883908ae 0x201c47f88971276) (w 0x1a244b3431590ba 0xc5429e873315da 0x352472380870f36 0x201c42e8f0d0512))))))) (q (q (q (q (q (q (w 0x24d4177807b02ae 0x47444b88ff0c56 0x11c49d806b125a 0x22c2bd88b10556) (w 0x1734077407b85e2 0x164177807b11da 0xbc447f862b077a 0x24b449d806b0556)) (q (w 0x3664066407b8116 0x22c449d81370fc6 0x172407740cd8af6 0x18ac03d80cd11da) (w 0xaac02c892d077a 0x22c47f82f100d6 0x1bbc540826480f7 0x2da437286e10d36))) (q (q (w 0x3c341448aed056a 0x4dc403889710ba 0x1ec49a85070fc6 0x22c403582ab11fe) (w 0x336045893b0af6 0x22c0668a3111d9 0x44c2418b56819b 0x25442d7845507a2)) (q (w 0x20e42e48599166a 0x235c490891f11aa 0x225c02f805900c2 0x44e14480ef91da) (w 0x172c13b827d01dd 0xef4066811310ba 0x140428185051286 0x16449688ff00f6)))) (q (q (q (w 0x22c403582ab00be 0x1ee045893b0af6 0x20cc12b85191595 0x24843b183bd090e) (w 0x1ec0a581430c82 0x1ee035808b0556 0x22c03d89490e69 0x36643b140cd80d6)) (q (w 0x36c06683bd0c0a 0x1ac03d873501ba 0x12846e4406b8116 0x316203dc48f078e) (w 0x1ec651408b80c6 0x3361b0863480f7 0x1ac33885c511c9 0x27c68f40ef8c4e))) (q (q (w 0x95e14d89ae8227 0xaae16588290c09 0x9d2177c3fb13f5 0x171c14d831583be) (w 0x12862d68c9888d7 0x32e22b5c1b517ad 0xb9463f45d39052 0x22a4066892e8bb7)) (q (w 0xfe2066c9b70c4e 0x1cca01fc573007e 0x52c3b4460d92e2 0x36c06e86048c3f) (w 0x18ee23689528c73 0x3bc03585e50ce1 0x17142368bd28bcb 0x1bdc37381668c7f))))) (q (q (q (q (w 0x190615a8d7e82cf 0x2a0a34acded1855 0x1a7e0f280a70b9a 0x151237cc02f0981) (w 0x1cae0038cb5091e 0x22206cc14b01b1 0x122c30240898c2a 0x34cc19d46158596)) (q (w 0x103620684f28ebb 0x1d961da83b70891 0x1da61dc83b50975 0x179a3e1c32917a9) (w 0xf72419c5550aae 0x2cd427c483987d6 0xa2436848498822 0x27c63446d19362))) (q (q (w 0x10362068b2090bb 0x992496c2890ba9 0x2b7c57345818b02 0x252e6578cac9293) (w 0x254e0db81c3138d 0x192c5828ae50c01 0x72c19c8a5a92b3 0x524398495b83a2)) (q (w 0x233c1e84965828a 0x5464f49679232 0x218a4b8c3bb0772 0x82443b430f861e) (w 0x82643e88750f96 0x130231ec63d10c1 0x4c4273498d805a 0x1c764b1871d135f)))) (q (q (q (w 0xf724ddc361189d 0x263668f84c1131a 0x3342360c6c110d5 0x26ec3d0447588ea) (w 0x1e863fc87ef100e 0x239c46e8e4f0f15 0x18bc49349bb8fea 0x127c46e49c790ea)) (q (w 0x3440d6449f91be 0x49c1b38e70939f 0xd843b7854093d3 0x2fdc4344541913e) (w 0x127c2eb80fd04fa 0x2ac426e87b114c2 0x5d40cd81990e5a 0x149c26284ff0a76))) (q (q (w 0x3c742548523078a 0x127e3fa88e911de 0x19c23b7c629101d 0x28fc63249fb83da) (w 0x239c44f81310426 0x151c47788dd0fea 0x29462a98dbc947f 0x148a52aca091649)) (q (w 0x19c252cc3c5078e 0x5b44c64a5f8a6a 0x2a0629a8a590a4e 0x17ac2f382490229) (w 0x2b7429184390b32 0x170c4198a590946 0x28fe2e38a3e822b 0x227c3c582871375)))))) (q (q (q (q (q (w 0x27ee54089fb151b 0x1bc46838edd11bd 0x1b046768ab99816 0x148c21c85eb04fa) (w 0x11d451f87631182 0x29ec76e86f0959f 0xa5c6098c0b1a42 0x17ac56a827d040e)) (q (w 0x1d8c46085230872 0x28fc41985bf14b2 0x2b3c546854708ea 0x2a044fd8e41113e) (w 0x17ac13e8ab8840f 0x230429184350872 0x304c72145bf8ec6 0x17ac56a82ad054e))) (q (q (w 0x148c1e684350872 0x29642df87631182 0x26fa103c2071502 0x1c8c39086b704c2) (w 0x11ec3fa8131135e 0x19bc2e384bd0a8e 0xd8454084ff040e 0x180a103c89f11ba)) (q (w 0x128c25786891412 0x10e432d85230eea 0x29522dfc4ff0b3e 0x27ee37786f10dc2) (w 0x16fc2f5827d1816 0x13fc23a87f50262 0x65c3d04a0986c2 0x15c42d68d208f43)))) (q (q (q (w 0x28fe2e185ed0bd6 0x25bc3258309180d 0x14f42918733095e 0x35bc51f8455086a) (w 0x1fe43d08d071826 0x170c504852709fe 0x238445a81bc8f43 0x9f4150854711be)) (q (w 0x275c60341bd8ba2 0x192c15a83090686 0x148c25184af0c06 0x18c40de85eb086a) (w 0x1e8409885bf0d5a 0x170c54085f11412 0x6f644f8361040e 0x390425e89610229))) (q (q (w 0x4560de820708ea 0xa8615682a70025 0x2f12153c4351035 0xc247198c07084e) (w 0x12bc46084bd0c96 0xa8415385230946 0x454317886b1826 0x23dc1b0863511fe)) (q (w 0x13fc0de88f11142 0x26ba08ac2070b86 0x1e0a0dec131109e 0x26ec2a342078336) (w 0xa8613e82af053e 0x151c317804910d1 0x239415082a70b8e 0x1d8c460852311be))))) (q (q (q (q (w 0x28ca156c1151502 0x148c0ba88c11b72 0x151c14f84a1054e 0x25542e185270072) (w 0x109e156811512d2 0x29ec2178eab054d 0x363c25785710a46 0x11d62e18b931826)) (q (w 0x241423a862f10d9 0xab621382ad022a 0x151c2b887411c85 0xe41918c131b1e) (w 0x109c15688e519f6 0x3c1a08ac1150a4e 0x15c460c42ad800e 0x45608a88ee884f))) (q (q (w 0x2e4c32582ad0d95 0x11d625184af0c06 0x1ec2250c48b059d 0x1b0c082878b032e) (w 0x1ca460389630a76 0x4c476e89fb0d62 0x23a444f87f506c2 0x2b9a2dfc4ff11be)) (q (w 0x2a042df463597fa 0x3a8a2dfc1150a4e 0x206e35887a19402 0x1dcc3c589eb0d85) (w 0x23a478e86550336 0x1282460c60711be 0x192c2ff8601065a 0x2b8436144a19726)))) (q (q (q (w 0x23a478e878b1562 0x33c24ddc19b11be 0x172c2a388df0092 0x12f42fb89bb0b2a) (w 0x230431a49bb8c6a 0x17e41238cf09183 0x26ec33788c10b2a 0x11d41e88439085e)) (q (w 0x13fc2938a590c6a 0x16fc5fe8115067a 0x151a08ac8dd0d5a 0x45447742479a4e) (w 0x11d659b8b76822b 0x201c2dfcedd168d 0x237a460c8b1121a 0x7e448445418a82))) (q (q (w 0x16fe2df87f483f3 0x2d624ddc22d0b31 0xcf406649d78952 0x275c066c8c11326) (w 0x149c5d984c509fe 0x1902460c11514b2 0x1ccc2a386010d12 0x2f3c29d89610c0e)) (q (w 0x227c473854106c2 0x45426284ff11be 0x16fc44f45418ec6 0x166a2dfc8df11ba) (w 0x3924180820f0bfa 0xc4c121886905aa 0xe6c32d83090616 0x1ca44b786891422))))))))) (q (q (q (q (q (q (q (q (w 0xd8429d89f90e66 0x237c470889f0f62 0x170c3ee42438be2 0x131426b824285ab) (w 0x10bc460854109fe 0x45425485230872 0x15066cc85468487 0x2964293819909b9)) (q (w 0x190612181150952 0x21a45fb82a1093d 0x3a8c0be835901fa 0x1ccc39486b70d12) (w 0x1ec43fa81310a76 0x63c150c4c509fe 0x237426b88df0a4e 0x127e12181150c82))) (q (q (w 0x63c67880270a81 0x90c24f852711be 0x6640668bb28487 0x14d426284ff09ba) (w 0x12a41218a590a4e 0xa8446e40cd822a 0x13fc26285bf11be 0x90c29a80cd09ae)) (q (w 0x35c46e542a1822a 0x38cc180449f8602 0x131427f85be8a83 0x16fe08a82430a6a) (w 0x99c36986870b21 0x9f414f854719ce 0xb5619e819b05aa 0xb546788323093d)))) (q (q (q (w 0x16542cc820f0b7e 0x2ad421c80cd0542 0x149c52c852309b6 0x19bc2598535149e) (w 0x23bc08a84a90486 0xd7c31387e2819b 0xf6457f41159486 0x56c78784c08487)) (q (w 0xd7c0b342a1931a 0x127e5508a8a85ab 0x164646e8e8b0fa5 0xcf408a45bf91be) (w 0x19061e28c5c822b 0x2482150cc6d0541 0xca40d043c98792 0x12f4300848b0d96))) (q (q (w 0xa8430789250ec6 0xcf406686ad0c82 0x1f764208bba8543 0x183c3238bfd0542) (w 0xe3a150c0cd0d5a 0x2b7417385c314ca 0xcf43208cbd0c6a 0x128c4928bfd0c1e)) (q (w 0x2ff415084bd0fba 0x334356860f0c8e 0x1f9c12882a68543 0x18042928cbd05be) (w 0x19043b18635178e 0x183c5828bfd124a 0x1a1468542a78cde 0x237c03388e91362))))) (q (q (q (q (w 0x217c13a859f0a8e 0x1f9c1c689750cce 0x180479282fb05be 0xa9c5dd856f0ec6) (w 0xc245828bfd067a 0x183c3238563124a 0xa8433780cd0d5a 0x10bc56e8f10854f)) (q (w 0x35847568ef114ca 0x249432086350b52 0x19bc3078b0517fa 0x26646098cf08b53) (w 0xa8415385a91e2a 0x1ab43078bfd160a 0x12446f42a1819a 0x37dc6288762854f))) (q (q (w 0x249458284a1065a 0xcf415086ad0c1e 0x29444b542a1819a 0x2d5427344a18b86) (w 0x1ccc3448c37038a 0x16fa0e2c7270e36 0x1c6c3b185ff08f6 0x237c262853b0e4e)) (q (w 0x33415086ad0c1e 0x71429d45a989fe 0x49c37145bf8a6a 0x16a44718bba8d0b) (w 0xa8435684d3019a 0x49c4278b448b53 0x180c23d89f90f9e 0x9f46fb820f05c2)))) (q (q (q (w 0x15c42ca859914ca 0x13144ec85c31d42 0x1f7a3eec3590c1e 0x151c34287cf1dc2) (w 0x1c9c0e285351b32 0x131446f87dd0a76 0x1f2a3eec3590c1e 0x1a143ed80490c5e)) (q (w 0x16fc6cc484f96be 0x1f7446f884f0a8e 0x23741ac860f098a 0x32f421a8439085e) (w 0x183c25484ff0a4a 0x16a415086ad019a 0x151c77088a68b7f 0x259c2e583590712))) (q (q (w 0x12844818a511436 0x16a42df85211776 0x131425486ad09a6 0x33627f80cd0542) (w 0xa861e083c30a45 0x26dc066c8b70199 0x2bc437c8ac28787 0x148e0918c2e8943)) (q (w 0x1f343f68bf1057d 0x396215fc8871132 0x3c7432a45a993ea 0x1be64e1882e8b7f) (w 0x30e402f813d0365 0x33444247dd9c26 0x1ec45e88b90909f 0x237c44f88e910d2)))))) (q (q (q (q (q (w 0x7e60fc890e9183 0x259e0a0813d103d 0x353a2d4c5a91575 0xb2476641398272) (w 0x334293888519e2 0x10e42178a2c8a4f 0x128c25484bc92d7 0x128c2578e6c92eb)) (q (w 0x2636066863c895f 0x20209cc5350271 0x3ab2416c377105a 0x6224cccbc90b1e) (w 0x18d426b81a1012e 0x25843b18bc7197e 0x2554320860f131a 0x2440d340978a4e))) (q (q (w 0x62402d87e70382 0x322465f8cbd06fe 0x183c6af8975146a 0x25544c6867112b6) (w 0x19c43bc85cf0a4e 0x25544c6860f012e 0x32f202dc1a10a4e 0x1d8c4ba8a351e56)) (q (w 0x149c4aa860f131a 0x25e6fb8c5a8123 0x2494582832f0121 0x183c02d84d717fa) (w 0x68202dc52712aa 0x95468d40918a6a 0x12741bf82191ac2 0x135c76d8037160a)))) (q (q (q (w 0x19bc29a8ef70122 0x2554307898d00b6 0x1314460405b8a4e 0x36642a38b7f09fe) (w 0xdfc6fb8b0509ae 0x26344ba8cbd06f6 0x149c307805b09da 0x12cc4f041c192aa)) (q (w 0x3d4c1a48b051183 0xdec1bf842f0b32 0x183c65e85250cc6 0x30f2331c5350cde) (w 0x2c1431a849d06fe 0x198c25184a91876 0x154c0e085350c82 0x183c4c6805b09da))) (q (q (w 0x18d202dc52712aa 0x286c21c8c030c82 0x16c02083770b6a 0x149c4aa860f131a) (w 0x19bc68d803680b7 0x369c3b189591082 0x300c323856f10be 0x70630783811436)) (q (w 0x37dc161816d06a9 0x70427685b10b1e 0x2eec30785210aea 0x8020e0c3811436) (w 0x15d40e0832d016e 0x30d450d8bbb1d5e 0x16c290851f0702 0x149c4c689550c1e))))) (q (q (q (q (w 0x30ac69c8ad880b7 0x384c02f823102aa 0x1854397876b1872 0x70633889611abe) (w 0x80661c805f1c25 0x1cbc693876b1492 0x19c416487630b9e 0x70602d83c30382)) (q (w 0x7060e080071a95 0x1dac61c820102a9 0x14d43b186150e5e 0x70602d83c30382) (w 0x8c456c80370485 0x8046938c2b07a2 0xe043ee8e131436 0xb2425781c10a42))) (q (q (w 0x70602d85270786 0x3092118c4dd0941 0x24561424386fe 0x8c418d8301064a) (w 0x190429283cd12d6 0x149c12184af0592 0x8c602d83c30382 0x8c41c0816d1871)) (q (w 0x5b6293805b0786 0x3d4c57881e31585 0x149421c896b1cc2 0x16c12184af1dee) (w 0xcea118c5350a4e 0x2bc477581e31332 0x29443ee8e131856 0x19bc11885210702)))) (q (q (q (w 0x149c0e083c302da 0x15ec02d416d80b6 0x1d8c30a41c182da 0x3b34164882d0637) (w 0x149c0b681c10a6a 0x70602d83c30592 0x89c3388b7f00f9 0x8c203ec2c90102)) (q (w 0xb240e0807d1d9a 0x16c293816d0786 0x1d8c121854080fb 0x1f44278ce10592) (w 0x1dba02dc52700b6 0x2c0088015162a 0x183c46b83bb0772 0xee444182a10bfe))) (q (q (w 0x16e066805b0776 0xccc58d857110a9 0x1f602081c90ae2 0x27a2040c3bb0551) (w 0x2b9430140cd8a12 0x5b630884a30c96 0x7063ed8367111d 0x7aa118c8451565)) (q (w 0x258c68742a18056 0x2e0447e42a982fa 0x3c041cf43558a0e 0x131c26487048787) (w 0x12860bb81a0893b 0x21e40248289115d 0x1c3a251c90b07e2 0x10a42eb44a98926))))))) (q (q (q (q (q (q (w 0x115c39387510a7a 0x8c06780fe8853 0x3fe0c0826902fe 0x129c326803d0af1) (w 0x23ac1eb83d1094a 0x25ec07f80830f32 0xefc210842912ae 0x130438a87190d3a)) (q (w 0xca401b84cd097a 0x246c469891d0202 0x21e412f84c511a2 0x1744485880507e2) (w 0xc9c182403d8c62 0x9944e581d501ff 0x129e12f820f043e 0x12be1828b6f0c9d))) (q (q (w 0x139a28fce0d0341 0x50447e87e10a0e 0xc9c28f811d02a2 0x1c9415e84a7095e) (w 0x12412f89f115da 0xfc443c8c491216 0x11ec48e871b12f6 0x14cc26083d7097a)) (q (w 0x12f42e984a791d6 0x23ac624853304be 0x147e2e883f110f2 0x6fc1228ae30ba9) (w 0x1bec18483110626 0x1d4421489b11cb2 0x20d4468891b0dde 0xfc443c8049115e)))) (q (q (q (w 0xf43e0851f1216 0xefa01ec3bd098a 0x15bc38c84a51d8e 0x277c266864b097a) (w 0x13140808329006e 0x15bc62642458c62 0x14f21dfc64f0c96 0x133628184e30846)) (q (w 0x12041e883d711d5 0x1c6c4f584cd11fa 0xc241cf86ef0dee 0x234c48e8421077e) (w 0xfc443c8049115e 0x12f423d84c11216 0x171427f8848899b 0x12f424088d310ae))) (q (q (w 0x28846248725123a 0x40c399451f91fa 0x147c3cc853d0106 0x23f451087250c7e) (w 0x97c12287c11216 0xf449c891d11a6 0xef4468891b100a 0xfc443c84c51892)) (q (w 0x25bc52e839e8a3f 0xfc443c853d0e66 0x190c3b845259216 0x16dc1c6866d094a) (w 0x2504182831d1a22 0x13fc28385050fc2 0x7a41eb851f0a4a 0x97c4758c490b8a))))) (q (q (q (q (w 0x109c4858049115e 0x24e426084bd10f2 0xef41f884c5007a 0x186c11b8d10894b) (w 0x2bbc32586811282 0xe7418483110626 0x147e41a891b073e 0x16dc2f385c511d5)) (q (w 0x149622a86431c02 0x2d41cb8a0f163d 0x24742db8d8b08c6 0x147c377895711a6) (w 0x21e402488af084e 0x191c2b7890b07e2 0x85433940b59272 0x398c13380f901f6))) (q (q (w 0xb742d384630106 0x8dc29280b51282 0xc14184831d1a22 0x12945088539139a) (w 0x147c37786f112f6 0x1af4382874d0e16 0x130426686fb142e 0x1244578835097a)) (q (w 0x109c318890b100a 0xef412287c1098a 0x21e412f803d1272 0x234c48d88d107e2) (w 0x14cc475403d923a 0x344201ec03d016b 0xc043dc82e51b2a 0x242c0248547060a)))) (q (q (q (w 0x9161f888790646 0x174426985790c92 0xfc443c88af0646 0xc140ef8244872f) (w 0xc8c48580490a8e 0x2e4c2e883f110f2 0x9161f88879115e 0xc8c1228e39072d)) (q (w 0x21e445780490a8e 0x9161de890b07e2 0x34441cbce850601 0xa7c5fb807d0496) (w 0x1242a382451272 0x22bc1de83231216 0x1102231c3f110f2 0x135c42b819f0a6a))) (q (q (w 0x19643038b93099e 0x2f429e87291422 0x1f842f5835508aa 0xe5c688874104b2) (w 0xd641b8846304ee 0x10403e8bf71282 0x171c14f83bd0646 0x1242a382451272)) (q (w 0x21e4469891d115e 0x69203ec90b07e2 0x14cc25e424589ae 0xb946b442ad855a) (w 0xdc60658b6a86ab 0x15e205ac0b50ce1 0x173447543979082 0x3e433f40b5816a)))))) (q (q (q (q (q (w 0x118e2e38c7c8883 0x1efa252c9b50301 0xc9c21385e91af6 0x992266c1c70ae2) (w 0x131c01e451f83e2 0x2d442d890b0992 0xcfc08f8e02807b 0x2b0416b8e570476)) (q (w 0x29841cf839d04ca 0x15742b4896f0daa 0x26443e487330e5a 0xdc474c411f8a7e) (w 0x161a19fc0870d1e 0xdc610885a51d66 0x32a200dc01b0191 0x33c028802303e2))) (q (q (w 0x6040bf826904ce 0x14616b86b70daa 0x1b7c07c822f062d 0x246c33d86b90ce6) (w 0x3261f8883511a2 0x21e411d883b04c9 0x7c605a885b07e2 0x4ca11dc5c517c5)) (q (w 0x1a9c382850d0a02 0x23aa001c0030cfe 0x16dc64641338476 0x366c04f8724862f) (w 0x2d41f8887913e2 0x1c4148ca28993 0x7ee0fd854c8a1b 0x167c329866b1281)))) (q (q (q (w 0x82292c4ff06b2 0x132423340218a3e 0x12bc19487c1007a 0x312426084bd07ae) (w 0x128c1f88879098a 0x2d442d81331272 0x129a01ec533077a 0x12f425184670992)) (q (w 0x12bc18489b10dde 0x14cc62484c107ae 0x216c1f88879077a 0x4cc49c807d016a) (w 0xe7c028839c88cf 0x1a1c0be405192de 0x19ec06486d30252 0x246c109835d04ca))) (q (q (w 0x128c03e883511a2 0x2d442d81331272 0xcfe19f817c8253 0x14fc0df80c908b6) (w 0x1a1c4f5875106e2 0x1b4c4bd87450d46 0x234448d86cd0d9e 0x24ac01e8bc3106a)) (q (w 0x242c09989390946 0x2d442d8085010e 0x129e03e83130622 0x14ec0b08e771c05) (w 0x1a944ab873302fa 0xcc07381090d42 0x1a3c08f845b0e0a 0x395c34081bf0192))))) (q (q (q (q (w 0x75409484a703e2 0xc241888313060a 0x234448d839f073a 0x1f41f88879106a) (w 0x24cc04280870842 0x1f045e1879904b6 0x24e4251892b007a 0x242c05a885b0266)) (q (w 0x234c48e84671806 0x39e299807f077a 0xc4c0df80c9067d 0x20d4468891b0622) (w 0x24ac01e8bc300fa 0x242c09989390946 0x2d442d8085010e 0xcc075810c8213))) (q (q (w 0x19fc0df868d0e0a 0x2140438e990cee 0x42c065817c8067 0x16042ea40cb81f2) (w 0x15a40eb83ad0ac2 0x32c33b80330e0e 0xdc429f845b0212 0x1ddc3518a6113d6)) (q (w 0x1bdc4ab897b0e6e 0x39c37786f30dea 0x2143cc825b1266 0x234448d8bc3010e) (w 0x24e4251890b106a 0x24ac05a885b0266 0x10843e0803d0a66 0x234c48e84671806)))) (q (q (q (w 0x324a019c07f077a 0x141c47e861f080a 0x11543cc818d0fc2 0x21e429f853b1372) (w 0x4cc49c890b07e2 0xb42065c03d0a66 0x2f9c5b781830bba 0xe7c18483050602)) (q (w 0x347c065873312de 0x21e403f8033100a 0x24e4251807d07e2 0x14cc05a885b0266) (w 0x24742338c0309a6 0x10ea019c3bd11a6 0x347a073c96f0daa 0x119c60180990196))) (q (q (w 0x1e641de88d3123a 0xcc07387331372 0x1f405a885b0946 0x24e401e83f110f2) (w 0x1752065c90b0266 0x9a41ce85250aba 0x1acc4ab869b0dde 0x24e4251807d02fe)) (q (w 0x24ac05a885b0266 0x3ec09680c881d7 0x1bac73b89dd06de 0xc1435d868103aa) (w 0xc24188831302c2 0x234448d839f073a 0x14fc22d87c1106a 0x3ac495874b06e2)))))))) (q (q (q (q (q (w 0x119c601825b1266 0x1e641de88d3123a 0x32c40285331372 0x242c01e87330a76) (w 0x24e425180e70eb6 0x1f405a885b0266 0x32601983f110f2 0x3ec07c82150005)) (q (w 0x25ec0c082671382 0x3ac06486ef12ae 0x234448d825b1266 0x10843e08533106a) (w 0x234c48e84671806 0x116c29d875b077a 0x1ccc4dc87990a7e 0x216c251803301ce))) (q (q (w 0xfc443c807d016a 0x242c0998939007a 0x3aa001c0cb100a 0x2bdc44a88fd0262) (w 0x1c9441489f101b6 0xc047809515da 0x13fc3cc80cb100a 0x1ccc3ad853b1372)) (q (w 0xfc443c803301ce 0x24e4251807d1216 0xf405a885b0266 0x13041eb84ae8007) (w 0x14cc00184d70652 0xef409983f110f2 0x193c1f58ece8007 0xdc26b83290982)))) (q (q (q (w 0xf6399853e8067 0x118a001c00311d5 0x346e6407d813a 0xfbc1f48b02813b) (w 0x32604981a4816b 0x228a065c3270601 0x1364682406780ce 0x4c409189e481d7)) (q (w 0x192c17386688213 0x393c3fc410b8c36 0x1132086c78f120e 0x19208fc571040a) (w 0x104459a808b0142 0x4a608e8a2e80cb 0xc3a096c5c90ec5 0x29e44df4133888a))) (q (q (w 0x18ac72241618262 0x47c30d8d110307 0x179c32786470b6e 0x344208fc5c5147a) (w 0x1f9c7228a350c56 0x20cc2db81f19bee 0xb4608f85710b8a 0x47c2b8883303e1)) (q (w 0x190c18241f18b8a 0x17142f58b430cce 0x358414b811f0bc6 0xb442f581f1062e) (w 0x19a20f8cc490b8a 0xc742f142d1941e 0x7c430d830f8c96 0xcfe5dd8cbc862f))))) (q (q (q (q (w 0xb4418b8e9102da 0x3b6c32582e7063a 0x15bc2b881f10c36 0x47e2e28833023e) (w 0x171408f85330ec9 0x5b62998768823f 0x21fc39386e31781 0x228c1bf81090a7a)) (q (w 0x349445488a10f9e 0x4261ac86510fde 0x1a140f8c62b1215 0x23c448287d71112) (w 0x1bdc4f5853d1dc6 0xd64084839b0dde 0x7c60f889048213 0x215c5d686190211))) (q (q (w 0x1194234845517fa 0x191a084c11f02da 0xe6a168c5e10cbe 0xe346928a7b13de) (w 0xb441ac84550212 0x2ea442b4109823e 0xe7413e8dc705a3 0xc5e1ac85c51a4a)) (q (w 0x25bc18b81cf05a1 0x5b422a853d0e66 0xc5c48182d0862f 0x47c0b681090612) (w 0x215c2f08c168213 0x5b42348a1b1ace 0x28f42f08d6085a3 0x47c08482d0862f)))) (q (q (q (w 0x109c51e85e28213 0x221a084c1090ae2 0xe2c0d142a98552 0x1a0c15442d188da) (w 0xb4418b830e8553 0x42608f81090c36 0x3a22168c5591d29 0x228c43687b5149a)) (q (w 0xb445a88664861f 0x47c08484ff02da 0x165421680b28213 0x171c14b8d1c823f) (w 0xb461938e3882db 0x9e218bc381069d 0x180a1b7c66f1a26 0x3ca2176c2ed05c2))) (q (q (w 0x38121b8c66f043a 0x266c1d4438b863e 0x17aa1c6cdff0716 0x38221d6c46d0b8a) (w 0xbd41e143eb881e 0xdcc1498d1a85eb 0xcb479643c38432 0xfc635b8c2e87df)) (w 0xa8613b82a104e9 0x213c45f0a79 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,810742502202146832),(13,16616688727486171559200523809223426057),(14,1188999232510689289),(15,614090803225904095234697863265),(16,411078048925822023393198867443441444667426),(19,869295344000442415),(25,1121528260892934297),(26,131955422773392),(27,14966702233),(28,1135013221251162159),(30,237501021880400),(31,40047374898444427758836872034806734993),(32,139104932995265),(33,1117012018358452376),(36,106115153797167),(37,16912449651),(38,2535581007247792759327058047754287),(40,8782530966338704686193726175043598),(45,133605495619790),(46,9335052420824926757018),(50,589326562163440389589654667403),(51,1004408282301333551),(53,9150666046528579223649),(54,1771099123350428139534),(61,8929224050653292281990),(62,8892118868581959327883),(64,16376553667),(68,139104530112690),(69,8781650092566125043851),(72,122608432677016),(75,76473745663674068514472104),(78,8781523974182225010827),(85,4827763193918320733557128191672454),(87,1139547611231748280),(88,927837191354318991),(89,71939794188743398680805580),(90,1058466323519627465),(91,1067478468093370536),(100,7084337941110877970567),(101,136901480038569),(102,4612095886679368613917),(108,999919527692329099),(113,138554573168781),(114,80273610948663),(115,15975704562301630013454),(116,12215058456),(117,75264524628587072376348825),(118,25942769225122153660684405521167855167062856146970),(119,9150584960291521372257),(120,12215091228),(127,136901479964838),(129,1072082975572320985181528924174),(131,1360181098931675150),(132,76473745654660274002067614),(133,1139547609688113333),(134,579403696268527435329508343855),(137,113810125045899),(138,1116978473857425467),(140,9187523499831867146419),(143,71939794188743398680830158),(146,85837127803408787347546131),(148,113811198828571),(150,16040878287),(153,1116998272919207993),(156,842269348257308807),(171,981886983952629915),(172,131404524945454),(176,3357676757270472679438),(177,981870484633411611),(178,1080969473349263407),(179,15791237121565339901978),(180,517249969260297448407461202620828797698114),(181,133053860487351),(182,8892204445222357557421),(185,1117025760575848616),(193,98967590600819),(214,282280554095039643588122443794),(215,194621209362531),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(220,111234457600773039487164461),(222,27808651527886044909617183),(223,14905419600110310195234),(224,837755300987322429),(225,873793445264703622),(226,7160294778276284340555670570369083),(233,1026919682631073959),(236,113261911859239),(237,2089335797133173826439968242941962),(238,10847144912192706764806),(243,100067236446375),(244,95668787273862),(245,100066833784966),(246,16175194158),(248,1982560),(250,1621361843598065703),(252,1135039063197065312),(253,297137347494716231541116469282),(256,1094478076094898315),(259,869294794177167376),(260,41875550224940676663520618621694238746),(261,15637864617),(262,41875611087040486561005054468813488175),(267,10994736881380184383498),(274,1058442681200550027),(278,837765199746654346),(279,1982585),(280,8191340764260302307484),(281,1053944578930204810),(282,1053944579064422538),(285,1974479),(288,6715317473095985897526),(289,9335147005211651268781),(290,1121515617113063568),(291,100617260425262),(299,8892402600856377434251),(301,8670969627573977489550),(304,129357461045743320324849679),(305,1360178899841269774),(336,8781469930986696687784),(339,113262651170863),(340,10552519497145680912406),(341,1094498966547316883),(342,118761350299795),(345,16912449657),(348,36272091640008663909163026),(349,11289920815357093109778),(351,5111707018198229858482824394784815),(359,837769598330101906),(360,136901480013993),(362,15791237121565272547354),(364,986402128183582863),(365,14020966716625669070901),(366,517249969341432039186687935647780430217282),(369,76171477058538600523563058),(374,133604757184693),(375,8781650092015764512843),(378,2398324453953180459022),(382,16913465468),(390,981871590655615111),(391,539799892283084789997877297183),(394,8781474434586324058281),(395,1139513522008703133),(397,133606367748243),(405,9334921798841869369497),(408,1139531116141191322),(415,5132053813379970043648528350724284),(426,9187559513785143550119),(439,68916999835184433292689550),(440,8670987650767506497709),(442,37783101309056311880015901),(453,869298094457872553),(454,68915893008025861477556399),(458,9298023808193931911324),(459,131957033517224),(465,76171514204247570341306537),(466,67103500542408132071235723),(467,1085496716705767594),(470,1085497266461343889),(478,2031858),(479,616566985757439349450776002744),(481,8781523983528879317165),(484,2031845),(490,990912328639307915),(494,113263121064070),(501,1058466323049865370),(502,109412682498185),(503,1121529913448865973),(504,1950088877301776409),(512,616566986126356214876518875309),(513,57491484122094753617131020108429475850),(518,70730351792736862400528523),(523,9298140900131283918875),(524,981897982156300426),(525,10552519480646496935950),(526,1053962173263995018),(527,1053962173398212746),(531,1585329197751697425),(532,1855545175393804336),(533,96723363809133160428929071),(539,8781708639910902710442),(543,106394770402113085169139809),(544,1012654900665982928595003195398),(545,1121528812259319953),(547,106112603701276),(549,936862535504150670),(553,589328375552165305186285469838),(561,1085463729074946190),(565,1085468127255675049),(567,8892357580805304238225),(569,14966112346),(570,29319845736440269612998687),(571,1067475718978773158),(572,594283158134581366046397169806),(575,1522279351851835410),(583,1089990970819895442),(587,1585335794821455960),(590,123314123386405014953541657),(591,4464621025927287545903),(592,544751652661596248284513599628),(594,1771099123350428106766),(596,34458075608697675058839570),(597,9150688564528998400152),(600,1080943082251624495),(614,616566986126428264773237211305),(618,1026940025743884441),(621,1026942225639678146),(626,29319845736436971480891418),(630,9335174031210683580598),(634,1687667),(637,1004403333962997902),(646,999912379256258707),(647,8781492450084345192587),(648,86744892178375570572714032),(651,8412710713539151020189),(657,10551947467966604615705),(660,3023201),(664,12483190842),(674,14094557319),(675,1425454),(676,1982691),(677,125903880405126),(690,16644243480),(693,5132029044302060292531397067882630),(694,13282196222757367775272),(699,136355549880488),(700,131957033337000),(701,136354341593271),(705,7708172341677700124820318760296474),(712,104580127104908852632109115),(724,37783101309053562094321711),(729,8781708637711677890730),(734,1080994218401956012),(735,114856808354500723073777756),(736,1135039063399170220),(749,139102986346675),(751,9335169496821240537242),(753,1982646),(754,1117014765660586081),(759,9150670558927856730280),(772,9298249016208954138736),(773,13724918087124272185396),(774,194075681103928),(778,133605830877331),(782,9150688575525389566132),(783,8191340757661420576902),(784,623997043402050974995499638963),(785,1135043461982617780),(794,1121530463741739208),(796,133605830647955),(797,8892389111500119351435),(798,12483739706),(799,8892330563055696093323),(811,616559428347343398083389521968),(816,15704416362),(825,14351864145614343323654),(826,2213875024314985824270),(827,14499438098204019736582),(828,14647012050793696149510),(830,14942159955973048975366),(832,15089887040847405711394),(835,3514655),(836,3547451),(837,6789212565475876470904),(840,1080962878159519856),(841,3350797),(842,9298276039463032807607),(843,3514641),(844,3547409),(845,3481903),(847,70729798237272470224715911),(852,986401580642427014),(853,3514653),(854,2031822),(855,9335147007963584495797),(858,136905573728409),(859,3547423),(862,14499591248083033849922),(863,3187043),(864,14631223386),(865,12987070839973862924305),(869,837771247731761298),(872,4169256925423617753102),(874,3547439),(875,1026942775663935697),(877,86749614864629408065093692),(878,3383607),(880,3383611),(884,3121467),(886,80273610948675),(892,601709588411321238805166506118),(894,981886983952621703),(895,80273610948709),(896,711649014735487006),(897,80273610948710),(898,15052993570294320398402),(900,3630860834290194806941325063348253),(904,1117005967486885977),(907,297135835857880420980431011864),(909,3383643),(910,3394610782212584628246),(912,3514715),(917,133055538389127),(919,1099011914909311159),(920,1080944184179867760),(922,1116972981198831736),(925,8855504605810728960144),(928,869295894897729693),(929,2974017),(930,3416427),(931,2974043),(935,1053922586415644778),(938,4169432588352093814832),(939,100617193595046),(942,614076294750996169974489481358),(943,8892195431974849200280),(945,1917155),(947,16040878255),(955,3383659),(956,9003105611335123452051),(957,11585118260681968443421),(959,8043618117555973234715),(960,15973703887),(964,37783211994004011390222362),(968,86447494243346119557873678),(975,136903694672041),(976,1032515439619671655611281924127),(977,73146875104243433854058664),(978,810742502202212376),(980,72846562326912168661221510),(982,75264524673627466696597649),(983,1771099123350428139537),(987,76171514204273408931692711),(988,76171514204273408931684519),(990,616566986126275141836217876649),(993,75263602219314245438480520),(996,4169432588351825379376),(1004,7121285486199667286183),(1006,73449401725068868234485894),(1011,1026919683100868776),(1012,14898896979),(1029,8966117539350199099539),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1036,1441187618846343197),(1037,710651029405472784137509625887),(1039,113259496685702),(1040,1089970077414260857),(1041,981864992377716826),(1042,80273610948704),(1043,8633923006042299809964),(1047,8633918497494601515146),(1049,132507124932816),(1051,190767348006926),(1052,128106930692230),(1055,1135006073687965820),(1057,16175055055),(1061,1491059),(1062,1094493470600011923),(1064,8670969628123868012742),(1065,1094495120471482569),(1067,8892357580805304344770),(1068,5111783787106199801156788100366530),(1070,71939757236698559762653323),(1085,37782510941179012280967216),(1120,9335174031209878200498),(1121,133605831123122),(1125,589330189051624734467613622470),(1170,1139547611231617208),(1174,13577312604388730609711),(1183,8633945524040772264110),(1186,623997044361407770916698906792),(1187,783705507583754289),(1188,623997044361407790160434364616),(1189,4827728531294509600602812186738822),(1190,16644964464),(1191,940931153109909574209830920251),(1192,8781650092016033931406),(1193,623994324130717167960246534278),(1194,2031798),(1195,3383583),(1198,106115154436265),(1199,157784281153584),(1200,16175055023),(1201,1288079525166702614),(1202,8855279415932480438384),(1203,927844338112880774),(1204,2031712),(1206,8191286726563405881489),(1207,3547457),(1208,133603750527158),(1209,157784281120816),(1211,837722313356206107),(1212,1117012018828288152),(1213,3383599),(1214,981886980193509403),(1215,2892063),(1216,16107069552),(1217,1139516820879220912),(1218,3579064711049407315982),(1219,1080943082252017745),(1220,8855148803293056737310),(1221,16242311280),(1223,100617260703911),(1225,991328),(1226,2398346971951317467150),(1227,1058466873409683663),(1230,16644915306),(1231,1094496770007457994),(1232,1026940026280878283),(1233,1071982069532442759),(1234,34156139382775536758947882),(1235,8412670175645416308881),(1236,4787213233618450788608549353701516),(1237,13614057440757258764296),(1238,1058448728514674830),(1239,12765561280206010277919),(1240,1441214007528063023),(1241,8855419025868775497821),(1243,16644522042),(1244,1585329197751664657),(1245,589330793994077818007768629386),(1246,16644571200),(1247,1288079525166702606),(1249,8965991420966902775942),(1250,14630723674),(1251,15704965226),(1252,10552519497145680912398),(1254,109413085282471),(1255,282280554095039643588122443799),(1256,1062978716488294539),(1257,1085496714558021771),(1258,80273610948729),(1261,122060556427459),(1262,1771099121151404851214),(1263,136904768422041),(1264,1139547611231568050),(1265,2398346971950243561486),(1267,9298276039463569662130),(1269,3514721),(1270,96217939001483),(1272,842273747310370950),(1273,157786428899408),(1274,3121473),(1275,8707655931444491026493),(1276,3579082729848245289008),(1278,76171182131344990706983051),(1279,2842939),(1280,3416379),(1281,2580767),(1282,3121499),(1283,1134987379708313724),(1285,9334921798841802350764),(1286,16644686006),(1288,3416445),(1289,133606032556210),(1290,136901480038553),(1291,14315123807345938333762),(1292,16309330098),(1293,16980418748),(1294,65893393987040002270527634),(1295,4612208489316584456252),(1297,864778549428609088),(1298,873798942822842502),(1299,999895335215251595),(1300,999901933358801035),(1301,1818819),(1304,14899863727),(1305,1085473625686343855),(1306,1139547611231699122),(1307,2398346971951317434382),(1308,3416411),(1309,8781650092566125289614),(1310,1139547611231748312),(1312,1134992872366907451),(1313,837755299443515453),(1314,2398328957551734079502),(1315,8966117539901095518355),(1316,999899732389216390),(1317,138553431654493),(1319,16309330130),(1321,12987642857603637977168),(1323,837756402579324955),(1325,16711983288),(1327,1949855),(1328,3481969),(1329,138553096110173),(1330,1071985917487980717),(1331,626466576730749234180510990490),(1332,136905372278937),(1333,1441187618644942865),(1334,2398328957552807952398),(1335,623994626362167563072124059817),(1336,4612208486566060326968),(1337,76171219038350535755694252),(1338,102816753819802),(1339,2398346977999235465242),(1341,98967590600800),(1342,2170465435547780508135207559380998),(1343,11142315338119445266446),(1345,71939720181062681064751242),(1346,101167352127657),(1347,16644874355),(1348,2398346977998698528794),(1351,76171218835662161023672476),(1352,9150422825756194070571),(1353,851282596369686674),(1354,1715904447336824858),(1355,1071985919098314891),(1356,1711498158918238268),(1357,12885844032),(1358,1071985919098216587),(1359,581899224122280501407271682186),(1361,626466576841461225469628711106),(1362,1117027414004408500),(1363,3481963),(1364,71032730817082911062605962),(1365,1071960626908471438),(1366,7637771797866612899974),(1367,1139544860908855477),(1368,1080977169931051089),(1370,1026942225639629000),(1371,1080959577744744497),(1373,14020088508102268911676),(1374,122060287893705),(1375,133605361270938),(1376,13577366650333239574576),(1377,1094477526070575238),(1378,1099011913835520147),(1379,7084252354570109820987),(1380,122059884912775),(1381,1026942775663935692),(1382,5132066196407620016681475903127746),(1387,14497136799),(1388,1116998273120706712),(1389,7084387452663326171179),(1390,1026942225236975816),(1396,1026934526239301767),(1397,101716503879814),(1398,100617260744838),(1399,123617277192009961460531234),(1400,133603213631654),(1401,1094477526070542490),(1402,869297544769151130),(1405,1292595222710714416),(1406,133605562736856),(1407,8412715208892306628743),(1408,76171477315273469722001586),(1410,136905573990569),(1411,14899888329),(1412,6715263390866586460175),(1413,6715398548333900587023),(1414,9298280542513306992820),(1415,309514329630174494103362068497),(1416,3579078226246335963158),(1417,999919527894032538),(1418,1094498968359362743),(1419,101167352160403),(1422,1292566082363932698),(1423,139104597278893),(1424,70730351792736862400528588),(1425,1441220604597829661),(1427,16644980832),(1428,13356005721448725102666),(1432,12765709902292852490266),(1434,8781650092566124912779),(1436,3579082731499056414746),(1437,13577312604388663763017),(1438,8966176068551893532811),(1439,1089990971155439762),(1444,4612208495364301086808),(1445,193528878342232),(1446,37782916774043986845720624),(1449,9187577560621595115701),(1453,1121529913046130869),(1454,9039467605451239809112),(1456,37783212016548400826384464),(1458,1139547611231781084),(1459,15772401871),(1460,94904624852840169098043423),(1462,136901479940249),(1463,131957033336999),(1464,1711502556964552764),(1465,1121529911972389045),(1467,12765561280205473407007),(1468,8670969634721743126733),(1469,9298276039463033012434),(1471,16175161566),(1472,1949915),(1474,8191340772507713495179),(1476,1558330689396105298),(1477,851278747542053002),(1478,1418702609883824188),(1479,109413689344135),(1480,11806425149669825175577),(1484,6863008500583537827867),(1485,1139540462862344379),(1486,37782510941183410327478320),(1487,1139544860908806301),(1488,76171182131347190535807180),(1495,14899937363),(1497,16644784218),(1498,122059884716167),(1499,235851754438736),(1500,460569614185615187195867635847),(1501,9335079443521531822237),(1502,15973687507),(1503,14020088509751939129436),(1506,8892389112049942503569),(1507,139104530219221),(1508,1139544311555645621),(1510,16309248216),(1511,4612208489316651565116),(1516,1139516821147566234),(1517,9298276040561604878514),(1519,1585335794821431325),(1520,3579082725447916797974),(1521,1949903),(1524,6369280803736230665563365718851643),(1526,9298240007917838819515),(1528,10588994098295986184221),(1529,1094477526137757862),(1530,175934276116540),(1531,1121502422705299632),(1532,1139544862318362829),(1533,1089973376687325330),(1534,16711983320),(1535,122059885232271),(1537,1121521666105114818),(1538,9335124487215729164461),(1539,1441220604597854264),(1540,14020088505352482938909),(1541,1441220604597854256),(1542,76473745650139080577949864),(1543,1139539913106481325),(1544,102816619479187),(1545,1121529912375042229),(1546,1139539913106366621),(1548,1121523865061089449),(1552,37783101309046965024546833),(1553,128107601871049),(1554,8966176069101918019757),(1555,1094498968963309715),(1557,133603213639863),(1560,1067475172176052429),(1561,76473745663674071132086466),(1564,1094478076094898330),(1565,1121529911972421813),(1567,869297544769175725),(1568,104575478007447634317598735),(1569,14020088505352482988077),(1572,14497210503),(1573,1139547611030290645),(1575,4464548965583463874585),(1578,1103511116020621519),(1579,1589832798117167152),(1584,282280554205729115229634494482),(1585,911199133549191299056666550380),(1586,4611978784841981575194),(1587,72544330876517609090138280),(1589,122407096840658888262115334),(1590,133605562712211),(1591,136905506963669),(1593,819754099772031030),(1595,133605831155925),(1600,6899902026121131114550),(1601,71032730835103358228185226),(1602,1094478076094660755),(1603,601707171482019217629267410998),(1604,1121529913046163637),(1605,65893947393870761792094364),(1607,94905289007702009469853725),(1608,1288079523287638030),(1609,936862535503716487),(1610,1071971074416189575),(1611,626466576841461225469494444186),(1613,16644825178),(1615,8966135548799832473746),(1616,71939720181062681064857742),(1617,122059885232262),(1618,133605831172274),(1619,1117014767607365784),(1621,8966135553747634798738),(1625,122059683086432),(1626,14295883911),(1627,1914088672081821738),(1628,8929061901823105974406),(1630,9335151499467107565724),(1631,5132053817913626334644123978662043),(1632,309519165923789295375412863002),(1634,15369437304),(1641,71032730830600308289519770),(1642,1135039063399170237),(1643,8929061901823105974415),(1645,11806479192865622056977),(1647,134156727959730),(1649,1071985919098724522),(1650,1121521666105172172),(1651,927828394320977935),(1652,1121515617113063580),(1653,105565330923584),(1654,12886392896),(1655,1687607),(1656,1687734),(1657,1491040),(1658,16107618416),(1660,1876150),(1662,134156727894235),(1663,1139540460714565787),(1664,9335174031211018780839),(1665,19647110851798349423779854),(1667,12215107614),(1668,16912924796),(1670,623994324130717185555184304282),(1672,1089970077414260850),(1674,73147133340642768407642226),(1675,837768498281513018),(1676,71939498793112749145948328),(1678,71938244450550581296488621),(1679,10671571086),(1680,810742502202261534),(1682,864790096045736000),(1683,100617260753031),(1684,66498041301226114029617291),(1685,102816283992218),(1686,102816753819818),(1687,7748465774755946111123),(1689,833262149740863630),(1691,122059079753881),(1692,56524108186543937176166553),(1696,616561242252851899208135983239),(1697,9187573047676521562297),(1700,27505239328232134907518990),(1701,1094496769067344006),(1702,70730351788228314701971594),(1703,999895335215251591),(1704,96217939001479),(1705,71032730812578761746538634),(1706,4612122917624928157722),(1707,986391685037899935),(1709,549707643542602090121444540550),(1710,1099011912359174291),(1711,16175194339),(1712,1139547611231781052),(1713,12483239994),(1714,36574175493945280184918033),(1716,1121530463741477031),(1721,1139516821147680944),(1722,10604142622),(1723,7490215850328657715346),(1727,11585037196439035723823),(1728,1139544860908757149),(1729,109412398870107956040917039),(1731,1058466322915647630),(1732,9187564022332975931565),(1737,134704335896755),(1738,1139516820946280621),(1739,1071953480082833547),(1740,15772401839),(1745,16711803081),(1748,9298276039463032750258),(1749,837756402579759239),(1750,4612208486566060294173),(1751,589330491504445070058420650126),(1752,7121262955002826727478),(1753,71939831077705953421156518),(1755,4827778044664619290737872855204008),(1757,981899631557959818),(1759,12987624833859011223644),(1760,1071985919300157646),(1761,606663767453115159190724403342),(1763,132507124932784),(1765,1121530463741477047),(1768,15973703839),(1769,71939794188743396533059756),(1770,7158160955549590634634),(1771,7158165463547801387146),(1772,14020660516382839636028),(1774,76171182144862937689718954),(1775,1116991675178483832),(1777,1597599),(1779,37783211917454912755327005),(1780,589328374592853540312551121064),(1786,1139541010403442861),(1787,124806650757288),(1788,8412557571359201657000),(1790,8412526040113757872262),(1791,869297544769167533),(1795,1121502422705234089),(1797,1012654900665982928595003260938),(1800,68915893003520062491336849),(1801,1094478076094898346),(1803,68915671629080378624761991),(1804,9335169527061367193780),(1806,594283158688024219005331275946),(1808,8781582520977380950155),(1809,1058470170803429546),(1810,76171182144862937689759914),(1812,122607627501736),(1813,16644292638),(1814,100617260417071),(1817,1121521114201645228),(1818,133605361016971),(1819,19647258430254539801411598),(1821,100617059377305),(1822,1026919682631098536),(1825,113261778665640),(1826,98967590600806),(1827,27505239328232134907518993),(1828,999914579823100087),(1830,10551947470166701629457),(1831,32342123247851515010080785),(1833,133605965389978),(1836,1441214007528095791),(1837,1441187618913443865),(1839,134702456807602),(1841,2398328957001978265617),(1842,589316285113278448538756702378),(1843,138555110088899),(1845,1121509569329463449),(1847,7158178974896976421002),(1849,1288055334031802385),(1850,747805852612901954708832616486),(1852,14020088509750865256508),(1854,8892402629446632841386),(1856,32342123274879160088256529),(1857,1121529912375124149),(1858,1085473625216540847),(1859,76473745650166568704188588),(1860,2398346975798534291481),(1861,12765583798204147130397),(1864,1139547611231649980),(1868,122406174417886809864421391),(1869,950361788171845811),(1871,1085497268340654256),(1874,4612231007314721120316),(1875,4827795386404672322385959475232907),(1876,794830952076878642830650073119),(1877,1071985917487882413),(1880,1032515441575152628214060523546),(1883,11142306355109513519118),(1887,226513958740060),(1889,2398346971400487747601),(1892,8781708637711678005421),(1893,1002758937318736161087940681743),(1898,8781442908838840901771),(1902,1032515439619671655611617468447),(1907,1445717610041507888),(1908,8892357563211104788625),(1910,15369650290),(1913,7158165463545855164550),(1914,8412544060560386654376),(1915,139103590629532),(1916,71939794179726302613209256),(1917,1826998),(1921,9298239962829606625341),(1922,12214992912),(1923,972892982059008134),(1924,138555109589116),(1926,9150639005139001606187),(1932,14966767646),(1933,1121529912375025817),(1934,1080992567254818925),(1937,9298212975316300472413),(1938,9003105606937009922230),(1939,9003105606937009897652),(1943,1026919682966642856),(1944,1049464069583937707),(1946,68915893003518413156712602),(1947,1288061931101593614),(1951,3579078221848289452046),(1953,9335151511563211907253),(1954,122608029483066),(1955,1072128615400135867292757213198),(1956,1094498966950027442),(1959,8855491099955487432747),(1961,564568062428469947000065081500),(1963,1135020366264803421),(1964,1135020362305347675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a21dc1cd1d0d 0x7342e18d5f1e92 0x10bc22444458586 0x11441f48ab4885f) (w 0x35dc27b43e9889e 0x19bc035444989e6 0x119e709898a889b 0x86471e843b1299)) (q (w 0x77c48c8467044e 0xdec1bf869088d3 0x11a60ef84690947 0x37e434882e70601) (w 0x23a2253c1df1232 0x5fc03f8aab0b9a 0xc2459186ef12ae 0xd2c4b288030602))) (q (q (w 0x11a449e81e5023a 0xdf43ef8373115a 0x2bcc4c5434b894e 0xd2e253824b0696) (w 0x129e1a58c391315 0x4f609e81410e61 0x12be1a5821908cd 0x36b2233c05f08cd)) (q (w 0x22b46ae893b0c12 0xc2418c82e9063a 0x142473787df127a 0x119c398814f11f6) (w 0x77c46784af0d22 0x1f7c1a58469127a 0x4f60f284a7027a 0x4f609e8af11315)))) (q (q (q (w 0x1f1c3ea8b770f99 0x23ec09888928697 0x11a624385e288cf 0x148a253c28904c9) (w 0x37a46db44af97e2 0xdcc73244c98cde 0x19bc6ff82930432 0xecc2c288c889b3)) (q (w 0x18ac00144f3875e 0x104c1148e228a13 0x117c57d817e8a3f 0x103c75345238106) (w 0x103c2e489508a4b 0x14e61858d028a4f 0x172c13b81fd1359 0x315c29e4227844e))) (q (q (w 0x153601b84c08a83 0x135c3278a4b072d 0x189c4f58943084e 0xc0415a83430dce) (w 0x484487892f0ba2 0x2402213c7e51132 0x1fc22a8f3f1702 0x118e2e384630bd6)) (q (w 0x243c23184271279 0x6740c9879d1012 0xc841c283730fca 0x96412581c706b2) (w 0xfcc310438584a2 0xb245868579078e 0x33fc0cf43f3857a 0x10457a8d730e76))))) (q (q (q (q (w 0x27d473c442786fe 0xa245604463873a 0xe8e1d183f28aeb 0x118a1f9c36d0b51) (w 0x237c44f88dd0512 0x237a2c0c8e911de 0x2a5c686458f9562 0x2c322d3c66f0456)) (q (w 0xc122dac3270ae2 0x1f9c19385b50f72 0x2bd22dac2bd0592 0x25122e9c323030a) (w 0x17760e382c91b12 0x151c2f0c039164d 0x5ae164816a8bc7 0x95470884271c31))) (q (q (w 0xaf4164816b187e 0xdc1b981cf038e 0x1774593416b89b2 0x136416485470072) (w 0x174c0c285de8073 0x282a01cc03902d6 0xddc50d87e7063e 0x17820b5c039057a)) (q (w 0x3452213c16b0592 0x109c2a3838d150e 0xea415e82c70592 0x3444312868a871b) (w 0x109c14c8314884f 0x178c15e82c90cde 0xe4164838d0692 0xc7c0b9429982d6)))) (q (q (q (w 0xe415e82c90532 0xc8c66285b482e7 0xe40b581730c62 0xc8c0b5c3010073) (w 0x2484397882082e7 0x5cc2a98559039e 0x5ce0b5831f0632 0x132471e83a1069d)) (q (w 0xa6618f831909b2 0xaf63378be311bd 0xc6479a8185004e 0x5ac01c8173063e) (w 0x5ac0b982990a8e 0x185c11740278072 0x2f8c02d40398cce 0x18740b5c66f1702))) (q (q (w 0xe6333866b0072 0x19bc68c83a11de9 0x5cc2968ef682e7 0xe1c1c4838312ba) (w 0x25740b940398072 0x5ce2ab83870706 0x1a4400b8d650f49 0x9f414f829d0642)) (q (w 0x5e3378d191dea 0xc120c2cab10a81 0xf0470e42998632 0xc5633783bb076e) (w 0x8ba18fcb171de5 0xc6451985af0d5e 0x155c2cf838b002e 0x6121a4c03902e6)))))) (q (q (q (q (q (w 0x176c2a484ff0a3e 0xd242de83010582 0x9b418a831f04fa 0xa7414c81e51466) (w 0xe2c00b83191306 0xe40b985570b3e 0x5c18c8a33129a 0x5cc1c5859f0aae)) (q (w 0x3cc69440178072 0x8bc30088c30cba 0x734008800d013a 0x61c0cf85b10ec6) (w 0x19bc149824f04ee 0x27429980ac813b 0xa4c1278277030e 0x1854117409d8cde))) (q (q (w 0x27404689d50ec6 0xc8417d81e504ee 0xa4c23b85b1049e 0x19bc01c80171b2a) (w 0xe629988ec802f 0x25747144017802e 0xc04160822e813b 0x151c04e80390632)) (q (w 0x9c6b18038813b 0xea40c38aaa815b 0x279a0b9c2930cde 0xdbc13b82fb043a) (w 0xa4c0e781cd0cde 0x19bc55583a9045e 0x61614980170072 0x17ac2cf8655125d)))) (q (q (q (w 0x14f429d84550c66 0x1ac44ab8a110e4e 0xa4c3378e2b137e 0x6743dd41878c4e) (w 0x14f429d84cb130e 0x189c4df89570e4e 0x14d40c2807f030e 0x14d471580170072)) (q (w 0x1c9c299843e8073 0x298c3c8819912ae 0x5c01380390a0a 0x61403f84df0a6a) (w 0x5e2a3809d015a 0x326a01cc62708e5 0x2b612f809d802e 0x298c0cf86db0709))) (q (q (w 0x5cc3a0852f0136 0xc8c6ca8aab06b2 0x26e149866f17ee 0x35a43038a4b1bb1) (w 0x17ac22a8a52830b 0x28440c282590cde 0x1d044ab87270d62 0x9d41918d9506b2)) (q (w 0xa4c3378bf70496 0x1fd204dc0ad0136 0x2aac03f81731e6e 0x32447a240ad8cde) (w 0x2aac03f80ad0fda 0x106a056c1730cde 0x2b43e687c70a5a 0x5cc3378aab00fe))))) (q (q (q (q (w 0xc8c5fb85330e82 0x27404d8293004e 0x2dc46b4409b84be 0x2f450a819e813b) (w 0x17ac525809c815b 0x28443bd82b5015a 0x1fc79b86b11402 0x2aac48787d70ff2)) (q (w 0x5cc182835904b2 0xc8c5fb8d950e82 0x26c44482930cde 0x26e04d8969004e) (w 0xc6418082c103e1 0x27604d895d14f6 0xb941608dcb0779 0x2b618c83011d0a))) (q (q (w 0xc8c662895d1de9 0x257400940bd8c62 0x97c29680bd002e 0x5e056809d0136) (w 0x5c2a380490579 0x27608688f08137 0x2b62ea83e103f5 0x2f60ff8a751c79)) (q (w 0x5e2e680170ce1 0x372c0f28d931946 0x15ec19183050602 0xd041b3890e82e7) (w 0x1b342848a011a02 0x24140ea821304ca 0x251c0c787d71966 0xc8c18082b5060a)))) (q (q (q (w 0x12448488890af6 0x1a2a0c2c1950a8e 0x8320c3c1fd0546 0x1a2c1c387a316ce) (w 0x14220cfc3010a8e 0x80c1c98905015e 0x61c1d4819f038e 0x66c0c283050c62)) (q (w 0x1242bd83230602 0xc0418283550a8e 0x7c20c3c57b0646 0x393408e88f11ca6) (w 0x9a4369868702fe 0x61c3c789470106 0x222448481850ff2 0xc8c52d830503aa))) (q (q (w 0x237c2a380490af6 0x5ce0b985470092 0x3654721861b1e85 0x210c0b941858646) (w 0xd2c1b38900830f 0x280451c834309d2 0x67e0b1841b0d62 0xa9a0fdc1210f5d)) (q (w 0x5cc4b08547030e 0x381c0c2409b8136 0x9c6cc80170af6 0x7c200bc09b06ee) (w 0x15ec02483231856 0x5c2a3809b004e 0xc0461583a2802f 0x32a0b9c32317ee))))))) (q (q (q (q (q (q (w 0x5cc1b98a7b0b6a 0x15ec1918a5b127e 0x151c024802716ce 0x5c2a3804911be) (w 0x1f646fe40498136 0x16d417f81df03ca 0xc8c52d80491bfe 0x26c01380170af6)) (q (w 0x1042da8300802f 0x26c00b8d8914b6 0x26c013857b0646 0x30e4277805a802f) (w 0x2c541bf85b70cd6 0x70c5c784c0804f 0x191445b82ab0402 0x357c0138da90c02))) (q (q (w 0x25841648301088a 0x29c2024c6710b8a 0x1241ac837d1eae 0xc04184802711de) (w 0x5c2e2889f11be 0x19c46af86010c0e 0x32c35640278592 0x258422280271c86)) (q (w 0x9e16486710b8a 0x2bc2024c02f15e1 0x37dc509409b8056 0xb24579824b017a) (w 0x2c5205ec2e703fe 0x5ce0d981b70772 0xc0418380bd1871 0x1d9c56140bd8592)))) (q (q (q (w 0x61600380bd0c72 0x5f407c8d370f61 0x1b1c0a686790fea 0x129c73a88dd009e) (w 0x1f4c4ab897b1d62 0xdf437786f111de 0x38dc1cc82370486 0x34b414483591bee)) (q (w 0x2074474889f1c26 0x15f45b38593116a 0x2bac3b189cd0032 0xcf400b87670a8e) (w 0xc240ea8671004e 0xb24183830103fe 0x130200cc0bd023a 0x1241bf86950c8a))) (q (q (w 0x180417485590012 0xb24183830103fe 0x19ac290830c809f 0xcec6d48aff1a72) (w 0x173c62484870c8a 0x13c7098c25016e 0x2f433880490012 0x156458a830703fe)) (q (w 0xb24180860105d2 0x61e6f387f4809f 0x9c00b804f1585 0x61c47740278032) (w 0x1f4c1bf814911ba 0x6c46fe89670d52 0x7942e681591c26 0xba4013825f04e2))))) (q (q (q (q (w 0xee423d86070ab2 0x7fc00c8b150c02 0x5c1838301017a 0x6633881850592) (w 0x17b2013c4050895 0x2940c4404f8b8e 0xf1c2408c9682b3 0x13e2b8804e830f)) (q (w 0x2da07fc1e301fd 0x1d8c65240b78aae 0x8061448f4e83e3 0x18fa106c5c704ad) (w 0x14b44cf422f8a5e 0x9b629a8c6c84af 0x27c2149c60f0bfd 0x14bc06c4299800e))) (q (q (w 0xa762e4885c81b3 0x1f2151c5350c3d 0x170c73e407d8436 0x56629b8158854f) (w 0x3aa15ec3d50819 0x173403240eb8396 0xbfe2e3844c80cb 0x1ef20c3c3cf030d)) (q (w 0x135c3e143158666 0xc7e1da8a668633 0xefa06fc0df0559 0x172429242ad8772) (w 0xfe1e3803e8643 0x2522191c1cb0999 0x1544201433397fa 0xd2614585228683)))) (q (q (q (w 0x3ba14ec5370539 0x14bc03240ef8c62 0x61e296818680cb 0xc8218ac1c70629) (w 0xc7460643218022 0xfe238803e86ab 0x5fa00fc631003d 0xdbe041828712be)) (q (w 0x10721c1c4d71799 0xdec6fb43858862 0xe26334838786fe 0x2c721c5c9a71929) (w 0x19921c6cf370242 0x15642ab891d00b6 0x2a7c6e0800e8727 0x58c3bf43998cde))) (q (q (w 0xe8e6c98d688743 0x1e4a1dbc5350349 0x173471043bf831a 0x14d429987f48783) (w 0x354c54e8226879f 0x17ac6dd8598844f 0x16b410e89d3052e 0x103641b84e68807)) (q (w 0x109e1b08ea91815 0x11161b0881b137d 0x2ca226c5a71aa5 0x389413b44718b82) (w 0x179a23bca9d08e7 0x16ac08f85eb1e62 0x3f4435411f99c6 0x14cc35644c98f66)))))) (q (q (q (q (q (w 0x16fa26ccc6f099b 0x23bc28284e7140a 0x37d4335452191ba 0x21ec3f7452386fe) (w 0x14963fb87ed1012 0x1fd446e81311109 0xafc673819e8a83 0x16406281a4833f)) (q (w 0x109c442457b82ee 0x313a2c9c8dd11be 0x2c7420d45b78a0a 0x290453b441b82c6) (w 0x1fd44428163113e 0x1d407180b282c7 0xe6410e82a081c7 0x111445645bd8cde))) (q (q (w 0x16fe49e88fb1126 0x19bc21e84330b29 0x88407f8e3c8867 0x1cbc64181b317b6) (w 0x37042d38bed0592 0x2a5c250443d8cde 0x11c411683910866 0x14d400b816b0cde)) (q (w 0x185421e803701e6 0x14b429984d91df6 0x9340ae84a08867 0x5ac219824b0446) (w 0xdc0798535002e 0x136477d8615087a 0x1282125c5330a5a 0x165c54b805704b2)))) (q (q (q (w 0x92c6ee8c830b3a 0x14cc337803701e6 0x185426c816b0a5a 0x92e29a8efb002e) (w 0x1ac4508865511dd 0xe601c88fe8867 0xe8418284e9064e 0xfec1cc834b03be)) (q (w 0x167c2cb8595043a 0x19bc35884331472 0x14b4299844d0a6a 0xe6410e84728697) (w 0xd2c4e4807f09f6 0x113477d866f079e 0xd2e299852d0496 0xd2a1d0ca9702b9))) (q (q (w 0xe421a5c52d14c6 0x38c0bb437186e2 0x3cc1a580e3834a 0x18541d084d902d6) (w 0x11341b8866f0a6a 0x5c12585330a5a 0x11dc641434b9df6 0x38ec1cc821d0867)) (q (w 0x3bec125834b087b 0x92e29685330cde 0xdc226843d1e4d 0x19bc219434b8cde) (w 0x27244bf8dbe8867 0x13ec582807f12d2 0xf3c219821d0732 0x5c1b880e314c6))))) (q (q (q (q (w 0x19bc2268f270742 0x3cc259853502d6 0x1364299852d0696 0x92c30385ff0916) (w 0xe86164895486e3 0x38c0d04433845a 0x3c9c00b839101c7 0x2c1421985a7152e)) (q (w 0x18043378ddd0732 0x14b41a580f30966 0x17fc24584d90a66 0x5ac125860706e2) (w 0x96407144338a6a 0x88c7938597002e 0x3cc33785a7152e 0x1364299852d0696))) (q (q (w 0x92c30385ff0916 0x38e219853502d6 0x93437e80170941 0x2e2c0e182211df6) (w 0xdc421980e31906 0x17fc245834b01e6 0x92c30380810c02 0x5ac29a852d0a66)) (q (w 0x3fc31140e389b2 0x5ce30a872f02e6 0xf64111c03f0349 0x2c18a83d11806) (w 0xe6426c8535006e 0x370408f80b30b5a 0x14b429980e30cde 0x122c16686048497)))) (q (q (q (w 0xc436a82628697 0x10fc0588ce70e66 0xf642598cf3007e 0x92c1e88b7b0076) (w 0x5cc1a5881f0016 0x1364641822d041e 0x47c05985ad0732 0x14b4299866f1b82)) (q (w 0x14d40718547006e 0x5ce520841a8077 0x12cc25c83150445 0xe647938c9f0c46) (w 0xf4429a80b30b5a 0x3704071811f0022 0x136400685330cde 0x14b401d822b006e))) (q (q (w 0x339c0b982be8447 0x11ec25984b9007e 0x5ce29685350a66 0x2dec125cc031831) (w 0xe440bb83cf02e6 0x154111801700ce 0x151c0b5820f0456 0xdc00680f3152e)) (q (w 0xec00883d10ae6 0x2cc2d6839909b2 0x14cc3378dc1023e 0x67a02ac0e30a5a) (w 0x11ec25984b9007e 0x92c6d48b7b056a 0xe440bb8a63079e 0x151c0b58017167a)))))))) (q (q (q (q (q (q (q (w 0x340798a970a6a 0x441e88573006e 0x2cc2d6839909b2 0x14b42998dc1023e) (w 0x167402b83fb01c6 0x15601d866f00aa 0xfc4aa83150349 0xdc29a84b30972)) (q (w 0xe6426c801107a2 0x370408f80b30b5a 0x19bc071852d0a66 0x1ea201fc03b00aa) (w 0x300c32784bf040a 0xf442b9803f16f6 0x136401d80050022 0x47c05985ad0732))) (q (q (w 0x14cc071866f1b82 0x11bc0d2403b8a5a 0x188c0758315009e 0x14d426c89711e4e) (w 0xe6401d82270536 0x370408f80b30b5a 0x19bc299852d01c6 0x6cc19280c8807f)) (q (w 0x11ac30a8535060a 0x77c13c8017041a 0xe6401d829b007e 0x370408f80b30b5a) (w 0x19bc071852d0a66 0x236c222889c80ab 0x220c45d87f3117e 0x77c13c807f00aa)))) (q (q (q (w 0xa6c113803f002e 0x2cc2d683990076 0x19bc6e080e3023e 0xee29a852d0a66) (w 0x1d5a01fc3271509 0x82c539405583fa 0x1560e3866f00aa 0x23a202bc3270d59)) (q (w 0x237c47388ef009a 0x38e44288b511c2 0x38a075c5bf1211 0x5c2a380670a66) (w 0x78c0ef8ac3023f 0xc1202ac03b00aa 0x156299805500ae 0x15ec02bc3590b01))) (q (q (w 0x70c1ee807107ce 0x15c0bb4071876a 0x1bf41ec83d100f2 0x5ac29a853300e2) (w 0x136407980170a5a 0x1541f683b50c2a 0x9e401681c280af 0xed402b85471b2e)) (q (w 0x19141948163097e 0x17fc5bd87e70c0e 0x14b4299866f149e 0x14d400b861509b2) (w 0xc1c15a8af100aa 0x70a02bc3050612 0x19bc6cb82790192 0x19a038c0170a6a))))) (q (q (q (q (w 0x1f9c038854701c6 0xec299832917fa 0xc1402a80170c2a 0x2bc402b84b30772) (w 0xfe44d44071860e 0x9340128035039e 0x107c0da80930466 0x365c13c82751b66)) (q (w 0x1c419d8577006e 0x15c1dc84b30972 0x5ac29685330cde 0x185400b803b09b2) (w 0xc141838af100aa 0x17bc6d98036804b 0xeda01ac66f0676 0x191425f4057802e))) (q (q (w 0x1c61dc83b50102 0xca403887ad0349 0x946e387e7006a 0x5c01d84d90cde) (w 0xc1c57880550a6a 0x5c3af4025860a 0x109c69240358a6a 0x345c0098a7b1a42)) (q (w 0xdc01a4071907e 0xa540d24035852e 0xd400b8535023e 0x24e02c815c80f3) (w 0xb8c4e48511113d 0x43c0bb40c98a4a 0x149407580930192 0xa544b4807f1562)))) (q (q (q (w 0x1e401b832904f6 0x94c1288249006a 0xad4012827d00e2 0x14cc3378307060a) (w 0x14b401d816b0a6a 0x2bc402a8615002e 0xd603981a4804b 0x3c1a038c0170121)) (q (w 0x135c4ef83f70bf6 0x188c1948319142a 0xdc0f284d90a66 0x86c7214073804a) (w 0x46c0d180bf1daa 0x17fc0d882fb0966 0x79403980810c02 0x19bc07a8071006e))) (q (q (w 0x5c26c85350a66 0x1c601280550c2a 0x180417d86b50d59 0x12fa039c0250a66) (w 0x135c4ef85fb1072 0x1cc3118329142a 0x1364299803703ca 0x86c0ae4073804a)) (q (w 0x1e6555827702ee 0x1c0440b84451025 0x2344128a071046 0xa5403c408d80fe) (w 0x12cc5274079806a 0x23403c409197fa 0x1e600b81e5034a 0x2c02b87ad01c5)))))) (q (q (q (q (q (w 0x1e42a381e900ce 0x14cc337809103a6 0x5c01d816b0a5a 0x1c401280550a6a) (w 0x185426c807301e6 0x9642f780e280af 0x19c37e817704a2 0xd403c854703d2)) (q (w 0x16da01ac0170cde 0x4c6928ddf06c2 0xd441f87a51a2e 0x1cc079805712d2) (w 0x13640b5853300e2 0x5c30a852d0076 0x4e01280550a6a 0x9242f4852111bd))) (q (q (w 0x19bc1be8e13049e 0x143c0f4403583a6 0x190c01a8155061a 0xc0423d811d03a6) (w 0x2f430385590c46 0x4c39782c9162a 0x19bc30a8055004a 0x136429a852d0a66)) (q (w 0x1b02009cefb0076 0x2552012cd090a0a 0xe201acf270c1e 0xcec77a403b8262) (w 0x12cc3cf4055802e 0x15e00984cd0526 0x3a445b282590fcd 0xec0b34071946a)))) (q (q (q (w 0x1a1c4df88dc8077 0x1c435640738076 0x4c2f8839300ae 0xd4299852d02d6) (w 0x12cc58240358026 0x5ac307829300e2 0x14b42f880130726 0x1cbc4aa40578a66)) (q (w 0x255203cc057006a 0x263c578408d80ae 0xd403c85fb011a 0xd458a808c80f3) (w 0x18a4639407980f2 0xe842918ddf00aa 0xc5c7a94055806e 0xa82046c7e71c7a))) (q (q (w 0x864164866b04aa 0x154046852306fe 0xe4c01a805700f2 0x14cc33785f10026) (w 0x4e0b585350a5a 0x10641e282450c69 0xa543b18eab00c2 0x19bc68e83c302da)) (q (w 0x37dc1dd852d0a66 0xd4c00985f90a6a 0x2f140d240358742 0x134c2d9842d0af2) (w 0xce432586491806 0x36ea02ac5350cde 0x9742f5859900a6 0xc202bc2a50b5a))))) (q (q (q (q (w 0x18d40588045096e 0x322c0db83c50336 0x14b429980610832 0x11601b83530a6a) (w 0x300c3238c230c69 0x15402b80451d92 0x14b4299866f03ce 0x17f46fb85530776)) (q (w 0xe841a982c9059a 0x4c2fc8035006e 0x1d8a01ac0130ec6 0x4c6fb80350442) (w 0x1163b18012806b 0x26f4399896f0855 0x1562f781331b7e 0x133c26989a11df1))) (q (q (w 0xc3c02a864b0c92 0xdc2a38339079e 0x298c0228a650b7a 0xdcc1be839504b2) (w 0xb241c4803506b2 0x14b4299866f0bf2 0x4c6fb855302d6 0x188c67484be806b)) (q (w 0xf141e5860307ba 0x1840db84190916 0xdcc1be8a65061a 0x14cc3378221069e) (w 0x5ac29185350a5a 0x4c6fb80351a56 0x2c0201ac0130ec6 0x12a202ac4b309a2)))) (q (q (q (w 0x5c77d405787be 0x3a4412c8b6480c3 0x23bc2c9889e80f3 0x3b7444f408d8fea) (w 0x19ac0464091910a 0x16f413e825504a2 0x14b42998037008a 0x4c6fb816b0a6a)) (q (w 0x3a22022c061006a 0x221444f87b106c2 0x3424049c8690a82 0xd429685331a0e) (w 0x11629a8061008a 0x37dc0b5807912a9 0x25a2022c0450026 0x141c23a40b180f2))) (q (q (w 0x301460a83fb0fb6 0x19bc26586270ec6 0x11d205fc16b0162 0xfec3f185070e22) (w 0x2fc3b18c05182a 0x5ac05880790cde 0x5ac03c89b70a66 0x5ac03c852d0072)) (q (w 0x14d40b580791c56 0xe60b580790aca 0x14ec1cd810502f9 0xd8437886b10e52) (w 0x23bc44f80910a0a 0xe43d8813111be 0x237429988850a66 0x14cc3fa85330a5a))))))) (q (q (q (q (q (q (w 0xf1c78340398a6a 0x180c50a862300aa 0xe4299848b0596 0x37dc01a8061008a) (w 0x26fc5d940558026 0x14b450a803b0d0e 0xbec35a80728077 0x9dc03f803b0bf2)) (q (w 0x874337853304ea 0x11401c80370ec6 0x14b40098df700c2 0x9f4046403b806a) (w 0xd403085350076 0x372a01dc5330a5a 0x1ce50a83290bf2 0x22c401dc3610075))) (q (q (w 0x14d44038943112e 0xdc3b1840300e6 0xe433785330a5a 0x1146fb803500c2) (w 0xec4db408d8026 0x1d8c2018073137a 0x19bc299852d006e 0x37dc01a80610072)) (q (w 0x89201dc013008a 0xa443be4091852a 0x2c629287ef1006 0x2ac4058803b0565) (w 0xdc3b184030a6a 0x37dc01a80610072 0x19bc299852d0026 0x375413a408d811a)))) (q (q (q (w 0x25a404682950122 0x1cc10e83bb0596 0x14cc01b87630806 0x37dc03080390cde) (w 0xd42968013008a 0x1fe401d890e80e7 0x1540db8091011a 0xdc29a80731a4e)) (q (w 0x18402280390ec6 0xee0098df7006a 0x9444e88d2f0361 0x19ac1808d27060e) (w 0x16c42fc85f702ae 0x1d8c01d8b1f182a 0x1840228039006e 0x14d42968df7006a))) (q (q (w 0xd600983bb02d6 0x133477d803f0645 0xd400983bb0cde 0x372c2fc80ca806f) (w 0xd40e380131c66 0x14cc01b8efb0d5a 0x176c460810a8027 0x33ca01ac01302d6)) (q (w 0x184c30184b31826 0x33ca01bc9690026 0xde00980370582 0xe6299803511dd) (w 0x5ac01c8aaf1e11 0x185c78440398026 0xe600980390c26 0x151a01dc61312a9))))) (q (q (q (q (w 0xa7c782863d1c9a 0x1ccc35b8579055e 0x134c26281c9092e 0xbb41d48c3b07de) (w 0x25541968e830966 0x3c6400980370072 0x255201cc52d0d82 0xcbc4aa403f8d6a)) (q (w 0x4c01d8013007e 0x4c2458ac4807f 0x272462084c8808b 0x1bbc4ab871b0552) (w 0xc24173839b143a 0x180c23d84b30c96 0x11401f83cf0a6a 0xd453180130c26))) (q (q (w 0x18f202ac52d12aa 0x1ca468486c10f42 0xb7c32584c50a76 0xf3c01b80550586) (w 0xd453180130c26 0x226202ac52d12aa 0x18652087cd06da 0xd6403082c31439)) (q (w 0xd429a852d00aa 0x4c4aa8613008a 0x11ec2628b52808b 0x22cc07e84af1622) (w 0x218c45087ab0f9e 0x255401a80450c26 0x4c296803f079e 0x360201ac039006e)))) (q (q (q (w 0x14b4360403f8c2e 0x18f476e8728808b 0x13146848ced092e 0xdc02289550c96) (w 0x5ac01a803f0072 0x4c16f82c305ca 0x2372022c5351a0e 0xfc43d840559eb2)) (q (w 0x1b04273872310d2 0x4740128c3b08f6 0x184c325832f06a2 0xde44aa8c3b0966) (w 0x5ac01f80451a0e 0x14d40098037006a 0x192a012c5330a5a 0x23bc50680931cd6))) (q (q (w 0x341c0e686030966 0xd40b5803f008a 0x14b429a80130072 0x4c01d80250a66) (w 0x12cc60984cc804b 0x180a01ac013004a 0x9416080351cbe 0xd845a640138026)) (q (w 0x165405b859c804b 0xde14d804e806b 0x102c26a8c030955 0xad46528763179a) (w 0x13dc5f4811d0686 0x14b4463891304ae 0x4747294039890e 0x181c30182b50686)))))) (q (q (q (q (q (w 0x121c01c84ff0cb2 0xe65088a011226 0xd1201dc3df01d9 0x231a01fc65b0dd2) (w 0x183c58240458c56 0x1ce10988e6809f 0x25a046cb9910d5 0x131424b4091809e)) (q (w 0x1c0098d4a8127 0x108c21285848163 0x2fe2e48dae816f 0x1762064c63703e9) (w 0x32e1f183e51356 0x13c5fe82e7012d 0x19c204bce91124a 0x3c9432540e38026))) (q (q (w 0x3b65c6834481d7 0x33aa07ac0071445 0xbbc4c2409b8136 0x21fa085c13102c2) (w 0x227c2e4810b0136 0x2ed4262847b1146 0x1fc45080130982 0xb407a87ef1152)) (q (w 0x14b42438bb4805b 0x25a016c02d0137 0x4c4275409780f2 0x19e00b806681eb) (w 0x47409881590fdd 0x20c028410b802e 0x5340ac410f850e 0x24bc1b687da8237)))) (q (q (q (w 0x20ac488810e823f 0x1ffc099c793118a 0x436086888882ab 0x2414447804d125d) (w 0x1e020abc8c51222 0x2940d2415d8b8a 0x31244d18c9509ae 0x58e2e280171066)) (q (w 0x371c29f83090c19 0x300c453890314b6 0x5c0058c49098a 0x58c23284550b8a) (w 0x34046e1864882c7 0xc2429b80a5060a 0x25bc099839f0ffe 0x1f2429f85630e66))) (q (q (w 0x261c494825f156e 0x1314624413382c6 0x24bc4b78cda82db 0x5b429f81330e66) (w 0x58c4c38793111e 0x46c0aa87328267 0x64262848f0a7e 0x14cc6248545196a)) (q (w 0x58c00389870266 0x4ce29980188237 0xc141808b6f0231 0x172466f411982c6) (w 0x350423c864505f6 0x4cc0b180a50232 0x134c2a283db0a66 0x91462441199892))))) (q (q (q (q (w 0x46c2848119002e 0x300c4d380268237 0x32d439585091226 0x2540058c4907b6) (w 0x14cc5b340278236 0x1bdc22a8bb682ab 0x246420e89b11926 0x27da0b6c005079a)) (q (w 0x5ce1cf839b04fa 0x35fc44384971131 0x63437e817706b2 0x27ac29d8a631e46) (w 0x5cc37786f70dc2 0x2b7421882b500f2 0x269c03b8c930c02 0x8d40b680091806))) (q (q (w 0x121c07981550ec6 0x6426284d30c8a 0x14cc6248545196a 0xca418e8327004e) (w 0x2c00380050612 0x9e08d825f02c6 0x151418283a30601 0x9c52d407782c6)) (q (w 0xdfc28c866a80f3 0x385c3dc8c030b76 0xc141808c490e56 0x1dc0b1800b1856) (w 0x1142013c02700f2 0xf6c23c80310182 0x79413c85331892 0x1e60b185cd014e)))) (q (q (q (w 0x84c60387430b11 0x222448781f90612 0x2cfc00c8b6500ee 0xfec55a84050862) (w 0x269c12d8c93120e 0x14cc0b18007012a 0x300c2698cb50a8a 0x151c01389031892)) (q (w 0x43203bc00b00f2 0x2cfc47881330232 0x9c4848289000e 0x312403c854702c6) (w 0x1422060c0770a8a 0x11e42e480c1090e 0xf6c299890502c6 0x1e42a380271892))) (q (q (w 0x10da086c0770a8a 0x17244288407041e 0x222447880c11c8e 0x1fe42848133090e) (w 0x1dc3c7810d014a 0x31241ed85451806 0x2414481800b0a66 0x58c01389090512)) (q (w 0x268a013c0790a8e 0xb645385c9005a 0x141445980ff00e1 0x2d6c0858b3909fe) (w 0x21fc450802d0ec6 0x19c2848019090e 0x228c45380790a8e 0x312426280171152))))))))) (q (q (q (q (q (q (q (q (w 0x9e013854508f6 0x228c3c389b91159 0x19e002869e805b 0x1724209808b0b31) (w 0x22e4e6854c80ef 0x2ce2060c62b0fb5 0xbc44aa410b94c6 0xe601c8728821b)) (q (w 0x4c08cc4830979 0x18bc11d88e48237 0x58e07180028267 0x46600984cf0231) (w 0x2f7a0b6c3611cb5 0x145c3ed81c10072 0x30cc202892f04ae 0x2f3426284d31806))) (q (q (w 0x244c4aa833d19de 0x18b400182f1118e 0x2a4a01cc62f120a 0x183c14986010916) (w 0x714054822c82e7 0x2eec29d807707d2 0x16645b284ff086a 0x172420385af14ca)) (q (w 0x4c1ac81730ec6 0x33bc01c86c1067a 0x131431680030c1e 0x231c4898c0309a6) (w 0x2a617889550c5e 0x133c054833f1d21 0x18bc463891309a6 0x18b4001860f0072)))) (q (q (q (w 0x1d8a054c2f112aa 0x4c05480eb16ce 0xc3078cef067a 0x241417889550c5a) (w 0x104c4a940a98c5e 0x1d8c2e48c671892 0x3ac5828647109a 0x18b400180130c6a)) (q (w 0xbc44aa8133067a 0x2a4677862f118e 0x5ce07e896281d7 0x318c2ff848b0d95) (w 0x168455d860106b2 0x22a45b389c70ec6 0x25bc5308a1102da 0x3a4399872d0e52))) (q (q (w 0x3ac26284d70a76 0xc00989050a0a 0x4cc67a833d0c5a 0xbc401c86c112aa) (w 0x18bc054892f19de 0x5cc0ca87fe81d7 0x22a44c3833501d2 0x25540998c070a7a)) (q (w 0xbc401c86c10a0a 0xc2431780a9125e 0x1adc4b789550c9e 0x19543b989eb0eea) (w 0xe436089050a0a 0x24bc075860705e2 0x271a0b6c62f0152 0x5b42d0817396ce))))) (q (q (q (q (w 0x33bc0998cf50026 0xbc431780a9125e 0x26ea0b6c62d0006 0xf442bc8407038e) (w 0x36646248703109a 0x16844e385c900ee 0x33d419e80130b3e 0x33bc46389130266)) (q (w 0x184431780a9125e 0x25540b6862d0006 0x26ba0cfc0eb05e2 0x1db438d81a3975e) (w 0x4c3ff819f0caa 0x3ac31680030c0e 0xbc401c86c10a0a 0x69631780a9125e))) (q (q (w 0x67c5b08195130d 0x158c303813319ea 0x1b0428280eb02da 0x2a449782f10072) (w 0x252a0cfc1a50c5e 0x2642a385cd15d2 0x2d8432b89870512 0x231c489895519ea)) (q (w 0x18b4001826d0c5e 0x312438141b185e2 0x6c42d089c7053a 0x9b40cf88a906c2) (w 0x18b40018505034a 0xe4360813319ea 0x18bc054892f19de 0x5b432185630c0e)))) (q (q (q (w 0x241407582f112aa 0x2efc0b9416d8c5e 0x14f40b9c7291422 0x181c0998cf50026) (w 0x5b4482850508aa 0x33bc316800301d6 0x24bc17880390d82 0x14ea0b6c62f0152)) (q (w 0x1314482850502e6 0x24bc075860702da 0xe43608cef0152 0xbc4009862f19ea) (w 0xe6099862d0006 0x1bb43a7804d102d 0x2a650387310dfe 0x794578806711d9))) (q (q (w 0x3ae2f2890c80cf 0x19c07182ff1219 0x38e33b868c80cf 0x6a099c3211551) (w 0xb6c1b580cf025e 0xe740c0817f0176 0x1adc34c8a1114d6 0x14f4399872912de)) (q (w 0x6e04182870a0a 0x5b63bd8a031e6d 0x285a0b9c4410939 0xf420cfc5010a06) (w 0xa0d2cc030236 0x329400141b189da 0x7063d080028367 0xa0e1c0830719)))))) (q (q (q (q (q (w 0x185c7a141c58c0a 0x79e4f0800283bf 0xa0fec05b16c9 0xd841a140b18162) (w 0x2a8c4fe420b8262 0x17344a889130902 0x86646384110a5e 0x104429785170749)) (q (w 0x8841ba87da8443 0x223c4978219124e 0x269c2408b851546 0x2414227895108aa) (w 0x14bc48988c70b9a 0x8bc4948411011e 0x180c38487fe8433 0x2e8462a814b0a92))) (q (q (w 0x20ac6608927017e 0xf2c4948911118a 0x2a8c4978b85111e 0x14bc1e389130902) (w 0x23c48288c70822 0x2fe10c8547045e 0xa099c51f0265 0xb040014219890e)) (q (w 0x88e16280028443 0xa112c6130005 0x180c00142278bfe 0x8be4e18002845b) (w 0xa11ac60f0005 0x121400142458906 0x92e24680028493 0xa126c48b0005)))) (q (q (q (w 0xb24001424f8bf6 0x94e308800284a3 0xa12ac2cd0005 0x2afc00142598596) (w 0x98e2f8854884bb 0xa136c5f11549 0x2d940014275962a 0xa6e57880028523)) (q (w 0xa14ecb730005 0x31bc00142a5978e 0xace61980028553 0xa15fcc6d0005) (w 0x31dc00142c19016 0xb1642980028587 0xa164ca470005 0x17c465c42cb9956))) (q (q (w 0xb6e2f88bfa859b 0xa171cc890005 0x17c466b42e5997e 0xbb6643800285cf) (w 0x1eda177cd430005 0x321400142fb8be2 0xc3651a800285ff 0xa187cbcd0005)) (q (w 0x1cbc001431599fa 0xc665f98002862f 0x370a191cd610005 0x399c00143258be2) (w 0x2be0578002865b 0xa197ce350005 0x2f2400143399ca6 0xd463bc8002867f))))) (q (q (q (q (w 0xa1b8cb5b0005 0x17c41de43739d22 0xdf6561800286f3 0xa155c2ab0005) (w 0x309c00143898c2a 0x2260448002871b 0xa03dc5f100f5 0x16c00143918c72)) (q (w 0x95e12b800280b7 0xa1cac7dd0005 0x17c419942438486 0xe6637c80028667) (w 0xa1d0caf30005 0x20400142938526 0xe8e51e80028103 0xa1d2c3ef0005))) (q (q (w 0x5ac00143a99872 0x6600c800282d7 0x2cfa05ec0bd0005 0x7c400143b58be2) (w 0xe0e1c1800283e3 0xa0c2c1850005 0x12400143b79432 0x24604880028093)) (q (w 0xa038c0710005 0x4c001404f809e 0xc6e18d80028027 0xa1a5c34b0005) (w 0x19c00143bd888a 0x25e04b800280cf 0xa08dc11b0005 0x46400143c395fa)))) (q (q (q (w 0x26e04d80028233 0xa0d2c1a50005 0x7f400141df83be 0xe78d800283fb) (w 0x1fbc43f8b691155 0x42c36043cf9142 0x74c1bf834e8217 0xcfc1728393049e)) (q (w 0x91413885cd0ece 0x47409c8cf30216 0x11ec26281e103ca 0x5340038ac9076a) (w 0x14d401784c11a9e 0x7863a385888217 0x69a127c5cd19e1 0x42c127801716da))) (q (q (w 0xfd401841398272 0xc665384dd096a 0xa6a138c01712a9 0x42c09c895506f2) (w 0xb7c1a6875c8273 0x353c4aa83051a4e 0x4e40ca81910216 0x60a16fc5350146)) (q (w 0xc741a68273052a 0xc1414d8d2701fe 0x42c09c82df049e 0x297c29a80a31a9e) (w 0x4e60e38a6e8217 0x3202127c5351491 0x42c0a2824f01ca 0x8646a640e58292))))))) (q (q (q (q (q (q (w 0x5c417580f684e7 0x12f40708111095a 0x3de262864c81c3 0x95417f824d01c1) (w 0x18b438180e18a6a 0x446072810b0c5e 0x3820b8c24f101d 0xd5a070c0e51096)) (q (w 0x3841638c1104de 0x14d408881710312 0x28a2070c0e50216 0x289a070c0e10a6a) (w 0x1d8c1b840e5826e 0x2b605685d68217 0x212a088c1c906a9 0x66c3e54189802e))) (q (q (w 0x10e1e2804284ab 0x8b2137c4c51695 0x11ec113429581b6 0x86e10d83c0858f) (w 0xb7e0098b6700b5 0xb9672c82891dcd 0xb2e16583910671 0x219c175cc0312a9)) (q (w 0x4c10c8b1310e2 0x151443442ff861e 0x86417f815105da 0xbaa176c8710596) (w 0x21c443387630816 0xbae187825705da 0xbac43884f10671 0x6dc0a387ea85ff)))) (q (q (q (w 0x97408e8b3502fe 0xfa403f809b05fe 0x1adc26d82ed0026 0x21c4436853b0e66) (w 0xbac27f84c510ce 0xbb4434812d10d2 0x1e0a096c0130786 0x191413642eb832e)) (q (w 0x18456388b284db 0x8f611e821685db 0x60a061c0c30561 0x60e0e881cf0396) (w 0x154c0c1831719f1 0x3a6c77642b18ab2 0xc5217fc1d1076e 0x21ec47a89130c56))) (q (q (w 0x179c6e3845504fa 0x15542ac85530b8e 0x20fc4818d250aae 0x22340e881cf0396) (w 0x30c6e3433f8562 0x72c2ab85550bce 0x2fd2061c33f039e 0xf243708a5b0dde)) (q (w 0xd841db82b51afe 0x73c0e881cb1a4a 0x2454722862b111a 0xcfc2a380c30b86) (w 0x7440e5883f0562 0x8ec1c940c3839e 0x199450d838f0a3a 0x15640e8833d0306))))) (q (q (q (q (w 0x30e0618557039e 0x30e06182b11119 0x3bb42aa8bbd0745 0x44c0b842b18792) (w 0x6f41e487fd004e 0xe4c16f89150426 0xe3c0b7851d11ea 0x199450d84ff06b2)) (q (w 0x73c2ac81d10a8e 0xedc12c888d0aae 0xbfc1788eed08f6 0xe3c28e839282df) (w 0x7442e686651436 0x5bc2ab81cf0ab2 0x238a0b7c1830562 0x155c2a98dd30b92))) (q (q (w 0xc5405942b1839e 0x8a41e4854b00f2 0xbfc1db8ddd04b2 0x154c15885cb0306) (w 0x155c1e681cf0ab2 0x3da03cc16f0186 0x27ac603853b0612 0x2aec3ba877312de)) (q (w 0xf2418a88f50a0a 0x240c2aa85590aa6 0x20fc1b080c31232 0x7440e58d2502de) (w 0x1e448a888d039e 0x60c18b40798306 0x33e403c85590aa6 0x1e400b8cf880f3)))) (q (q (q (w 0x23c4d3844a80f3 0x4cc10986608167 0x1e4131862b111e 0x2ce03c80b28187) (w 0x186176806110fd 0x1b0a01cc0390c79 0x3de22f8ac10a52 0x271c3608f051a12)) (q (w 0x277a099ccf319ea 0x1e41e8416f8ae2 0x72e03c84d48307 0x3a0e7c0790dad) (w 0x1e4004400f80f2 0x74603c88588013 0x2b32114c0791805 0x1e415942b180f2))) (q (q (w 0xbb603c84da8567 0x268a17fc0791775 0x1e4229433f80f2 0xd3e03c8aa2869b) (w 0x33921aac07910ad 0x1e470b435780f2 0xe4603c8aca871f 0xc7a19cc0790671)) (q (w 0x1e4774431f80f2 0xede03c846e8727 0x3cba156c0790559 0x1e44d343c180f2) (w 0xc8603c83208787 0xe2a1e4c0790b69 0x1e40e9438b80f2 0x24603c809083a7)))))) (q (q (q (q (q (w 0x692038c07900e1 0x1e416541a580f2 0xb2e00b8cf280f3 0x73418e838f0609) (w 0xe3e2048356839b 0x2e40bf815f00d1 0x9a2034c6970d0e 0x1cf403486d30192)) (q (w 0x168c38286bd0d26 0x175c2ec854f0b4a 0x1a614580cb0932 0x8c06780e30039) (w 0x6040bf80bb0352 0x1adc34c810304d2 0x14f4034875b0daa 0x77200ec28b1372))) (q (q (w 0x19f4362855d05ee 0x6a401180cf03e6 0x6040bf80bb0bb2 0x1adc34c8a6104d2) (w 0x74399872d0daa 0xebc07a401d8516 0x4a43f840238762 0xec41d7802309d6)) (q (w 0x2e631788c480d3 0xb1201cc2f10071 0x864207834f016a 0x84c1af8a88816b) (w 0x5440a188810fa2 0x219400b889b023a 0x235205dc8c90172 0x189c46240c98c4e)))) (q (q (q (w 0x33e28a82b08197 0x3afa065c0cb11a9 0x1bb40bf82bf12ae 0x73c6c38b3500fe) (w 0x13fc08e82a30fe2 0x17244cb83eb0a8a 0x4c45e80b910ca 0x2ea071c8b50432)) (q (w 0x73c03288470512 0x104415e825d00a6 0x38c18d85450dda 0x23340098219116a) (w 0x2e443280171136 0x9740e78b348177 0x2ec2e2841107aa 0x38e45a82190026))) (q (q (w 0x102c46282290191 0x32612b83ab061e 0x3d610c85451169 0x32407a831b0dd9) (w 0x32607180b910ca 0x3d605c831b10c9 0xa6c1c8851b02a5 0x21943768ac90672)) (q (w 0x38c10c80130172 0x3b446c40e38192 0xa9c28c835f041e 0x47444087d10c0e) (w 0x4fc07a822d0722 0x38c12c8339029e 0x5c44d80c909fe 0x4c05d80b910ca))))) (q (q (q (q (w 0xf6c45a40bb8432 0x2ec19c84c30546 0x2e443280130432 0x25c5fc82288177) (w 0x171445a40c9846a 0x253a071c0130ce2 0x19bc00c40f58126 0xea2081c0b910ca)) (q (w 0x58a094c359023a 0x5843f841038206 0xec41d7807f013e 0x40c44080bb1172) (w 0x17240b14153916a 0x347c3f8415f916a 0x1c842758023023a 0x1bb42c581530e92))) (q (q (w 0x57c464831b0426 0x22041d883b3075e 0x9c05d88b90206 0x54e45a80b910ca) (w 0x47439082d50fa1 0x226c4f6806901ca 0x22e40818881002e 0x219400988b50176)) (q (w 0xc8c46c40698172 0x23242798b290b3e 0x38c46683b3075e 0x2a9c0b383591b32) (w 0x8c098871f0e42 0x5c44d80690fe2 0x2ec45c81031102 0x21940a988470026)))) (q (q (q (w 0x366418d40238172 0x8c37640698026 0x9c0a9884700d2 0x32c45a80b910ca) (w 0x8c31588c48047 0x1a62958b208047 0x2e601180f91c15 0x17aa05dc05b0191)) (q (w 0x3fc00440cb876e 0x38e4b9817e8013 0x334c1a98cd50b35 0x3fe115841516fe) (w 0x93426183d70161 0x1724052833e8207 0x57e207825c82a7 0x5862e2846d1929))) (q (q (w 0x34003818d1ab5 0x3b2c0be4135826a 0xd4a0e7c0230302 0xa5c20041dd86fe) (w 0x8ae129822c83e7 0x4b40d983890369 0x4a14bc62b0c5e 0x355449e429b9302)) (q (w 0x864121890911f6 0x2408e84c508f6 0x73405e84c10986 0xa6c4c08cf50092) (w 0x53c0a887308013 0x36c0038e2c839b 0x3aac20788e88487 0x255c79b807f04ee)))))))) (q (q (q (q (q (q (w 0x74c40c821d0dde 0xc1c18482e903fe 0x5c45687670602 0x74c121854683a7) (w 0x36c1c68763045a 0x53c449880301ba 0x18ac09f81470fbe 0xd3a06eccf51252)) (q (w 0xce2081c103081e 0x12f206ec0dd1302 0xc6a049c9eb0126 0x19c209fc53716ce) (w 0xe544494147830a 0x54003835906c2 0x28520c2c017115a 0x61478141d384b2))) (q (q (w 0x61600b88ad127a 0xd0a0e9c1d31299 0x1ccc24a86890572 0x141424b8a1f1672) (w 0x224c0f3893d030a 0x23ec0638631028e 0x242412c82f101ba 0x4c15f84c5049a)) (q (w 0x24f40c28ea4818f 0x31c49d8ca70112 0x37447d8013049a 0x242400b88ad04b2) (w 0x8c53e408983a6 0x51e011867c818f 0x1c120c2c023142d 0x8c33941d38046)))) (q (q (q (w 0x87601182dc83ff 0x76a121c02318d5 0x8c02641db8046 0xa6e0118e98809b) (w 0x1420b4c02302d1 0x8c24e40518046 0xa9e01187168547 0x6a01dc0230075)) (q (w 0x8c087401b8046 0x67e011819e821f 0x720b9c02302e5 0xc6467a401d8046) (w 0xe6c18486490406 0x22b429d873312de 0xe0425183771366 0x33d2011c23506b2))) (q (q (w 0x8c1b9816b0032 0xdf2011c4df127a 0x2667a87630012 0x181c27381291cf1) (w 0x141413a831708f6 0x1c9c38d800919ea 0x8c24b87291422 0x2409e8cf48013)) (q (w 0x2bb40f189cc8013 0x4f412883070982 0x23a2011c01319ea 0x33d2094c2190a8a) (w 0x374398832f0742 0x2532094c129039a 0x23ec01184c50012 0x112a004c9090252))))) (q (q (q (q (w 0x9b2011c02f0056 0x4c15f402b85d2 0x4f629785268253 0xbba0b5c0171b61) (w 0x3845dc41cd8026 0x7e2e8801e81c3 0x720f1c52d04e5 0x22ac3f788a30106)) (q (w 0x117c3c2401d8f0e 0x9b6208825c8407 0xa4c139c06b12d1 0x25442e287630a56) (w 0x141e283c7027a 0x50c22480590822 0x641368219001a 0x224209ec52f01b2))) (q (q (w 0x21fc44988990b52 0x22cc72c893c8563 0x1b84377876d0cb2 0x181c15a82b10686) (w 0x17142a38227038a 0x1dc59a80650ec6 0x14c08e8c31086a 0x364006844909fe)) (q (w 0x104409e834f00c2 0x6400b80110432 0xe4413681430a5e 0x86400681430892) (w 0x14bc06c801904da 0x1e741b7880880ef 0x30c544413d9166 0x5c3f787ed04db)))) (q (q (q (w 0xaf60a5811d00ee 0x1dc1b7826d0f09 0x5c0b282bd023a 0x172454c859884db) (w 0x5b44558a110be6 0x39cc04182130d62 0x21fc3c387cf0386 0x4f40b282bd04da)) (q (w 0x1840ae80770822 0x52c02f811d002e 0x1e4c610892e80bf 0x14c44c0862b0cc2) (w 0x1944fe84551536 0x1dc297805f0a8e 0x14e029801702ba 0x60c060862b017d))) (q (q (w 0x14bc2e6896d12a2 0x47403b84110022 0xa24632405980b2 0x2604061888f125e) (w 0x57403b811d0c56 0x2a6c02980590a8e 0x2652029c01700ee 0x7ea02cc0770186)) (q (w 0x21fc3c387cf0186 0x35d403b801700b2 0x27c050854702ca 0x57403b807f011e) (w 0xd3202cc01700c2 0x14166405f8b9a 0x17c006c077001a 0x1044008805300b2)))))) (q (q (q (q (w 0x166050805e80a7 0x14c0a184110022 0x117c4514053801a 0x12a00ec787003a) (w 0x26042a3801d0b52 0xf241bc401d8cc2 0x741ac8353043e 0x9ca00ec017008e)) (q (w 0x2cc1eb84b50666 0x1457684ff003a 0x120406c815d0022 0x13e45c2826301fe) (w 0x14c29781510822 0x14c0a8805900ee 0xde200ec4110022 0x61c18f84c10452))) (q (q (w 0x4429781510662 0x28c4006801d00ee 0x71c0f5400d8a5e 0x14bc23484fc8023) (w 0x222200ec00d0822 0x7e448787d71812 0x14e09c8a8e8097 0xc8413180390259)) (q (w 0x16600e8151001a 0x1d8c02fc84b00f1 0x740a8805900cb 0x86427b400d801a) (w 0x29c2e6833e803b 0x6203bc8ef00b3 0x4dc03040198026 0x8e463040798292)))) (q (q (q (w 0x4fc058408f83ee 0x29e30382c68143 0xe5a058c2a3092d 0x22aa05fc3a3009e) (w 0xe7c13280c195b6 0x19244b786d50612 0x14fc2b1855d0e66 0x37dc01a40c38f92)) (q (w 0x14144f989be806b 0x8cc0088a8281b3 0x276c28e82308023 0x4e622d819e81ff) (w 0x4e29984f50025 0x4f6450813110fd 0x8b20a1c5ab0305 0xa520a5c223044a))) (q (q (w 0xed42614151849a 0xf020aec01315ae 0x5b613c827b040a 0x4c5158b070305) (w 0x67e26b8096830f 0x74a0e1c0130981 0xf5c0c141c78d02 0x7de2d7829083d7)) (q (w 0x23c20fcc017138d 0x319448741fb92ee 0x37439841fb83f6 0x6ac0d4826a81bb) (w 0x9ac1008268840b 0x403 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1121515066619011186),(4,131953945624688),(6,14698537099),(7,98967590600843),(8,4827792897829249134015138061435014),(9,223),(11,1581239),(12,12550856818),(13,20771215915287549316696197796276199441),(14,999920078253408370),(15,8191178601134249877601),(16,411078048925822023393198867443441444667426),(17,936862535503896711),(18,4612172457769041354800),(19,136903090692231),(21,134704738541683),(22,12987588797364873920576),(24,614085362875379010649776570503),(25,1121528260892934297),(26,8781708636060934045864),(27,1121528812326477993),(28,1523767),(29,386577386038335467288713041540026365878298),(30,237501021880400),(31,37782916774041237999403034),(32,139104932995265),(33,136354006147224),(34,1597555),(36,896319142465953906),(37,940910601039015830519781523548),(38,309519165923802827066224107567),(39,1139547609419292786),(40,1072086299564922611997169934350),(41,5111763979158876712721135143559324),(42,1135026966690013277),(43,34458075608697675394416658),(44,13892968583),(45,121510666289266),(46,9335052420824926757018),(47,124259512303798),(48,1135012671697158205),(50,128657558814902),(51,9150639003489801273458),(52,5111746643162070122198147643572380),(53,9150666046528579223649),(54,1771099123350428139534),(56,76473745587108476802629746),(57,1053955566462165035),(59,138550210257020),(60,9298023791699646570557),(61,8191336266705304338547),(62,1085463729074856075),(64,16376160370),(68,8855261394934149546010),(69,972873188299301017),(70,8043618185727237677083),(71,282280554205729115229970063378),(72,9335174016363585175666),(73,15828306329817181855835),(75,1139547609688113266),(77,120406120915058),(78,579421830672546664361889234991),(80,100615985455218),(83,124252666609747),(84,41875550224943698609341980537870835759),(85,4827763193918320733557128191672454),(86,61146921975065661993044060364001869858),(87,1139547610493157490),(88,1010265462141132823407605940249),(89,64080706301457851414093963),(90,76473229060259466482040946),(91,1630361895557537869),(92,15089589791725851959306),(93,76473745654661373446602866),(94,102816619380850),(95,9335174029560543641714),(96,8633941019883402027051),(97,2776774931690990976962078150751081067278893103),(99,264949393471234821048244518918),(100,9335174030110165057650),(101,72846562344926566835159185),(102,4612095886679368613917),(103,5132066196407619976145230966096066),(108,37782510941179011878084622),(110,1080984316354281584),(111,118760679039123),(112,55919571453724933393424519),(113,2398328957551734112270),(114,999895335215276171),(115,15975704562301630013454),(116,12215058456),(117,1117014765660586104),(118,37783211921946417352228890),(119,999899731583770721),(120,12215091228),(122,63145470000320874737957369572219166779),(123,37783101309056312618123281),(127,9335052420823920361630),(129,5132031528645800354373795365150834),(131,1360181098931675150),(132,76473745654660274002067614),(133,1121524962358108274),(134,2031671),(135,130869909614858166656557073),(136,1139547611030020277),(137,113810125045899),(138,1116978473857425467),(140,16711852146),(141,14497259634),(143,1134992874849968189),(146,85837127803408787347546131),(148,14496718962),(150,120408737988662),(153,76171182126839190378381360),(154,8191282205918462451859),(156,117269973917192983598030929),(158,8043645209524696244251),(159,932345738851147890),(161,8892398125846535667906),(163,1823976541990764550),(165,1121511768084078706),(168,134150821666930),(169,129206509101191),(170,1925327),(171,76169189333482646570278959),(172,113810125045895),(174,981893581089423475),(175,1058466322848104562),(176,132505043869831),(177,1949810),(178,1080969473349263407),(179,15791237121565339901978),(180,63140865388219903370051416335550390344),(181,869282146840879158),(182,8781483443984602022030),(183,1121528810715816089),(184,716152614362857526),(185,16617317561419300461217300369379508230),(193,116561924391106),(194,1747451636638908488),(195,14228799692),(196,1581171),(207,1139547609687597170),(209,104580274723862253807296543),(210,1121508470824648818),(214,282280554095039643588122443794),(215,194621209362531),(216,9335174026812032729202),(217,124259512238194),(218,873796743799586950),(219,124804368777350),(220,111234457600773039487164461),(222,27808651527886044909617183),(223,14905419600110310195234),(224,1032479775902164654429017956383),(225,1769670),(226,124258908258418),(227,247613398103517349159771635746),(229,119310703411353),(230,1121520566123569266),(231,122414291183444772698447894),(232,623997044324487271618218393794),(233,1837523629186318408),(236,113261911859239),(237,255045873156951779398740230154),(238,1139513521673158810),(239,9335133493863415980146),(240,1562808451506716714),(241,8634062628074497851506),(243,1139547609016713330),(244,95668787273862),(245,954876934147858626),(246,16175194158),(248,128657558749298),(249,616566986126356214876518867117),(250,1621361843598065703),(251,9335174026811630264434),(252,15705055338),(253,5111707018195942052343386793656351),(254,9335174027361251868786),(255,1751918947952836614),(256,747788327911460495553596801038),(257,6862837375895211745338),(258,166029410197518),(259,869294794177167376),(260,41875550224940676663520618621694238746),(261,94905288935630121780789279),(262,1085468127255666827),(267,10994736881380184383498),(268,14698569842),(269,932341891634405515),(270,63140865398124028221031242144504447048),(272,100617462112370),(275,134155586912370),(276,136903761952962),(277,1121513419297931378),(278,134154512908402),(279,7158178972145177116786),(281,1053944578930204810),(282,139104933027954),(285,1974479),(286,10994750418568285085706),(288,6715317473095985897526),(289,14942272545964605792262),(290,14295916658),(291,100617260425262),(292,117112149532786),(293,120410684416114),(294,14161174642),(295,824246152782233734),(296,102816619585650),(297,136905641074802),(298,869294793371861020),(299,120960977551474),(300,100617327632498),(301,8670969627573977489550),(302,120410080493682),(304,129357461045743320324849679),(305,1859699),(311,193528879325281),(312,2031809),(314,1017928977057505394),(329,1139547610090717298),(331,8338914716297001484391),(332,102816619544723),(333,14942074387581001416719),(334,1121511768218574962),(336,8781469930986696687784),(337,15052993577442018426905),(338,139103389261938),(339,36271464338120168576712728),(340,136904366006386),(341,1017914132777820274),(342,9187564034978970435768),(344,5111761502068322764266882344632367),(345,9335174018015335825522),(348,36272091640008663909163026),(349,11289920815357093109778),(352,8191340768108660023410),(353,124259378307186),(356,8191345281052122964082),(357,1581152),(358,6863013049819072610419),(359,837769598330101906),(360,136901480013993),(364,986402128183582863),(365,837770147146121331),(367,129207449108594),(369,1121520564580032626),(370,4169450606597081890863),(371,6863013049819072684147),(373,819741454112309264),(374,121510599205058),(378,2398324453953180459022),(381,76171514195235423082831987),(382,16913465468),(383,1139532215182966941),(390,1139547610090455154),(391,14698610802),(394,134155586986098),(397,128655142576242),(401,1139547610761625714),(402,606657721495842504987141849203),(405,9334921798841869369497),(406,138555109695602),(412,14698102898),(415,130855776403591),(416,7018003432872599576236663391862794),(420,34156139337708199907377169),(421,124257364500594),(423,76472749431397803013767362),(424,9003065053099081228402),(426,1085484072456282306),(427,136903762010316),(439,2398346971400487780369),(440,1121520564311597170),(441,1139547609687883890),(442,37783101309056311880015901),(444,2031731),(449,136903895752818),(450,1067481769178652810),(451,1139535512979595432),(453,8781605056019222896775),(454,1017933924591100018),(455,9187455945838866030731),(457,1085466478256726161),(459,131957033517224),(460,579414578187675272741955616882),(466,1121523863517569138),(467,1085496716705767594),(470,1085497266461343889),(475,1085484072456175761),(478,309519467786282299260091490318),(479,87421711335440),(481,954878033860771985),(487,6369256037378551627566080588136495),(505,37783101309053562094215197),(512,616566986126356214876518875309),(518,3394610782210705539086),(523,9298140900131283918875),(526,1053962173263995018),(532,1855545175393804336),(533,96723363809133160428929071),(535,71939277616849043687317702),(541,9335174029561348718773),(545,1121528812259319953),(547,106112603701276),(549,936862535504150670),(561,37783211944481458322112560),(563,8855419042361449373723),(572,594283158134581366046397169806),(575,1522279351851835410),(587,1585335794821455960),(591,4464621025927287545903),(594,1771099123350428106766),(595,11142342363015744405542),(596,34458075608697675058839570),(599,37782289539703984942719001),(600,1080943082251624495),(612,8043600154838469697559),(626,29319845736436971480891418),(634,1687667),(646,999912379256258707),(664,12483190842),(668,2398324453952106733582),(674,14094557319),(675,1425454),(693,5132029044302060292531397067882630),(694,13282196222757367775272),(698,111225787599529898595065903),(705,7708172341677700124820318760296474),(711,131955220938833),(712,104580127104908852632109115),(724,37783101309053562094321711),(773,13724918087124272185396),(794,1121530463741739208),(797,8892389111500119351435),(798,12483739706),(816,15704416362),(826,2213875024314985824270),(832,15089887040847405711394),(835,3514655),(836,3547451),(845,3481903),(853,3514653),(854,2031822),(858,136905573728409),(859,3547423),(863,3187043),(864,14631223386),(872,4169256925423617753102),(874,3547439),(878,3383607),(880,3383611),(897,80273610948710),(909,3383643),(910,3394610782212584628246),(912,3514715),(920,1080944184179867760),(922,1116972981198831736),(930,3416427),(935,1053922586415644778),(938,4169432588352093814832),(945,1917155),(955,3383659),(964,37783211994004011390222362),(982,75264524673627466696597649),(996,4169432588351825379376),(1012,14898896979),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1042,80273610948704),(1047,8633918497494601515146),(1061,1491059),(1085,37782510941179012280967216),(1125,589330189051624734467613622470),(1174,13577312604388730609711),(1190,16644964464),(1193,623994324130717167960246534278),(1194,2031798),(1195,3383583),(1200,16175055023),(1201,1288079525166702614),(1204,2031712),(1207,3547457),(1212,1117012018828288152),(1213,3383599),(1214,981886980193509403),(1216,16107069552),(1218,3579064711049407315982),(1219,1080943082252017745),(1220,8855148803293056737310),(1225,991328),(1227,1058466873409683663),(1230,16644915306),(1234,34156139382775536758947882),(1239,12765561280206010277919),(1240,1441214007528063023),(1243,16644522042),(1246,16644571200),(1247,1288079525166702606),(1250,14630723674),(1251,15704965226),(1255,282280554095039643588122443799),(1262,1771099121151404851214),(1263,136904768422041),(1265,2398346971950243561486),(1269,3514721),(1270,96217939001483),(1276,3579082729848245289008),(1279,2842939),(1280,3416379),(1288,3416445),(1298,873798942822842502),(1307,2398346971951317434382),(1308,3416411),(1309,8781650092566125289614),(1313,837755299443515453),(1314,2398328957551734079502),(1316,999899732389216390),(1323,837756402579324955),(1328,3481969),(1329,138553096110173),(1332,136905372278937),(1334,2398328957552807952398),(1339,2398346977999235465242),(1343,11142315338119445266446),(1348,2398346977998698528794),(1352,9150422825756194070571),(1354,1715904447336824858),(1357,12885844032),(1366,7637771797866612899974),(1373,14020088508102268911676),(1374,122060287893705),(1376,13577366650333239574576),(1380,122059884912775),(1387,14497136799),(1388,1116998273120706712),(1399,123617277192009961460531234),(1412,6715263390866586460175),(1413,6715398548333900587023),(1415,309514329630174494103362068497),(1417,999919527894032538),(1428,13356005721448725102666),(1432,12765709902292852490266),(1436,3579082731499056414746),(1437,13577312604388663763017),(1444,4612208495364301086808),(1454,9039467605451239809112),(1456,37783212016548400826384464),(1460,94904624852840169098043423),(1462,136901479940249),(1468,8670969634721743126733),(1471,16175161566),(1476,1558330689396105298),(1480,11806425149669825175577),(1485,1139540462862344379),(1486,37782510941183410327478320),(1487,1139544860908806301),(1497,16644784218),(1503,14020088509751939129436),(1511,4612208489316651565116),(1516,1139516821147566234),(1519,1585335794821431325),(1520,3579082725447916797974),(1532,1139544862318362829),(1535,122059885232271),(1539,1441220604597854264),(1540,14020088505352482938909),(1541,1441220604597854256),(1543,1139539913106481325),(1569,14020088505352482988077),(1572,14497210503),(1573,1139547611030290645),(1586,4611978784841981575194),(1593,819754099772031030),(1607,94905289007702009469853725),(1609,936862535503716487),(1616,71939720181062681064857742),(1617,122059885232262),(1626,14295883911),(1627,1914088672081821738),(1630,9335151499467107565724),(1632,309519165923789295375412863002),(1651,927828394320977935),(1654,12886392896),(1656,1687734),(1657,1491040),(1658,16107618416),(1667,12215107614),(1668,16912924796),(1679,10671571086),(1683,100617260753031),(1689,833262149740863630),(1700,27505239328232134907518990),(1704,96217939001479),(1707,986391685037899935),(1711,16175194339),(1721,1139516821147680944),(1722,10604142622),(1727,11585037196439035723823),(1729,109412398870107956040917039),(1740,15772401839),(1745,16711803081),(1749,837756402579759239),(1768,15973703839),(1771,7158165463547801387146),(1777,1597599),(1787,124806650757288),(1795,1121502422705234089),(1813,16644292638),(1814,100617260417071),(1825,113261778665640),(1826,98967590600806),(1828,999914579823100087),(1831,32342123247851515010080785),(1836,1441214007528095791),(1841,2398328957001978265617),(1849,1288055334031802385),(1856,32342123274879160088256529),(1861,12765583798204147130397),(1871,1085497268340654256),(1874,4612231007314721120316),(1883,11142306355109513519118),(1889,2398346971400487747601),(1892,8781708637711678005421),(1922,12214992912),(1926,9150639005139001606187),(1934,1080992567254818925),(1937,9298212975316300472413),(1955,1072128615400135867292757213198),(1959,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x232a10fc01312c1 0x2612111c013085e 0x1e6c23c845f00fe 0x89600984c5121a) (w 0x6a60d484a71061 0x8c600980ff0659 0x3ba11cc2eb0f95 0x7c04a8013067e)) (q (w 0xf7c0b4401f8026 0x3ba04ac53d0a76 0x2eca0b4c0131892 0x9ae4db82698262) (w 0x250c3f1851d0039 0x4860098121023a 0x864497805d14ad 0x484009811d0c4e))) (q (q (w 0xde40bc826b136e 0xf0c51d818280bb 0x8ec47641218026 0xc14110816c84d7) (w 0x5b62e581e51a4e 0x24ec46b838b0449 0xe14335422587b6 0x1e6c1ac83c31926)) (q (w 0x24d47868e811512 0x13fc14482250b92 0x131402c8b390a8e 0x1514624847b048a) (w 0x23fc46b806b000a 0x23b448680131276 0xde44a1895504d6 0x1ab2112c9b700ba)))) (q (q (q (w 0x84c65b42458476 0x6bc275899d0e3e 0x7c35f83fb0b92 0x261c22d81851926) (w 0x127c280850308aa 0x131423d85471672 0x3bc0b4854500b2 0x4c3138911129a)) (q (w 0xde431388f7120a 0x1744db8225048a 0x6ca00fc9550d5a 0x3410c8545036a) (w 0x40c0db405d871a 0x342a2805d0ec6 0x5e411882190d5a 0x7c1bc82fd0026))) (q (q (w 0x26c0b6401f92aa 0x2d600980b48207 0x258c35881c11219 0x344047416986c2) (w 0x82c1a28c071816 0x1ac44ab8a010dde 0x3aa047c13106c2 0x5fc03f833f0026)) (q (w 0x4c448f8169011e 0x1724178889711fe 0x7c4aa837911da 0xd847528992811f) (w 0x23c4db8169938a 0x584075408f803e 0xa243cd894d11da 0x2a442a38c6506de))))) (q (q (q (q (w 0x4c4ce836100ce 0x7c4db826902d2 0x19e4aa8379011e 0x2f3a047c11d0671) (w 0x54427f84c50c0e 0x1cd40af8997061e 0x3402e85450ec6 0xd840bc823111da)) (q (w 0x1ab2075c90d0432 0x4c10c80ef0a8a 0x26dc0758627120a 0x2554033801f06f2) (w 0x139c3f48496803f 0x1ac44ab8a390e4e 0x60a033c0130a0a 0x26f2075c1cb157a))) (q (q (w 0x4c338401f803e 0x1b54102805081df 0x57e02d819e82a3 0x2ea0b4c1c10de1) (w 0x2dfa0c2c2350102 0x614477419f8026 0x1c8426281a2830b 0x151c3948261092e)) (q (w 0x4c46cc83bd0382 0x68e009850506c2 0x171c01b81f31c85 0x11ec0494037916e) (w 0x84c1a281bd0dce 0x4c447380370a8e 0x68c085850506c2 0x70439440378026)))) (q (q (q (w 0x46401b84550a7a 0x22140c283610a0a 0x69201bc01f09ea 0x3a7c2f685ab0ade) (w 0xdc46e40938b86 0x6160098d98806f 0x8a404b41a38a8e 0x5a4605409783ee)) (q (w 0xa2404b88ef06c2 0x6142a388e9116e 0xdc00f888500b6 0xb44038416989ea) (w 0x82c16989ce830b 0x1adc3448c0712c6 0x1dd4147828d12de 0xd8478e8abb004a))) (q (q (w 0x23a447088ef00aa 0x158c057402591ce 0xd64193854705ca 0xdcc03881850b3e) (w 0x16c474802503fa 0x22143b1837105e2 0x13d401b801f02d2 0x9667888df11ba)) (q (w 0xad4303811d0f11 0x4c0e2822709ee 0x2b243228304806f 0x86415984bc80e3) (w 0x24c47340af8026 0xd141ce821304fa 0x1ac44ab8a010dde 0x7c2049c885116e)))))) (q (q (q (q (q (w 0x95c062840b0726 0x36ac014851b00ea 0x1fc65184c3030e 0x1e2c1db809302fe) (w 0xd8419c811d06de 0x87c057854711de 0x46444288b702f2 0xa60098219053a)) (q (w 0x4c10c81031945 0x13fc54a865880eb 0x71401b8607056a 0x8643b18f1d062a) (w 0xde45b80af11de 0x328c25e80710459 0x1bbc3708343056a 0xdc03a85471cb2))) (q (q (w 0x2bc4778361011e 0x7c10c802911d2 0x13d40098885116e 0xab425e4029804a) (w 0x98c02f40378026 0x2de2038c029004a 0x5c03240758026 0x8241a4820680cb)) (q (w 0x7e443e85050b42 0x234435886d0a8e 0x23e00b887700ca 0xa4c186824d059d) (w 0x23c0ef89550127 0xe40c48763002e 0x9dc10d8010811f 0x31cc13e85cd00b2)))) (q (q (q (w 0x66c1d2813310d2 0xd9c70387cb072e 0x2554439862b06b2 0x23403389bf00fe) (w 0x21ac04782cb10fa 0x46009801700ca 0x83c67880591559 0x26fc03f8011007e)) (q (w 0xb2c282808d00ce 0x1684032886b011e 0x5c43b81f910fa 0x1c9c10e84968023) (w 0x255c22d84571422 0x77c04940598d62 0x18ac4aa8011011f 0xe43b1801710e6))) (q (q (w 0x3160098d990023 0x232081c25b0241 0x5c0964169825a 0x25c13780be82f3) (w 0x255c03387271a12 0x40a0cdc01312aa 0x39cc0bf878300fe 0x46443485c90336)) (q (w 0x5e4435886712aa 0x21b40c4854702d2 0x5c01c8011018a 0x4c4b080118026) (w 0x5c02f808c818b 0x71a046c0390ec6 0x124c1b1845908ba 0x19d406c827f0506))))) (q (q (q (q (w 0x2c2c7278b0f081a 0x21bc2a382130f06 0x2cc206cc505101a 0x113c2cf83fb03c2) (w 0x21a42e2846d075a 0x76a081c01300fe 0x2cc453f80d707fe 0x280451c869b068e)) (q (w 0x1ac4359823f06c6 0x26fc6a4840d0cea 0x141406c82af0206 0x17c020886b10fa) (w 0x21cc437808d12aa 0x3142a382130072 0x4400b876303f2 0x17c5bf801080bf))) (q (q (w 0x4600b8cf30026 0x18f202fc56f0285 0x3aa008c011002e 0xa2c07b408d8026) (w 0x16842898c08818b 0x3ae00984ba81b3 0x2aa081c0130979 0x4c52440ab8026)) (q (w 0x5a60098ac88287 0xb020bcc0131625 0x4c16441898026 0x6960098bfe8337) (w 0x328a0d7c013069d 0x4c12d41c18026 0x71e0098e48838b 0x1ea035c01300d5)))) (q (q (q (w 0x4c31d407b8026 0x786009850c83bf 0xc20f8c0130649 0x4c07240318026) (w 0x1a6009806881cb 0x7209ac0130269 0x4c05f401d8026 0x4e00980fe817f)) (q (w 0xa7c00b80530541 0x83c10985470b8e 0x3fe0f2854680a7 0x173a051c0a30a8d) (w 0x17342a341e584be 0x2ae12f80aa83e7 0xb320f4c25f03d1 0x97c17341f784be))) (q (q (w 0x386070854683fb 0x151a102cd330a8d 0x97c1a842079bae 0x82e12f82aa8413) (w 0x151a10dc25f0531 0x97c2b5422593da 0x87e10f85468463 0x20ba106c20d0a8d)) (q (w 0x97c1cc423f84be 0x78612f81e0848b 0x151a019c25f0065 0x97c045407d80fa) (w 0x96e6a885468117 0x151a072c0e50a8d 0x97c09a42619942 0x1de03b8546826b))))))) (q (q (q (q (q (q (w 0x151a0c2c1850a8d 0x5c047416d82da 0x5c0aa8868811f 0x97e00b803910ea) (w 0x19612f857d00c9 0x25544258041011d 0x5c12f857d0ec6 0x1f2c0b583748083)) (q (w 0x14f2047c017031e 0x4947458bdf00ae 0x1b9c355872113d6 0x14c066834507fa) (w 0x64c3d3886f1096 0x49c28983670afa 0x23c43b818f0f96 0x1fac436825f10fa))) (q (q (w 0xe400b88610022 0xe4020806510d6 0xec29e4011802e 0x25c057805a8077) (w 0x8a462581828083 0x1db407a40539b46 0x1b9c37089eb0dde 0x32c02f85ec80af)) (q (w 0xf1c067405f876e 0x1940f580ea80cb 0x10140d740658452 0x6a2032c065078a) (w 0xdac056408f8356 0xb8421d40978b42 0x2ea049c30d0126 0x7c71540ad815e)))) (q (q (q (w 0x7cc077401f8022 0x32e124822a8177 0x347c71680db03ed 0x33e00889bc819b) (w 0x25a206dc2591c59 0x7c0a9895500d6 0x30600880c081d7 0x47409b81151511)) (q (w 0x84c09f81710226 0xe44a689b70512 0x33c4ce8379003e 0x33e05d80eb12aa) (w 0x25e4018841d0045 0x1740ad818b0086 0x2940ac8c49196a 0x33c00280070016))) (q (q (w 0x3ac3b1801f06f2 0x24a003c23b12aa 0x21f400387631096 0x55443a804d0072) (w 0x44437886110c6 0x21b405d803910ee 0x7e11d800b8072 0x1c0a011c0111535)) (q (w 0x9c31580650912 0x7c0038155001a 0x10e026892e8063 0x176330862b02ad) (w 0x55405d80230062 0x7c003802701ba 0x4c0544031801a 0xc400a8883117e))))) (q (q (q (q (w 0x9c05d8011001a 0x560aa8007003e 0x7fc59c81390a7d 0x2da407c81730bea) (w 0x255c37089eb12c6 0x2da2018c6ef0dee 0x1b3414d8a01056e 0x26c41898021037e)) (q (w 0x2141ad835d0062 0x1eec2108a89010e 0x241447b897d1a92 0xcc029882b1222) (w 0x198431582890426 0x7c00380391302 0x8c29880bb02aa 0x260200acd75002a))) (q (q (w 0x55405d802300ba 0x8402280148043 0x861618c4a802b 0x1c0c0548013052d) (w 0x341c688251026 0x7c01380bb0022 0x540aa8763000e 0x2cc4f5802c8027)) (q (w 0x131425a838f0dce 0x8415a80bf079e 0x1d8c05d8293061a 0x5418d8817113a) (w 0x1c00f802702aa 0xa140df402d8022 0x76c53f82650536 0x26bc4ff83ce8063)))) (q (q (q (w 0x228443f80d301a2 0x28041e740458022 0x5f438e86b101ae 0x228409e887f008a) (w 0xff425440458022 0x139c598853b1676 0x25ec51c89eb0ea2 0x11401886cd0da6)) (q (w 0x141401f836506c6 0x11c01688b30b42 0x4f4450831b102e 0x22a445580c11146) (w 0x21fc40a88a5115a 0x2ec00380270022 0x7c0aa80150026 0x30c0598202805b))) (q (q (w 0x2fc26284b5071e 0x4411a82930042 0x224c44187630176 0x9c447831b1026) (w 0x157c4d2403f800e 0x11614484a70aba 0x284402ec21d0a75 0x1d4c22d845713d6)) (q (w 0x1962ea87550eb2 0x1c6c0e780d309cd 0x21c121829b12ae 0x1db4214805c810f) (w 0x21c100405d8e4e 0x159c0df805d12f6 0xda4032855d0ad2 0x168428282b106d6)))))) (q (q (q (q (q (w 0x221c144803f1132 0x2244449888f1112 0x18c400888111116 0x30a01fc0bb000e) (w 0x44483879508be 0x3522049c0070176 0x117c225878d00fe 0x2ec00880c308aa)) (q (w 0x2ec0498213000e 0x249c74087928127 0x2cc04e809311ee 0x2fc26284b5071e) (w 0x840408259036a 0x9c11a8293061a 0x4c01f8763000e 0xa2400f8155002a))) (q (q (w 0xd02049c0bb005a 0x118c22d84570e36 0x21ec02381310dde 0x3c8c47c8c0b06c2) (w 0x27648389370e9e 0x28e4280847d135d 0x5f422d86b103a6 0x1f1415180f90f92)) (q (w 0x15740eb868116da 0x129c01885a303aa 0x248c41e8047008a 0x7a2018c2890426) (w 0xc2418181ad03de 0x258c4d882b501a2 0x280434386ef068e 0xc436686d312f6)))) (q (q (q (w 0x2404544835b06ba 0x9c01c84171246 0x2ec1098289000e 0x154423188f28063) (w 0x2a4018804d06c2 0xa2400380270022 0x10a018c31b0176 0x84c0fd80311222)) (q (w 0xa24049831b013a 0xfc00380270176 0x55400a8013005a 0xe3c0594031803e) (w 0xa4c01080bf096a 0x3b405381bc8043 0x8449e83610a0a 0x3a0404487970e62))) (q (q (w 0x3d3c49888fb08ce 0xfc01888cf1212 0x9c05d8013005a 0x5543b18007003e) (w 0x26240614013802a 0x6d405f8021098a 0x202411a830d04b2 0x1ffc400804d0512)) (q (w 0x1fbc3f988030ff2 0x5400987ed0ff6 0x7c01380110ec6 0x4e05d8155000e) (w 0x2efc3e784ff0335 0x360c3bb876d01b2 0x79c11688b30c0e 0x9641c6824b0a86))))) (q (q (q (q (w 0x56013800d102e 0x209200fc2d7012d 0x8ec009402d8152 0x261c262803c8027) (w 0x2646d180df01ce 0x3340fb8e2d00fe 0x260448288a90512 0x4c05d80110c56)) (q (w 0xc6003884b004e 0x69a01ec24d0295 0x44c01084d7026e 0x82c0408171017e) (w 0x2ec01c8011046a 0x8600380270026 0x63408e8cc10f9d 0x4fc0b887870226))) (q (q (w 0x22cc00a88a1018a 0x21fc45688ab1146 0x4c05d80390022 0x2c0108007004e) (w 0x5601881550ec6 0x221c03c85050561 0x204c04f800d1a3e 0x2ec00888891132)) (q (w 0x8400380270026 0xc40aa87630016 0x1f7c01d853a807f 0x39641ce804b122e) (w 0x1bbc3b6808f0856 0x27ac37286e10d36 0x59c53183430d56 0x47409b8079056a)))) (q (q (q (w 0x27c00a8d1f1c5a 0xfc016800d0026 0x55401887630042 0x2ec003800b004e) (w 0x2c01380db0022 0x8ec00380bb0062 0x218c03887ea800f 0x2e00380390022)) (q (w 0x1c00880291ae9 0x92005c0230016 0x4443187eb025a 0x227a009c0070072) (w 0x1fd200ac0070022 0x2c00980150052 0x21a2005c0070022 0x13d2009c0070072))) (q (q (w 0x1cc4424021800e 0x16444424023800e 0x131438d810308f6 0x18472c89f90dde) (w 0xa24003801114c6 0xcec1198204804b 0x81c11080e115b2 0x28c12d816d048e)) (q (w 0x44050806b000a 0x1d8c0c240299bc6 0x1d8a016c1a30222 0x7040d281cd02da) (w 0x892018c219038e 0x7040a1847b1712 0xfe00388848077 0x59c390803b11b9)))))))) (q (q (q (q (q (q (q (w 0x39403c811d14c6 0x1c0088143044a 0xd841848a768077 0x1dc103811d056a) (w 0xec002825b048e 0xc402d802d007e 0x378c00a80070142 0x2c01080130052)) (q (w 0xa600386ac800b 0x1d403084ff13f1 0x61c262813b0ec6 0xc3c19c81c7039a) (w 0x378c00880af0432 0x3ba016c0070232 0x23ba018c04103ca 0x1c44288dd10f6))) (q (q (w 0xc4012818d0b1e 0xa400a8289005a 0x8400580131bc6 0x23a2002c007000a) (w 0x237a002c005000e 0x93a002c005000e 0xbc16d402184b6 0x1c0f0815d00f6)) (q (w 0xb610f8004804b 0x135c0b7808b0609 0x131c15c40318652 0x347c09d80248077) (w 0xb4425813503fa 0x7c2020c00b000e 0x2f7c497402b8056 0xac0b38bf913d6)))) (q (q (q (w 0x13bc08e84c50452 0xbc0b48d1f15ae 0x24140fb82db03fa 0x22a44478a430fb6) (w 0x44315802503c2 0xb40208005000e 0x46005884b06f2 0x357c10c81cd038d)) (q (w 0xa400280071ba2 0x9600580130022 0x8405180ff04c1 0x2c0cf803902e2) (w 0x8600281ed0026 0xa400880070159 0x35401d402b800a 0x35fc1a28b9d08c6))) (q (q (w 0x1e2c3d88057050e 0x2374473802300aa 0x23bc1b086310072 0x67c012802d0056) (w 0x1c00280110052 0xc40c68015007e 0xa401680130016 0x8e00388df000a)) (q (w 0x3e03e820d001d 0x4400580a10041 0x67c085800f0026 0x2c00980290022) (w 0x15c647400f800a 0x1f4c47788dd11ce 0x237c5318015007e 0x940158007001e))))) (q (q (q (q (w 0x14014819f0046 0xcf4002c00b1bc6 0x2e1bd8004800f 0x12007c22f0009) (w 0x5340024011829e 0x560a480048027 0x12010c1410009 0xe040024023828a)) (q (w 0xa60038216804b 0x12015c0070575 0xddc002402d84a2 0xc61958004805f) (w 0x1201cc2750009 0x303c002403b8312 0x1065cd8004807f 0x12021c2e30009))) (q (q (w 0x355c002404b97b2 0x1566b98004809b 0x1202bc2090009 0x86c002405b9d92) (w 0x1ae118800480c3 0x12038c23f0009 0x640024073848a 0x1de1c380048033)) (q (w 0x1203cc0bd0009 0xd2c00240498092 0x1f65cf800480f7 0x12003c0070479) (w 0x24002408183ba 0x2605d84f4800b 0x5da044c0bb19e1 0x2400c408b85fe)))) (q (q (q (w 0x94c31a40098112 0x23e0cb811e8113 0x24e39f81b9037d 0x1b4204bc0171535) (w 0x7e1448a37003e 0x41a005c00b0875 0x474377808112f6 0xc74071839f1c8a)) (q (w 0x13d2040c309064e 0x84045409982aa 0x3cc03781a1004a 0x3e40a380928043) (w 0x27740f782d701f6 0x7540f486d1146e 0x20401983050f76 0x11c41589110c62))) (q (q (w 0x1d6c01380610e06 0x96494828901ce 0x115c3dd84c70001 0x241401983e1092e) (w 0x168400f8575125a 0x1ccc3ad8025125e 0x20ac31882f101ce 0x184381800d11ee)) (q (w 0x64948289004e 0x2c01983cb0041 0x212c030801700a6 0x2e27a8da30012) (w 0x2efc26286070c69 0x27ac4828505092e 0x24bc37886f71422 0x7240f4401f9252)))))) (q (q (q (q (q (w 0x26c4184830505f6 0x1e4c0058929003e 0x198404b80010106 0x346d188f70132) (w 0x18ac00480610e06 0x8ec27a884b004e 0x66ba837909ea 0x93a005c51307e5)) (q (w 0x9c004811300c2 0x7e00084f51096 0x7c00a8023049d 0x427a884b004e) (w 0xb6468f400186f2 0x240068071036a 0x400c401f82b2 0xa1c02f87828043))) (q (q (w 0x962e1800904fa 0x2552013c02119e1 0x5d40264033815a 0x78c0bc806300d2) (w 0x4c10c825d003a 0x1361df811e803b 0x58a029c155004d 0x64676405f8002)) (q (w 0x1f407840618002 0x32f2031c4ff0a0e 0x27e41ac837305fe 0xa2467986c100c6) (w 0x2fc26284d300c2 0x2400c8235062a 0x14c3b182a5000a 0x400c89550002)))) (q (q (q (w 0x1a42e2805e80d3 0x12d4111405f804e 0x42406482930566 0x415283550b8a) (w 0x254c10c854480d3 0x172401dc40f0076 0x9c006800100be 0x112c176825680df)) (q (w 0x8a41ed809b080a 0x8640d98103001e 0x1d8c038c00d0002 0x9c11d802700de) (w 0x8a408d812080df 0x1fc3c9807d838a 0x18bc18585391cc6 0x6407485c90012))) (q (q (w 0x1fc03e40818002 0x247318a450f06 0x22e2e480010032 0x2bbc39984290161) (w 0x6044f1805112ae 0x1f458440938512 0x400c800900fe 0x24c436407d8b92)) (q (w 0x21bc045831300fa 0x3a43608081101a 0xa2400080191a12 0x1c133407f8012) (w 0x90c4bd892d0d92 0x38c377855d025e 0x25e144839f0da2 0x266082849710d9))))) (q (q (q (q (w 0x144399875b012e 0x2034437887300fa 0x342407480fb01fa 0x17c00c807f0992) (w 0xa24013857d00de 0x240308001000a 0x14600080191a0e 0x15b417c81bb0055)) (q (w 0x1b6439f83e103ea 0x73c560892d0256 0x255c36e8a6102fa 0x2e4441586ef0dea) (w 0x407e862f0616 0xae2d080090512 0x2ca41b484e10b51 0x8442ad8569037e))) (q (q (w 0x5f40e78045125a 0x255c4bd877714c2 0x1fe2d086ef0dea 0x194043856700b9) (w 0x21b40df85050126 0xe74189831106d6 0xa24000807f073e 0x21bc40685a10012)) (q (w 0x1184285858280ff 0x74c041817b06d2 0x2dc53680c70e1a 0x156c2ae85690172) (w 0x2b0449682150ace 0x1ddc5088a61008a 0x1bc437a897b0e36 0x1684144839f0dde)))) (q (q (q (w 0x24b2049c0f901f6 0x1d143a885870ab6 0x31c02286cd12f6 0x3e404983130622) (w 0x21bc439807f01f6 0x1b042d0802b101a 0x644e38d0901d2 0x14468380090002)) (q (w 0x400c8061000a 0xae037863100be 0x31ca022c7ad1c89 0x402182a90f5a) (w 0x32c2008df680a3 0x3c13e807b007a 0x17140ef80810e06 0x11b422181610c5e))) (q (q (w 0x3f41858e631e0a 0x400c800901d2 0x10c1548044807b 0x3c14221803d0ec6) (w 0x18bc07e830b1cc6 0x6407485c50012 0x182c04a403d8002 0x21b424887610a0a)) (q (w 0xa04012836915de 0x18c4004808b0736 0x64437880d0ba2 0x1ac4508857d0002) (w 0x6044ab87270dde 0x8a401b404580fa 0x1294184820f074e 0x9403e8009008a))))))) (q (q (q (q (q (q (w 0xde00080190232 0x1c01485051885 0x1b244bd826710da 0xe7c09782430dde) (w 0x5443ba880d01c6 0xdc07d809910de 0x1f401281510e66 0x342408c80090afa)) (q (w 0xf443786c101d2 0xac030805f00de 0x1e00080270032 0x400c844300a1) (w 0x2c443640258b8a 0x3b0c1898aef0053 0xde437880d1cc6 0x203409780b90051))) (q (q (w 0xc4c063402990de 0xdbc071806d05ae 0xdc07d80f90052 0x2c2408782870e66) (w 0x74421080251e0a 0x21bc003876310ea 0x3a4360803d101a 0x1bc02f80091a12)) (q (w 0x6408c80610056 0x646838001004e 0x400c89550002 0xa60ac806a800f) (w 0xae0048013001a 0x2ce408e81130051 0x1b042628cf300c6 0x15c23d802b017e)))) (q (q (q (w 0x6400482350526 0xa6000823b0ec6 0x4c006815900e5 0x1c02980010012) (w 0x1342d4402b804e 0x342467980f70a0a 0x1b0402989c70052 0x6467a82890056)) (q (w 0x401380070476 0xde317800900c2 0x14140c682410b51 0xa46848cf30266) (w 0xac3608053138e 0x8ec00c8cf50512 0x1840008027000e 0x644aa80370012))) (q (q (w 0x5c67840078002 0x2fa015c0070053 0xc8c149843906ae 0x1d8c2e2802f06e6) (w 0x400380ef0b92 0xde015800704e2 0x2d7201ec4af088d 0x11ec0818227098a)) (q (w 0x23dc0628f05007a 0x18bc03885a10ffe 0x34240748cf519e6 0xdc00b800903f2) (w 0x40aa87630476 0x95201ec0070056 0x2f82022c0170246 0x136282817d00b2))))) (q (q (q (q (w 0x11fc22b83fd09c9 0x14638984c70546 0x2d2459c849508fd 0x21405c871300a2) (w 0x13407c806702fe 0x3142828f05008a 0x21bc40680010012 0x21ac43680170b42)) (q (w 0x21f443a887700e2 0x1d8c01e87eb0f4e 0x5c318823b02aa 0xde01b802b000e) (w 0x1724000800d0075 0x5c01b89548077 0x5540144037800e 0xc5465e4029800e))) (q (q (w 0xbe154802f046a 0x4009801f0039 0x18bc25881328027 0x8ec0048017032a) (w 0xaa401780130056 0x1c0008037031e 0x4e08680290ec6 0x314002823b10d1)) (q (w 0xbc43e81950f06 0x21b4096886b0012 0x255400b8001031e 0xdc01481f90ec6) (w 0x1e0098007002e 0x24403b85b10645 0x1c0008003009e 0x761e380888027)))) (q (q (q (w 0x7e0008383000d 0x2552014c001061d 0x2d401d402b803e 0x64015402f8002) (w 0x146403a402b8002 0x410c80290396 0x135c0094029800e 0x4e00380010362)) (q (w 0x1d54231808f130d 0x1b0445485050512 0x140048d090c5e 0x8e201bc0070002) (w 0x1d54231845f06da 0x1b0443185050512 0xac67980371a12 0x181c00280130012))) (q (q (w 0x277c2b183c50c6a 0x172402d8035066e 0x7404684070006 0x1c678800109ae) (w 0x27741798a448007 0xe00189548027 0x660cf80010032 0x1a00ec0010251)) (q (w 0x135c05f402b832e 0x1f6a01ac0070002 0x3424317800b0056 0xa244e38cf30266) (w 0x33b40048001000a 0x2e00c801f006a 0x3c1404182f50025 0xd5420087ad04fa)))))) (q (q (q (q (q (w 0x18bc7228cf10b8a 0x1c53482a919da 0x2c00080430012 0x3ada005c0190ec6) (w 0x1740df897b010e 0xda41b585670ad2 0x14142d085a900ca 0x21dc01a828910fa)) (q (w 0x21bc40686310002 0x4e439800910d6 0x1c000806902bd 0x76c2b0402b8032) (w 0x138c1b4812b0afe 0x126c249865909ce 0x158c24b82a7043a 0x1ccc39c877508ba))) (q (q (w 0x179c02383d30e46 0x203c055810f0036 0x31243c184210b72 0x1714012808d06aa) (w 0xaa4639823710d2 0x141426b801d14d2 0x10c009802b10fa 0x21d4435876310e6)) (q (w 0x2034437886310da 0x404004801f0016 0x43188019000e 0x2e01089551a0e) (w 0x4e0058191000d 0x4ca00cc03512a9 0x5940018019003e 0xe4aa80090026)))) (q (q (q (w 0xe001823b19e1 0x289402481170385 0x1e418080150046 0x40058003005a) (w 0x7647a34003800e 0x47413e85d70eb6 0x1634018804b00aa 0xb7c020803f0b3e)) (q (w 0x67c2c780050052 0x339c00080ef002e 0x1c001819d0012 0x2c01981e48017) (w 0x407780170012 0xc00381930006 0x5c11d80188017 0x1a005c0030016))) (q (q (w 0x6da009c003033a 0x3c03981b30022 0xbc2a280010012 0x9c00680010432) (w 0x33cc22f8f048013 0x16842b1860716c2 0x144ef86b51a12 0xcd4009800b002e)) (q (w 0x40aa81f9000e 0x245318003004e 0xc00b89550016 0x8ec00380030332) (w 0xe1dd8001804e 0x219a002c3b90001 0x14315862f0072 0x446380010006))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h39 h59 h75 h80 h95 h107 h112 h115 h125 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3976,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z999 82),(R Z1874 u39 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z303,Z4051,Z303,Z303⟩,Z1187,(R u107 Z2091 107),Z3328⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2330,Z3637⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1536,Z2707,Z3900⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z1905,Z3016⟩,⟨⟨Z342,Z4069,Z342,Z342⟩,Z1218,(R u98 Z2145 98),Z3432⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,Z1426,Z2375,Z3739⟩,⟨(R (R u80 Z826 80) u112 112),Z1643,Z2755,Z3919⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4017,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1088 18),Z1990,Z3111⟩,⟨⟨Z398,Z4089,Z398,Z398⟩,Z1265,(R (R u107 (R Z2221 u75 75) 107) u123 123),Z3496⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2461 u16 16) u64 64),Z3800⟩,⟨(R u82 Z901 82),(R u98 Z1731 98),Z2805,Z3937⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1132,(R Z2033 u39 39),Z3222⟩,⟨⟨(R Z455 u75 75),(R Z4106 u39 39),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u82 Z1319 82),Z2285,Z3589⟩,⟨Z681,Z1504,(R Z2617 u55 55),Z3849⟩,⟨Z949,(R u34 Z1811 34),Z2897,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),Z1882,Z2966⟩,⟨⟨(R Z323 u39 39),(R Z4056 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1191,(R u107 Z2103 107),Z3339⟩,⟨⟨(R Z587 u16 16),(R Z4137 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1394,Z2339,Z3661⟩,⟨(R (R Z776 u75 75) u95 95),Z1542,(R (R Z2724 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u34 Z1922 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z346,(R Z4073 u115 115),Z346,Z346⟩,Z1225,(R u98 Z2154 98),Z3452⟩,⟨⟨Z630,(R Z4154 u115 115),Z630,Z630⟩,Z1430,(R Z2379 u112 112),Z3759⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1654 u95 95) u128 128),Z2781,Z3924⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4021,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1103 82),Z2005,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,Z2241,Z3524⟩,⟨Z658,Z1478,(R Z2538 u115 115),Z3808⟩,⟨(R u82 Z907 82),(R u98 Z1737 98),(R u127 Z2846 127),Z3943⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4038 u39 39),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2043,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z471,(R Z4110 u39 39),Z471,Z471⟩,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨(R Z695 u16 16),Z1513,Z2654,Z3866⟩,⟨(R Z966 u115 115),(R u98 Z1827 98),(R Z2907 u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3985,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1027,Z1893,Z2994⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,Z1202,Z2117,Z3375⟩,⟨⟨(R u80 Z604 80),(R Z4141 u115 115),(R u80 Z604 80),(R u80 Z604 80)⟩,Z1406,Z2344,Z3703⟩,⟨(R u80 Z808 80),Z1548,Z2738,Z3911⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4009,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1072,(R u98 Z1937 98),Z3071⟩,⟨⟨Z350,Z4077,Z350,Z350⟩,Z1229,(R u98 Z2163 98),Z3462⟩,⟨⟨Z634,Z4158,Z634,Z634⟩,Z1437,(R u127 Z2424 127),Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),Z2788,(R Z3928 u39 39)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2009,Z3177⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,(R u107 Z2253 107),Z3540⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u82 Z914 82),(R u98 (R Z1745 u66 66) 98),Z2859,Z3947⟩⟩,⟨⟨⟨Z281,Z4043,Z281,Z281⟩,Z1168,Z2056,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z498,(R Z4124 u112 112),Z498,Z498⟩,Z1341,Z2311,Z3615⟩,⟨(R u80 Z709 80),Z1527,Z2691,Z3875⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),Z2912,Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z1051,Z1900,Z3003⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,Z1213,(R u34 Z2128 34),Z3399⟩,⟨⟨Z611,Z4146,Z611,Z611⟩,Z1421,Z2363,Z3729⟩,⟨(R u80 Z815 80),(R (R Z1628 u31 31) u64 64),(R Z2750 u125 125),Z3915⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R u59 Z3080 59)⟩,⟨⟨(R Z377 u16 16),Z4083,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1259,(R u107 Z2207 107),Z3488⟩,⟨⟨Z647,Z4162,Z647,Z647⟩,Z1441,Z2446,Z3792⟩,⟨(R u18 Z890 18),(R u98 (R u65 Z1694 65) 98),Z2795,Z3933⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),Z2026,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),Z2265,Z3560⟩,⟨Z668,Z1500,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z935,(R u107 Z1781 107),(R (R Z2884 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z293,Z4047,Z293,Z293⟩,(R Z1180 u95 95),(R Z2063 u112 112),Z3321⟩,⟨⟨Z513,Z4128,Z513,Z513⟩,(R Z1362 u31 31),(R Z2326 u125 125),Z3619⟩,⟨Z724,Z1532,(R Z2696 u115 115),Z3895⟩,⟨(R u18 Z984 18),Z1850,Z2947,(R Z3972 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3977,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R Z1875 u39 39),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z308,Z4052,Z308,Z308⟩,Z1188,(R u107 Z2093 107),Z3331⟩,⟨⟨Z574,(R Z4134 u112 112),Z574,Z574⟩,(R (R Z1391 u75 75) u123 123),Z2331,Z3639⟩,⟨(R u80 Z752 80),Z1539,Z2710,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1059,(R u34 Z1906 34),Z3017⟩,⟨⟨Z343,(R Z4070 u112 112),Z343,Z343⟩,Z1222,(R u98 Z2148 98),Z3434⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,Z1427,(R Z2376 u112 112),Z3741⟩,⟨(R (R u80 Z827 80) u112 112),(R u80 Z1644 80),Z2756,Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),Z1996,Z3112⟩,⟨⟨(R u80 Z399 80),Z4090,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1268,(R (R u107 (R Z2222 u75 75) 107) u123 123),Z3498⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,(R (R Z1470 u31 31) u61 61),Z2488,Z3801⟩,⟨(R u82 Z902 82),(R u98 Z1732 98),(R u127 Z2834 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4035,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1150 u31 31),(R Z2034 u39 39),Z3223⟩,⟨⟨Z459,(R Z4107 u39 39),Z459,Z459⟩,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨(R Z692 u16 16),Z1507,Z2647,Z3854⟩,⟨Z951,(R u34 Z1813 34),Z2898,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1011 82),Z1886,Z2989⟩,⟨⟨Z328,Z4057,Z328,Z328⟩,Z1192,(R u107 Z2106 107),Z3341⟩,⟨⟨(R Z588 u16 16),(R Z4138 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1400,Z2341,Z3690⟩,⟨(R u80 Z804 80),Z1545,(R (R Z2726 u55 55) u61 61),(R Z3906 u39 39)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4005 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u34 Z1924 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z347,Z4074,Z347,Z347⟩,Z1226,(R u98 Z2157 98),Z3456⟩,⟨⟨Z631,(R Z4155 u115 115),Z631,Z631⟩,Z1432,(R Z2381 u112 112),Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),Z1659,Z2782,Z3925⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4022 u39 39),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1107 82),Z2006,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4094,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,Z2242,Z3536⟩,⟨Z659,Z1479,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨(R u82 Z909 82),(R u98 Z1739 98),(R u127 Z2847 127),Z3944⟩⟩,⟨⟨⟨Z275,Z4040,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),Z2044,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z475,(R Z4111 u39 39),Z475,Z475⟩,(R u82 Z1331 82),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨(R u80 Z700 80),Z1515,Z2664,Z3868⟩,⟨(R Z967 u115 115),(R u98 Z1828 98),(R Z2909 u128 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z1894,Z2995⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,Z1210,(R u34 Z2119 34),Z3380⟩,⟨⟨Z607,(R Z4142 u115 115),Z607,Z607⟩,Z1411,Z2345,Z3706⟩,⟨(R u80 Z809 80),Z1551,Z2739,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4010,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1074,(R u98 Z1938 98),(R u59 Z3074 59)⟩,⟨⟨Z351,Z4078,Z351,Z351⟩,Z1231,(R u107 Z2197 107),Z3464⟩,⟨⟨Z643,Z4159,Z643,Z643⟩,Z1438,(R u127 (R u107 Z2425 107) 127),Z3764⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),Z2789,Z3930⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4027,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),Z2010,Z3197⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),(R u107 Z2257 107),Z3542⟩,⟨Z665,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),Z1746,(R (R Z2880 u55 55) u64 64),(R Z3949 u39 39)⟩⟩,⟨⟨⟨Z287,(R Z4044 u115 115),Z287,Z287⟩,(R Z1176 u95 95),(R Z2059 u112 112),Z3317⟩,⟨⟨(R Z509 u66 66),Z4125,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u59 Z1350 59),(R Z2323 u125 125),Z3616⟩,⟨(R u80 Z711 80),Z1528,Z2692,Z3878⟩,⟨(R u18 Z973 18),(R u98 Z1839 98),(R u59 Z2916 59),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1052,Z1901,Z3004⟩,⟨⟨Z336,Z4065,Z336,Z336⟩,Z1215,(R u34 Z2131 34),Z3417⟩,⟨⟨(R Z615 u75 75),Z4147,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1423,Z2364,Z3733⟩,⟨(R u80 Z817 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2751 u125 125),Z3916⟩⟩,⟨⟨⟨Z177,Z4014,Z177,Z177⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R u59 Z3081 59)⟩,⟨⟨(R Z378 u16 16),Z4084,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1260,(R (R u107 Z2217 107) u123 123),Z3489⟩,⟨⟨Z648,Z4163,Z648,Z648⟩,Z1446,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3793⟩,⟨(R u18 Z891 18),(R u98 (R u65 Z1695 65) 98),Z2799,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),Z2028,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),Z2269,Z3561⟩,⟨Z669,Z1501,(R u59 Z2596 59),Z3832⟩,⟨Z936,(R u107 Z1790 107),Z2889,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4048,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1181 u95 95),Z2064,Z3323⟩,⟨⟨Z517,Z4129,Z517,Z517⟩,Z1369,(R Z2327 u125 125),Z3620⟩,⟨Z735,Z1533,(R Z2697 u115 115),Z3896⟩,⟨(R u18 Z985 18),Z1852,Z2948,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z1880,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z314,(R Z4053 u39 39),Z314,Z314⟩,Z1189,Z2100,Z3335⟩,⟨⟨Z575,(R (R Z4135 u112 112) u115 115),Z575,Z575⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2332,Z3641⟩,⟨(R u80 Z754 80),Z1540,(R (R Z2721 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4000 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u34 Z1917 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z344,Z4071,Z344,Z344⟩,Z1223,(R u98 Z2151 98),Z3439⟩,⟨⟨Z625,Z4152,Z625,Z625⟩,Z1428,(R Z2377 u112 112),Z3756⟩,⟨(R (R u80 Z828 80) u112 112),(R u80 Z1646 80),Z2757,Z3921⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4019,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1094 18),Z1997,Z3113⟩,⟨⟨Z402,(R Z4091 u115 115),Z402,Z402⟩,Z1271,Z2223,Z3505⟩,⟨Z656,(R (R Z1471 u31 31) u61 61),Z2512,Z3803⟩,⟨(R u82 Z903 82),(R u98 Z1735 98),(R u127 Z2840 127),Z3939⟩⟩,⟨⟨⟨Z244,Z4036,Z244,Z244⟩,(R (R Z1151 u31 31) u55 55),Z2040,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z460,(R (R Z4108 u39 39) u115 115),Z460,Z460⟩,(R u82 Z1323 82),(R Z2298 u47 47),Z3594⟩,⟨(R Z693 u16 16),Z1509,Z2652,Z3860⟩,⟨Z960,(R u34 Z1814 34),Z2904,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,Z1887,Z2990⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,Z1197,Z2109,Z3352⟩,⟨⟨(R Z591 u16 16),(R Z4139 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1401,Z2342,Z3696⟩,⟨(R u80 Z805 80),Z1546,Z2730,Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4006 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1070,(R u98 Z1932 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z348,Z4075,Z348,Z348⟩,Z1227,(R u98 Z2158 98),Z3458⟩,⟨⟨Z632,(R Z4156 u115 115),Z632,Z632⟩,Z1433,(R u127 (R u107 Z2420 107) 127),Z3761⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),Z2783,Z3926⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2007,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z415 1),Z4095,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1280,(R Z2247 u43 43),Z3538⟩,⟨Z660,Z1490,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u82 Z910 82),(R u98 Z1740 98),(R u127 Z2852 127),Z3945⟩⟩,⟨⟨⟨Z276,(R Z4041 u112 112),Z276,Z276⟩,Z1156,Z2047,(R Z3229 u128 128)⟩,⟨⟨(R Z483 u2 2),(R Z4112 u39 39),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),Z2307,Z3613⟩,⟨(R u80 Z701 80),Z1516,Z2671,Z3873⟩,⟨(R Z969 u115 115),(R u98 Z1829 98),(R Z2910 u128 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3987,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1898,Z2997⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,Z1211,(R u34 Z2125 34),Z3382⟩,⟨⟨(R u80 Z608 80),Z4144,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1413,Z2361,Z3725⟩,⟨(R u80 Z811 80),Z1552,(R Z2747 u125 125),Z3913⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4011,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1075,(R u98 Z1942 98),(R u59 Z3075 59)⟩,⟨⟨Z353,(R Z4079 u39 39),Z353,Z353⟩,Z1235,(R u107 Z2198 107),Z3465⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,Z1439,(R u127 (R u107 Z2427 107) 127),Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1689 65) 98),Z2793,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4028 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2011,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4099,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),(R u107 Z2258 107),Z3543⟩,⟨Z666,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z917,(R (R Z1768 u39 39) u43 43),(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,(R Z1177 u95 95),(R Z2061 u112 112),Z3318⟩,⟨⟨(R Z510 u66 66),Z4126,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u59 Z1351 59),Z2324,Z3617⟩,⟨(R u80 Z713 80),Z1529,Z2693,Z3879⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R u59 Z2928 59),(R Z3969 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3993 u39 39),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1053,Z1903,Z3013⟩,⟨⟨Z340,Z4066,Z340,Z340⟩,Z1216,(R u34 Z2132 34),Z3422⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1424,Z2365,Z3735⟩,⟨(R u80 Z820 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2752 u125 125),Z3917⟩⟩,⟨⟨⟨Z184,Z4015,Z184,Z184⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z3091⟩,⟨⟨(R u80 Z388 80),(R Z4085 u112 112),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1262,(R (R u107 (R Z2219 u75 75) 107) u123 123),Z3493⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1447,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3794⟩,⟨(R u18 Z894 18),(R u34 Z1723 34),Z2802,Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,Z2029,Z3220⟩,⟨⟨(R u65 Z450 65),(R Z4104 u39 39),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),(R Z2275 u112 112),Z3572⟩,⟨Z670,Z1502,(R u59 Z2603 59),Z3842⟩,⟨Z941,(R Z1795 u115 115),Z2891,Z3956⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4049,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1182,Z2071,Z3325⟩,⟨⟨Z518,Z4130,Z518,Z518⟩,(R (R Z1388 u75 75) u95 95),(R Z2328 u125 125),Z3632⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1534,Z2700,Z3897⟩,⟨(R u82 Z997 82),Z1860,Z2958,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z1881,Z2965⟩,⟨⟨Z317,Z4055,Z317,Z317⟩,Z1190,(R u107 Z2102 107),Z3337⟩,⟨⟨Z581,(R Z4136 u112 112),Z581,Z581⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2333,Z3644⟩,⟨(R u80 Z759 80),Z1541,(R (R Z2722 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R u34 Z1918 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z345,Z4072,Z345,Z345⟩,Z1224,(R u98 Z2152 98),Z3446⟩,⟨⟨Z628,(R Z4153 u115 115),Z628,Z628⟩,Z1429,(R Z2378 u112 112),Z3758⟩,⟨(R (R u80 Z829 80) u112 112),(R u80 Z1649 80),Z2776,Z3923⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,(R u18 Z1095 18),Z2003,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z406,(R Z4092 u115 115),Z406,Z406⟩,Z1273,Z2236,Z3521⟩,⟨Z657,(R (R Z1473 u31 31) u61 61),(R Z2537 u115 115),Z3806⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),(R u127 Z2841 127),Z3940⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4037,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1153 u31 31) u55 55),Z2041,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z463,(R Z4109 u39 39),Z463,Z463⟩,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨(R Z694 u16 16),Z1510,Z2653,Z3861⟩,⟨(R Z965 u115 115),(R u98 Z1826 98),(R Z2906 u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,Z1892,Z2992⟩,⟨⟨Z330,(R Z4059 u115 115),Z330,Z330⟩,Z1200,Z2115,Z3357⟩,⟨⟨(R u80 Z603 80),(R Z4140 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1404,Z2343,Z3697⟩,⟨(R u80 Z806 80),Z1547,Z2733,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,(R u98 Z1936 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z349,Z4076,Z349,Z349⟩,Z1228,(R u98 Z2160 98),Z3460⟩,⟨⟨Z633,(R Z4157 u115 115),Z633,Z633⟩,Z1436,(R u127 Z2422 127),Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),Z2787,Z3927⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4025 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2008,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,(R u107 Z2252 107),Z3539⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 Z912 82),(R u98 Z1742 98),(R Z2855 u115 115),Z3946⟩⟩,⟨⟨⟨Z277,Z4042,Z277,Z277⟩,Z1167,Z2053,(R u127 Z3260 127)⟩,⟨⟨Z486,(R Z4113 u39 39),Z486,Z486⟩,Z1337,Z2309,Z3614⟩,⟨Z707,Z1525,Z2690,Z3874⟩,⟨Z970,(R u98 Z1836 98),(R Z2911 u128 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3988,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1048,Z1899,Z2998⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1212,(R u34 Z2126 34),Z3397⟩,⟨⟨(R u80 Z610 80),Z4145,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1418,Z2362,Z3726⟩,⟨(R u80 Z814 80),Z1606,(R Z2748 u125 125),Z3914⟩⟩,⟨⟨⟨Z172,Z4012,Z172,Z172⟩,Z1076,(R u98 Z1943 98),(R u59 Z3079 59)⟩,⟨⟨Z356,(R Z4080 u39 39),Z356,Z356⟩,Z1254,(R u107 Z2201 107),Z3467⟩,⟨⟨Z646,Z4161,Z646,Z646⟩,Z1440,(R u127 Z2428 127),Z3784⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1692 65) 98),Z2794,Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2025,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4100,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R u107 Z2259 107),Z3553⟩,⟨Z667,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z924,(R u107 Z1777 107),(R (R Z2883 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z289,Z4046,Z289,Z289⟩,(R Z1179 u95 95),(R Z2062 u112 112),Z3319⟩,⟨⟨(R Z511 u66 66),(R Z4127 u115 115),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u59 Z1361 59),(R Z2325 u125 125),Z3618⟩,⟨Z722,Z1530,(R Z2695 u115 115),Z3881⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2946,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3994 u39 39),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,Z1904,Z3015⟩,⟨⟨Z341,(R Z4067 u39 39),Z341,Z341⟩,Z1217,(R u34 Z2137 34),Z3427⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,Z1425,Z2374,Z3738⟩,⟨(R (R u80 Z825 80) u112 112),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2753,Z3918⟩⟩,⟨⟨⟨Z186,Z4016,Z186,Z186⟩,(R u18 Z1087 18),Z1955,(R Z3097 u64 64)⟩,⟨⟨(R u80 Z396 80),(R Z4086 u112 112),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1264,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3495⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,Z1455,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),Z2804,Z3936⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,Z2031,Z3221⟩,⟨⟨(R u65 Z452 65),(R (R Z4105 u39 39) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2276,Z3582⟩,⟨Z680,Z1503,(R u59 Z2609 59),Z3848⟩,⟨Z948,(R u34 Z1810 34),Z2892,Z3957⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,Z1185,(R Z2088 u43 43),Z3327⟩,⟨⟨(R Z536 u43 43),Z4131,(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1389 u95 95) u123 123),Z2329,Z3633⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1535,Z2706,Z3899⟩,⟨(R u82 Z998 82),Z1872,(R (R Z2959 u123 123) u125 125),(R Z3975 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
