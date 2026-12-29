import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 16241279072) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 97318524510375) (lf 14564368595) (lf 3195205)) (node (lf 10182981059645284720658) (lf 101167352037526) (lf 121510733455517) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 630857) (lf 129207784521898) (lf 128653330300956)) (node (lf 11745435815) (lf 14027432139) (lf 3260675) (lf 12482797626))) (node (node (node (lf 900812294652559497) (lf 15436054630) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879702697) (lf 119311441748167) (lf 3359063)) (node (lf 118208171548823) (lf 94298575369917379513745432) (lf 133056343867619) (lf 85771570872336)) (node (lf 10738720922) (lf 127007486189767) (lf 15906709681) (lf 126454441230366)) (node (lf 7046766601) (lf 114363102478534) (lf 3424537) (lf 786496))) (node (node (lf 94568470151309) (lf 102266796671155) (lf 66526963769429) (lf 3490145)) (node (lf 119307817394313) (lf 102816351084699) (lf 6913024071) (lf 9664692240)) (node (lf 53328528777233) (lf 7047159881) (lf 133605898215603) (lf 983075)) (node (lf 129204361732267) (lf 14027399313) (lf 3309861) (lf 1015875))) (node (node (lf 792721505079361672) (lf 16443154611) (lf 120960977617098) (lf 3342701)) (node (lf 50031738740763) (lf 68723570810909) (lf 15638257833) (lf 10201530392)) (node (lf 811043) (lf 129206509478091) (lf 66528305946681) (lf 11677958190)) (node (lf 11879686315) (lf 133605361377491) (lf 3506487) (lf 128657222615126)))) (node (node (node (node (lf 1368215) (lf 15436914790) (lf 1368215) (lf 1368215)) (lf 11812593834) (lf 14832836821) (lf 3342661)) (node (lf 117110136348821) (lf 66524279136309) (lf 121510666272924) (lf 3506553)) (node (lf 121506840682651) (lf 1745097) (lf 13429720636300764741676) (lf 10603487262)) (node (lf 15503532199) (lf 14832771277) (lf 3350935) (lf 12483035194))) (node (node (node (lf 352267) (lf 16241328242) (lf 352267) (lf 352267)) (lf 1466419) (lf 972895731106496662) (lf 3539287)) (node (lf 12282224791) (lf 101716906541208) (lf 893029) (lf 102264245534736)) (node (lf 18144022470681) (lf 15503794375) (lf 1908945) (lf 10604216350)) (node (lf 12416589993) (lf 1712209) (lf 3391773) (lf 15704342592))) (node (node (lf 5301854225) (lf 3825639475) (lf 66526426767385) (lf 3228003)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 128108608413863) (lf 100065759117336)) (node (lf 53330676293657) (lf 15638012103) (lf 1099011914909499570) (lf 11677466670)) (node (lf 1053944579064430763) (lf 63227757764691) (lf 3244331) (lf 13825253454))) (node (node (lf 936845490254913672) (lf 12685058197) (lf 1810525) (lf 3285391)) (node (lf 85232590957988797898440714) (lf 103915929829532) (lf 7315742795) (lf 95667980976156)) (node (lf 1417385) (lf 128656686547147) (lf 1693419987324829752) (lf 113261912113206)) (node (lf 15906250925) (lf 133055538446547) (lf 3391803) (lf 14630518874)))) (node (node (node (node (lf 22541666230281) (lf 16242221170) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3162443)) (node (lf 47830836387863) (lf 66524279136297) (lf 1585320401323098144) (lf 3375485)) (node (lf 8117414157133615939732) (lf 1876181) (lf 876647) (lf 10603724830)) (node (lf 15503646887) (lf 5436465227) (lf 3383707) (lf 128655343566906))) (node (node (lf 5033517067) (lf 63225610002451) (lf 1777753) (lf 3490139)) (node (lf 1253401) (lf 32439015923739) (lf 1941733) (lf 117657408552976)) (node (lf 35736342749209) (lf 15503909063) (lf 129757943038128) (lf 524323)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 3408159) (lf 13825065027))) (node (node (lf 5301985311) (lf 3825639445) (lf 119311374549144) (lf 3211625)) (node (lf 17044376608779) (lf 35738222026781) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 66528306159701) (lf 119858445107246)) (node (lf 3288703019) (lf 63227757748243) (lf 3162419) (lf 133054732320846))) (node (node (lf 5570207763) (lf 1396146674501828646) (lf 53332555816989) (lf 3359091)) (node (lf 120409073901723) (lf 1441187618913452064) (lf 13355929156955920744490) (lf 10469531676)) (node (lf 1876141) (lf 5436448843) (lf 1711436585663037532) (lf 12214640694)) (node (lf 26941189349415) (lf 7852433491) (lf 3350935) (lf 128657491050586)))) (node (node (node (node (lf 11342585993) (lf 1876092) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 1540279456911474758) (lf 3162451)) (node (lf 47832446984211) (lf 35737953443865) (lf 106993846205060452603936802) (lf 3506557)) (node (lf 2080595991) (lf 56630687899719) (lf 843823) (lf 119857371365406)) (node (lf 3825606697) (lf 647243) (lf 3178773) (lf 548928))) (node (node (lf 42333143965709) (lf 102816619602099) (lf 66526963769431) (lf 3375457)) (node (lf 84628054144109948558278664) (lf 11584825526706189451290) (lf 57731273482279) (lf 126453501706256)) (node (lf 53330676293663) (lf 4899528713) (lf 1666395641519816754) (lf 786467)) (node (lf 58827831894059) (lf 14027448521) (lf 3178789) (lf 15435874371))) (node (node (lf 82209907429036952849055752) (lf 7852171285) (lf 1558296054712647706) (lf 3359083)) (node (lf 32437673615379) (lf 68723570860061) (lf 66527500755017) (lf 15369175064)) (node (lf 88521156264080) (lf 58829979639883) (lf 112434528969722038816768052) (lf 126455514972206)) (node (lf 4094042157) (lf 102158438020455122562727954) (lf 3326259) (lf 14362083414))) (node (node (lf 3422773267) (lf 101717107957911) (lf 68725987057749) (lf 3539315)) (node (lf 119859250970779) (lf 581699) (lf 129207851638955) (lf 10469769244)) (node (lf 30239724216359) (lf 7315529805) (lf 3162371) (lf 133053121708086)) (node (lf 401455) (lf 5973385237) (lf 3506497) (lf 827488))))) (node (node (node (node (node (lf 1237129) (lf 983136) (lf 1237129) (lf 1237129)) (lf 96768768688294) (lf 14832804051) (lf 3227973)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 121510733389981) (lf 3408249)) (node (lf 85837127663781805736280076) (lf 696397) (lf 1941613) (lf 133051376877596)) (node (lf 127005338443943) (lf 14832738507) (lf 3285391) (lf 113262180548666))) (node (node (node (lf 106507) (lf 133056611369066) (lf 106507) (lf 106507)) (lf 11879702673) (lf 119311441748119) (lf 3408215)) (node (lf 12282175639) (lf 101717107974297) (lf 133056612303075) (lf 86871082516496)) (node (lf 10738720918) (lf 13893181639) (lf 1941713) (lf 128653464518686)) (node (lf 11879653543) (lf 13960339658) (lf 3490073) (lf 827456))) (node (node (lf 112161729937549) (lf 133053122248883) (lf 66526426865689) (lf 3514795)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 6913024039) (lf 85772107743256)) (node (lf 53330676293661) (lf 7047028745) (lf 134156727894226) (lf 1015843)) (node (lf 129205167038635) (lf 941365585509941392) (lf 3326245) (lf 117661569302606))) (node (node (lf 936836693155217544) (lf 12685090997) (lf 120960977617050) (lf 3162479)) (node (lf 50031738707987) (lf 68723570745373) (lf 1049465172316979368) (lf 10201563160)) (node (lf 368681) (lf 129207314784459) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 12684992683) (lf 119861130461395) (lf 3522871) (lf 133055269191766)))) (node (node (node (node (lf 1630359) (lf 15704342629) (lf 1630359) (lf 1630359)) (lf 11812593830) (lf 16443449557) (lf 3162439)) (node (lf 1237015) (lf 35737953558569) (lf 121510263619740) (lf 3539321)) (node (lf 103914386186381) (lf 1876169) (lf 15906726093) (lf 95668115193886)) (node (lf 12282355879) (lf 15906611405) (lf 3449251) (lf 12483076154))) (node (node (node (lf 614411) (lf 16241361010) (lf 614411) (lf 614411)) (lf 32439284441139) (lf 118761685926038) (lf 3359067)) (node (lf 14429708439) (lf 1531963) (lf 958565) (lf 9664200720)) (node (lf 35736342749213) (lf 127008023109831) (lf 1908913) (lf 11677319203)) (node (lf 15637815465) (lf 53331750412365) (lf 3490077) (lf 16241279040))) (node (node (lf 5301985297) (lf 4094074931) (lf 119311441764505) (lf 3309923)) (node (lf 7969822190145161576584) (lf 1548349) (lf 127008828350631) (lf 102264782405656)) (node (lf 53330676293649) (lf 14564335817) (lf 133605831098546) (lf 11677491246)) (node (lf 128654538801323) (lf 63228026200147) (lf 3309867) (lf 15369617486))) (node (node (lf 1543675923) (lf 16443220149) (lf 53332555817045) (lf 3309935)) (node (lf 102815008792731) (lf 35738222010417) (lf 7315742763) (lf 100066027552796)) (node (lf 1482921) (lf 128657491853515) (lf 68727329366109) (lf 117659958689846)) (node (lf 12684992653) (lf 1744981) (lf 3440955) (lf 14630559834)))) (node (node (node (node (lf 40133852274697) (lf 983141) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 1761367) (lf 3342667)) (node (lf 47832447000599) (lf 66524279136281) (lf 1585320401323032608) (lf 3391869)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 876623) (lf 10603749406)) (node (lf 1384489) (lf 5436465223) (lf 3211529) (lf 133053390143546))) (node (node (lf 15944059559947) (lf 92484965266054652776169490) (lf 53332287348821) (lf 3539291)) (node (lf 31338296188951) (lf 1414163272303001642) (lf 2007269) (lf 119856431841296)) (node (lf 53328528793625) (lf 1646665) (lf 1990771) (lf 13825064995)) (node (lf 1400875) (lf 53331750363153) (lf 3440927) (lf 14362001475))) (node (node (lf 1216014783430656010) (lf 7852204085) (lf 119311240331416) (lf 3228009)) (node (lf 32437673631771) (lf 68723839311931) (lf 127558852591782) (lf 117657945423896)) (node (lf 88521223381137) (lf 1663051) (lf 66528306159669) (lf 11677728814)) (node (lf 4094009387) (lf 63228026183699) (lf 3195187) (lf 13825409102))) (node (node (lf 1812127763) (lf 1396146674501828630) (lf 68725718605909) (lf 3391859)) (node (lf 102265185861787) (lf 1441187618913386528) (lf 130307900334283) (lf 113260167282716)) (node (lf 1876149) (lf 6241755211) (lf 1711436585663037500) (lf 15369420854)) (node (lf 3288719403) (lf 5704933397) (lf 3375425) (lf 133055537627226)))) (node (node (node (node (lf 11342651529) (lf 128658296356966) (lf 11342651529) (lf 11342651529)) (lf 11215841098488869093392) (lf 1540279456911474710) (lf 3277139)) (node (lf 47832447049751) (lf 66524816023593) (lf 106994141370980030466244642) (lf 3539325)) (node (lf 1288047087694594070) (lf 56630687948871) (lf 647215) (lf 10603986974)) (node (lf 3288670217) (lf 647239) (lf 3277077) (lf 13825065024))) (node (node (lf 42334217707533) (lf 133602945179827) (lf 53332287348761) (lf 3408225)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 7047274567) (lf 128652524994576)) (node (lf 35736342732825) (lf 5973352521) (lf 1666395641519685682) (lf 15435874339)) (node (lf 58827831861259) (lf 114912858284177) (lf 3195173) (lf 15704342595))) (node (node (lf 114910844559501) (lf 12416622771) (lf 1558296054712582170) (lf 3178861)) (node (lf 50029859659795) (lf 68723839311925) (lf 66527500754985) (lf 126454038577176)) (node (lf 319523) (lf 50033081278475) (lf 112434676543674628493180980) (lf 128654538260526)) (node (lf 3288702989) (lf 120410953392339) (lf 3359031) (lf 14362124374))) (node (node (lf 5570256915) (lf 828762948696850582) (lf 68725987057741) (lf 3309941)) (node (lf 1286173) (lf 614467) (lf 129758144512202) (lf 10469810204)) (node (lf 56628540153895) (lf 5436448781) (lf 3187075) (lf 12214796342)) (node (lf 3154468903) (lf 7852499029) (lf 3522881) (lf 1876064))))) (node (node (node (node (node (lf 1368201) (lf 1015904) (lf 1368201) (lf 1368201)) (lf 96768768688294) (lf 16443416787) (lf 3260741)) (node (lf 99516339658901) (lf 1515577) (lf 121510666338508) (lf 3424633)) (node (lf 88521223397525) (lf 11953940565911115726914) (lf 68726792478765) (lf 10469965852)) (node (lf 12282306727) (lf 15906480331) (lf 3293443) (lf 117660227125306))) (node (node (node (lf 2885787659) (lf 15704457322) (lf 2885787659) (lf 2885787659)) (lf 11879686289) (lf 118211661586583) (lf 3424599)) (node (lf 14429659287) (lf 101717107875993) (lf 827491) (lf 95667175669776)) (node (lf 10671571094) (lf 127008023060679) (lf 1941681) (lf 133051511095326)) (node (lf 12416524455) (lf 13960339654) (lf 3522841) (lf 1876032))) (node (node (lf 2080514059) (lf 133053390684339) (lf 66526963769417) (lf 3539297)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 6912794663) (lf 86871619387416)) (node (lf 35736342700049) (lf 14027399367) (lf 134156727894194) (lf 100067235512366)) (node (lf 129205167055019) (lf 1728595) (lf 3162407) (lf 119860592590926))) (node (node (lf 936845489248239752) (lf 12416622741) (lf 120960977551514) (lf 3211631)) (node (lf 50031738707979) (lf 103916399665309) (lf 1925227) (lf 86871887822876)) (node (lf 434217) (lf 129207314800843) (lf 1693419988130267192) (lf 12214337590)) (node (lf 15906218155) (lf 133055269994707) (lf 3211577) (lf 14362280022)))) (node (node (node (node (lf 1630375) (lf 15705350250) (lf 1630375) (lf 1630375)) (lf 11745444006) (lf 16443482325) (lf 3211591)) (node (lf 17044108140563) (lf 35737953558553) (lf 53332555800657) (lf 3187075)) (node (lf 121508719763613) (lf 1745101) (lf 15906726061) (lf 100066161770526)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 3514795) (lf 15369453626))) (node (node (node (lf 2885902347) (lf 1015928) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 118761685827734) (lf 3391835)) (node (lf 118209782210711) (lf 33539064487963) (lf 1876195) (lf 9664225296)) (node (lf 53328528793629) (lf 14430101703) (lf 15638077617) (lf 12214255651)) (node (lf 12416524425) (lf 53331750412361) (lf 3522845) (lf 983104))) (node (node (lf 3154370571) (lf 7852171315) (lf 119311441666201) (lf 3342691)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 127558852821190) (lf 10201071640)) (node (lf 88521357631641) (lf 15638077641) (lf 2007157) (lf 113261375242286)) (node (lf 128655344107691) (lf 63228026216531) (lf 3326251) (lf 126457662455886))) (node (node (lf 1812111379) (lf 1499191) (lf 53332555817037) (lf 3342703)) (node (lf 120407194837147) (lf 35738222010401) (lf 59930565173323) (lf 102265050841116)) (node (lf 1876137) (lf 128657491869899) (lf 68727329235005) (lf 119858981978166)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 3506491) (lf 15369715802)))) (node (node (node (node (lf 1188989886728896521) (lf 1876088) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 35737416622097) (lf 48934106587159) (lf 3391821)) (node (lf 30238650327059) (lf 35737953542169) (lf 1585320401054597152) (lf 3416479)) (node (lf 8117414157133615890572) (lf 1630279) (lf 876591) (lf 113260301500446)) (node (lf 3288670247) (lf 663631) (lf 3244303) (lf 12483231802))) (node (node (lf 42332338626571) (lf 92487031301390908245950482) (lf 66526426882133) (lf 3244381)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 1892455) (lf 9664462864)) (node (lf 35736342749201) (lf 5436416071) (lf 64329148424243) (lf 14362001443)) (node (lf 32438747504683) (lf 14027448525) (lf 3490079) (lf 14630469699))) (node (node (lf 1187857) (lf 4094074901) (lf 1794139) (lf 3309929)) (node (lf 50029859676187) (lf 68723570860085) (lf 127008761233574) (lf 119856968712216)) (node (lf 88521290514576) (lf 50033081294923) (lf 68727597867093) (lf 11677769774)) (node (lf 3020251149) (lf 102157552558725185994768402) (lf 3277107) (lf 13825441870))) (node (node (lf 3422740499) (lf 1396146674501730326) (lf 68725718605901) (lf 3424627)) (node (lf 119857371906203) (lf 1441187618644951072) (lf 130307900334251) (lf 117658213859356)) (node (lf 125356406571176) (lf 7315497035) (lf 1711436585662906428) (lf 126456051843126)) (node (lf 3288719399) (lf 6241853525) (lf 3408193) (lf 14630715482)))) (node (node (node (node (lf 92919001391241) (lf 133056342933606) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526737) (lf 1540279456911376406) (lf 3293523)) (node (lf 10671562903) (lf 66524816023577) (lf 133606435250403) (lf 3383707)) (node (lf 88521357615255) (lf 12027736546106405347394) (lf 1648375744579616814) (lf 10604027934)) (node (lf 7046832169) (lf 114912858300615) (lf 3326229) (lf 14362001472))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 66526426882121) (lf 3440993)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 7047274535) (lf 133050571571216)) (node (lf 53328528777241) (lf 7047094345) (lf 1666395090623021106) (lf 15704342563)) (node (lf 90068884478223274941366282) (lf 14027448465) (lf 3227941) (lf 16241279043))) (node (node (lf 97317584773257) (lf 12685058227) (lf 1558295504352788506) (lf 3244397)) (node (lf 32437673615371) (lf 68723839311917) (lf 13282128667113555558440) (lf 128653061865496)) (node (lf 352291) (lf 99740291179273090748661770) (lf 134706483601589) (lf 133052584837166)) (node (lf 7315267629) (lf 133605092925651) (lf 3408183) (lf 15369683030))) (node (node (lf 5570453523) (lf 101167352135846) (lf 68725987057693) (lf 3342709)) (node (lf 33537319477275) (lf 680003) (lf 129758144512170) (lf 15369207836)) (node (lf 10847144907794660253730) (lf 7315628109) (lf 3195139) (lf 12214829110)) (node (lf 385067) (lf 6241820693) (lf 3547567) (lf 15435874400))))) (node (node (node (node (node (lf 1630345) (lf 15435874405) (lf 1630345) (lf 1630345)) (lf 96768768688294) (lf 14295916693) (lf 3293509)) (node (lf 117108525703317) (lf 35737953558581) (lf 121510666338460) (lf 3449251)) (node (lf 103914654638235) (lf 1679561) (lf 68726792233005) (lf 10469998620)) (node (lf 127005875314855) (lf 13758980237) (lf 3326211) (lf 119859250413626))) (node (node (node (lf 221195) (lf 15704490090) (lf 221195) (lf 221195)) (lf 11879653521) (lf 118761685926086) (lf 3490135)) (node (lf 118209782161559) (lf 101717040857256) (lf 860261) (lf 100065222246416)) (node (lf 1318945) (lf 14430052551) (lf 15906513073) (lf 10604183582)) (node (lf 15637749927) (lf 13893189830) (lf 3244315) (lf 15435874368))) (node (node (lf 3154370577) (lf 1482805) (lf 66526963769369) (lf 3162467)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 128108608643239) (lf 95667712540696)) (node (lf 53328528744465) (lf 14564270279) (lf 134156727763122) (lf 102266258800686)) (node (lf 102266259734699) (lf 50033618231379) (lf 3309863) (lf 13825212494))) (node (node (lf 936845490254913676) (lf 16443187381) (lf 120410617757850) (lf 3244399)) (node (lf 85231410240267290920763402) (lf 103916399599773) (lf 7315742819) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 1693419988130136120) (lf 12214362166)) (node (lf 12685025453) (lf 133055538430163) (lf 3359035) (lf 14362312790)))) (node (node (node (node (lf 108862792450184) (lf 16241279077) (lf 108862792450184) (lf 108862792450184)) (lf 1450033) (lf 16443416725) (lf 3342663)) (node (lf 30238650343447) (lf 66524816023607) (lf 1585320401323098192) (lf 3219847)) (node (lf 8117288054694580748428) (lf 1876173) (lf 15906480301) (lf 102265185058846)) (node (lf 15503581351) (lf 1695823) (lf 3547567) (lf 126456320278586))) (node (node (lf 5033385995) (lf 63225878470707) (lf 118211594469526) (lf 3440987)) (node (lf 14429905047) (lf 33539064422427) (lf 1908965) (lf 113259361976336)) (node (lf 18144022437905) (lf 15503843527) (lf 1712305) (lf 12482723875)) (node (lf 15637881001) (lf 53331750412305) (lf 3359007) (lf 1015872))) (node (node (lf 5301854219) (lf 4094107701) (lf 119311374647496) (lf 3178857)) (node (lf 1269787) (lf 35738222026797) (lf 127558852821158) (lf 10201096216)) (node (lf 88521357631633) (lf 15638143177) (lf 68727597867123) (lf 117659421818926)) (node (lf 1417261) (lf 50033618214931) (lf 3211569) (lf 128656685744206))) (node (node (lf 3422724115) (lf 31339772796951) (lf 68725987057755) (lf 3482023)) (node (lf 120409073885339) (lf 1441187618913452080) (lf 59930564976683) (lf 10469507100)) (node (lf 1482925) (lf 1679437) (lf 68726792364093) (lf 12214599734)) (node (lf 1433647) (lf 6241820755) (lf 3522875) (lf 126458467762266)))) (node (node (node (node (lf 10268844169) (lf 1015909) (lf 10268844169) (lf 10268844169)) (lf 35737416605713) (lf 48934106488855) (lf 3457357)) (node (lf 47830836371475) (lf 66524816023605) (lf 1859683) (lf 3441021)) (node (lf 1302559) (lf 47834058006599) (lf 843855) (lf 117658348077086)) (node (lf 7046766631) (lf 5302214727) (lf 3522833) (lf 12483264570))) (node (node (lf 24740957921293) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3318163)) (node (lf 48932092846101) (lf 1414163272302936090) (lf 7047274595) (lf 15369109520)) (node (lf 53328528793617) (lf 7047028807) (lf 1666395641519816786) (lf 14630469667)) (node (lf 58827831877675) (lf 114912858316945) (lf 3522847) (lf 786499))) (node (node (lf 5436219409) (lf 7852236853) (lf 1558296054712647754) (lf 3342697)) (node (lf 50031738724379) (lf 68723570860077) (lf 1908841) (lf 10201333784)) (node (lf 88521290481808) (lf 50032947060747) (lf 68727597867061) (lf 15369355310)) (node (lf 7315234859) (lf 102158438002440724053245970) (lf 3309875) (lf 119861129461846))) (node (node (lf 5570224147) (lf 1396146124410372118) (lf 68725718605853) (lf 3506547)) (node (lf 119859250954395) (lf 11806208974138999439392) (lf 130307900137643) (lf 119857237147676)) (node (lf 1368103) (lf 6241787981) (lf 1711436585126035516) (lf 128655075131446)) (node (lf 3288719399) (lf 7852466261) (lf 3440961) (lf 14630748250)))) (node (node (node (node (lf 110511187435657) (lf 15436021862) (lf 110511187435657) (lf 110511187435657)) (lf 11879702701) (lf 1540278906820018198) (lf 3342675)) (node (lf 100615985504407) (lf 66524279021593) (lf 128658297356515) (lf 83572547584016)) (node (lf 87971601793174) (lf 118211393167559) (lf 1941737) (lf 15369224222)) (node (lf 7046897705) (lf 114363102478534) (lf 3375385) (lf 14630469696))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 66526426882073) (lf 3473761)) (node (lf 84628054252200188107194376) (lf 103916399583387) (lf 57731273252903) (lf 9664659472)) (node (lf 35736342732817) (lf 5436416009) (lf 134706483716275) (lf 16241279011)) (node (lf 102816082665643) (lf 14027432081) (lf 3260709) (lf 983107))) (node (node (lf 114910844690577) (lf 12148170901) (lf 120410684874907) (lf 3309933)) (node (lf 50029859659787) (lf 68723839311901) (lf 15638257865) (lf 133051108442136)) (node (lf 417827) (lf 120410416455883) (lf 134705476960436) (lf 11677925422)) (node (lf 7315365933) (lf 133605361361107) (lf 3424567) (lf 126458199326806))) (node (node (lf 1220629) (lf 101167352135830) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 51131384569877) (lf 811075) (lf 129758144315562) (lf 126454307012636)) (node (lf 100617059377319) (lf 100344827939109294114947084) (lf 3227907) (lf 12482773050)) (node (lf 385063) (lf 7852433429) (lf 3178821) (lf 15704342624))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a417c3e1084d 0xea41d148318696 0xe9c1a283a29067 0x20de02386b8906b) (w 0x17cc2d7c69d0b5d 0x1b6a41dc11b1073 0x1a742f9483d888e 0x2106070811a907f)) (q (w 0xbd42fdc58f0bf5 0x207c41e87fc9087 0x21163438684907b 0x3843c448478bee) (w 0x212e24e84cc9093 0x18f2426c44d0625 0x2146342884f8d0e 0x21562b38853892a))) (q (q (w 0x18e242bc1390929 0x1a7434048598b5e 0x217634e863890b7 0x18e42f3c69d0bcd) (w 0x1702430c2b710bf 0xc140b386070c6e 0x159c42382f490c7 0x216e42d85da90cb)) (q (w 0xe9a433c36508c1 0xcb41d34869862a 0x21b61f0846090d7 0xe94437c3811061) (w 0x21ce1c083a490e3 0xede1db83bb0625 0x13f22dbc58f0b6d 0x71410648758366)))) (q (q (q (w 0xe9243cc18b10ef 0x8fc161487b8752 0x21fe04d884090fb 0x1064440c3150749) (w 0x1c2c0e2870e9107 0x221e045827e910b 0x10b2444c09d0245 0x21c41d3488b814a)) (q (w 0x4e409a86b490e3 0x11c40a686f4911b 0x10e422387d70da6 0x223e09384950926) (w 0x1742448c18f09a5 0x8d42dc85d18d1a 0x2b4092489382ce 0x225e1478270912b))) (q (q (w 0xf74215840b0a85 0xd2426484e29133 0x227616982ee9137 0x82244fc2670abd) (w 0x228e0e088a1843e 0x17ca452c25b0481 0xbc415988a78bce 0x180a454c13905a6)) (q (w 0x11fc18286350cfe 0x18d60c684ce88ff 0x22ae34986950c75 0x1a42456c0a10245) (w 0xa9406148af8b22 0x22ce32186409163 0x22de24988b58bf2 0x124a2c5c58b0bbd))))) (q (q (q (q (w 0x1a542fa45df90b2 0x22ee17988b98d26 0x18e445ec69d0c55 0x23062c685ec917f) (w 0x16c42f4c6950bd1 0x230646086309187 0x16fa462c8b705e5 0x2040b3859b0cd2)) (q (w 0x2326195839e918f 0x176a426c44b1099 0x216c13a48cb8d3a 0x233e4238566919b) (w 0x9d4468c8cb0be5 0x235611482b491a7 0x9d446bc58d0bc1 0x1a1c31248d98b6a))) (q (q (w 0x107446ec5b311b7 0x238634e862091bf 0x162c2d948e38d02 0x1dac14787e491cb) (w 0x63414148e78f3a 0x1dac21c877a91d3 0x238431c48eb8ede 0x23be34a869291db)) (q (w 0x200a2dac58d0b69 0x1dbc478c7a1051e 0x1634320849291e7 0x8dc2c185d48b1b) (w 0x1f740ba45838b7e 0x23de2ff830491eb 0x137247cc81902e9 0x16242e148fb8a32)))) (q (q (q (w 0x188420e458982ce 0x23f625985448b87 0x22d417948ff895a 0x240e0e282049203) (w 0x13f2482c1c509fd 0x6341054907893a 0x242e34a862c9213 0x12742a5490d8c46)) (q (w 0x244619583a4921f 0x134a489c31f0749 0x134a48ac18309c2 0x6341064917831a) (w 0x1c8428b87149233 0x24761e687ee9237 0x144c391491f903a 0xb4438349218e2a))) (q (q (w 0xb4437f492385a6 0xb443c949258f1e 0xb7c3b049278e06 0xb7c41349298dd2) (w 0x146c3cd492b8e02 0x1f7a497c749125b 0x150a498c7c30a2e 0x14c2499c4ad0966)) (q (w 0x1d7a287c3b50a1e 0x1ffa49ac74f0872 0x24e63a989378a2a 0x1be440284770fd1) (w 0x24f626f83509277 0xe9232cc69d0cb1 0x85417a493f865e 0x250e107820a9283)))))) (q (q (q (q (q (w 0x17ac33ac6870ce9 0x251e34e8670928b 0xcb41d249498be6 0x25360a6811e9297) (w 0x5bc153494f8142 0x22e4178495182d2 0x255616f89538aea 0x255e33986950bb9)) (q (w 0xd42338c8af0ce1 0x1a042b44351835e 0x96c13182c4915f 0x256e1a9886892b3) (w 0xbc44aec8a70569 0x2586346857892bf 0x258e0b380010b72 0x159a4b2c5510acd))) (q (q (w 0x153c3934967888e 0x19ce34a867292d3 0x25ae29c895704ed 0x25b6412828f0f51) (w 0x24b4c9690e51 0xe922bcc57b0af2 0x153c29d457b8016 0x9d442d856892df)) (q (w 0x25ce0f081cc92e3 0x1b82245c4030915 0xada4bac28d051e 0x6e43af4977914e) (w 0xa3c3a441b98f2a 0xee418949798e8a 0x163e2c785ee92f7 0x259a2f7c36509f5)))) (q (q (q (w 0xd9443549678526 0x128625684a090d7 0xe9a4bec5e70d21 0xa3c17a497f86ca) (w 0x260e42885689303 0x26160bb81b30419 0x8224c3c00d0415 0xa3c3884989838a)) (q (w 0x263602386b49317 0x263e0f181e70411 0xad24c8c1a30411 0xee41d24993845e) (w 0x18663468618932b 0x1a3430849978bfe 0x26662a787d48c23 0x13424cdc36508cd))) (q (q (w 0x5dc13a499d89ae 0x268614987ac933f 0x4924d1c0090249 0xf8423349a588be) (w 0x26a619583a6934f 0x10ba466c8cd0ac9 0xc4a4d5c009001a 0xc7c1cf49ad8812)) (q (w 0x26c600683a6935f 0x10ba4d9c04b0f35 0x5a415449b5865a 0x26e62018312936f) (w 0xe924ddc43f0acd 0x1a442bb49bd868e 0x25842ff45918b22 0x258a2ffc3050002))))) (q (q (q (q (w 0xa0a115c22b045a 0x8fc164422d847e 0x1f5c06b86f492c3 0x127e256849e937f) (w 0x1222480c9010921 0x10aa243c487061a 0x213444549c187c2 0x271620685429387)) (q (w 0xe7a4e3c3df08c6 0xd1c21549c986ca 0x160c0b349cb885e 0x119c1c184628b07) (w 0x273e048811a939b 0x12824e8c23f0a95 0x1a542d849d38996 0x4414f80bc93ab))) (q (q (w 0xd541ad85fe853f 0xd341a284d286ab 0x275e46182b6869b 0xbc24ecc2df05e1) (w 0x3c416248cf919e 0x115c2c8862a93b7 0x135c2a685628b23 0x12524eec4cd0a86)) (q (w 0x278620e89df91da 0x21044eac9d50c59 0x159a4f1c0e108b6 0x1252176c49105da) (w 0x34c08d49e590b2 0xc4c1ed836693cf 0x27ae195842e93d3 0x8324f6c46f08b5)))) (q (q (q (w 0xd4c1d149919322 0x27c645f849093df 0x190c33b49f388b2 0x184a4fac6310a6e) (w 0x41ae85870be2 0x27e611f874693ef 0x2744fdc1510245 0x27fe11f854493fb)) (q (w 0x482500c0eb0241 0x2844fd4a0381da 0x15742868174940b 0x28261148546940f) (w 0x282246bc8d70c4d 0x23941394a098a9a 0x189442784909417 0x17842628276909f))) (q (q (w 0x283604d86410c86 0x46a4f2c9e50235 0x133a46fc09b11be 0x28460c38a0f89c2) (w 0x1242509c3ad0929 0x1a742e14a158c76 0xa022e1c639141a 0x1242506c185054a)) (q (w 0xc122e1c09b0b86 0x31c36346098c12 0x107414280b3024e 0x18ec31185670922) (w 0x15c434986950d06 0x102c207876108de 0x11bc3b040b38a9a 0x283a50cc491142f))))))) (q (q (q (q (q (q (w 0x133a0c4c1750312 0x5a45034a1b801a 0x12742a1855d0312 0x287605386c6940f) (w 0x9cc248885d0bb5 0x217645c85768bb7 0x15c250fc5230745 0x145c3ac4a219156)) (q (w 0x24c0a489e09447 0x47e093811e944b 0x1072313c6430c4d 0x145c3a64a278116) (w 0x287e3ac8a1f1453 0x1d4a515c6910ae1 0x17ec4ec4a2d926a 0x482518c645145f))) (q (q (w 0x17f42f14a33824e 0x109c005842a8bc7 0x28de1698748946b 0x158c25d8a270165) (w 0x1a4c34a86830c46 0x1d7c2a6846f0ae2 0x28b43ac87530ec2 0x150c2058a350e9e)) (q (w 0x140c3a88a1f09e6 0x190c34c85768167 0xb6415a46938c82 0x287c1b28a28944f) (w 0x225a059c7590166 0x107250fc569097a 0x213c20e4a2d8976 0x1d5c50380b29473)))) (q (q (q (w 0x3400582808167 0x28ee2858312940f 0x157a059c7570166 0x28f62a1854b04c2) (w 0x4e43854a3f893a 0x3f408886e89483 0x3f609382cb019e 0x18bc50c857708b2)) (q (w 0x1a7434386390d22 0xc6c20c86210c4a 0x24d429183a30e9a 0xf7420384030e9e) (w 0x142c3b0831308de 0x2cc1e285030eae 0x1d3250cc7530eb2 0xc5418d8a43874a))) (q (q (w 0x188c49a85230832 0x11bc22b862d0d2a 0xc4c1ee874f0ec2 0x1d5c50c8353070a) (w 0x1d4c3ac80b3078a 0x286604d811a8c5b 0x18b43a883df1475 0x19ea316c0b30eae)) (q (w 0xc142ad86070c6e 0x29160d482809477 0x291e31e88db0835 0x1b1a524c00b0505) (w 0x4e40a4870b115a 0x71c2804a4b824e 0x180e3018304949b 0x135c527ca1b0999))))) (q (q (q (q (w 0x294e19784d494a3 0x5d411e83671499 0x293624e8a4f09c2 0x15145268523127d) (w 0x142c18983df080a 0x127405987570a1a 0xea44f740b38c5a 0x18bc24784570c5b)) (q (w 0x189434e86870c72 0xd841d146218c42 0x1d240a586a48d3b 0x29362a6857493df) (w 0xc1252ac0e108b5 0x21442b146078c0e 0x29661da83a294af 0x1d5c1898a5b86c2))) (q (q (w 0x297e514875894bb 0x29763ac8a5d1451 0x18c24cbc9970609 0x20fc31546318c86) (w 0x20fe04d82728c57 0x15a2530c0430225 0x1d144bc8273082e 0x170e09c85c2882f)) (q (w 0xb1c51284f91065 0x28040a6810d0d8e 0x1d142e1870b01d6 0x8a43a78759047e) (w 0x217c15a4a258e9a 0x298e09c80e10922 0xea4159885f091d 0x299627f83a30366)))) (q (q (q (w 0x28e604981491471 0x1b1c533c14d1111 0x29ae3a28a3914d3 0x2a409181090249) (w 0x298c3858a6b14db 0x1224512874705a6 0x11bc114874f08aa 0xb4c5314a258ea6)) (q (w 0x170c3a2823f0e8e 0x12422e1c46f0452 0x1ba40a08a319462 0x1b1c4fe80870d4a) (w 0x1d3c3a289791472 0x41407b4a398e92 0x8fc0548123024a 0xc3451284111472))) (q (q (w 0x1c2c237845514ba 0x1d4c49a87490b86 0x151c3af85431446 0x176a082c7590e9e) (w 0x25e453480930292 0x122453687490e8a 0x12263a982290e9e 0x40411f80d70e8d)) (q (w 0x1a242f085ad082e 0x190432286430bfa 0x24a40a184910976 0x1d2423782290dd2) (w 0x124425d8982882f 0x21c363829d0292 0x1224208807f082e 0x1d242e1870b020a)))))) (q (q (q (q (q (w 0xc343a9846f126a 0x11543ac875f14ba 0x4163b085470e9e 0x15d220bc36709f5) (w 0x1a5c24889ed01fa 0x3f6237863d0c5e 0x31c092814d01ed 0x274438586c70152)) (q (w 0x1d244bc85c3053a 0x1a1c3428567050a 0x14fc27d835301fa 0x123a244c54d08aa) (w 0x11bc31e80fd0c5a 0x9fc0458a2c8a7f 0x158c2b3828512f2 0x14fc34386250d0a))) (q (q (w 0x1d4c49a8a290912 0x1534207840d0ec2 0x1d7c52e80b3020a 0x287a082c74f0eb2) (w 0x12263a4874512f2 0xad429fc0cf0249 0x8fc04f874705a6 0x1a242f085ed0912)) (q (w 0x52c24886410c86 0x170c38589fd0d4a 0x1d4c228846f0e92 0x10c43a787590ebe) (w 0x102c2a387610452 0x27e2082ca5d020a 0x1784178848905a6 0x190432185f90d12)))) (q (q (q (w 0x1d2414e81490922 0x28d4218884d0d8e 0xc343ab85470452 0x11bc3ac875f14ba) (w 0x2872228c1050ea6 0x12263a48979053a 0x2974228840b1469 0xbc2082c761020a)) (q (w 0x170e2b48451908e 0x24a41608a650e8d 0x11a424084ff08ce 0x145c3a6886706ca) (w 0x8a43a989350e92 0x1d6452e80b30a8e 0x28a22edc1050ea2 0x29742ed840d10ce))) (q (q (w 0x176e08287510eb2 0x219c312c4091469 0x4143a885db14be 0x135c2b1410594ba) (w 0x176e3af8a4f126a 0x1a1c2f58a370571 0x1d1c51a85db0d0a 0x6cc4e380cf0582)) (q (w 0x102c2a582290a9a 0xc341b385430ec2 0xcbc4ee42b98ea6 0x24d407e86870d0a) (w 0x3f63af85430a9a 0x3f4320c32b084d 0x1d8415c83650ea2 0x241c205840f081a))))) (q (q (q (q (w 0x127427d83530a86 0x3f63a981050166 0x28f215cc97d0ae9 0x41424e875701fa) (w 0x41614e88ce81fb 0x227a207c4af1135 0x12cc2af46858966 0x138e25784e28abf)) (q (w 0x13720dec15d0379 0x12ac2ad44dd894e 0xd7617d835c8ab7 0x8da2acc4ab0ab1) (w 0x57c11a423782be 0x8ce0af8232846b 0xf62284c4a90a11 0xbf41ea43d985fa))) (q (q (w 0xf5e17e83d687ab 0xc720bec15b02f9 0x58424c431d85f2 0x5860b0849a8933) (w 0x283224dc4a711f5 0x57c449489b8146 0x227e17d89f69127 0x21aac2fb06a9)) (q (w 0x161c00045858b0a 0x15f62be80008b0f 0x22bfc57f0001 0x16e40b340018b02) (w 0x16e62dd81668b03 0x59a2ddc5bd02cd 0x17040b345bd8b7e 0x16fe300830482cf)))) (q (q (q (w 0xdfa182c6050609 0x18541bf45c18c2e 0x1806333851c86ff 0x1472302c6650a39) (w 0x19b428e46158cd6 0x1476331851c8c2f 0xdfa2d4c6950b51 0x1a1c2d0437f8d2a)) (q (w 0x170633785c08b43 0x16aa2d1c6430b45 0x17f42cb45ab8c86 0x16962fe85a48b2f) (w 0x191a2d6c5fd0b59 0x1a3430545fd8d1a 0x171634685c48c17 0x174a28ec68d0a39))) (q (q (w 0x1a3c2be45d38d1e 0x16e634785b88afb 0x19222dfc68f0b7d 0x19fc32946438cfe) (w 0x15fe33f857e8c8f 0x180a2ddc67f0b75 0x19a400046038cfe 0x16f633485bc8003)) (q (w 0x1872182c6690609 0x18dc2c2461d8c6e 0x181e31b86068b0b 0x17322cec5f10b39) (w 0x17c42ec45cd8be2 0x161e2f885868bb3 0x58224cc2ff0931 0x129424c416185fe)))))))) (q (q (q (q (q (q (q (w 0x58625281608933 0x103a251c4ad0945 0x12c40c4440f834e 0x10f421a86068313) (w 0x17c618a839e886b 0xf8a31bc1910481 0x35c51346498662 0x9e613c88a48ca7)) (q (w 0xbc2331c97d0ae5 0x136c431466585a2 0x78c0e5466789b2 0x175a334c2c9058a) (w 0x238c20d45d78b0a 0xd7c1d1466b8ace 0x19be28887588cdb 0x152a33fc4031389))) (q (q (w 0x1622343c545080a 0x2c091468d85ba 0x1a561e289ea8d1f 0xa02431c49714a1) (w 0x161c32648a58322 0x2716055812291f7 0x151a4e8c9110e99 0x5dc26949f7878a)) (q (w 0x3bc3a349f989ae 0xbc43748a0d85a6 0x15342a14a1d93b2 0x2896198842e943f) (w 0x19aa513c5fb05e1 0x13b42b8466b8126 0x251c47784570a6e 0x153c3408683117a)))) (q (q (q (w 0x22ee45d857489db 0x28a62a7847705be 0x221a516c0930835 0xa4c33548878452) (w 0x28de30386548cd7 0x218e29b88630ac5 0x28e628486070cbd 0x194426e4a5d83be)) (q (w 0x1262531c5b914bf 0x130429b48fb91f6 0x1192532c4190983 0x2a40914a6986ca) (w 0x21a6434841894d7 0x273a536c45f0745 0xdd444f4a6f825e 0x29ce477857294e3))) (q (q (w 0x18ba53ac0cf08c9 0x27d422b4a778cea 0x29e60a1890093eb 0x150a1ebc99707ad) (w 0xe4c2474a7b893e 0x242c46d863b0832 0x23b420c4a7d8c5e 0x115c1c88397091e)) (q (w 0x67c26e439794fa 0x29fe1e6839694fb 0x115a540c0a10855 0x12741e284fb06a6) (w 0x5241784a8381fa 0x2a1e4778570950b 0x1422544c3e7084d 0x2a2e2b8857503be))))) (q (q (q (q (w 0x1332546c65d0a11 0x15d2547c32509be 0x1d243b0854f05da 0x2a461cc89ec85db) (w 0x8a429d83c51469 0x2a42549c431058a 0xb4c3a38a93019e 0x251c47785750596)) (q (w 0x124c31c863b117a 0x1d84525854f072a 0x2a463af89350e92 0x198426e83011515) (w 0x67c12785890cae 0x15d42b1856703be 0x18f447788450ae2 0x14e2549c48f0c76))) (q (q (w 0x9fc32682290932 0xa144bc84890b12 0x159c0ef82db033e 0x21142b885750ac6) (w 0x18ec31e894711de 0x153c52584910c72 0x29fc3a787490ec2 0x1d5428b85131522)) (q (w 0x29fe50b875f0e56 0x2cc548c49d151d 0x2a5e151827e952b 0x1d6c3ae8a951445) (w 0xcc44454a958a26 0x1b1c28b87591117 0x288a54cc431088e 0x2a6449a4a9b9522)))) (q (q (q (w 0x144c3ad4a9d8ebe 0x292e5258748953f 0x1354352800500c5 0x124419883af024e) (w 0xe1c1c0863b091e 0x127454184fb1216 0xf7418985170eb2 0x2a7454a875701fa)) (q (w 0x1d7454d8a7f0eba 0x288a541ca9f14fe 0x1d5c0598309147e 0xe5c1e28a7f0eba) (w 0x2a7c54e8a830e9e 0x145c24e8758952b 0xe3c07e8307082e 0xe5c1e2875d08aa))) (q (q (w 0x2a0c3a78a95153e 0x12421cbca9d14fe 0x127427d4a7f9496 0xe5e50b83969507) (w 0x161a50bc32509a5 0xf6254ac609009e 0x1de20c841d00ee 0x2a6e05984df1095)) (q (w 0x49c54eca030e15 0x1d82550c49510ae 0xca454d4aa388f2 0x2ce289875b0166) (w 0xe4c1d6899700ed 0xc4c1ef80fc932f 0xca44254aa58eae 0x2a0c1b18aa509be)))))) (q (q (q (q (q (w 0x2ce289875b0166 0x159a553c0ed08c5 0x229253ec56314fa 0x29f2554c41d0116) (w 0xc5c328c5bf0ca2 0x159c14289791552 0xc5e3ac874b0eaa 0xc5c34488b31541)) (q (w 0x24d43a78749072a 0x1d7c3ae854f08f6 0x2cc3b0847d0dd2 0xe5c28b87590ea2) (w 0xf14553870a862f 0x19441d6886310ae 0x19cc31e86810e92 0xc5c31188db11c2))) (q (q (w 0x11f423d854f0dd2 0x1d54059875d0ec2 0x24d4234875f0e96 0xe5c3a885170eb2) (w 0x9fc3a240b39546 0x22c29d822904de 0x1f41ea4317850a 0x251c431c5390a6e)) (q (w 0x18642a786510d02 0x2a4407e4aa191ee 0x192c24c4a9187c2 0x13ea550c6071542) (w 0x1252551c50b06c6 0x2a9e34488b31496 0x2aa619889ab09a5 0x78435283bf0a61)))) (q (q (q (w 0x3bc38581c70092 0xd8c27f846501da 0x2aa41ed83130a16 0xeb4553856309ae) (w 0x153c3748aa10666 0x1d543ab847d08f6 0x1d7420984690e96 0x1d64289875b1522)) (q (w 0x1d8423c87510a2e 0x2a8605983970ebe 0x2892553c38700c5 0xc944e14aa9815e) (w 0x2a640594aab8626 0x28d2059c75f1542 0x23bc5454a9987c2 0x180c328865d0d06))) (q (q (w 0x191c32e46038a9e 0x1a04323ca8b14fa 0x106431188e111de 0xeb41d586030792) (w 0x153c28985170726 0x2a2c1808a7c8793 0x153c1e48a928c07 0x1d543b085130a2e)) (q (w 0x1d3c3af872b0e96 0x238c4cb43c98166 0xeac1d685170ca2 0x67c2c4865691c7) (w 0x159c53e81df049e 0x1a042b885750ac6 0x106431188e111de 0x238c1f58a3f078a))))) (q (q (q (q (w 0x238e1d683930a2e 0x50c09c8a9d0dd1 0x18f424881270e92 0x238c2aa899711b6) (w 0x1d2c3aa87570756 0x1d843a7875f0e56 0x1d7405985130eb6 0x1d4428b87590792)) (q (w 0x176c3ac48e3872e 0x2a0c1b18aa48bb7 0x265e4258a9b09be 0x10642ed83c5143d) (w 0x18e431e88e1108a 0x12743a788e3091e 0x144c3ad8997062a 0xf243ae85170eb2))) (q (q (w 0xf261cb87510166 0x18f447788450c8d 0xeac53f854f0c76 0xc0c43145db875a) (w 0x17f432e84991516 0x59c2c085bb0c3a 0x159c0ef819f049e 0x21142ba85710ac6)) (q (w 0x18ec31e894711de 0x153c2ed848f0c72 0x1d74209872b0eaa 0x1d64289875b1522) (w 0x1d7c3b087510a2e 0x93e1cb83c90166 0x15d4181c8ab0921 0xbc445a84908793)))) (q (q (q (w 0x18762188a348bb7 0x1264545867110c5 0x23dc325865f0c32 0xdbc55546478c0e) (w 0x139430e83db0c8e 0x11143a587550eae 0x1b1c3a884410872 0x2a7c25a854f088e)) (q (w 0x2cc54c8a230eba 0xe5c3a889350862 0x2ce3b0875f049e 0x5f2127c01d0361) (w 0xca426a43978b8e 0x1242323c1910c3b 0xb4453c465f948e 0x238e135855e8eab))) (q (q (w 0x12745418383082d 0x265e198842c882f 0xb24163825d0485 0x177e2ef811a943f) (w 0x288e3a2829304e5 0x2352059c0b30ea5 0x291e2318547019e 0x9f253fc36908c9)) (q (w 0x12041894a8b847e 0x17240de4a918906 0x2ac4cb4a938b76 0x2a760a781209537) (w 0xa0c140825b0489 0x2a7e0548191048b 0x28361798a0d1251 0x13ea437c40110dd))))))) (q (q (q (q (q (q (w 0x2bc4cb4aa18a16 0x10241c488309557 0x2ab61f284609063 0xbca557c2d305e1) (w 0x90c1614ab185a6 0x2ad609381229567 0x240200ec01d0195 0x70c1614ab785a6)) (q (w 0x52455b4ab9847e 0x289e1658a269577 0x229255ec08f0235 0xe2418948a58146) (w 0x29d62348a74957f 0x182560c23f0589 0xf8c2a14ac3807a 0x5842fe8580958b))) (q (q (w 0x17c61a985f0958f 0x115a564c32b10e1 0x238445e84190be2 0x2b2e1b283a28be3) (w 0x219a566c32b0999 0xc0418e4acf8802 0x1cc2c3889f0c1e 0x106422b8459005e)) (q (w 0x7940e343018836 0x86c2dc85ce913f 0x115c1a983a68437 0x2b4621383c50b9f) (w 0x22f4568839d09f5 0x2cc3a684930c72 0x140c5434ad18752 0xea42498ad10c76)))) (q (q (q (w 0x23dc308835c950f 0x1034202886695a3 0x28b621d8a2c880b 0x1d82569c3651351) (w 0x2a442324a0d941a 0x274605989d095ab 0xc0256bc31d0831 0x153c3014301879a)) (q (w 0x2a1e2a78a868c07 0x2996470894714c9 0x21a2567c409159d 0x1b1a434c867078a) (w 0x10c4223842d014a 0x1904218860295b3 0x14741e2864f0cb6 0x251c47788450a6e))) (q (q (w 0x18e431d863d092e 0xea42948493159a 0x2cc3a684b513a2 0x1d842a78a4b09ca) (w 0x14e4114827e8a3b 0x12dc142848912f2 0x251c42285630ace 0x122624886390c7a)) (q (w 0x252a301c3611541 0x12842448431150e 0x1d842a7851d0eb2 0x2cc3a687511496) (w 0x12263af875d0ea6 0x1476059874d15a6 0x196e27d85231595 0x12241b2851d0942))))) (q (q (q (q (w 0xbb2244c0b30e9a 0xbb631c86810d22 0x2cc3a683cd0be2 0x219c53684648a3b) (w 0x22ac2ba49d186ca 0x147456587509157 0x1d3c059874d0eba 0x21a61b288688a3b)) (q (w 0xb6c14783d10465 0x14dc29c85d305a6 0x125c30285750ace 0x1d843a484fb0a9e) (w 0xc043a883650a46 0x22f44a388ef108a 0x18e431d863d11c2 0x12d428e83a9091e))) (q (q (w 0x13943ae872b0e96 0x8ce3a780b30e9a 0x1d842a78a6505d9 0x196a1e8c759079a) (w 0xf443a8851d86ca 0x1d3c49a82330942 0x1d4c059874d0912 0x115a119c75f0eba)) (q (w 0x122620c83d192b6 0x15d22e9c0b31485 0x1d84494865b8a9e 0x2442494c7571522) (w 0x159a4adcacd0a52 0x153c276841b062e 0xbb43b088e1128e 0x1242176c75b079a)))) (q (q (q (w 0x24fc3a6431790a2 0xbac50644ed8166 0x52c23285750ace 0x1a94494854f073a) (w 0xee43b08749099a 0x23bc4228529077a 0x191431d863d0bf6 0x1d4427683a9091e)) (q (w 0x256c3a7893505da 0x1d7c3a980b30e9a 0x19bc3ae82330946 0x20ca119c2330eb6) (w 0x14d413942ed86ca 0x17c61e685f090a3 0x3f2494c2491125 0x29043a44a0d863e))) (q (q (w 0x290e1d489109483 0x15a2525c3831359 0x1d144bc889713f2 0x27e63a48229047e) (w 0xe7a213ca0d084d 0x28361b080fd0842 0xe7a532c40101f9 0xed44bd4a6d86c2)) (q (w 0xc4a543c3a312f7 0x109c1ee875714b2 0x26be1dc89ae884f 0x1d443a786211105) (w 0x220e42186448c43 0x296618687571591 0x127c51e84210749 0xc1c1868a0d14b2)))))) (q (q (q (q (q (w 0x2cc3a682330eae 0xc4c1ee80fc941b 0xd1c4384a598eae 0x2a863ab8a590612) (w 0x2a8456dc5110eb5 0x8cc50689110eb2 0x288a506c0b30e9a 0x8a44f5808b015e)) (q (w 0x178c2a18547093e 0x191436383dd0816 0x123c426831314b2 0x28341d483b50772) (w 0x1d3411987530eae 0x2836218875f0166 0x288e183830d089d 0x29ea532ca65089d))) (q (q (w 0x113c532840b0802 0x2cc3a6893f137a 0xaca4deca0d0466 0x29ee169857709d6) (w 0x29ec3a3832f13f1 0x8a4059874d0e92 0x21142a1849f0a8e 0x1d6c2f1858f11de)) (q (w 0x18ec31e840b0802 0x123c2278a650c8a 0x28344de83a90772 0x1d3411987530862) (w 0x26f63b0875f0166 0x190448883dd12f5 0xd8452c4a0d8eae 0xee44894427884e)))) (q (q (q (w 0x28343ac8adb084e 0x1882213c0b30e9a 0xf1449a83a306ca 0x22f4244462181fa) (w 0x2a9431c875111c2 0x18841d483b5091e 0x2cc3a680fd078a 0x19ba07ec9350e9e)) (q (w 0x122607e875b09da 0xb4c53d8a090ae9 0x6444bc46218e8e 0x27e42a3854d0ace) (w 0x1d2428887590c42 0xf7c2e787508c43 0x1d342698621078a 0xcbc28887590166))) (q (q (w 0x1d341da83130a52 0x163c2f187570166 0x18ec47788bd0c8a 0x14443ac863d108a) (w 0x12241d4848f0c72 0x24d43b080fd0eb6 0xee419185d281fb 0x109c07e80b30e9a)) (q (w 0x1d7c1198753137a 0x8ce1de83a481fb 0xc02213c3831371 0x124431c88e1117a) (w 0x122621c84948603 0x173e2b183a910a5 0x21ea2e9c32b15b1 0xcbc1d34621862a))))) (q (q (q (q (w 0x18e447088689227 0x27441d48753092a 0x2cc3a680fd08d2 0xf6c3a7893510d3) (w 0x219c1da83b90626 0x1d44234875713a2 0x1d343a980fd08de 0x153c2e749798166)) (q (w 0x2b3426b875f1222 0x1d6c3b087530cde 0x173e059874d0e9e 0x173c33785d30ebd) (w 0x2cc3a687530e9e 0xcbc26645cf8eb6 0x24fa2e9c56309ae 0x22cc24a89b98752))) (q (q (w 0x1d342e98689137b 0x1d7c3a9854f0166 0x1d743b089790946 0x1d844bc875b0cde) (w 0x128c2e78413126a 0x1d843ae875312f2 0x174e0a681208b9f 0x3b4232836515b5)) (q (w 0x1d44234847d0dd2 0x1d343a980fd08de 0x21ec4f2466f8166 0x1c2c19689b50116) (w 0x10c423180cf01da 0x1ba42348a9907c2 0x173c059874d08fa 0x3f43b0846f0ea2)))) (q (q (q (w 0x644529475b8ea6 0x64419784d28ebf 0x25e6197899490f7 0x118c1af83df0626) (w 0x8d23abc75708ca 0x28742ea82b50492 0x1143a4800105a6 0x26c04b85fb0b1e)) (q (w 0x12544f286a50c8a 0x1c2c27683a9077a 0x33c07780ed0e8e 0x14cc395874b0eae) (w 0x1d342e7875b0e9e 0x1d4423e86e90166 0x11a43a9876108de 0x21a456d45cf81fa))) (q (q (w 0x1d6c3a785cf0eb2 0x1d4c3b0846f0ea2 0x1d4c3ad893501fa 0x173e20083e681fb) (w 0x1252352ca430929 0x182c56b472b94ae 0x1d643378a408e8f 0x13b63a980fd09da)) (q (w 0x1d3427683bd13dd 0x1d4c3b080fd0166 0x3f61e6841a8167 0x233a276c3cd0831) (w 0x243420f466f8a9e 0x230415b474d88ae 0x1d4e114827c8ea3 0xf2623e81410791))))))))) (q (q (q (q (q (q (q (q (w 0x714105818f093d 0x1d6605581248eaf 0x244a3adc54f1175 0x11f43be476186ca) (w 0x1da41d7849310d3 0x22ee3b785f91166 0x2402460c32d0859 0xea41d2832d11d6)) (q (w 0x22ec3be847d0926 0x22cc0a8876f0d4e 0x124245dc2f30bf2 0xea41d2832d11d6) (w 0x1dbc3be847d0926 0x21a643486ea926b 0x1da24e8c46f0ef9 0x2ada4f7c7770a26))) (q (q (w 0x220c24a49f988de 0x231a506c29d1413 0x2dc1fc825100e2 0x40422c819903b6) (w 0x22f417882f30206 0x191431c85fb0b5a 0x222436440b785a2 0x49c09c81490e1a)) (q (w 0x94610a876483b7 0x11a423784650ed9 0x231e23e8a3087f3 0x240250ec5470ef1) (w 0x1dea518c2df08fa 0x17ec4ec8a41853a 0x1d9423e84910c8a 0x5440a786c90dd6)))) (q (q (q (w 0x295e0e282c89487 0x296623788b71561 0x1d14532c0090415 0x5253dc20f04a2) (w 0x6841bb85bf0b26 0x1254248833d07e2 0x106c2b48567017a 0x238442285a11166)) (q (w 0xbd42f985f70bf2 0x1dc43b3877b053a 0x1dbc3b5843b0292 0x27436480ab0116) (w 0x2a86111820a8343 0x1da20d0c1a10ec9 0xc0344aa5874a 0xef428d8768956f))) (q (q (w 0x24107820b0e8a 0x2ade08e820f156e 0x68256cc2d90aed 0x8220d0c6a7156e) (w 0x21c255bc2b70366 0x26d4196842d0802 0x1dec2238a4295b7 0x54436481270efa)) (q (w 0x684091876f1487 0x24d43b441a18d4e 0x1dd249ac493075e 0x2b7e3b48add8a2e) (w 0x23ac3b98adb132e 0x224a570c11d0862 0xad410b8219049a 0x1df41698abb0aea))))) (q (q (q (q (w 0x1b244f983cf079a 0x1dc4075814d0ec6 0x19142c781a1019e 0x2b84248863b11de) (w 0x15e42cc80809577 0xf3c1e383c904b2 0x40c019810113e6 0xb7c24886450b5a)) (q (w 0x1bac0ac80b10efa 0x1cb43b3876b1576 0x2b840d08055019e 0x1dd41e28a248067) (w 0x2b6c3b4851713e6 0x33c3b98ae10066 0x24d2019c9d1023a 0x1df423e82b710be))) (q (q (w 0x9443a282090366 0x56416888bb041e 0x3c407687630dd6 0x15406780330eda) (w 0x1d543b140338342 0x29ec50180f10dd6 0x59a040c1a10246 0xa5414c8083006e)) (q (w 0x166402c80bd0172 0xd542c285790026 0xe9c3b483af06b6 0x116c1e783c706a6) (w 0x22f4040876d13e6 0x191431c85970b4a 0x1dc439687670922 0x68453d808b019e)))) (q (q (q (w 0x2ac3b5843b0016 0xcc091809d0d92 0x21a201bc9d10027 0x4c01b876d1406) (w 0x4e3b787650066 0x1d92019c85d1561 0x2743644037828a 0x4c0938123006e)) (q (w 0x153c50e40138342 0x141c1bf40378a9a 0xf6423a8357006a 0x18642bc83050b7a) (w 0x153c04185990b36 0xce412c83f300e2 0x2f405d841b0ace 0x16944708845053e))) (q (q (w 0x191431c863b0c7a 0xd621d849513c2 0xd41d483af1549 0x3ec3be877b053a) (w 0x1cb43b3805502b2 0x484093808b0ee2 0x2ac3b5800b0eca 0x4c092809d0d92)) (q (w 0xd452186a6806b 0x4e3b780130242 0x1db201ac54f0ef5 0x1443b4405986ca) (w 0x111c14e85da80e3 0x2e628a87768103 0x68606c80dd0b0d 0x94614b82db05e1)))))) (q (q (q (q (q (w 0xb6c17882530ae9 0x844109858084a7 0xb4c4bb8ab0852b 0x11bc02c83f8853f) (w 0x37c06d896280b3 0x94c22d82dd0536 0x22f447782f305ea 0x191431c863b0bf6)) (q (w 0x1cb43b384930673 0x76c009870d0ee2 0x252c47543558ef6 0x1cb43b3833886af) (w 0x1244009870d0ee2 0x1dec1aa83a906ae 0xd943b6835300b2 0x7744b1405983b6))) (q (q (w 0xb2c17885770332 0x1dc43968767058e 0x17ec31d88ef04a6 0x15e414a43398c8a) (w 0x94c19c81c50e8a 0x1dc4396876700b2 0x18ec47786450bf6 0x1d8c06d80df019e)) (q (w 0x22f41a989ed01c2 0x1c341b2876d0c72 0x1663be87650026 0x135419cc4f90419) (w 0x11c43aa4355831e 0x844109816686af 0xb1c12e82c886b7 0xf1e02486a686ff)))) (q (q (q (w 0x14da1e4c5270749 0xa6c2c443cf8a9e 0x29f42b382dd0cae 0x23bc42282510aea) (w 0x191431d863d0bf6 0x1c343b281390922 0x1dc4396854f0026 0x212c3bc83330862)) (q (w 0x1df41a385170eea 0x1dbc1a785130eee 0x12438643f38ef6 0xebc429865087f3) (w 0x145c23d84790296 0x88c3b286a70ede 0xccc21887710ece 0x153c1f9851b0e8a))) (q (q (w 0x212c3bc877d0ef6 0x145c3ba85130eee 0x822199c34f068e 0xccc29884cd09ea) (w 0x146c3bb87750e8a 0xd1c1a785130a2e 0x1dcc43843338696 0xccc3b483470612)) (q (w 0x1ddc2898aa48667 0x13d606782b687e7 0x10042a1459788c6 0x2a8c18985db8816) (w 0x7143b14651893a 0x22f41cc820914aa 0x1c3423784910c72 0x1dbc0ed877d0026))))) (q (q (q (q (w 0x146c3a282230eca 0x1db41aa84608caf 0x10241f984310cae 0x1d1428b87750802) (w 0xf1c1d287690a36 0x4c38683a50ed2 0x1d560248768878f 0xf1422b8353073e)) (q (w 0x113c22980a5085e 0x18e445e8333078e 0x1c3409b846f0922 0xf3a429c4310026) (w 0x19445518779092e 0x18e44a388530eda 0x10c409b83af092a 0x145c3ba80130e1a))) (q (q (w 0x29421783c50ef6 0x1da4227877d08a6 0xfcc3b9831314da 0x82a328c3c70666) (w 0x14c43b68aa3098e 0x194435382230cae 0x1d1428b87750862 0x29b43b4850b0a36)) (q (w 0x1dcc19983c70626 0xfe21e3c76f07e6 0xfce1df86a70026 0x3ac1fc4651878e) (w 0xf0c32b876c87f3 0xf1c418843108c2 0x19441898401071e 0x822328c7730666)))) (q (q (q (w 0x14a4266883189f2 0x145c3ba83c70a5e 0x1946328851b0e8a 0xb1a429c2230411) (w 0x149c104485d838a 0x176a434c1c5120a 0x16442b48bb893a 0x1df43b2813708de)) (q (w 0xe9c1d483bd0d4e 0x1da41e384310ede 0x24d6009870d0ca2 0x1da43b98acf10e1) (w 0x24d43b646518ca2 0x14b410546518ca2 0xdac1d344c7898e 0x63c26384d2926b))) (q (q (w 0x14a426644c793ba 0x1d1426384a313a3 0x125431e88450a2a 0x1a9c009870d026e) (w 0xea43b78431077a 0xed418984010ef6 0x1dd419985130ed2 0xf1c32887770a22)) (q (w 0x4c38643c78ee6 0x77403e8892898f 0x27cc2bb82f10332 0x3841698ab1056a) (w 0x832328c46f04a6 0x14cc4e949dd801a 0x1d8c27d820b0ca2 0xe8c43485230a5e))))))) (q (q (q (q (q (q (w 0x164009870d0ee2 0x23bc322858f0bf6 0x1d940ed84910c76 0x1de202cc77d08de) (w 0x1dac22784ed1176 0x1d1428c87750656 0x124431c88e100b2 0x1df43b2846f03b6)) (q (w 0xf1c18a83330862 0x2b3c196844e80b3 0xf1c19980590eda 0x13ac2b940598ede) (w 0x82c4b9820c83b7 0x21a62a788aa8ca3 0x1ddc288832f0ee9 0x82a02cc3c700b2))) (q (q (w 0xfe416348ab8992 0xb7c3b186eb038a 0x17ec1798ab10596 0xebc0a584950c8a) (w 0x83c11187650d4e 0x11842798a4e87f3 0x12435386570eda 0xfe429880130e1a)) (q (w 0x144c3bb84310efa 0x146c3a285170eea 0x100420480590ed2 0x13ce3b983330626) (w 0x1d141118987078d 0xf0c02c87690a36 0xcce27980590666 0x1df419983f91155)))) (q (q (q (w 0x144c3bb83c70862 0x146c3a285170eea 0x14c2199c0590ed2 0x1d1428b87751156) (w 0x144c3bb850b0a36 0x13cc1fc877c89e7 0x144c3bb851b0e8a 0xf1c218833307e6)) (q (w 0x1663b780590ed2 0x22ba199c40107c5 0xe041b543c791c2 0xfe645f845687e7) (w 0x243420c44f38922 0xe141b3465788ba 0x5d23a2c50109fa 0xd3c18948ab8ee6))) (q (q (w 0x22be24e88bb149e 0x43c08881eb0085 0x25ce19683a083d7 0x261e10784d70a61) (w 0xe7a210c42110e1 0x2421648718772 0x135c0bb8970943b 0x118a521c4cd09aa)) (q (w 0xbca53dc3130812 0x234c17a497792ee 0x11942018abe91a7 0xe8c1a28aa588ce) (w 0x9841204345874e 0xe9255dc54b0a86 0x10b21f9c3a707e6 0x152a437c3a510de))))) (q (q (q (q (w 0x2afe1f0854304c2 0xf8455f82410a95 0x29ee4e68a7a95c3 0xbd4571c20f0411) (w 0x2b9e0c5865095cb 0x2b6a574c18d0501 0xa344694aeb8156 0x2bb61de86b291a7)) (q (w 0xcb44da84010859 0x140444f84fa95df 0x2bc619584d4913f 0x14ea4a2c9450a75) (w 0x140c27f453b845e 0x8bc1384af386a6 0x12bc566880895eb 0x21bc4f54af7895a))) (q (q (w 0x1082437c32b1352 0xcac26944218802 0xd3c1a4842c9353 0x17cc465827095f3) (w 0x10ac1928a7a95f7 0x8545584a7b885e 0x2bfe00584d495fb 0xf92580c0a90501)) (q (w 0x54435a4b038806 0x26561918994960b 0x834583c2c10505 0x13f41c285009613) (w 0x12c02886a29617 0x1c5402386ae961b 0x14438d4b0d961a 0x2c4604d841a961f)))) (q (q (q (w 0x1aaa589c2df0df1 0x2c563d08711026e 0x13f258bc47d0921 0x2c340594b198a1a) (w 0x1e6c02887109637 0x2c7e2c285ca963b 0x822590c81102e9 0x62c1064b23857e)) (q (w 0x2c9e38f8174964b 0xa0a594c7a502e9 0x1a12595c18b0146 0x196a596c5450d0e) (w 0xc5c2b346718ce2 0x2cbe4c782c6862f 0x1352598c32f001d 0x12742674b33893a))) (q (q (w 0x2cde13182c2966b 0x2ce60d481a50409 0x194259dc40307c5 0x2cba59ec20d0382) (w 0x96c59b4b2f837e 0x11bc2388706966f 0x2d060c5820a967f 0x2d0e38284470d85)) (q (w 0x2d163fa84470da9 0x2d1e23389cd06d1 0x27ca5a4c18b0505 0x11f43fb4b4b88de) (w 0x1f4259fcb3f0dee 0x213c07e4b4d9332 0x2d3e12f82c2909f 0x8320c0c1810415)))))) (q (q (q (q (q (w 0x7143a24b51831e 0x2d4e00481228e8b 0x21da5aac1c50a01 0x15344fb4b578012) (w 0x24ee59f893a93ef 0xbba5acc18f0415 0x70458c4afb95f6 0xf0e18683c296b7)) (q (w 0xc4a5aec35908b5 0x83c42143c18782 0x2d7e07784629087 0x29b25b0c46f0e31) (w 0x146c38a8b63876a 0x283e0c18a0e96cb 0x28f25b3c1af0501 0x1c7c1b3830d0c92))) (q (q (w 0x1c2a5b4c49d065e 0x2d9c59381c10a36 0xf7c2a1855d0482 0x293c5b483630626) (w 0x1c7c194800d0016 0x2d9e1978715093a 0x2d9c155851b1109 0xf8a442c32f0e2a)) (q (w 0xcc4194831306c6 0x1c7c442854b0d0e 0x2c640c44885893a 0x13f41ef85430aba) (w 0x221458583290626 0x2c2c1b3849d0e3e 0x2216197849d110a 0x2d9e24e83e31479)))) (q (q (q (w 0x148411e820b038d 0x140454181e50312 0x13245b3849d0d0e 0x127438f8331149e) (w 0x15740c444c9910a 0xc4a0c4c3df0a86 0x79438f81891546 0x127444285011506)) (q (w 0x10fc33541898992 0x62619481888993 0x151411e818f038d 0x137c5b283128a43) (w 0x1574425870b0e3e 0x62426a816f0a42 0x127426a818f093a 0x1a1c2af45218312))) (q (q (w 0x2c9c0e186370a8a 0x127426a81a70a42 0x212a290c1891096 0x148427e81890a3e) (w 0x10fc36b4189893a 0x10ec40145218872 0x1b4a31bc5210dc2 0x1b12335c7d9088e)) (q (w 0x19ac3f2470b888e 0x10ec40048858c6e 0x6cc1014b658dbe 0x2da60c4872496cf) (w 0x2dae0d581a70415 0x24ea094c1291579 0x184a55ec46908c6 0x52c38d46138b9a))))) (q (q (q (q (w 0x13fa446c88d0d46 0x2140664b6d8366 0x1d563aa86a696df 0x231616881431189) (w 0x2c52199c4230665 0x14843354b15911a 0x19ae0578b488a43 0xf5a51ec9331479)) (q (w 0xbec56843d785fa 0x28c60a18a3095a3 0x202333c4a70ccd 0x35c05b40818292) (w 0x15fc2ca8052816f 0x16560c5824480a7 0x286a5a4c46908c5 0x49250dc84b093a))) (q (q (w 0xd941a24b7181ee 0x1f541d786c096e7 0x1a841d786f296eb 0xc541a9865696ef) (w 0x4f437746578746 0x16e42f282a0827b 0x19e01e80668543 0x20d22f2c18b1601)) (q (w 0x20540ba483586ca 0x1f8c2a787e696f3 0x2df629384fa96f7 0x812450c1bf1141) (w 0x103c1d24b7f8382 0x8fc596440f8416 0x20442a788189703 0x2e160ba8b83902a)))) (q (q (q (w 0x5d25c3c4ad02e9 0x341d24b898472 0x2e361f085429717 0xe9a5c7c0ef08c9) (w 0x2e225c8c50113a6 0x2e4e16482c705ce 0x8fc545800904fd 0x6145c4827e972b)) (q (w 0xd1c4d64b978012 0xb0a4d6c42b085e 0x26725ccc2290596 0x5fc105499d862a) (w 0x2e760c6827c9737 0x2e225a4c3c51691 0x2e7e13f8281030e 0x27de22c89f70ae9))) (q (q (w 0x1c8a5d0c8690921 0x25c25d1c7250312 0x25c6149843f0126 0x2e1a5d2c22f04e5) (w 0xaea59ccb371672 0x118406783c5128a 0x20340ba494588ca 0x2ea63e58174974f)) (q (w 0x2eae28c85151035 0x16ca5d6c0d30ded 0x3845d64baf8cea 0x2ec60bb8b66975b) (w 0x2ece04d808f0da5 0x2ed606b80e10dc9 0x1daa5dbc0d50dd9 0x2ece5d986c90122)))))))) (q (q (q (q (q (q (q (w 0x4be09781330d69 0x5d25dcc7fb02e9 0x11c3914bbb9012 0x26b42314bbd8d76) (w 0x20ba4e6c3e1139a 0x2a621a4c349069e 0x118c4d383491496 0x26c13a434987c2)) (q (w 0x292e0e28990905f 0x2efe1f089ab10ed 0x492587cb0f0f8d 0xd8c27f4bc1813a) (w 0x2f161de85309787 0x2f1e146813105e1 0x4925e4c52509f9 0x2e5c1404bcb8152))) (q (q (w 0x14bc4188686979b 0x20c61d283a712f6 0xacc15a802d0379 0x14ee1e6853a979f) (w 0x6f42e686610a11 0x15642ec867c8b9b 0x1f3a2acc24d046a 0x151a5e8c51b0a2a)) (q (w 0x5bc4db4bd3847e 0x2f563a8845a936f 0xe8c20784f71789 0x24c4207c3bd0412) (w 0x1e7425a82190d62 0x155c56344f7841e 0x26243c24ac78a9e 0x2f163ce87e705a6)))) (q (q (q (w 0x22cc30383b10925 0x15d414b869902ce 0x52c222844112a6 0x15cc45c825097af) (w 0x11ec3038a3902ce 0x52c10b8ac717ae 0x1ecc498840f0d62 0x1e743f387350fb6)) (q (w 0x11043f0820f178a 0x2f5e3f287d9088a 0x15d42bb81dd158d 0x12d427b8bd697b3) (w 0x2f5e3f085190e9e 0x2f645edc4790c0d 0xec41d988ef02ce 0x233c3958683052e))) (q (q (w 0x52c10b8ac70ac6 0x24c425b840f0d62 0x12d439a87db0f66 0x1e743f387d90fca) (w 0x1d3c27b820f178a 0x2a1227bc7e10a32 0x2f5c27b4bd9853a 0x8ec57d876a89ef)) (q (w 0x15345bd85450452 0x17dc42284c30aca 0x136c14d817505de 0x1f9424b87dd0326) (w 0x11ec283857697af 0x2b1c0b0864b0c0e 0x58622284410a9e 0x13ec5eec3650fad))))) (q (q (q (q (w 0x15d45efc50308de 0x23bc0b08be18ae6 0x1ac40a582f30bea 0x1cd43ed87b3081e) (w 0x1e743f387d90fca 0x24c424b87e1178a 0x1e7425a8bc517ae 0x1f8424b8b5b09ee)) (q (w 0x29542e9871697af 0x2b2c3eb89bf08de 0x17cc49880cf117a 0x52c1a98ab1053e) (w 0x71435884fb0f0a 0x88c292852f0366 0x125c4428bd71792 0x1f9c3ec87e1096a))) (q (q (w 0x12524dfc4f70f3a 0x17e43eb88b305da 0x52c48082f308de 0x1f643ce840f0d62) (w 0x2f5e4988bc50fce 0x27e43eb83651261 0x1ac427d87850296 0x2f241118525038a)) (q (w 0x12d424b89bf17ae 0x1e743f387d90fc2 0x1d413a44f789ee 0x2bec2f982371196) (w 0xb6c34649bf85de 0x13dc28c874e8d1b 0x15a442382ee89ef 0x2bee5e48208908f)))) (q (q (q (w 0xb4c3c28bc9838a 0x4e4444871697af 0x2f8e0a486d3024e 0x2f962a689ff16f5) (w 0x50c38b8a010de9 0xbd45f3c1270272 0x13da5f4c89d0f0a 0x2f8c55844f78a22)) (q (w 0x2f764f68bdc97d7 0x2fb623d84790c11 0x284a5f7cb811729 0x11ec5ed4a13888a) (w 0xde42aa860697b7 0x2f6c24985770aea 0x1ecc3008be31426 0x2fc616987d90fb6))) (q (q (w 0x153c32d8bdf0ae5 0x64c11d88f497bf 0x2c6444b85890ed6 0xacc0d981fb036a) (w 0x15342ab85450452 0x2f8416987350fb6 0x146c3e18bdf0fc6 0x23bc45987e517e2)) (q (w 0x17d42fc88cb0bce 0x192c3f084970be6 0x13dc24c86430c9a 0x2fac5f8c2d30fb2) (w 0x14ac1054beb8fb2 0x1e125f9c635031a 0x125c5e44beb97d6 0x211a5facbeb0fc2)))))) (q (q (q (q (q (w 0x5e4267816109ae 0x1dac47389bf02ee 0x1f6c3d9855717ca 0x17643ef84970e6a) (w 0x1f6427b84990c9a 0x2fd43a78beb0556 0x1f945ef8be10fca 0x1f8424b851b0f86)) (q (w 0x23bc5fa874f0fb2 0x29442b241618bea 0x1f9427b87df092e 0x8a40bc88968bb3) (w 0x2dec5f285450ed6 0x1f9414d85d90a9a 0x17dc42285f31196 0x2fac24b8bd70e9e))) (q (q (w 0x1f6c16e85890fc2 0x1cd427b84990c9a 0x1b4a0b0c16105b6 0xa2c14c876b114a) (w 0xbcc16d82dd0b12 0x1cd43ed8be9050a 0x2fac0b085d997ce 0x126432687df0fb2)) (q (w 0x284c5ed416189ee 0x13f428186010aee 0x1f6c3d9874f038a 0x190c32587e1092e) (w 0x18063f284f70932 0x233c2b2844509b9 0x84414a8ac7052e 0x1cd43ed86010426)))) (q (q (q (w 0x13dc24c85fd0c9e 0x17dc42285f511de 0x2f9c3f285f91166 0x2fc43c281610fb2) (w 0xb6c14a874e8c03 0x1cd43ed8601178a 0x13dc24c85fd0fc2 0x239a300c161041e)) (q (w 0x2f8c327c2f11212 0x83c3ef874f0fb2 0x13dc0b0860105a6 0x1b4c4fe8716908f) (w 0x9443ec8bd90272 0x211c10a82950d62 0x1cd43ed82d30fca 0x58427b84990bfa))) (q (q (w 0x63447346d38c02 0x7145e2820505e2 0x2f9c12882950e9e 0x1b4c3c287d90fca) (w 0x1f7c39a87db0c02 0x13dc24c85fd0fc2 0x294a0b0c161041e 0x1f0c3a78601831e)) (q (w 0x1f7c24b85130a2a 0x239a0b0c16109ee 0x2f8c1788285173a 0x1b4e28a874e89ef) (w 0x1f9a39ac17710ed 0xf5a0b0c79d02c2 0x3bc534484780f6 0x294e1e28536937f))))) (q (q (q (q (w 0x1bd2534c18d10ed 0x11bc23e87d7137e 0x6cc15d4ac788d2 0xb1c0678bdc97bf) (w 0x2e525eec35309f2 0xbd447382f5050a 0x17140be4be18f3a 0x2fae2c38bec97cb)) (q (w 0x186c3e18a130609 0x11e43eb83d510ce 0x1f4234846f08f6 0x14dc29c8575078a) (w 0x1f6c3d987e316f6 0x1f943f387d902c2 0xd54194831297e3 0x15d423787d71546))) (q (q (w 0x8a434385450a9a 0x241c27d81b30566 0x1e7416987d90fba 0x63c26743558fce) (w 0x115a1aac3550a3e 0xde4220844507ae 0x29644fc846f01c6 0xd940d987d7053e)) (q (w 0x140c27d84fd06a6 0x22f43f287d90fb6 0x1e743f38ab10be6 0xf7c4ca831287af) (w 0x153423785430fae 0xf5c52cc5730aee 0x1f741aa89310c06 0x23bc2f985e705a6)))) (q (q (q (w 0x2f8c3f38ab10bea 0x2fd6299879d0fb2 0xa0a5fbc52f0749 0x14bc47a823b0af6) (w 0x62c1058221043e 0x2fc45fa849d1262 0x17d447785f91166 0xb4c55885f3128e)) (q (w 0x1e743ec8be30fce 0x14bc19c83a297f3 0x3441843398416 0xce40bb88970452) (w 0x1f943ee8bf90ed6 0x2fd424e89311196 0x23bc2fc88b317e2 0x2ac42f989470bea))) (q (q (w 0x1f645f187e705a6 0xf7c54343398f3a 0x27b442384569063 0x13fc1a983650fae) (w 0x1f643ed850306f2 0x149448248478fce 0x15dc1658bc517ba 0x124c2208445108e)) (q (w 0x1f9c4988ac70922 0x1e743ec8be30fca 0x22f447788b3038a 0x2f842f985f50bf2) (w 0x1e743ec8be3093a 0x2bec29983390f0a 0x211e19c8785038a 0x22cc44b8b9917e1))))))) (q (q (q (q (q (q (w 0x17e4465894711de 0x239c5f485f30bea 0x1f940bb818d0ed6 0x7143ce87d917c6) (w 0x1f9c42383390f0a 0xce43c284a110ee 0x29cc2fa476b908e 0x13f4179850314e7)) (q (w 0x211c5bd876b17ae 0x2f8c19c8785038a 0x1f943ce87e70fb2 0x1dae41984928673) (w 0x1274419c5190fbd 0x2962423c3390e9e 0x2ac41eb85f511de 0xb4c29987d90fba))) (q (q (w 0x2f8c30187e70f3a 0x1f0a1ebc79d0fb2 0x1d3c1eb8a598a36 0x1d3a1ebc8470672) (w 0x124a419c3391066 0x22cc5f38ac71372 0x2fbc4738be90bf2 0x1e7442383d70f0a)) (q (w 0x296441987e70fb2 0x2fc21ebc3390e9e 0x17e44a388ef1166 0x2ac4423c5f30bea) (w 0x2f8c3f3879d05a6 0x29661eb879d0fb2 0x2fa42fc88b30ed5 0x1f643ce8be70fce)))) (q (q (q (w 0x239c0c8827c8ed7 0x2b1c27c876b050a 0x14223b5c7e70fb2 0x124c2b8866106f2) (w 0x17ec45986910bb2 0x1f9c33c8677128e 0x1f643ce8be709ca 0x8a43b582c28bb3)) (q (w 0xb2c16e85d90a72 0x2dec0b08ac70eb6 0x1f9c1eb87e30fca 0x1e7452c878517ce) (w 0x24fa1ebc8330fb2 0x1f0c1eb832f13a2 0xce43a788330a36 0x1f8428887de8673))) (q (q (w 0x19422ecc33907af 0x132c5fb4661831e 0x1982265c20d0412 0x14543a785d90672) (w 0x134a3adc3390fc2 0x63c19787570a56 0x132e3e186010996 0x1d6c19c87e10a26)) (q (w 0xce43f086d30bb2 0x63414287528673 0xde41d98a388bb3 0x15d42bb84930aaa) (w 0x17e445985f511de 0xd9441888668da7 0x1f74234846f0fae 0x239a3a9c7e70fb2))))) (q (q (q (q (w 0x1d4c36982f11682 0x1f8420786b1042e 0x83c3f287db0f66 0x1f645f187e705a6) (w 0x19843ef440f8f3a 0x1e1420784e50a22 0x179c4778354881f 0xd5624e85f30bea)) (q (w 0xbc427b823b11cd 0x2d6c50788f506aa 0x24c428987e1093a 0x1e14169840f0f86) (w 0x1e743ec8be30fce 0xb4c42343558672 0x2d02207c7e70f3a 0xbc447384f7841e))) (q (q (w 0xb4c19c87e1081e 0x1e743ec8be30fce 0x13ac2cb87d6881f 0x15cc1e2846908de) (w 0x251c47785370aea 0x5842f985f50bce 0x1f9c3ce82d30fb2 0x193c3f28b7b0fc6)) (q (w 0x83c20785110fbe 0x2f8c3f382d30672 0x1e141aa879d0fb2 0xd561de893e82c3) (w 0x146428d87df0f86 0x103e3a782150d62 0x5863ce833902c2 0xce410789890fc1)))) (q (q (q (w 0x132c3ef459782c2 0x5842cb85110a26 0x584207879c82c3 0xef456541618672) (w 0x103e0c686508673 0x15e2265c4a11791 0x16ec546459781ba 0x142c1b084fe8b77)) (q (w 0xf561ea853c8c9f 0x14fa330c50b1785 0x341f9453f8116 0xf8a369c20d0d63) (w 0x116a3a7c54b0d0e 0x27da277c57709de 0x82a3a9c8ef1216 0x163c55b475b8306))) (q (q (w 0x1f660bb88968ed7 0xffc035833b0bfd 0x124c2ba837b0046 0x40c080811b0922) (w 0x16ac2da88b30d22 0x11f415a85ed0bce 0x177a011c2d901a6 0x30a1bdc0e108de)) (q (w 0x16ae1318269000a 0x280a2e2c5c50b01 0x179c4c947db829a 0x17a44c947dd8be6) (w 0xa440bc82708fc3 0x165e06c859682f3 0x1262418c0950af1 0x14e2419c5810bfa)))))) (q (q (q (w 0x192c0b384990aa6 0x239e0268584908f 0x1d4a498cbb30e2d 0x38446a846f01c2) (w 0x7060e084fe8ea7 0x27460f081e909fd 0x24a21dfc3bf0781 0xf0615b82b300f2)) (q (w 0x179c42088870569 0x38417985f30b5e 0x15a41fb855a910f 0x21408849298aca) (w 0x27de1518b6e8223 0x2966381854f0e0d 0x2a1e41185130fa1 0x8da546c28f0dd5))) (w 0x11bc3fa45d78bae 0xab7905a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(9,12215115830),(14,65288783422205408773849233),(17,20771215915279992755492794126762762269),(25,309517654212968340240143351840),(26,819723859510845494),(27,63475320946320323218677814),(41,23576488659887274332389386),(44,14564114486),(51,7674638263316085186705),(56,927841582420713503),(59,846853145309220565352855535686),(64,4464548965583463874585),(89,1425454),(91,58654213782778251633642296189116481565),(92,128655074705455),(126,12618090910408166268950),(130,36574286084320138514137113),(136,66497856869815823421882521),(143,87421510402081),(148,10551785325185745502233),(151,79167052046361),(158,702614872478982169),(176,1753174),(179,14905419600110310195234),(188,11437526291494759424041),(190,1324114368627277863),(192,11812593833),(196,1094503917570736158),(208,15089733922307694649371),(220,837765196256469035),(222,10994736874783114616842),(224,1062978718233125037),(237,14020088509751536091179),(245,66498447071048940483936400),(269,247603725700719154157431570448),(277,2028404386284037923462673126932490),(278,1094477526070509718),(281,13893157009),(282,11289920813158069854226),(283,11289920815357093109778),(290,1089973376687325334),(295,70124486732194071539032209),(296,11806479223652350337056),(297,114859759342597481028821024),(316,102266997989527),(330,117269494144196338226946082),(335,37781330205425513064038426),(336,2028399433919380983149711151349784),(348,1418702609883824188),(374,129207314800721),(384,1282437145588709876344517400990511179273355296),(385,1715924790516842528),(386,14794739153262386675778),(395,36574286124867380446691360),(398,1468229558850879559),(409,119861331779735),(412,129207314800785),(418,1026941125456904346),(420,8966167083895043580058),(422,127007620407462),(424,65289669010057027776749704),(426,15503843473),(427,29319808829428677921341469),(429,122105197422654854925770786),(430,12175328513094859710474),(445,309514329630138465305336471574),(447,102816485294234),(459,1819510327638032423),(475,1026937277300465809),(479,125358554357905),(480,52174511276858908223245567086349860904),(481,959381633421082768),(483,1544801199621603384),(484,130306021048497),(487,13651153631026661310546),(488,12766079194713517867079),(490,7505328435577908255056601729613842),(491,128658297241686),(492,12470512453668838203410),(505,128657491878086),(508,1589821252104241226),(514,1103511116020621519),(519,1053969318881452207),(523,73450951463264434129682638),(528,1026940026482221263),(531,1026942225236975816),(538,122408203798455938494070850),(552,1697892797673570336),(575,2028478672963555933725056765018140),(579,14832844956),(580,12987052816778589241376),(581,121510196510876),(588,194620672491619),(589,1621353595046060072),(591,15705358563),(592,16242229475),(593,16242262243),(608,13651113095330674655303),(611,12214255646),(612,4464634531228745654297),(613,1090000317876494511),(622,1621353597059530792),(625,128108541313192),(630,12618090910408166268998),(631,7708172341677700124820318760296474),(633,29319845736440270149992480),(634,1414215499172503594),(635,12282355761),(644,1639370194860736556),(647,1044948926762188973),(654,129207784661199),(656,117657945710681),(669,111829918476942290041921591),(671,10670530583),(684,36272091640008663909163026),(685,13724936101522781667380),(687,16443408564),(700,1751936541212688394),(701,13960339607),(702,1769950939722170378),(703,1787965338231652362),(704,14315123789751604543522),(705,2312442300355490579888528234397714),(706,1823994135250616330),(707,1842008533760098314),(708,15089887040847405711394),(709,3449143),(710,1932097572630560800),(711,3547451),(712,37782916774058281973399612),(714,1089973376687399062),(715,14351864159359312584731),(718,3350805),(720,3449113),(721,3514649),(722,3547417),(724,3416349),(725,6973684503214724161686),(726,3547421),(727,3383583),(730,3514655),(731,3547423),(732,14499591230488700059682),(733,269902968788123804504984715298),(734,14794739135668052885538),(735,14499591248083033849922),(736,128452353245149422426865676),(737,36573843362462369485094944),(738,10884029392041627942946),(742,32947139636541134836424714),(743,133055538471123),(744,3186995),(745,87421711761561),(747,282270278373146871829142585354),(748,1040432130981044275),(749,133605831155925),(751,29319845686869884500394006),(753,3547447),(754,101167352111263),(755,3383611),(756,3416379),(759,1062978719844098255),(760,1022601344229814078840305811543),(765,3547457),(766,3187043),(767,247613398103517356855681761290),(768,127008761307311),(769,129207784562893),(770,1765469334891249710),(771,14942313105852063088706),(772,15052993570294320398402),(773,3187015),(776,3187019),(777,2711851),(778,1819512530419695662),(779,1837526928929177646),(780,3187027),(782,127008761258150),(784,13892198471),(786,121510465020114),(787,3514711),(789,2842945),(790,13892198475),(792,3514715),(794,1044962122311065775),(795,10201276503),(800,1040450275608510671),(801,3252579),(803,127008761258167),(804,1040451374918820039),(807,129206509478058),(808,128655344132262),(809,11585118278274758623261),(811,515045625596097268704669745178),(812,3383659),(813,14020088512500852293692),(815,29319845722928921511723030),(816,129207314784426),(817,1418702609883955260),(818,11806208973589243494429),(819,2454431560583041301546289728946210),(820,1053945129088696474),(821,118209782366383),(822,120410483581133),(823,309521584070535900715876286496),(824,13688047119174080364604),(825,3416435),(826,3449203),(831,133605831188693),(834,16443408569),(835,133605831123122),(838,123617277192009961460531234),(839,13355974815),(841,1589839395187032124),(842,1040449725315334227),(846,129206576603341),(850,106393995490237147035402272),(856,128657491878055),(873,1053962173465092266),(901,5829855740962542395422),(917,36574286156395326617550880),(922,129205167054887),(930,8670987648019868377263),(931,963220717485135060304172531784),(934,27808651550416138681237526),(935,1094498968896454834),(936,1562782060006162458),(937,8458542304514273450104985848602655),(938,927841588460568607),(939,1022419931562893483),(940,14429708442),(941,127005405601961),(943,127008761307319),(944,129208120205519),(949,15975673097578183352346),(1004,11437733493362508881970),(1005,120407194837145),(1006,11843327642267988451354),(1008,15385102504420222361626),(1047,11437373169657520111647),(1048,117570471175457090184601610),(1049,262474119626695491017844785186),(1050,129207314800841),(1051,1035907085977903135),(1052,2629919),(1053,1445673074652561430),(1054,126454038577241),(1055,11437373169657520209951),(1056,10551947470165694996502),(1057,1950155949793017888),(1058,3449209),(1059,549957784193497929607120731413282958934050),(1060,837722313356206107),(1061,1094503917638443206),(1062,1026940026482163865),(1063,284755528881373903497283764246),(1064,93696068076206599713513494),(1065,11745443985),(1066,36574286124865180886564896),(1067,12986944725439260139551),(1068,2892063),(1069,3088695),(1070,1058449279075868826),(1071,2892091),(1072,1589803657770385434),(1073,916177787583101432530488442964),(1074,36574286084320138245832736),(1075,1058466873409683663),(1076,13023964332520536506428),(1077,129207314866383),(1078,1094495670428688586),(1079,1040456872678252694),(1080,113813011112134),(1081,113813212455110),(1082,129758144512043),(1083,129205167055014),(1084,129205167120559),(1085,127558852665527),(1086,1094478076094898346),(1087,86441553801713007995387935),(1088,13960339527),(1089,1589806406348177440),(1090,14362542169),(1091,3732416480631746550397719739105311),(1092,10738720921),(1093,127008090284185),(1094,86871082803233),(1095,871575682010008341325995057232),(1096,127558852591791),(1097,282280554095039643588122443794),(1098,118209782210714),(1099,11437526296992653131814),(1100,1094498968695120022),(1101,12282306713),(1102,11806479192865622130736),(1103,1058470170803519662),(1104,12550791341),(1105,15772016813),(1106,127005942538393),(1107,2629947),(1108,309514328670813196232205615135),(1109,819754099772031030),(1110,118208238706841),(1111,8966176092744169758924),(1112,55314591967526261657600136),(1113,3514721),(1114,2892097),(1115,1445708812874547232),(1116,3121473),(1117,1094503917571219669),(1118,3383643),(1119,2892123),(1120,118761685901462),(1121,2580767),(1122,29319845686888028321480733),(1123,37782510927659966457446429),(1124,1040449725382910154),(1125,3383607),(1126,36574286156372784414244886),(1127,36574286084320138514333728),(1128,2629943),(1129,19647073926779507122053142),(1130,1414228693312036890),(1131,2810167),(1132,1292563883072208918),(1133,3449175),(1134,2810143),(1135,26599578080272879938953242),(1136,3383639),(1137,16443408573),(1138,2547999),(1139,14942159963120948469778),(1140,1040432131183337622),(1141,117659958714422),(1142,2892119),(1143,3416445),(1144,6442917943),(1145,12214599737),(1146,963869287847886934),(1147,14315123807345938333762),(1148,98967590600828),(1149,32040297801471359153487882),(1150,133606032556210),(1151,16309330098),(1152,29319845722916825407553568),(1153,1058448728581857446),(1154,1062978718233223343),(1155,1094504467595583658),(1156,127005875372207),(1157,3416411),(1158,2842967),(1159,1094503917571162290),(1160,127008023118031),(1161,15503843530),(1162,127006881996969),(1163,1044962120432017583),(1164,127005875364010),(1165,126457662914590),(1166,8486484121853924925523),(1167,8929260079443331440723),(1168,128656686170142),(1169,85766269542459),(1170,8486340029205837258813),(1171,8929061886975671803965),(1172,931043344219167655751412285492),(1173,1053928081825734717),(1174,13824950319),(1175,13825851456),(1176,7896026205551489368087),(1177,16309330130),(1178,1053962173465329862),(1179,15704260655),(1180,15704899680),(1181,14631010397),(1182,8523368653936024666248),(1183,15503851727),(1184,11806208971939372072977),(1185,11745411121),(1186,544759813427198308464242081834),(1187,3383667),(1188,3039553),(1189,14430109903),(1190,716158662750707862),(1191,968361341596418201),(1192,12416630957),(1193,37783211921949166198521888),(1194,37783211921949165929889821),(1195,3039543),(1196,102816753819802),(1197,127008761372879),(1198,1445688469694595098),(1199,19647258443769736931311642),(1200,1094477526070542490),(1201,247607957051759260403119570954),(1202,13872496542212319518776),(1203,13872496542762679066649),(1204,86869271273502),(1205,35063091961344202671177750),(1206,128649974456375),(1207,13651153631026661179442),(1208,4464580488031405129753),(1209,118211460325578),(1210,83567246254135),(1211,19647258443765338347929626),(1212,15503843529),(1213,125358554357967),(1214,3121467),(1215,129207314800838),(1216,11806461178466844147744),(1217,1589837195895308344),(1218,11744403495),(1219,129756331581489),(1220,129205167063215),(1221,711635265403674654),(1222,79171280035871),(1223,12685009069),(1224,11745444009),(1225,11585073225236054728730),(1226,1695945),(1227,127008090284182),(1228,927808051544481870),(1229,1058466323049865370),(1230,1040455769877454919),(1231,1396207697464320022),(1232,35188197744665),(1233,11208482970),(1234,986404330495271062),(1235,1094495120404332698),(1236,1044962121573064870),(1237,14430126247),(1238,8412710711340798935190),(1239,118211393175753),(1240,13893189799),(1241,113253993013265),(1242,118211594543254),(1243,12416557208),(1244,15503843409),(1245,13872496542762007986201),(1246,15828346860562681626656),(1247,8670960626971927077021),(1248,1094495120471548054),(1249,1026938926232289433),(1250,14429716639),(1251,1094498968963555482),(1252,1058466322915647686),(1253,118211594494102),(1254,8966144560948835467414),(1255,10551929440923711389721),(1256,129206173704365),(1257,133056142303399),(1258,2842911),(1259,1292566082363932698),(1260,11806479192865420607517),(1261,986391685037965471),(1262,13356097706),(1263,1544788004408262688),(1264,29319698144468883111936022),(1265,27808651491856696322809878),(1266,29319698112917294823981078),(1267,10551803340134145040406),(1268,68916704768358342830153928),(1269,1040449725517127830),(1270,12765709902292852490266),(1271,128656686366774),(1272,1562802403186245664),(1273,29319845736440270149648410),(1274,35063091961364546388115530),(1275,65288746582760457151651976),(1276,309514329630174497402702397472),(1277,87421443293329),(1278,10671562897),(1279,1099011914909311159),(1280,102815075917981),(1281,120407261962397),(1282,118208171548817),(1283,13356171447),(1284,29319698112935438443741216),(1285,1292563883072307222),(1286,299610809205174961963494801433),(1287,127008761045161),(1288,127008761110697),(1289,12987052816778052313120),(1290,1873550777474809888),(1291,1044962121573015718),(1292,10551929453568162258970),(1293,133606435258599),(1294,118761685827751),(1295,1089973926376063130),(1296,1589839395724034140),(1297,14564376781),(1298,127008023134358),(1299,1950162546862784544),(1300,309521584070549411513952895005),(1301,1855551773738893404),(1302,12618009843415447429145),(1303,15975443353523779272733),(1304,4612122915974116933661),(1305,10671570977),(1306,14497276114),(1307,13318999627365622546498),(1308,269902968788159846498022473772),(1309,2515308503280075497729613917339700),(1310,133605831114962),(1311,8966176092744169717970),(1312,819690870134980633),(1313,571996609764109550677930729494),(1314,824256049930616982),(1315,777500098112323837167787278395),(1316,109413689344166),(1317,129205167055017),(1318,1711502556964552764),(1319,15571149026),(1320,15503999081),(1321,1666447868389384290),(1322,12765561280205473407007),(1323,1058448728716075162),(1324,1089956879851757596),(1325,15772278989),(1326,269902968788159846498022473789),(1327,1765468785135386664),(1328,544755279439118144216222564496),(1329,259998239548003133278107533346),(1330,11812593815),(1331,10671595673),(1332,1058472918575931567),(1333,12282232991),(1334,1058460275534569670),(1335,10551929440373620023313),(1336,32947139645564276338475018),(1337,1445724207648178236),(1338,120410079993883),(1339,3039579),(1340,29319845722916825407553565),(1341,69823878784448976383066262),(1342,113652309244507546731610184),(1343,8634067138824441004186),(1344,972895731106177177),(1345,1094504467595583690),(1346,11806353092076122865689),(1347,133056612122738),(1348,8929206035155875692742),(1349,1094477526137757862),(1350,6715317470896962609180),(1351,127008761372873),(1352,1026942225773822109),(1353,2150183021712667094620374800023562),(1354,2028448958170856153064497570111506),(1355,824258249557745814),(1356,133605361385687),(1357,127008090284191),(1358,87421711761553),(1359,1089998115900416159),(1360,11745411217),(1361,129207784661197),(1362,8412701700842472407194),(1363,7674768884197953249416),(1364,127008023134391),(1365,127008090284215),(1366,8929215044004330766538),(1367,11806479192865622130720),(1368,11806479192865622065184),(1369,8929070911221921120426),(1370,10671538209),(1371,119854821285981),(1372,8966176069101918019757),(1373,1094498968359354550),(1374,115459191160925),(1375,1094498968963571893),(1376,1094478076094898330),(1377,6494033124652764766344),(1378,9003105606939157643476),(1380,8523422702080295076047),(1381,129207314809039),(1382,1044962122311327951),(1383,1058466323519676623),(1384,262473514573395310948597170186),(1385,1058472920723677391),(1386,8412701696994047139994),(1387,846849518089030855946956030024),(1388,14020088505352482938909),(1389,125358755668118),(1390,126456051654710),(1391,126457663111222),(1392,8966135553749580988598),(1393,11745443889),(1394,11806704430571753766944),(1395,128655344197807),(1396,1040432681274695830),(1397,125358755668127),(1398,981899631624142864),(1399,118211795869846),(1400,1040455773166624934),(1401,129204025663563),(1402,11437499272096421175334),(1403,125908511481958),(1404,128107534688406),(1406,96718677547955175890878481),(1407,127008760971415),(1408,101167352037535),(1409,133055739773139),(1410,725166961449500688),(1411,6899906536318566621334),(1412,6899906538517589876886),(1413,129207784546474),(1414,113260302041135),(1415,113260301647919),(1416,12617969311018801094687),(1417,702630267789516861),(1418,10604380193),(1419,12987070831177165439005),(1420,129207784284330),(1421,113261375897744),(1422,113260301385775),(1423,1346612574749343754),(1424,1089970077414260850),(1425,851283145722814619),(1426,12282355882),(1427,810742502202261534),(1428,98967590600768),(1429,100617260753049),(1430,133605830893746),(1431,102816082665626),(1432,1040445324517359752),(1433,1094503917571063974),(1434,1094503917638443174),(1435,102816753819818),(1436,8375664084311025746090),(1437,121510666354899),(1438,102266326851750),(1439,119857237205085),(1440,12282364079),(1441,702645111263797276),(1442,981868288160776281),(1443,1053962723422486682),(1444,120406858768467),(1445,37782510941183411468107802),(1446,1089984367642452046),(1447,846779546430947477),(1448,15503581354),(1449,11208491167),(1450,1058470170803527855),(1451,129205167054999),(1452,15503589551),(1453,129207784300717),(1454,12765628834750780792858),(1455,990912328639144093),(1456,8043492053604476100638),(1457,129206509478086),(1458,1089954680358510679),(1459,96768768655403),(1460,1058472916629209118),(1461,15637799081),(1462,129758144315435),(1464,981886984019738774),(1465,1058471271456170138),(1466,927820696397815889),(1467,7600761199081552486428),(1468,98967590600824),(1470,1058470171273412785),(1471,1058442681200779430),(1472,1094498966815842487),(1473,16242221173),(1474,1089970077414260853),(1475,124806650757288),(1476,8412557571359201657000),(1477,13960339623),(1478,1099011914909573335),(1479,990912328102273181),(1480,8929282591400865906855),(1481,68915671624569631903293594),(1482,133603213639863),(1483,8412557571909225906343),(1485,100617126535337),(1486,1040432681274720431),(1487,69823878640316744065187990),(1488,309521584070576447957808676896),(1489,1040418382992457758),(1490,11437499272096421175318),(1491,1053941280395296874),(1492,927840490828922958),(1493,15705358383),(1494,981870484633411611),(1495,3039519),(1496,96768767647783),(1497,963870386016215063),(1498,711654509138894875),(1499,6862891406993494630427),(1500,98967590600800),(1501,1035926881885814886),(1502,1053929183887835183),(1503,8966176086146227331247),(1504,10671571097),(1507,11806208974138932191257),(1509,12282224794),(1510,8412557571909225906326),(1511,777516413555760094553181634604),(1512,15705161775),(1513,1099011913835569335),(1514,27808651491857247890653210),(1516,11806461196059701379097),(1517,122408351372412926619615298),(1519,1414224295198343194),(1522,1751956333227474983),(1525,2535548817784198423396313035063306),(1526,123315045737123898500644930),(1527,133605830910135),(1529,127008761110703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a563c0490f35 0x1a041788afb8ada 0x3225bdc5f316df 0x8544c04b99800a) (w 0x10e41d787d29303 0x3a25e1c4910926 0x15da074c57f0b4e 0xa1c1ad860706f2)) (q (w 0xbe417e841e86b7 0x2f2610580b2978b 0x7d6107817703ea 0x1e60af80790bad) (w 0x28622ebc21905e9 0x15d2505c09b1416 0xb7c3794bd788de 0x208424e882697bb))) (q (q (w 0x246a5f0c5170a26 0x2c420c4c9210312 0x135437f4be391c2 0x2fa628d87c697cf) (w 0x1afa5f8c0470d81 0x2f0e5e184910872 0x2dde3828b770911 0x11f44168b750911)) (q (w 0x1af25bbcbc316ee 0x14643e64bc38092 0xebc3e24bf58a36 0x2fde248849508de) (w 0x1c325fcc46f109d 0x2904364407180e2 0x26843664a4192ea 0x1cdc07449a192ea)))) (q (q (q (w 0x2ecc04986c497f7 0x144c36e4bfd8826 0x26ce4d986aa97ff 0x5d2600c0470d79) (w 0xbd2601c225044e 0x24cc4084c0583ea 0x1b0423786b29267 0x2d865b08728980f)) (q (w 0x2c32604c0470d65 0x2e8c3904c0b822e 0x7e40fe829e981b 0x129c2b14c0f81c2) (w 0x26c3b64c118956 0xde452e47d78fae 0x20ba52ec5710aea 0x8940334c1391a2))) (q (q (w 0x305601f806280cf 0x4e4609cc1305e9 0x28c0c88b30982f 0x9840ba4b31802e) (w 0x3066070876284c3 0x306e2408087021d 0x209260ec0850185 0xa9400e41b98372)) (q (w 0x70c28681ec803b 0x169c07341ed807a 0x169e03d80e78afe 0x307e0a1814b0d41) (w 0x308614784390ad1 0x2c9e17382e5164d 0x1f4a546ca8d0e09 0x2de2611c769051e))))) (q (q (q (q (w 0x31a455c8ab051e 0xf3429e4c25810e 0x11bc3f84c27845e 0x3942c24c29904e) (w 0x4b437740e381c6 0x30ae0f0817481cb 0x113a616c0470d75 0x4b44f34c2f8802)) (q (w 0x1b0402487289863 0x4e409986cc9867 0x4e40a486c4986b 0x1b4422387d2986f) (w 0x30ee22387949873 0xebc35f84470d3d 0x30f624884931872 0x30fe37184471059))) (q (q (w 0x1c1261dcc3b0d95 0x11f43ea4c4188fa 0x11bc5ba4c438de6 0x30fa622c4950922) (w 0x1f9a623cc3d08de 0x20b2624c6e30876 0x311c6224c419882 0x4dc0a386c4988f)) (q (w 0x1a8c099869e9897 0x1443cd4c4b9896 0x3f446e8840989b 0x176e2ed8a3c989f) (w 0x301c3fb8b4517ed 0x1fda5fbcc3d188e 0x121261ec79701c2 0xebc35e4c518712)))) (q (q (q (w 0xcac2164c538fa2 0x315e28d871498ab 0x2ae655c849f1701 0x1e1a62cc5190e41) (w 0xb645d04c5b81aa 0x146441b4c5d88fa 0x31861b2889e98bf 0x1afa631c5190db5)) (q (w 0x1bda632c7d30092 0x133a633c9e71082 0x2c02634c1870356 0x12bc1a44b018322) (w 0x2ff61368bfc8693 0x28e20f6c22503d9 0x12a42dd42258952 0x28e63da8bfa8b77))) (q (q (w 0x8aa011c12d0045 0x12742a1412d82be 0x7b617381ec82bf 0xf0a115c143118d) (w 0xc3453f43c38612 0xf965a383e50806 0x1fba0f2c1e502e9 0x240a463c6ff01ae)) (q (w 0x10e43c4490382fe 0x12436047858f0a 0x209c288882094ff 0x208c288881c97f7) (w 0x1ff428b87c698d7 0x31be28b87d498db 0x31c602485170d71 0x1f9e40284390fcd)))))) (q (q (q (q (q (w 0x31ce3c885110f1d 0x31d637f85110e01 0x31de3f785110fe1 0x1aea101c17f0405) (w 0x11bc3f74c798092 0x31f65a186f898f7 0x1f3263fc0d30569 0x31bc4104c818a26)) (q (w 0x2de421c8bb898df 0x11a44334c8391ea 0x1e143ca4c85878a 0x322602486a8990f) (w 0x5dc3284c8b8f06 0x323e28a80b2991b 0x1c42648c1bf02e9 0x1aaa649cc35186e))) (q (q (w 0x5243654c95828e 0xc0c5eb4c978efe 0xeec1d0430388de 0xeee05381608743) (w 0x11941e284690cbd 0x3254366465f88ce 0x10e42158160992b 0x3943884c998862)) (q (w 0x11641f88ad081cb 0x4e437243f188b6 0x3960728ad18286 0x326e3cd81390e29) (w 0x32763d381390e41 0x1dae107876b0c89 0x13b264fc5110f51 0x2eac0594ca19102)))) (q (q (q (w 0x329628887229947 0x2ca64fcc9f0f4d 0x14643f74ca797ea 0x32ae28c88209953) (w 0x1e3a2ebc29b0bad 0x145c3c14cad8a32 0x8845cd4caf8f1e 0x32c628b86d09737)) (q (w 0x2ca101c2210405 0x146440e4cb38a32 0x32de28c87a6996b 0xebc3544cb98166) (w 0x32f64bd83a49977 0x2ac265fc2150d71 0x320440d4cc1841e 0xe7e4bd839e9903))) (q (q (w 0x330e5fd82df18e9 0x320428885170f9d 0x329665287209903 0x33160a581490d3d) (w 0x1aaa33fc67f0909 0x331e60f86ef0282 0x332638f81390f49 0x1d4a665c5111049)) (q (w 0x207a666c5e905a6 0xcbc2504ccf8a32 0x227e1b2897f113e 0x82c10681a91921) (w 0x2bbc1f389b499a3 0x334e1e2896e87cf 0x2bba66ac0cf1325 0x22c5124cd794ca))))) (q (q (q (q (w 0x24c65fe893099b3 0x23ea5fec08b13d5 0x26843b248fb85fe 0x4d409586a099b7) (w 0x337e070845899bb 0x1b74670c2d30101 0x338e3ff87a9104a 0x1c6a1e1c3c318a1)) (q (w 0x4be62586d7025e 0x1ea2625cc9b0f8d 0x1e7a628c7ff0272 0x338436a4c9b8272) (w 0x33863f487f50f3e 0x1c62672c14b0d75 0x31443914c9b9936 0x1ea40a486dc99cf))) (q (q (w 0x33ae1498a4299d3 0x33b65e3808f1075 0x1212677c0490d55 0x22b2678c3070612) (w 0x20436888ad829a 0x1f1c3cd82d30fa6 0x1ffa679c48708d2 0x22b42434ce599ca)) (q (w 0x33d42898ce299eb 0x1ad2671ccf308d2 0x51666286d7028a 0x1ea2662cbd10165) (w 0x15043354cf38a26 0x12141c5838309f6 0x33de056842b0806 0x22cc20b8c4718d9)))) (q (q (q (w 0x2abc24285f90716 0x33dc51a8a410806 0x329c2348cf519c2 0x100c242838b082e) (w 0x53c4e24c47946a 0x338c2438c4719c3 0x271609389c4988f 0x145c3d34c47988e)) (q (w 0x12141c5841719eb 0x311c3cd8a350806 0x144c3ea4c4799c6 0xe2c5f084fa99c7) (w 0x28d42018427090a 0x20646788ce3104e 0x1e6a213cc470faa 0x144c3e24be199e6))) (q (q (w 0x17d45574c478fe2 0x1f1c6118ccd19c7 0x31e62898c7899e7 0x1fa267bc2231211) (w 0xa3c6714c9b9936 0x1ffc3bb8825199a 0x32044848cf30a26 0x19fa671cbd10166)) (q (w 0x105e20b849d0716 0x10342c788d50a8d 0x15dc242869b0806 0x103623485030716) (w 0x1fba33fccf50f35 0x337a46ac7c50a2e 0x1f1a3a8c0e10ea2 0x2ac463c85f5199a))))))) (q (q (q (q (q (q (w 0x2cc671820f0446 0x144c6284ce397a2 0x6245f08ce31896 0x6cc1c184fe98a3) (w 0xb4c3a88485081a 0x28d433f83c50806 0x6240708c51082e 0x1fba206c42708d2)) (q (w 0x144c28b87f1082e 0x209a206c40d0f8a 0x2082213c7d50a26 0x109c3a8c4170a2e) (w 0x9d2206c40d0faa 0x1d4a671c29102f6 0x1a445eb47538bd2 0x121c5338c5099e7))) (q (q (w 0x33c42048453082e 0x314620b8c47081a 0x312c50acccd1429 0x1f1c3cd8a670e2a) (w 0x22b42294ccd88d2 0x327450a4cf58812 0x19fc28b8c6d1236 0x10c42348ccd19ea)) (q (w 0x121c46a840908a6 0x2856628840d19e2 0x27c609c89f114a9 0xd644f888ad0e51) (w 0x20143d787d5104e 0x11a422987510fee 0x33c424387d50862 0x103650a840d0812)))) (q (q (q (w 0x1ffa3a8c3271385 0x4ac38d4a1599d2 0x314607287a10df2 0x33363e385130ffd) (w 0x160246cc8d90235 0x32543d04ce9852e 0x144c4064c95828a 0x290417a4cf58f96)) (q (w 0x2f765ee87d499f3 0x33ee3c185130f21 0x114e678840908a5 0x33c6243814d1536) (w 0x55a648c23d1921 0x29944cb4cfd9116 0x33f66788cfd0446 0x8f4198891502e9))) (q (q (w 0x33fe16382c5037e 0x33ea67eccfd1989 0x424086840d19fe 0x121c2048485061e) (w 0x114c0a98b1b19fa 0x426678848719fa 0x115c5ae80270b4d 0xebc2498639117a)) (q (w 0x103467d410d86b2 0xb1c64882c4861f 0x178c602827486b3 0x1b44322808f0bf6) (w 0x1da4445845397ee 0x261c2b445a79846 0x18f42fd884505ea 0x2134622838b0c8a))))) (q (q (q (q (w 0x1da42d384530862 0x33d463c87d31846 0x28045f08189199a 0x121c1e18109061e) (w 0xf0c11f866a8787 0x144c5d343c3861e 0x169e1118b5888a7 0x169c58a43c38786)) (q (w 0x4241878a010786 0x4266628c47090e 0xc3e0c880af0459 0x32021e1c0eb129d) (w 0xcc444841098212 0xcc40c784d4890f 0x261e0758758929f 0x10340848417195d))) (q (q (w 0xe2c1c18904881b 0xe2e20186248707 0x12142068383194d 0x42608484170716) (w 0xe0e372813f0d45 0x1c9a1c5c6430cb9 0x1c32206c8030272 0x234a20bc76f0272)) (q (w 0x33741c14485841e 0x18965a687d28707 0x190e3e985131049 0x197615a897d0cb5) (w 0x18e4482c3950925 0x25f61cc845b117a 0xa0c142822912bd 0x2ca4afc18d15d2)))) (q (q (q (w 0x24c43864b4d8412 0x14405949319766 0x2e9e06b8bd496bb 0x1e3a5d9c8dd083d) (w 0x1162602c6ff05b2 0x2eda622c5b11216 0x2ca5dbc11b1082 0xd7c4644c79808e)) (q (w 0x289e51386449923 0x2302653c8b50929 0x88c5e148c1815e 0x2e4e0778b929787) (w 0xfbe1f7807b0bfd 0x17fe1fe806d0bfd 0x93a662c29b1051 0x93e0c384e1054a))) (q (q (w 0x46a653cca71281 0x1b604680bb00da 0x1b7c0a589fd0d79 0x1eac09c87250292) (w 0x16e02d8114811b 0x12e35e804b0eb9 0x200208ac0e10fe5 0xa8c590408d811a)) (q (w 0xd2c1a389c899bb 0xd2e45f845a868f 0xbc445fc1950d19 0x11bc22b49c985ea) (w 0x33d607e879e99e3 0xa02677c22319dd 0x242c22b4cfd8316 0x63426a4cff8c46)))))) (q (q (q (q (q (w 0x340e29584ce9a03 0x1172682c54f1375 0x275422e4d07879a 0x3426532812493ab) (w 0x2ca451c8a302e9 0x8340594d0b9542 0x1b3404987649a1b 0x77c0eb82b69a1f)) (q (w 0x29065208cda9a23 0x162266dc8770165 0xf3422c4d13842e 0x1e2433286f89a2b) (w 0x2edc3c34d178f42 0x4c46764bb798ce 0x2b960e28ae498cf 0x106a676cc230f35))) (q (q (w 0xaea68cc43f0122 0x184c0de4985930a 0xc41b9861386ba 0xad466f845d03a6) (w 0x19dc2c786310576 0x74e070853d0cf2 0x2ca1b9c131139d 0x34764a08d1b95ca)) (q (w 0x22c268fc01700d1 0x124200dc01b0146 0x92c2c148b188de 0x3486238845a8497) (w 0x1f62531c19d14c5 0x2a444df47d98452 0x15dc274845a937f 0x2e942b0853a9a47)))) (q (q (q (w 0x18cc2f1809b1622 0xf34317867511b6 0xadc2818b6c9a4b 0x182256cc2d915b2) (w 0x12525b6c433086e 0x23b407e4d278876 0x3482694c43b092a 0x9544b14d2181ae)) (q (w 0x1b405d819b03b2 0x33a20cdc0bd05ea 0xbcc17882170432 0xec41d988f684ab) (w 0x33a6095866492c7 0xbc20cdc19b05e1 0xb4c5ea4d2b9076 0x13b41e68cfe97ab))) (q (q (w 0x209c23b870099ff 0x1e54147877e9a5b 0x1eb409587049a5f 0x30d661a87a09a63) (w 0x17a447781db0565 0x107446b8ba483b7 0x2aba69ac0931a67 0xf6269bcba511a2)) (q (w 0xfb620e841f07da 0x1f8a69cc39b0839 0xb340b34d3b90de 0x34fe14788289a7b) (w 0x2044045809b1a75 0x2a9e1c08aa69a77 0x1e0a6a0c9df0835 0x17c02d4d439596))))) (q (q (q (q (w 0x17e04380c880b7 0x122e232848b08cd 0x30d26a2c21f02e9 0x1b5c38d8c358262) (w 0x22e45eb4d479926 0x33d43ce48b985e6 0x2d8438d4cf58f56 0x2c4e58987a09a93)) (q (w 0x13f2664ccc90ff5 0x8fc3a74d4b838a 0xbc441d87269a9b 0x2a2c11682850116) (w 0x6944ac81749077 0x10ec049841c9517 0x2fe65fc87969a9f 0x2f5a439c873074d))) (q (q (w 0xb9c55c4d518a6a 0x8ac5c381910de6 0x28c14282a30506 0x8fc5f7889b172a) (w 0x1f0c21c87d50f36 0x106255cc7d30f8e 0x2fd26a9c315078a 0x299400580b309a6)) (q (w 0x6140d481af045a 0x2d2c3e24d55972a 0x2f4c06780ef078a 0x3554154826712b2) (w 0xa7411586f3172a 0x10e455c86d10292 0x1f543cd87c70f86 0x32cc3e642678fa6)))) (q (q (q (w 0x99c11f830f0cd6 0xc3e28c87fc84cf 0x22c4036804d1471 0x2214393883b12fe) (w 0x2bc00580a90166 0x1684459822d1206 0x6140d480fb0b5e 0xba42f985f70bf2)) (q (w 0xb2c1318a8502ea 0xa1411f88ff0556 0x2c44db882d0f5a 0x2304442483b972a) (w 0x17e445984950862 0xea41de86bf1a3a 0x20ec43e84f90746 0x2e541428bef0162))) (q (q (w 0x2cac659483b8f5a 0x207c24f883b0dc2 0x24fa41dcbef047e 0x64419784d30a52) (w 0x49c535840c9207 0x21f241dc7ad1076 0x2b4427c889b164e 0xef453583a3186e)) (q (w 0x2c524dbc139024e 0x5244db869f1112 0x2c5234fc1270296 0x2ca24dbc12714d6) (w 0x39444d82a303da 0x1a7c4db8a6b1926 0x8b2072cb95024e 0x32ca34fc00d0016)))))))) (q (q (q (q (q (q (q (w 0x28e63d3889b8316 0x28e455cc8771965 0x28e65f7849f0f4e 0x289e24a8a2710f9) (w 0xe941d383a909f2 0xa1405180af110a 0x289a568c69f172a 0xea40b084f90872)) (q (w 0xa0c5c58adb074e 0x20ec0728a3915a2 0x2e54142823f11fe 0x1a7c5f78903093e) (w 0x2ae444d87fc81cb 0x240c24f80e50ffa 0x99e13380e597de 0x78c5458b8711f9))) (q (q (w 0x98c0d2823f12c2 0x8fc13f82831582 0x1d6e110875a83c7 0x124241dc0f11795) (w 0xa9413d48fd8872 0x792513c0a3030a 0xf145f141e58962 0x2a2e0588c349473)) (q (w 0x93a55cc1c31631 0xc1c3a84227844e 0x1d460ae8a92849f 0xfba531c4a714c5) (w 0x56c4e443ef85fa 0xfc625583f09393 0x93a1adc2eb06b5 0x124086424f8616)))) (q (q (q (w 0xc2e50c8160821b 0x2532074c02701d1 0x10e418b494d81da 0x262e4c5870c9527) (w 0x23f2560c21114c5 0x1c6c1788ad1916a 0x7d44174b198e22 0x28961f08a24964f)) (q (w 0x1be2595c293062d 0x2eb462d4be381ae 0x84c12985bc986b 0x312423786d48427) (w 0x104c24a84930876 0x316e64b87889893 0x1db24c1c9831161 0x1df2649c6d5011e))) (q (q (w 0x201441686e312ce 0x1b2c14e8794992f 0x1f1407087829967 0x16342f64d558e2a) (w 0x29160d18a448b1b 0x1eb2124c24900f1 0x262c393440d881a 0x34be69787629aaf)) (q (w 0x157a1a5c34b0925 0xa3c557455f8816 0x356e23787d49ab3 0x248c37682df0f2d) (w 0x356e6ad87c49abb 0x207a6a2c2211a89 0xfca6afc7d30a2e 0x8543594d61865a))))) (q (q (q (q (w 0x35960a78a6a9ac7 0x119e2328b0308cd 0x1402019c2d30065 0x1ea20f2c4fb03ca) (w 0x11541b54b038a2a 0x35a621c87ac9acf 0x359c1d38315083a 0x11bc249863911c2)) (q (w 0x359e3ce808b024e 0x12045af8c8d04e9 0x1d945e081591482 0x238420d83c50152) (w 0x125432286390bc6 0x1e746b3879f1ad2 0x25ec1de83b50eb2 0xea43d281250116))) (q (q (w 0x120609384e50166 0x2d7e328818f193d 0x26961d1857b1349 0x7bc240c4810f5d) (w 0x32364d287a10f52 0x3c422f89b10ca1 0x12043d04c8d991a 0x4844cd857b0f52)) (q (w 0x2d7a240c1ef024a 0x124a5afc48101e2 0x1e8416c81b310c2 0x3423487af041a) (w 0x2b2c4bf88670752 0x1dfc067812716be 0x120407686ef01e2 0x2c4bf865090c3)))) (q (q (q (w 0x21840918b5f8012 0x3232240c48101e2 0x1204092800b12fe 0x13ec1ef84a090c3) (w 0x82c328852712f6 0x26941d3832f001a 0x1e94078848108be 0x3c45af448190c2)) (q (w 0x120624081210246 0xe94430c52f14c9 0x2696091800b0246 0x1eb41e6896f0f5d) (w 0x39a5afc77f045e 0x2640178b5f0556 0x33d422b84590eca 0x238445e8947136e))) (q (q (w 0x123c0a081370c72 0x14cc1d483bd0d56 0xc0449783cd0826 0x1cc43d087ad0872) (w 0x146428d85150f3e 0x21da073c7990166 0x8bc4154137801a 0x50615b82bb05a6)) (q (w 0x1c82247c39d16f9 0x1ad25afc7750136 0x331c37c87a1027e 0x106c46e8bb6827f) (w 0xb40e8875096fb 0x1c9a646c2b50566 0x21f2663c6c5053a 0x2a640b04cf58396)))))) (q (q (q (q (q (w 0x35a621884391acf 0x262223fc37d08fd 0x2d646524d6b8446 0x3126b5cd6b0446) (w 0x1bb2132c0cb04ca 0x2eb43c380d5176a 0x237646e8d18975b 0x1b825dacc450235)) (q (w 0x1a9a5e3c7ad178e 0x1db2622c765026a 0x10fc3624c199832 0xa743774d198e4e) (w 0x200c0a586be9adb 0x35b66b686c29adf 0x35c61ee844b0855 0x2a126b9c8b51161))) (q (q (w 0x268637087ad1342 0x1b0c36b81430d99 0x1dbc505871a8d87 0x2b3c1a38312950b) (w 0x1cd639a877e868f 0x16dc2f1884104ea 0x35de45887ae9aeb 0x1eb42238d750c8a)) (q (w 0x1d940478a8b1482 0x2e940744d758d9a 0x16942f1811b00da 0x2c5c2b3868b0b6e) (w 0x1cc43cc87af0a9e 0x1b60478a8b088e 0x178c13a8ba50e69 0x191403640e9811e)))) (q (q (q (w 0x1d943d68d7501d2 0x1eba036c6cd1482 0x3a634589670a9e 0x13439ac33f0bfd) (w 0x169408d80bd0176 0x12441bb80e90b6e 0x1cc43cc87a3092a 0x3a60478a8b088e)) (q (w 0x19142f181ff04e9 0x23c03680b301d2 0x29043b287ad0d9a 0x3a615c82b680db) (w 0xae637782d90f5d 0x14ea545cc450e19 0x2244059453b8a9e 0x19142c782b2988b))) (q (q (w 0x2a0c1ce884a9aeb 0xe762918529196e 0x1e8422a846f01cd 0x13ec48984a081cf) (w 0x1d92489c52306ca 0x19142db8a191682 0x35e63d68439092a 0x23dc283803b0b81)) (q (w 0x15e42c3858117da 0x1ec02282890632 0x2c4441789e119c6 0xe9c3b283530136) (w 0x82c0bb800d0316 0x1cc43cc87a30f4e 0x19142f1863f0f5e 0x10e424a863911c2))))) (q (q (q (q (w 0x13c201dcd790f5a 0x125c1a986050a0a 0x15f42c084cd074e 0xa4418a879b0af2) (w 0x12403d80450512 0x26c588882f13c2 0x5dc0c681b30eca 0x1e643d1820b0412)) (q (w 0x178c0f787af0e62 0x18e432c88e10c8a 0xea425a8439092a 0x25ec1f5803a80f7) (w 0x35e403d80490f36 0xea43d28711162a 0x1eb43d085290a5e 0xd4c4d8403b8d56))) (q (q (w 0x1e7c68480cf13da 0x18e445e87af0902 0xea43d68439092a 0x19fc297820b0f42) (w 0x51c44486cc80f7 0xa2635587a1024e 0xa2403dcb5900f5 0x1ea01dc52f0076)) (q (w 0x2994091407b8a5e 0x1ee297807b024e 0x25aa144cb590cfd 0x1eac3bf854f045e) (w 0x26c5f0849d1312 0x293c0c684970eca 0x14a410581770cfe 0x1ebc3d6807b0e22)))) (q (q (q (w 0xee01d83bd0a5e 0x25ea03dc52f0511 0x1e7403d87a519ae 0x24ba01dc52f0076) (w 0x39c3cf407b877a 0x1ea41ce87ab1226 0xec05987af0a2a 0x146443787a681cf)) (q (w 0x2ac01d80b30f4a 0x1aac01d8c788633 0xe7418c8710873b 0x2cc4d980e70f3a) (w 0xee01d807b0076 0x343d385191a15 0x351a03dc233065e 0x219a073c12714d6))) (q (q (w 0x2dcc1ef80f31522 0x38422e43198612 0x15f657380b2873b 0x2f2c38845c19606) (w 0x1eba31fc0cf01c2 0x18e46bb491393da 0x1e8421d8913117a 0x49c07b814d0d9a)) (q (w 0xd4c0548a6b024a 0x1dfc1b2879f0c7e 0x9ec1518c2a9227 0x1b3411480a3144e) (w 0x16dc2c78a6f0576 0x35124b5c1b30f4a 0x1eac2a589b18476 0x18cc22e83c5079a))))))) (q (q (q (q (q (q (w 0x18fc489871112d6 0xd4c1b284f90f3e 0x82c3bf86ab0f4a 0x17062e0818b041a) (w 0x17062e0803b0745 0xee65c803b127d 0x21e401d45c18b82 0xee3ce807b0b82)) (q (w 0x99c251875f193d 0x1ec2e0803b071e 0x144436d407b8f3a 0x17cc2d783730dba) (w 0x3bc1c182f5194a 0x33444ac82a3019e 0xdce105820f050a 0x1b6c40f8a0d0ff9))) (q (q (w 0x1b7450687fe8707 0x18dc1c18511104a 0x28c2bd83a9111a 0x82c107823904f6) (w 0x99c43c84a30ebe 0x5d21c1c18b071e 0x8340df83830442 0x20ec1b9818b0416)) (q (w 0x21e4251875f0316 0x20321b9c38f04ce 0x128c3af88090a22 0xe0e1c7826710f2) (w 0xdce1c1837302c1 0x2cc251875f1755 0xe3c133807b06e6 0x316462f80b28707)))) (q (q (q (w 0xdcc05983830ec2 0x14021b9c83b00f6 0x1284006800b160e 0xd943b0897f08ce) (w 0x3121c1c38f04ce 0x14443fe44018802 0x2a8465145c18ffe 0x128c3af83a5001a)) (q (w 0xef41c782670706 0xb7c37f437386e6 0x265427143839042 0x106231fc903035e) (w 0x14a41d2483b8872 0x2e2231fc63f140e 0x2e5c001827d0362 0x14644044003979a))) (q (q (w 0x2cc2978ab90006 0xe941d3836b10f2 0x12841b98a0710e6 0x18fc1c782671206) (w 0x52c2378a928007 0x1fec40c88151706 0x34720d8c6b70fda 0x153c3228c6b0bf6)) (q (w 0x292213eca9311fa 0x21e466883f30472 0x9f440f436b8316 0x32a423785190d72) (w 0x2cc4db830f1956 0xe3c13381b106d6 0x1ec0b08003050a 0x1ff2001c90306e6))))) (q (q (q (q (w 0x6c63ef881f0912 0xa0414181af1711 0xef400141af895e 0x1b84098872684fb) (w 0x1a046828caa8263 0x32d414e8ca111c2 0xdcc4428ca902c2 0x9f4667807b18c6)) (q (w 0x2082187c0e50166 0x10e464e84f308de 0x333c28c87fd123e 0x27f41de83a306a6) (w 0xdcc65483730006 0xc3c07280b302c2 0x39413e893e81cb 0x9f60c58aa081cb))) (q (q (w 0x2eea001c00301ca 0x20e442040e58a32 0x303c3f7430f955e 0x17ec57e436b8e42) (w 0xedc553897286e7 0x332400b832d1386 0x28c577812714d6 0x1ade1518c1c8c7f)) (q (w 0x21c062840900b5 0xf40f38063076e 0xc8c227405b9586 0x6c00e800f010e) (w 0x1adc02d8175030a 0x18fc5358c511992 0x28c09389b7002e 0x7620384008037)))) (q (q (q (w 0x39a02dc0af1369 0x210c105401b8036 0x416290810481cf 0x4fc191c9fd0d85) (w 0x7145a843b78292 0x31440a483228803 0x2b2c3794323827e 0x1b92204c7010752)) (q (w 0x119459f444f9432 0xf8455e463f88d2 0x49437246b7967e 0x206628986f28d87) (w 0x582421c3230df1 0xf142188879946a 0x146437f488d91fa 0x1bcc1c884569227))) (q (q (w 0xea451a83a3078a 0x23f4249843102c2 0x17e445e88b30922 0x1be419182f10be6) (w 0x254a48fc6f70e0a 0x1c1c3828a591086 0x23f42188d6692d7 0xbc42fc88b30922)) (q (w 0x247c38286f90646 0x340c105491f92d6 0x3534546496b831e 0x24ec1818a931aba) (w 0x1bbc19187070dee 0x1c1437c84390826 0xcd44e48bec92e7 0xf141148419112e)))))) (q (q (q (q (q (w 0x1bc437d8abd058a 0x1c1437c84390e0e 0x33c078844e9367 0x16dc2f188e11366) (w 0x1a2c34082cb0bf6 0x2a4c2b388cf10aa 0xc8c5f786eb151a 0x1c1437c84390dde)) (q (w 0x226c37f444f92e6 0x226e05188a50502 0x233c1428d6d151a 0x1bbc191844f1aba) (w 0x113e38286f90872 0x1c14142889b1ad9 0xcd40398bea9137 0x106c47e8495005a))) (q (q (w 0x22cc15a82b30832 0x17cc2fc85e711c2 0x226c54649738872 0x35744b98aaf1137) (w 0x1bc437386fb0dda 0x1bbc37c83230e0e 0xf142a282290e0a 0x25ce227854d0a86)) (q (w 0x5dc25f831517cd 0x211444b84191842 0x17cc2fb88cb11c2 0x1c1437c84390dde) (w 0x12fc19b8a629367 0x211444b84191842 0x18e431e85e311c2 0xb742b684910c8a)))) (q (q (q (w 0x2a344d982f105ea 0xf144b98bef0dd6 0x155c2a285430452 0x1b9c21c844f0a9a) (w 0x1be419187070e0a 0xbc2bc444f8dde 0x24ec4f984f300e6 0x226451e83e10dee)) (q (w 0x9cc0ca808b0b02 0x1bc437386fb112e 0x58437c83230e0a 0x1c1c16e82db089e) (w 0x35745f78a8d0dd6 0x2bec24844bf8dde 0x178446588b30d02 0xc8c3838705097e))) (q (q (w 0x35745f78a8d0df2 0x145c37f44bf8dde 0x2b6c4cb85438de6 0x1bf42188c7d014a) (w 0x176e2ed8a348adb 0x1c1c25f88831161 0x1bdc1e286f90646 0x113c0b085db07c2)) (q (w 0x1bbc6ae8bef151a 0x12fc0178078897f 0xb6c2b689f309e6 0xc8c29986f11246) (w 0x24ec1e286ef0df2 0x5842ed83e10dee 0x247a25fc707089e 0x17cc45e845706a6))))) (q (q (q (q (w 0x24ec25f83c505e2 0x176c1f086f70646 0x1be4377844f02c2 0x2bfa227c6ef1136) (w 0x145c37944bf8012 0x176e28c86e88adb 0x17ec2f18b2705e9 0x1ba244cc68b1107)) (q (w 0x1c0411685150ca2 0x226e227849d0322 0x14643748d450415 0x1bfc37e82830476) (w 0x62c2ed491f9136 0x176e44d86ff123e 0x1bcc44dc3bd0af5 0x1a8602380510d42))) (q (q (w 0xe944488c710de5 0x2994550852f0a56 0x2a437286a10dd2 0x176e2ed80090016) (w 0x1c02350c8430ddd 0x13e40d984f189e2 0x196423082c306a6 0x11a449d856f0596)) (q (w 0x159c18b88cf0d02 0x1be422784970e0a 0x1bbc2ed8a8d0e0e 0x21e22b7c5470a9a) (w 0x3572421c4310872 0x153442188cf0ade 0x2a3437c87050a8e 0x1bca421c6ef0bb6)))) (q (q (q (w 0x125418a8393074e 0x1bd447088b30832 0xf8422f85f30bf2 0x1bb407b8aaf1ad2) (w 0x2a3438386f90e0a 0x21e61e286ef0bb6 0x224644186291621 0x1be437b893b13e5)) (q (w 0x1b9444886f4923f 0x1bac48f80f107c2 0x33c37785db151a 0xcb42b64891878a) (w 0x15b64cb842d0dfe 0x247e218843902c2 0x1c1442188791122 0x1c1243cc6a10df2))) (q (q (w 0x13c248fc6f9123e 0x15ac31f835309f2 0x17e432c88b30922 0xb2c17888cf0be6) (w 0x1c1416482c50366 0x1c1c37c844f092e 0x13c637785db151a 0x10641c984bb0639)) (q (w 0x1adc2df86f50c1a 0x1254248833d08f6 0x238442288b30ad2 0x17cc2fb85f90aaa) (w 0x1bb46ae8aaf119e 0x1bec1e2891f09e2 0x1c1c37c87050de2 0x1a8437785db151a))))))))) (q (q (q (q (q (q (q (q (w 0x13c6350884310f2 0x124432288830d85 0x176c54686eb157a 0x150464c86a10dde) (w 0x1c1437c844f09e2 0x12f40fb8be48ad7 0x15a416e819d0b02 0x211417882f5112e)) (q (w 0x18f42ab85fb0bc6 0x183624883170c8a 0x1bb46ae895d155d 0x1b94306893b01e2) (w 0x1bec2b580cf1416 0x2a3437587070dce 0x8a435086ef0bb6 0x113c27885411932))) (q (q (w 0x150a2b5c7050df2 0x58421789b50662 0x113c27885410ad6 0x232c5bd860c889f) (w 0x1bec11482730646 0x1c1c37c87050dce 0x1bbc2ed8a8d0dd6 0x2dba191c44f0116)) (q (w 0x13c631488e10bf6 0x357416288910add 0x150619186ef0596 0x13c41f0841b0de9) (w 0x113c04587071276 0x233c2a68547078a 0x176c54687050a82 0x22cc24883230dde)))) (q (q (q (w 0x1be42a082f10bf2 0xc8e37785db151a 0x10e45a180a502c1 0x1be422786a10646) (w 0x2942b643238e0a 0x1c1421c8b4302c2 0x251c4b7444f8862 0x150669b85f3082a)) (q (w 0x492227c44f0df1 0x2a42b5c18b1612 0x146c48186f28adb 0x15b437485190dfe) (w 0x15b405485948adb 0x3574337456f8646 0x1c0c22787050e0e 0x2c0448945db8646))) (q (q (w 0x15be2b786e9050a 0x15b42b78ab50bb5 0x1bba2b6c0a90dde 0x334a1dbc6f9076e) (w 0x3c44a384630452 0x1a04234893b13b6 0x159c18b82cb1aba 0xedc3838a590cde)) (q (w 0x1c1419187030df2 0x1bbc2b68a8d089e 0x128c4b58c74876f 0x357434585fb15ca) (w 0x1c1c52c866f0ace 0x113c38283230e06 0x28c67e456d8dde 0x176e05185948adf))))) (q (q (q (q (w 0xa146b6856f1519 0x15b637787050ada 0xa1437488a51225 0x1bbc54687051ada) (w 0x102449d456f8ada 0xc5c42a85150a36 0x1ba42b786f914b2 0x113c38283230ada)) (q (w 0x2aba191c3b718a2 0x33c08f43b7916a 0x2b3429683a4823f 0x2456d44098656) (w 0x15b62568ac8889f 0x3404005856b153d 0x291412d8c2a8adf 0x80610085e50506))) (q (q (w 0xfca2f2c4471305 0x234413b460d8656 0x5dc093808b05e6 0x18fe1068121024a) (w 0x14443bd8919103d 0x1c9c10788250c7e 0x6e40d987ad0412 0x1e5415782b1019e)) (q (w 0xabe2cb811a8373 0x208a158c439162d 0x2d9424a45978a2a 0x19663ed87028c7f) (w 0x1d741de8acb0b2d 0x165c28d87d08b2f 0x11bc41545978eba 0x2d944a587e28d43)))) (q (q (q (w 0x2fc03580828d6f 0x298c1a18555017a 0x17942b3859b13b2 0x20a41298213053a) (w 0x203c39f82111056 0x17ec25a87f30eba 0x18ec47786450b4a 0x524248863d108a)) (q (w 0xa7441442118f56 0x17ec10882f50427 0x1eac0a484910c8a 0x1d7465a87f30d42) (w 0x1a8622388288423 0x8462cb86df0422 0x126a109c2130f55 0x159c2b483fb146e))) (q (q (w 0x211445984911052 0x84c4a085f70bf2 0xea41d883b30d6e 0x1b7c0a4880f0f7a) (w 0x1d7410886bd0f56 0xa742238ca68427 0x165e414849b8292 0x1eac36f875d0426)) (q (w 0x84e3e882110d7a 0x19ec041822b0ab5 0x159c30486070b3a 0x2fc41483fd00d6) (w 0xecc35b8491017a 0x203c3de83a90762 0x1684422801102ca 0x25042fc88b30bee)))))) (q (q (q (q (q (w 0xa640a486bd0fa2 0x1b7c108804b0426 0x1af42cb87ab0eba 0x1b7c3d5875d0422) (w 0x10e441440119002 0x1ae56587f28097 0x1f4205fc1ff182d 0x146428d881d06aa)) (q (w 0x8463ae8c010eba 0x1e4c381814d1401 0x443d582d305be 0x1fca109c2110e4a) (w 0x124c237847d0cb2 0x84c17985f91166 0x1f441de86bd042a 0x2004008875d0a36))) (q (q (w 0x84439287ab011a 0x1f42008c82b0752 0x146428d881d127e 0x562008c75d0022) (w 0xbcc3d542119542 0x15ec29684d08427 0x2c2518a8718d6 0x2d5c0088a650012)) (q (w 0xa4c13a42998022 0x444a7881c87fb 0xe427585cc8ab7 0x40c2bb81d5004a) (w 0x20ac23e88008b2f 0x83c109459d8e06 0x18265b987f28427 0x75401280390c25)))) (q (q (q (w 0x242c08182b708b6 0x2c7a012c5a90bd2 0xad468881bd00ea 0x132c0084039856e) (w 0x40c20080108207 0x75669f87788207 0x17cc40e82f11212 0x83c15b85e70a2e)) (q (w 0x1eac008829f05a6 0x34ec08d44cb8fa2 0x31ac0c681d48c27 0x344bf41d58022) (w 0x13a42dd41d583aa 0x124c2bb837103ba 0x6644f6846f04a6 0x7543f9425385e2))) (q (q (w 0x1a44178820b04a6 0x179c31888b30be6 0xb4c10782b70bda 0x200426587ab053e) (w 0x75641580110e7e 0x3372129c0930fc5 0x292c59044cb854a 0x19ee1478c168cb3)) (q (w 0x20aa35bc25b11d1 0x2abc3c946c385a6 0x1b96046801115ca 0x1b941478b410ef1) (w 0x1de2372c0110f56 0xa14008828b19fa 0x2e2c10546e98532 0x441118c528deb))))) (q (q (q (q (w 0x249c17946fb871e 0x348431985fb0f56 0x2e441a983650fe6 0x83c0468011041a) (w 0x20aa3aec0fb0556 0x1bec3d588c508fa 0x1d76107875d0fa2 0x249c025859d14f1)) (q (w 0x31ac20487ab0fc6 0x3ec3ae84a3150e 0x234a2cec2ab041e 0x1de420487ab04a6) (w 0x31ac106891902ee 0x23400884a3150e 0x18ac4f64253841e 0x1eac046882b1562))) (q (q (w 0x2e441a983650fe6 0x94c1078011041a 0x16743818a670dbe 0x94e04681d50366) (w 0x17e445986a10929 0x1eac204c82b1562 0x1b7c12987d10df6 0x6cc2ce870314ce)) (q (w 0x94e107808d03aa 0x3c42cec32f07e5 0x40c5438c6b024a 0x102436f41038532) (w 0x1eac37d820f011a 0x94c0678bc08533 0x1f8a204c1030f26 0x15ec3ac83a90c7e)))) (q (q (q (w 0xa3417a85f91166 0x1f4405487790f56 0x49420486df0532 0x40c3c98253019e) (w 0x2994081c08d041e 0x33c0ea42538022 0x7143c981b3011a 0x49214cc0110412)) (q (w 0x94e081829904a6 0x94c204cb5918d5 0x2782081c1030022 0x102400842538096) (w 0xe6c1ca82528813 0x3843f98b730fa2 0x26c50c89890f26 0x1c9404680111022))) (q (q (w 0x94e3bc84090206 0xe6e50e89d30ab5 0x1f8c00884b50416 0x17ec372425384a6) (w 0xe5424a86451056 0x454309455b811a 0x456046881116e6 0x4543e8855b1051)) (q (w 0x94c21889890f26 0x102408187250022 0xe6c3f141158ef2 0xe5424a804b0862) (w 0x752025c4b5011a 0x2dcc129c7f301c2 0x6cc3c9804b0fa2 0x204410582091312))))))) (q (q (q (q (q (q (w 0x40c392808d0022 0x4542d786390812 0x94a025c0111212 0x20441048b730366) (w 0x40c392808d0022 0x207428b87d10812 0x444c487930096 0x12e63582990812)) (q (w 0x12e0258b590021 0xf2208ac39311bd 0x12d425084fd001a 0x1e4c30b81c510ee) (w 0x84c4158ab10d1a 0x2340f7880f0e7e 0x443d584e5041e 0x21da109c7d10096))) (q (q (w 0x1e4c129c0851732 0x4416f82d30e06 0xa6636f808b050a 0x11f4080807f018d) (w 0x40c046870302aa 0x1fe02580110446 0x1562080c2530021 0x9bc03a83f50ac2)) (q (w 0xe415a85770ae6 0xa6403f81010f26 0x13940f787bd0e7e 0x87c1108b210f56) (w 0x179c1428431008a 0x22c2fa88ef0b52 0x16bc08d80b50dbe 0x1af402482130be6)))) (q (q (q (w 0x23402580110446 0x331441581030e4a 0x1b0c15a40398f56 0x6f42e4857f00ea) (w 0x7bc3de873f03aa 0x16bc08d85e70022 0x1d60818725011a 0x55406385ab169d)) (q (w 0x440e288770202 0x21406440b58206 0x834415800500fe 0x75403a81b3059e) (w 0x2c8427280b50f26 0x1af4022821f0442 0x17d42d484310446 0x17cc2d7811b0116))) (q (q (w 0x443d5803905ea 0x1c94046804b041e 0x1a8436f40758206 0x2fb4249407580ea) (w 0x111422089630b0e 0x1de44148831012a 0x20ac35086df0996 0x16bc459811b00ea)) (q (w 0xe417a85f30bf2 0x23440787bd0e7e 0x11410f87ab041e 0x12c00882230d7a) (w 0x1aa01cc1030e4a 0x23424a88b10752 0x2ac4374879280d7 0x19142fd82f50426))))) (q (q (q (q (w 0x1eac107808d00d6 0xe441587d10096 0x4411186bd0092 0xe602581030e4a) (w 0x3843f9836513a1 0x440f3885d0f26 0x33c02581030e4a 0x97432c406b8072)) (q (w 0x440e2885d0592 0x1ae0358039019e 0x182203ac32110e1 0x2044035879301c2) (w 0xe406781030e4a 0x12c5e180108073 0xe43e881030e4a 0x128c4b580108073))) (q (q (w 0x1252008c03918d6 0x236c31c841d0c42 0x200201cc5b30b5e 0x68c26940118022) (w 0xdd42e6404b8356 0xcc22d81d70062 0x1ae55885f3117a 0x1a0403fc8e11a71)) (q (w 0x1e6c3d6843f0ad2 0x1b343ce803b09ae 0x2c051866b09a6 0x23a45ce808b050a) (w 0x33bc3cd408d831a 0x634122803b14ca 0x2a7c388403b94d2 0xee3a48a690076)))) (q (q (q (w 0x30ac59481e9120d 0x2cd411d89090356 0x236046818d0f4a 0x29a40c680af0489) (w 0x1d24046803b011a 0x2363a4840f0077 0x2e240d78c6914c9 0x6343d2808d037e)) (q (w 0x1d2401d84a30c6a 0x23400588e8811b 0x1d2401d84a31a02 0x2422046c7491232) (w 0x2b1a05acb9d1362 0x8b4054871100f6 0x1aac046803b0ca2 0x2b1a01dc749031a))) (q (q (w 0x2b448b87110656 0x6341058a450356 0x2ca411d866a818f 0x82c0f0803b018e) (w 0x1d240c686ab1232 0x88c3a4403b811a 0xee3a489090076 0x291a063c0d70ddd)) (q (w 0x4062a680c987c2 0x42064c0c90021 0x2a8c45741018202 0x2ec41594103893a) (w 0x8bc2f1858f15ea 0x1b6c1aa86d08347 0x6ae36385190a36 0x6ac091822314c9)))))) (q (q (q (q (q (w 0x75659980108357 0x23da0f0c46f17a9 0x30da0f4c46b08da 0x49c0a286d70356) (w 0x2bd40f882b28357 0x22bc54c41f1845e 0x94e65886da8427 0x982137c7530021)) (q (w 0x23c36542618966 0xe6e2a580108533 0x102640f81c51995 0x2054204844f0419) (w 0x25fc57580f88813 0x207a227c32d102a 0x102422784cb9996 0x113e55b88028813))) (q (q (w 0x16c41a9890b08b6 0x1dec0068a19074e 0x33c2098003041a 0x1f94665897f0fea) (w 0x834006881f0812 0x263c5bc440996a2 0xb1e4c8837f058e 0x2de41728d310811)) (q (w 0x79e104899103ce 0x1406181310f59 0x97c20481270012 0x45c4c88b7904b6) (w 0xb1c0f382c3041a 0x1afc09a84088263 0x824098821d0f5a 0x11c41a54131858e)))) (q (q (q (w 0xd4c1d481271006 0xe9c1d287f50246 0x834004800d0e0a 0x4c439380eb01e2) (w 0x1242098c2c7019e 0x1fc31c41e79932 0x23bc691407f8136 0x303c3c142099216)) (q (w 0x87602887d50f8a 0x16ea163c1ab0d99 0xb4c15a434b83ba 0xb945c3440981c2) (w 0x28fc2ae815e8a97 0x2c2c07783668ab3 0x8f4250838316aa 0x2624161885d1a8a))) (q (q (w 0xd9e0e288090596 0x144c28b89891035 0x1ae22adc51b0166 0x83c11182f3026a) (w 0x146c05983670ab6 0x144c28b881b071e 0xa1c64643678bf2 0x2ca2adc199045e)) (q (w 0x16a628d857f8316 0x2f222d5c21f16fd 0x88c63845c98a36 0x16a428d80b30b92) (w 0x17262998ab28b53 0xc5a2e6c9070021 0x1c9a304c6251ab6 0xf8400846138e16))))) (q (q (q (q (w 0x8ee11d801087c3 0x4211ec23d0021 0x1514008455d8aba 0x151e2a380108a8b) (w 0x422a4c5490021 0x14cc251449d893a 0x90e29982428947 0x421eec3dd0021)) (q (w 0x14cc1f443df87be 0x8fe11f801087d3 0x128230bc9a70021 0x271c00844a18a66) (w 0x8b611680108c43 0x2a22315ca3f0021 0x212c008463f8a66 0x1a1e34380108cb3))) (q (q (w 0x2a7a346ca830021 0x291c00846a18a66 0x1b0e2998aac8d7b 0x42363cac50021) (w 0x2b8400846df9176 0x1ba655f80108dcb 0x42122c5330489 0x2e0400846fb965a)) (q (w 0x1c2e50d80108e07 0x42392ca990021 0x2e54008473f971a 0x1d4e2998b848e93) (w 0x423aec9ff0021 0x2f4c008477990fa 0x1e7655d80108f27 0x423d2cbbf0021)))) (q (q (q (w 0xd2400847ab9382 0x1ef64e680108693 0x423a7c74f0021 0x57c00841898312) (w 0xf9e29983e682bf 0x423e8c533113d 0x21b400841098212 0xd661ac80108fb7)) (q (w 0x42312c5330c49 0x14cc1f247e392c2 0x1f96487801087cb 0x423f9cb350021) (w 0x78c008426784ce 0x20062998a1e83c7 0x422e7c5330b9d 0x1a7c008480f91fe))) (q (q (w 0x119e29984668d3f 0x502408ccf50021 0x35a400841418a66 0x208e5128010903b) (w 0x1652414c8af0021 0x14cc2b745958a66 0x176e29985da8adf 0x42415cd710021)) (q (w 0x14cc04643198632 0x2d605a8010811b 0x42081c1030021 0x156400842138426) (w 0x14ce29986088023 0x15663fd8aeb18d9 0x2b922b5c0ab0ad5 0x1fd463b85fb051e)))))))) (q (q (q (q (q (q (q (w 0x12444f986450f3e 0x4c09380cf0ab2 0x48c218818f0ad6 0x3c44d583c50156) (w 0x24ec0068a1d0eb2 0x15663ac80f1130e 0x3584640852b090d 0x3c42ac820b10ee)) (q (w 0xf845a345598eb2 0x308c31285648ad7 0x13bc15b46098f36 0xb6606b847705b2) (w 0x12c060805d0041 0x82c00784d3069e 0x63c1988a9b0246 0x4ec19140218156))) (q (q (w 0x24043b584908097 0x17cc4658ba480bb 0x1fa421c87f48183 0xd3e33182b28277) (w 0x6aa044c0890225 0xf3446e41138292 0x11fc2b944ef939e 0x131a23fc54f0cb6)) (q (w 0x27f420b44c78266 0x98c15344178eca 0x105c0098a8a854f 0x1b24263876e882f) (w 0xd8c5c74417882e 0x198e1de86f4898f 0x1e543c48d2f1525 0x1bd66b787ac8d93)))) (q (q (q (w 0x1dae34585690c85 0x1fa2063c0c70f3d 0x35c3fa484397c6 0x1146228856481af) (w 0x212e67687d30f36 0x1c12228c28f08a1 0x5f413840d781ae 0x12c09e87a090bb)) (q (w 0x14443ba404b858e 0x164392413d8eee 0x21c604b8a9490db 0xddc43884790ef9) (w 0x1dc447e8a13092a 0x58420b87670e5a 0x135c385487190da 0xf140af854d0ac6))) (q (q (w 0x18f447088450832 0x1dec47588710c72 0x1dbc56e886d02c2 0xc4c1ef879c90e3) (w 0x127432c8aa309be 0x21c418a831b0eea 0xc6e43681610ee6 0x2f6c01a865514f9)) (q (w 0x21c63bd87670ee2 0x9dc13a822f1a5d 0x21f62578a4e90f3 0x224657a8957184d) (w 0x128a338c6710a75 0x21dc251489f838a 0x333421c864290ef 0x22ee1e68a2c915f))))) (q (q (q (q (w 0x114e11084531751 0x180246ec28f05e1 0x206244fcb51113e 0x11de2138d2d08ee) (w 0x2d4240cc40117c1 0xf9462342bf857e 0x17d4477865b08ee 0x295c321842705e6)) (q (w 0x9745ac820f1032 0x48409382cb05ca 0x1b6212ec89f057e 0x1d4c5bc8175020a) (w 0x114c10544779652 0x53423b8a4b0306 0x484093825d05d2 0x97644f82cb057e))) (q (q (w 0x60c5b584a3099d 0x21f40ba41839496 0x311a0c1c183170e 0x14dc11483cd13b6) (w 0xd0453142bf8a72 0x1a0417786090ace 0xafc33c89470bf6 0x153c5f0850509ce)) (q (w 0x33b43998643084e 0x22bc2b344538a26 0x15cc34b884508ef 0x144c676845309cf) (w 0x114e32184270a9e 0x139e21384e70c85 0x11de321854f08ed 0x77424c838b0a11)))) (q (q (q (w 0x17ec4a382ef057e 0xdf423b868b0d02 0x298a15fc6430a9e 0x159c2b281dd087a) (w 0x1a5c2fd884505de 0x139c15f865b0d36 0x114c3bb873d12da 0x190c2138be10a9e)) (q (w 0x227c0c18247096a 0x60e12e840102c2 0x211420f899d0ac9 0xbd42f985f711c2) (w 0xafe04e8a4084bb 0xf141e68b47188d 0x128c093811d04ba 0x24ac2898bdc823b))) (q (q (w 0xafc045811c84bb 0x97407581250242 0x190c2138be10a9e 0x5840c7820b041e) (w 0x47644f81830802 0x4740c688770add 0xebc24a411d8166 0x9766ae82b88307)) (q (w 0x2ad215ccad111b9 0x352c05942bf8116 0x144428c880d0717 0x2bd2200c4b1095a) (w 0x12b42f744539196 0x293c07244778962 0x5b425784ad0166 0x2022072c17102e6)))))) (q (q (q (q (q (w 0x10642008315099a 0x12bc25685e10c4e 0x1c7c4a686d889cf 0x9cc41f808b0126) (w 0x320c11586fd09ce 0x8a43fd8b291156 0x23d449983c5101e 0x5b40b981710e7e)) (q (w 0x12b4259875d0ee6 0x203423b87ca89cf 0x11de0598c8f0a36 0x1f2a284c8990acd) (w 0x10042898809113e 0x12c42568d4b101a 0x5cc47c84e70a6f 0x11de23b817102da))) (q (q (w 0xd4c47a8c8319fd 0x20343e581e515ee 0x133418a8c8f0a36 0x5b425681731012) (w 0x1fec23784af02e2 0x11dc3f685190166 0x5cc0b8816d11f2 0x2bda266c5370166)) (q (w 0x203428987cb0802 0x133436380e51a96 0xc4425984ad08ee 0x174c38f43118962) (w 0x33c07086fd0db2 0x11bc0f08ba70102 0x6cc1a983650fda 0x20343e584fd03ca)))) (q (q (q (w 0x12c425685110a2e 0x5b459482d30ff6 0xc443c6817102e6 0x5cc0b8816d11f2) (w 0x90440741e1902a 0x21d415941e582e6 0x17740ed85e9101a 0x7943a9822f15ea)) (q (w 0x39431a87731156 0x78440484cf02ee 0xb4c25884af095a 0x23e459483110f1a) (w 0x3960b9817102da 0xf9a0b6c0af0b29 0x28c68c4171815e 0x1c646a4874c82e7))) (q (q (w 0xe9c25d897f06a6 0x23843408569194a 0x2c20d8727198e 0xf1404580a302e6) (w 0x78638b87210e22 0x135c0f2c3c70835 0x5cc43d8727198e 0x1c5c38883c50116)) (q (w 0x124a0b9c0a303c2 0x108c46041e187f2 0x27520b9c1730623 0x328a1e3c84101c2) (w 0xc4bf83f995ce 0xdac65544018622 0x11de05985190f1e 0x55c442810f16f9))))) (q (q (q (q (w 0x2cf40b08aa10086 0x22c00180f908ee 0x1ec0048173078a 0xf8c203830d1676) (w 0x43e05183110802 0xfa418681d51269 0xf7c189417387c6 0x15ec43984a3069a)) (q (w 0x5cc07284d512fe 0x43e0048311021e 0x43e08780a31a8d 0x5ce3f483c70f11) (w 0xc460598c8f1859 0x20b2087c00b021d 0x35743bf434d8fce 0x21842bd425d84ba))) (q (q (w 0x350223bcc8f0803 0x11dc41287ff0872 0x5841e2808b162a 0x15ec1d4800b12fe) (w 0x13ca23bc57b077a 0x1ff4410846f0872 0x124a256c7ef103e 0x12b2257c6b5180e)) (q (w 0xe9c1a98b150a32 0x5841e284010166 0x11dc1f4800903aa 0x2c49a44018016) (w 0xea41a981e0895b 0x786005857b074e 0xf8c18684010959 0x32f2200c89b08ee)))) (q (q (q (w 0x10041ee8477884a 0x11bc0f044ad81ca 0x5cc5d685de8963 0x1c3c1468d3682e7) (w 0x1c4438687290d8a 0x55c0f5893b02e6 0xf140458b5701f2 0x7820abc353025e)) (q (w 0x5ce38d871916c2 0x30245f884b11319 0xea40ab80b302e6 0xf14097894b074e) (w 0x100c203830d021e 0x108c21284ad0c7e 0x43e20080a50802 0x252a036c06d0e21))) (q (q (w 0x8cc087412f877a 0x10944bf8401084a 0xf6c23b410f8802 0xfca0abc0e50802) (w 0x10040ab810f084a 0x3944bd857a821f 0x2ac07883e882af 0x2a408741738242)) (q (w 0x8dc0ac817283c3 0x3ec16880551a2e 0x17542c98083002a 0x1bc2de85b90b36) (w 0x76412b834307fe 0x2f405d8273033a 0x16942f18cf911ba 0x13240f286290bf6))))))) (q (q (q (q (q (w 0x22c31b88030836 0xa343fc8739078a 0x43c3b786d70f42 0x2ac0b0401583c2) (w 0x277a00ac10f002a 0x22142bd841b0752 0x541e2808b02c2 0x43c04e810f0156)) (q (w 0x2740558884802b 0x51c5764173821e 0x33c22e87e90daa 0x106c311890b0242) (w 0x49c1e2808b02e6 0x2ac00a8161013a 0x4820a3c353021e 0x15ec1d3814708be))) (q (q (w 0x54093810f0016 0x15a42a7834c802b 0x394189410f8aca 0x5ce072884c828f) (w 0x18aa0ecc0e513d1 0x3940ba41eb81ca 0x95e0728a9082eb 0x2baa189c0e515b5)) (q (w 0x39443743e981ca 0x100e0728aa48803 0x29ea1a2c0e50689 0x394210440781ca) (w 0x108e072897a8843 0x26b222fc0e51711 0x3945cf447781ca 0x12c607287bc895b)))) (q (q (q (w 0x2b52259c0e51591 0x3941cf44c981ca 0xd660728358873f 0x228a266c0e51805) (w 0x3941df44d581ca 0x139e0728b92877f 0x30aa29bc0e5137d 0x3946a2456f81ca)) (q (w 0x16e60728b728b27 0x8022dec0e51051 0x39418c420181ca 0xd1e07283468633) (w 0x42109c0e50425 0x39405a401181ca 0x3960728102816b 0xff2081c25b0df5))) (q (q (w 0x20e44f3425b8126 0x4ae095809b19d2 0xddc05d87350179 0x323c28c8c0c87fb) (w 0xbfc1e745d38166 0x5462a43cf85fa 0x14438945ef8c82 0x18ae28987b08c13)) (q (w 0x18fe5ac852f127d 0x1bc2315c62b191e 0x33c0a6899305a2 0x1c4c36781250246) (w 0x2f14045809b0126 0x19e433b858f0c4e 0xbf417f822f0a7a 0x1ad6156883e8c83))))) (q (q (q (q (w 0x4e450c82ad05e1 0xab63cc883f0f6e 0x178c156828f0f7d 0x2f1431485fb0b6e) (w 0x21cc0b942ad8136 0x1ab236cc5ef0656 0x1e0237ec2230092 0x283c130471f9312)) (q (w 0x12740af87e516b6 0x2abc3c0426187c2 0x33c43da473595ca 0x22f44a383cf04c2) (w 0x1f0414787350be6 0xbf417d87990f7e 0x9863db862b0f76 0x1efa39fc1390f31))) (q (q (w 0x1e043e087991ab2 0x17ec35682231312 0x26c5e286290092 0x1edc39f82610f66) (w 0x1eca130c62b0f76 0xab63cc85ef055a 0x1cfe24e86030b79 0xcac1b28acf073d)) (q (w 0x19040e987b30f6a 0xbfc156873f045e 0x7bc31587bb05fa 0x74e3cc82610f62) (w 0x98631587bb0e3e 0xa3c1e789490e69 0x14943df87c10b9a 0x4d431587bb038a)))) (q (w 0x9843cc82230d5a 0x4d40e98780826b 0x74e02887b0826b 0x98617e82fb0739) (w 0x84e24e8aa30425 0x1eec02887610f61 0xab609a874b0c56 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(1,117661637238967),(8,1058472920119418994),(9,12215115830),(10,14161666199),(13,13893034017),(14,7859263322892843270280),(16,127008022847647),(17,2535548817783202240660741470543901),(18,4649849668905177246855952763819621033412083729),(25,37782916774043986778521632),(26,819723859510845494),(27,63475320946320323218677814),(28,86748064946293707244830742),(29,127005874454574),(37,10470228001),(41,23576488659887274332389386),(44,14564114486),(45,118211594543287),(46,3549661868815204458824508392079386),(47,65289853400914029070958728),(51,936843840987570321),(53,170158797597620390137328398109107162447898),(54,71031107228854606017339456),(56,927841589400092719),(58,127007486197961),(59,846853145309220565352855535686),(60,34456821090472030252523530),(61,117661637206080),(63,13023797680640209903647),(64,4464548965583463874585),(68,66498779238556251163148428),(70,1040432126954569774),(89,1425454),(90,1040432681274695794),(91,58654213782778251633642296189116481565),(92,128655074705455),(95,240186664156269352916145791007),(96,11843327641718031310870),(99,981870484969185307),(100,777500097263769103972054827067),(107,981870488727281691),(113,14942272563558670942235),(114,1058472920723693682),(115,15975668589031089176608),(116,37783211921946417352228890),(126,12618090910408166268950),(128,777492843671939859775008243771),(129,124257230561394),(130,529884280459922632698105167897),(132,995415378846400626),(134,145656971797817566969107077688709546737681),(135,13872915380278011953208),(136,66497856869815823421882521),(137,83569393803297),(138,217903744039531901117022855194),(142,69823362131476081516896302),(143,87421241008155),(148,10551785325185745502233),(149,26296534919090934823247901),(150,247607957310063223078939590666),(151,14430101649),(152,932347938948333688),(154,1040427725686759455),(155,129205972459695),(157,119852807954519),(158,128658296979510),(159,10470162465),(160,94904919883651758474739738),(162,83572547919905),(163,14228750536),(171,14228775063),(175,1099007517198532722),(176,1753174),(179,14905419600110310195234),(182,968376186748395635),(184,981902930159788147),(185,119311441690777),(186,12081004712),(188,11437526291494759424041),(190,1324114368627277863),(192,11812593833),(193,12986944725439192760337),(196,113260301795358),(205,239478555724302879372056982676053456799775627191435274),(208,15089733922307694649371),(209,1072109273214080734491128037431),(213,83567246057496),(215,8597025012095827361942),(216,12987543773460409483296),(220,8633913962000344662043),(222,10994736874783114616842),(224,1062978718233125037),(233,113254194339871),(234,1058472919313989746),(236,7933050324479871901896),(237,126035128903319903525101618),(240,116012369764503),(241,842273745968218226),(242,36573843362474465589395478),(243,106393220434204796455190560),(244,117269494288334069109948482),(245,1058472920253874290),(246,1058448728380383377),(248,6369444173129812637842476311650351),(250,401447),(256,6752305564330484818070),(257,100617059385513),(260,126035128862779262621941786),(264,788221205060747416),(265,1058472920723677298),(269,247603725700719154157431570448),(270,65894058065260926329946143),(274,32947139672586426409041964),(275,1040432130579177617),(277,4612122915974116999197),(278,842273746773524594),(281,13893157009),(282,11289920813158069854226),(283,11289920815357093109778),(285,100617462112370),(286,102816485367922),(287,102816619585650),(289,100067639189619),(290,837770147146154099),(292,34456821090474779031592970),(293,2312442301262406305528384630046738),(295,14430052505),(296,11806479223652350337056),(297,126457662865432),(298,7870367244415686452791706793541649),(299,121510733349021),(301,11437526309087280939033),(302,12483526717),(304,1558295503346032671),(306,7969808679346279465096),(307,102816619053134),(311,1032479775902164654429017956383),(316,102266997989527),(318,12282355857),(324,113261510254656),(330,117269494144196338226946082),(332,6862873374452841963543),(335,37781330205425513064038426),(336,2028399433919380983149711151349784),(339,103916265455784),(342,1040451914942570527),(343,963203791195364248659031220246),(344,106390084357094681826557981),(348,299610809352780439751368302624),(351,10670579735),(355,10200817688),(364,940939013525403961419945697309),(374,129207314800721),(384,1282437145588709876344517400990511179273355296),(385,37783211944481459865616416),(386,14794739153262386675778),(389,10552501410720838311962),(391,309512515282083774287235506198),(392,128654538571807),(393,14430101654),(395,36574286124867380446691360),(396,71032472535644281364529266),(397,4766908530817115286564888622915607),(398,1468229558850879559),(401,1277980),(409,119861331779735),(412,129207314800785),(418,120410416431258),(419,1058466323519627468),(420,1049459124130234482),(421,32947139636544433706827810),(422,14362312793),(423,37783211994004011390222378),(424,65289669010057027776749704),(426,15503843473),(427,29319808829428677921341469),(428,6936818041063652671602),(429,284361177655804617240852458975203837999482091549876258),(430,12175328513094859710474),(435,15791448857819310727199),(437,4665493998454194643506903682244640),(441,130870831952068450076327953),(445,309514329630138465305336471574),(447,102816485294234),(449,1035913683047817277),(453,1062978719843835950),(459,1819510327638032423),(461,124258908258418),(463,116562125734086),(464,932356187030601873),(475,13023964301730452537376),(477,100615582834774),(479,14228791441),(480,52174511276858908223245567086349860904),(481,968376734893449369),(483,27506087995559712257204246),(484,130306021048497),(487,1666400589724934211),(488,12766079194713517867079),(490,7505328435577908255056601729613842),(491,128658297241686),(492,12470512453668838203410),(494,118211795902578),(495,120410819158130),(496,120410953375858),(498,8634062632476034154611),(499,981902930159517811),(500,14430101663),(502,846853145309220564801958363154),(503,247616118444883924500303011850),(504,57491484122092335728539755907505143818),(505,128657491878086),(508,128658297012407),(510,25577393817150391245302906748612852972202871668746),(512,127008023109782),(513,986403230916870298),(514,1103511116020621519),(515,8523382168583801094294),(516,94905288935630121780789279),(518,10604183585),(519,1053969318881452207),(523,12214255649),(528,119311441748175),(529,14228791503),(531,15705161852),(538,122408203798455938494070850),(551,14630715485),(552,36574286156377732552253472),(553,15237528551280588808230),(559,842273747646120104),(563,986405979695562867),(571,995413729243398294),(575,4237311749011185027091816076414821594164592668),(576,986402129592967232),(578,53497365842395795596451862),(579,127558852731055),(580,12987052816778589241376),(581,986400482137440410),(583,8670987643072133259441),(588,194620672491619),(589,36573585072016539659739153),(590,129208120270962),(591,15705358563),(592,15436898419),(593,15705333875),(598,8523238036351483216022),(599,12987489691780497276944),(600,986406526230118514),(601,1040450825364340943),(607,15503999127),(608,13651113095330674655303),(611,8670960626971792859293),(612,986399382491603098),(613,15705358456),(614,12081045649),(618,129204697292968),(622,1621353597059530792),(625,128108541313192),(627,8080516178031825715357),(630,12618090910408166268998),(631,299616249482075199291347124249),(632,849264650346164774728439889952),(633,29319845736440270149992480),(634,1414215499172503594),(635,12282355761),(644,2454458790730544387276827103854623),(647,1044948926762188973),(654,129207784661199),(656,117657945710681),(665,4422075361466498960470792552775712),(667,8670956116774760177821),(669,916113412467674390415538610231),(671,10670530583),(672,3579439765654531617179110517549393493321203744),(673,126457662898204),(674,134155586650226),(675,134154512908402),(676,1099002567986659442),(677,8375673092609590755485),(684,118210050777247),(685,427413762655321143917864083924467887513646),(686,134704470073458),(687,16443449524),(693,8634062633025789968498),(694,8523418198480667705551),(695,98967926169768),(700,1751936541212688394),(701,13960339607),(702,128655344197678),(703,12282290222),(704,14315123789751604543522),(705,2312442300355490579888528234397714),(706,1823994135250616330),(707,1842008533760098314),(708,15089887040847405711394),(709,3449143),(710,1418687215110324256),(711,3547451),(712,37782916774058281973399612),(713,12081045679),(714,837770147750133875),(715,517276387849205828537089389757512491941905),(718,128658364383439),(720,3449113),(721,3514649),(722,3547417),(723,15503581329),(724,126456118763551),(725,129204361732262),(726,3547421),(727,3383583),(730,3514655),(731,3547423),(732,129207314800794),(733,32947139636544433371283490),(734,1058472920589369458),(735,14499591248083033849922),(736,15705358432),(737,36573843362462369485094944),(738,10884029392041627942946),(740,6936818044912748806259),(742,1062978720179241074),(743,119861331779699),(744,3186995),(745,95668115750942),(747,11806461178465904492561),(748,1040432130981044275),(749,837770147750158451),(751,29319845686869884500394006),(753,3547447),(754,309521583664748077784295014425),(755,3383611),(756,3416379),(759,127008090284239),(760,1022601344229814078840305811543),(765,3547457),(766,3187043),(767,2028471240184721324206693776793610),(768,127008761307311),(769,129207784562893),(770,1765469334891249710),(771,14942313105852063088706),(772,86866720743471),(773,3187015),(774,1053969321029198031),(776,3187019),(777,711652310518538270),(778,1819512530419695662),(779,986406529451376754),(780,3187027),(782,127008761258150),(784,1017933926604423282),(786,113257550340174),(787,3514711),(789,15503024195),(790,13892198475),(792,3514715),(794,1044962122311065775),(795,10201276503),(799,15503843503),(801,15705161848),(803,127008761258167),(804,1040451374918820039),(807,129206509478058),(808,128655344132262),(809,11585118278274758623261),(811,515045625596097268704669745178),(812,1058473471284658290),(813,14020088512500852293692),(814,309521584070553912365539541018),(815,542278793642921171429886263318),(816,129207314784426),(817,113811266068625),(818,11806208973589243494429),(819,2454431560583041301546289728946210),(820,1053945129088696474),(821,118209782366383),(822,120410483581133),(823,309521584070535900715876286496),(824,2535600816705977789725482202652727),(825,3416435),(826,3449203),(829,299610809168213914324107051039),(831,15436726336),(834,16443408569),(835,124259109585010),(838,1062978720179503218),(839,13355974815),(841,1589839395187032124),(842,1040449725315334227),(846,129206576603341),(847,109413957820530),(848,1040433780786192499),(850,106393995490237147035402272),(856,128657491878055),(858,767549120744280908782603853851),(859,8523229028602338467990),(862,777500097263769101223275757627),(865,8117553798412569755763),(867,9003029041347177382002),(868,56221765749391227049426976),(873,1053962173465092266),(876,127008023109785),(879,1058472920589443186),(882,8338914727845095194738),(884,1017933926738862194),(890,9664659489),(893,124257230536818),(894,797233346614157343),(897,1017916332539568242),(901,129208187412594),(914,120411020517490),(917,36574286156395326617550880),(922,792352655991469147989219934240),(927,1058472920589394034),(930,8670987648019868377263),(931,963220717485135060304172531784),(932,102816686727282),(934,27808651550416138681237526),(935,1017933376915914866),(936,262473513392659557448776220682),(938,927841588460568607),(939,1022419931562893483),(940,14429708442),(941,15503581353),(943,127008761307319),(944,129208120205519),(949,15939040835254534996024),(956,846779546565165170),(962,963872582959571002),(969,1098993770350174322),(974,1017928976990388338),(978,8670956121171934175346),(981,986407080079573106),(1000,8670956116773820547187),(1003,8043744286519219970071),(1004,11437787561850562945079),(1005,990912328974811250),(1006,11843327642267988451354),(1008,15385102504420222361626),(1009,842273747041992818),(1011,117656066662489),(1017,1058473471284396146),(1024,842273197286178931),(1032,70729097265501268822294642),(1038,986354846498824281),(1041,1040451924875460722),(1045,968391028141899890),(1047,11437373169657520111647),(1048,117570471175457090184601610),(1049,262474119626695491017844785186),(1050,129207314800841),(1051,1035907085977903135),(1052,2629919),(1053,12618117935304398225478),(1054,126454038577241),(1055,11437373169657520209951),(1056,10551947470165694996502),(1057,981870487116668955),(1058,3449209),(1059,549957784193497929607120731413282958934050),(1060,837722313356206107),(1061,62266394847470969388761120),(1063,284755528881373903497283764246),(1064,93696068076206599713513494),(1065,11745443985),(1066,36574286124865180886564896),(1067,12986944725439260139551),(1068,2892063),(1069,3088695),(1070,767611684168065468537604784168),(1071,2892091),(1073,916177787583101432530488442964),(1074,36574286084320138245832736),(1075,1058466873409683663),(1076,13023964332520536506428),(1077,129207314866383),(1078,986406528108871734),(1080,62477407509958680832727770880264437814),(1081,13893214406),(1084,93698614028647538784256022),(1085,127558852665527),(1087,86441553801713007995387935),(1088,13960339527),(1089,130869429999517199419834399),(1090,14362542169),(1091,3732416480631746550397719739105311),(1092,10738720921),(1093,127008090284185),(1094,106389936675052952448819232),(1095,871575682010008341325995057232),(1096,284755831075917288663650066470),(1097,282280554095039643588122443794),(1098,118209782210714),(1099,11437526296992653131814),(1102,11806479192865622130736),(1104,12550791341),(1106,127005942538393),(1107,2629947),(1108,309514328670813196232205615135),(1110,118208171581593),(1111,128656685604951),(1112,12987070831177367224352),(1113,3514721),(1114,2892097),(1115,1445708812874547232),(1116,309520072249192106574746091552),(1117,103367400765086945107173401),(1118,3383643),(1119,1012672734756945604285275889698),(1120,118761685901495),(1121,2580767),(1122,29319845686888028321480733),(1123,8486484144393913065499),(1124,1040449725382910154),(1125,3383607),(1126,36574286156372784414244886),(1127,36574286084320138514333728),(1128,2629943),(1129,19647073926779507122053142),(1130,126458468614234),(1131,2810167),(1132,16926990787607296603275286),(1133,3449175),(1134,11806461178467179749408),(1135,26599578080272879938953242),(1136,3383639),(1137,16443408573),(1138,2547999),(1139,14942159963120948469778),(1140,1040432131183337622),(1141,117659958714422),(1142,2892119),(1143,3416445),(1144,6442917943),(1145,12214599737),(1147,14315123807345938333762),(1148,98967590600828),(1149,3911169165216524156938),(1150,12987052816778924843040),(1152,29319845722916825407553568),(1153,15503843511),(1154,1585320401323024416),(1156,127005875372207),(1157,3416411),(1158,2842967),(1160,127008023118031),(1162,127006881996969),(1163,1044962120432017583),(1164,127005875364010),(1165,126457662914590),(1166,8486484121853924925523),(1168,128656686170142),(1169,85766269542459),(1170,8486340029205837258813),(1172,931043344219167655751412285492),(1174,13824950319),(1175,13825851456),(1176,963870386419859479),(1179,15704260655),(1180,15704899680),(1181,14631010397),(1182,8523368653936024666248),(1183,15503851727),(1185,11745411121),(1186,544759813427198308464242081834),(1187,3383667),(1189,14430109903),(1190,986375740105891990),(1191,127008761372847),(1192,12416630957),(1193,37783211921949166198521888),(1194,37783211921949165929889821),(1195,3039543),(1196,102816753819802),(1197,127008761372879),(1199,4685689757393953241241532473016346),(1201,117269494288329120636485649),(1202,13872496542212319518776),(1203,13872496542762679066649),(1204,86869271273502),(1205,15503999151),(1206,128649974456375),(1207,13651153631026661179442),(1208,4464580488031405129753),(1210,83567246254135),(1211,19647258443765338347929626),(1212,15503843529),(1214,3579082731498452025370),(1215,129207314800838),(1216,96718529974000387191210001),(1218,11585343440663337033754),(1221,819742001720664094),(1222,79171280035871),(1224,11745444009),(1225,11585073225236054728730),(1226,1695945),(1227,127008090284182),(1228,927808051544481870),(1229,1058466323049865370),(1230,1040455769877454919),(1231,1396207697464320022),(1232,11806600820294681067575),(1233,11208482970),(1234,113811198836895),(1236,1044962121573064870),(1237,14430126247),(1239,118211393175753),(1244,15503843409),(1245,13872496542762007986201),(1246,15828346860562681626656),(1250,14429708321),(1253,118211594494102),(1256,129206173704365),(1259,1292566082363932698),(1260,11806479192865420607517),(1262,13356097706),(1264,29319698144468883111936022),(1265,27808651491856696322809878),(1266,29319698112917294823981078),(1269,1040449725517127830),(1270,12765709902292852490266),(1271,128656686366774),(1272,240188176272918688670088126495),(1273,29319845736440270149648410),(1274,35063091961364546388115530),(1275,65288746582760457151651976),(1276,309514329630174497402702397472),(1277,87421443293329),(1278,10671562897),(1280,102815075917981),(1281,120407261962397),(1282,118208171548817),(1283,13356171447),(1284,29319698112935438443741216),(1285,26296202859679909463449626),(1288,127008761110697),(1289,12987052816778052313120),(1290,128653061865505),(1291,1044962121573015718),(1292,10551929453568162258970),(1296,1589839395724034140),(1297,14564376781),(1300,309521584070549411513952895005),(1301,1855551773738893404),(1303,15975443353523779272733),(1304,4612122915974116933661),(1305,10671570977),(1306,14497276114),(1308,15237960912789815353375),(1309,2515308503280075497729613917339700),(1312,12215058489),(1313,571996609764109550677930729494),(1317,129205167055017),(1318,1711502556964552764),(1319,15571149026),(1320,15503999081),(1321,1666447868389384290),(1322,12765561280205473407007),(1325,15772278989),(1326,63140865388218089759925032312006836290),(1327,1765468785135386664),(1328,544755279439118144216222564496),(1329,31738066224962816346259490),(1330,11812593815),(1331,10671595673),(1333,12282232991),(1334,1058460275534569670),(1336,32947139645564276338475018),(1337,1445724207648178236),(1338,120410079993883),(1339,3039579),(1343,79173159346207),(1344,972895731106177177),(1346,450657930411919904025178538010),(1351,127008761372873),(1353,36574286124867380379582496),(1355,824258249557745814),(1358,87421711761553),(1360,11745411217),(1361,129207784661197),(1363,923349534779777160),(1364,127008023134391),(1365,127008090284215),(1367,11806479192865622130720),(1368,11806479192865622065184),(1371,119854821285981),(1372,129207784399021),(1376,259998238514953939953316651042),(1377,6494033124652764766344),(1381,129207314809039),(1382,1044962122311327951),(1385,1058472920723677391),(1387,846849518089030855946956030024),(1388,7708093146764150929878369727389722),(1390,126456051654710),(1391,126457663111222),(1393,11745443889),(1394,96722736381154319414001696),(1395,128655344197807),(1396,1040432681274695830),(1400,1040455773166624934),(1401,129204025663563),(1402,11437499272096421175334),(1404,128107534688406),(1408,127005942538399),(1409,15703998511),(1410,725166961449500688),(1414,113260302041135),(1415,113260301647919),(1416,12617969311018801094687),(1417,85770296361021),(1418,10604380193),(1420,391225625814816265119904038942),(1421,113261375897744),(1422,113260301385775),(1425,851283145722814619),(1426,12282355882),(1429,299616551934913580619228512281),(1431,102816082665626),(1432,1040445325658235025),(1435,102816753819818),(1436,8375664084311025746090),(1440,12282364079),(1442,981868288160776281),(1443,1053962723422486682),(1444,120406858768467),(1445,37782510941183411468107802),(1446,11812552750),(1448,15503581354),(1449,11208491167),(1451,129205167054999),(1453,129207784300717),(1454,11677589535),(1455,8486322015906839584791),(1456,981871586695684126),(1457,129206509478086),(1459,96768768655403),(1460,1058472916629209118),(1462,123314123386405015691821122),(1464,981886984019738774),(1466,927820696397815889),(1467,106393072887286448926679072),(1468,98967590600824),(1485,12282355881),(1486,1040432681274720431),(1488,309521584070576447957808676896),(1489,1040418382992457758),(1490,11437499272096421175318),(1493,15705358383),(1494,8043618172539943247899),(1495,3039519),(1497,1292580927314640918),(1498,27808651527870649867649046),(1499,86446239720617418101612566),(1500,98967590600800),(1502,1053929183887835183),(1504,10671571097),(1507,11806600820292197998623),(1508,11812519982),(1509,12282224794),(1511,777516413555760094553181634604),(1512,15705161775),(1515,14020088509750865256508),(1516,11806461196059701379097),(1517,122408351372412926619615298),(1518,927827290380312637),(1519,1414224295198343194),(1520,15705161792),(1524,13825212463),(1526,123315045737123898500644930),(1528,79173159084063),(1529,127008761110703),(1530,15436726319),(1531,106393515834328600525152288),(1532,3772812941808055165758188019777558),(1533,15705358460),(1534,1040449725517127703),(1535,128653061644312),(1538,8486340029207381065789),(1541,113259361722399),(1543,37782289463144991374442527),(1544,206716307021912),(1545,215421213946507966182341214239),(1546,7674768860558251925640),(1547,240186664156269352916145717279),(1548,8043618185727237677083),(1549,66196547657538609962229900),(1551,702640713217089569),(1552,113643491624268673533354039),(1553,927841584031473721),(1554,65289853400915678606860438),(1555,111829881506892948957519927),(1556,1053962166686457949),(1559,119311374639304),(1560,10551974491763392094230),(1561,86871083286607),(1562,8043618171432042995739),(1564,927825092632322126),(1565,837753100084912186),(1566,981886981669904411),(1567,83571206004825),(1568,85769960824925),(1569,927827291655610446),(1570,127558852591662),(1571,128657491869786),(1572,106393515591103980252037152),(1573,113260301500449),(1574,113253993013279),(1575,284753715345052498618726211606),(1576,10604478497),(1579,113260301246494),(1580,126454440779806),(1581,102264782405665),(1582,309521584070576445756839034909),(1584,8670987648569691291822),(1585,126454038126616),(1586,113259362320415),(1587,2398346975798534291481),(1590,15436726368),(1591,15436726396),(1593,128658297012282),(1594,128658296766492),(1595,128658297274458),(1597,8486484127351483146333),(1599,11584825526706189361181),(1600,15705358542),(1602,1058466322847604819),(1603,117660227149882),(1604,837748700830187551),(1605,927843787483856927),(1606,52174349017582079009859655311515041832),(1607,1425515),(1608,8523382168583667310797),(1609,8043600154838469697559),(1610,10201727009),(1611,1693453525650997364),(1612,945838393240854617),(1613,119857371365409),(1614,1035914782559707169),(1615,15705358400),(1618,128658296782878),(1621,15436054575),(1622,126456319918127),(1623,126457663143994),(1625,837753097937174585),(1627,15435563055),(1629,6862837367098044964922),(1631,8486150848332190588975),(1632,11806713413031996907552),(1633,1053968767111405629),(1635,711652308370792478),(1638,15705161824),(1639,15436021807),(1642,11585253399457786454071),(1644,127008023134231),(1645,129205166981166),(1647,12765561280206010277919),(1648,118208171581585),(1649,11437526317883373985814),(1650,1053921484755968033),(1651,128653464518689),(1653,571996609764109550677863374870),(1654,113261912113209),(1656,12765709902292852555850),(1657,15200680130468276559932),(1659,127005875363985),(1660,11806735945873540644896),(1661,128656686399546),(1662,101167352111254),(1663,34760011924706101771714630),(1664,1040455772025577647),(1667,12765664862997775466522),(1669,11141259310),(1670,11409866798),(1671,819738700904136727),(1672,1414190210337841178),(1673,1012665177679242374300435759121),(1674,12765664863547799822362),(1677,96722736381093845670412320),(1679,936845490254979217),(1682,859166961513258265664530341919),(1683,12986944724889504055321),(1684,284755528844462396549617623062),(1685,19647258430245742634549270),(1687,102266795671609),(1689,284752808613717738307371589654),(1690,284752808613717738307371589657),(1691,309519768837001462063827255318),(1694,1000285777286429109445917474850),(1697,8670956117323575574586),(1699,10604445729),(1700,119857371389982),(1703,12618009843414642122777),(1704,940872213031940002235445379123),(1705,1540347084392824919),(1706,8043708259925788049435),(1707,100066161795102),(1708,96718677800160054364004384),(1709,981897974974750798),(1711,15436726392),(1712,128657491943631),(1713,8043428983966091583535),(1714,100615985537169),(1717,842269348190101534),(1721,11843372698607375024160),(1722,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d343e0846f0f6d 0xbf417d82f90136 0x13ca1cec2ad0f6a 0x1f043db8d4708de) (w 0x10c417e82fb02e6 0x1ecc19585ef16c6 0x45c31587bb073a 0x1d2c0e982ad0f6a)) (q (w 0x1f642a24135826a 0x159c26b854d0fe6 0x23842f186811842 0xa3c21c84190c52) (w 0xbe43cc87bf0f6e 0x18ac3dd849d05fa 0x1cfc2f742ad8f66 0x1d2c28d87b1073b))) (q (q (w 0x4d438982ad0ab2 0xada320c62b0f76 0x163c0d98d59023e 0x18cc2e680a10bf6) (w 0x20422b85030d9e 0x1f04169846f0b22 0xbec3cc87bf0f6e 0x1ed409a871305fa)) (q (w 0x18ac3dd849d0dca 0xab4320878104da 0x1d2c4e28734823f 0x1ecc2f787b10a36) (w 0x1a042b384310872 0x153c33c89470bf6 0x1edc3e0828f079e 0x1c4c08f87990f7e)))) (q (q (q (w 0x47e31587bb026a 0x1e0438983c30de1 0x1ecc57a81390286 0x10e425e86cf0e6a) (w 0x15944b387bb0e96 0x1a0428885190ace 0x19e44a385fb0bc6 0x4d614783cf0a9e)) (q (w 0xab628b83e90f61 0xf0e17e82fb19e1 0x22f41e187250f69 0x14643a587350be6) (w 0x4e43e087b70f32 0x1e6421882ad0e26 0x26bc12b42ad8f6e 0x16461f0836510ce))) (q (q (w 0x44c3898a050d59 0x11bc27981390296 0x145c3d885910f6a 0xbec156822b0de2) (w 0x1f043db879905fa 0xab628887ba8227 0x1c4a2e6c7b90226 0x20bc13a8735057e)) (q (w 0x1eec28c84bd0e96 0x178c3408c210a22 0x106431488e10bf6 0x4d42e687b30872) (w 0x1efc3db87c1051e 0x1ee417e82f90f32 0x33c5ef411f823e 0x4d61b284030a02))))) (q (q (q (q (w 0xafe17e82f91075 0x44a2e6cc8f0f75 0x5cc3df86cf053a 0x84c39283630f72) (w 0x192089c7db0f32 0xe041c386ad099a 0xda43748049000e 0x16c24f842f0f62)) (q (w 0x47c3b38aa9015e 0x44c1f087db0e26 0x11dc24180f28093 0x26ac05784b1045a) (w 0x1241f0811f0ece 0xa1411587c08093 0x3b42188a070de2 0x2b425887ab085e))) (q (q (w 0x1d9c3cc83e10092 0x78a024c7b7023e 0xac4378405b81e2 0x1b3c4fe894d183e) (w 0x16c3c082d317b2 0x23842fd86390152 0x1efc3e082bf0c52 0x47c3b387b70f32)) (q (w 0x23f202dc0490f66 0x1efc032c2bf11da 0x70628681c08227 0x10e43cc84f10f81) (w 0x1ec2032c2bf00ca 0x1ee428b81e39596 0xa1405a87b9055a 0x215c1d4813900ca)))) (q (q (q (w 0x10e415f88e10c72 0x16c38980490f66 0x47c3b387990f6e 0x173402881e280cb) (w 0x215c1d480650e96 0x10e415f88e10c72 0x16c38980490f66 0x1263df87b70f32)) (q (w 0x5d202dc46f0f81 0x2d6c50886fb0476 0x1eec3a5849d016a 0x47c3b385130a36) (w 0x243415f40658f62 0x1ed43e087b70786 0x78e3d987bf0092 0x752032c0650bde))) (q (q (w 0x1b7c0f586490322 0x194024811f0ece 0x204413184ac855b 0x8ec0b788e90392) (w 0x2d440881c884c7 0x151c205868511c6 0x5bc11d82630666 0x47c57387668393)) (q (w 0x8b4199879284c7 0x157c647818d04c6 0x12408f87670392 0x19615687bb00ca) (w 0x1eda0e4cb390e05 0x22742f988bd0786 0x83c10f81c90f02 0x63405a8205050a)))))) (q (q (q (q (q (w 0x1ed408f87670f32 0x19464787c10092 0x1ec2024c2ad0f76 0x1d9c05785170626) (w 0x78c02487b9023e 0x342e7842c8093 0x3b407582451356 0x47c3b380ad0092)) (q (w 0x19608f8767112a 0x78e08f8a6b0ecd 0x1efc02483cf0f81 0x10ec20c86230ce6) (w 0xbe40f1814d0d9e 0x1edc03287b305fa 0x1d9c056840080cb 0x10043d841e3823e))) (q (q (w 0x2b4474874b0a36 0x44a102c11f0ece 0x1e640a187c108fa 0x19437882050f66) (w 0xa8c10841138f6e 0x48c032818b04f6 0x1d9c28c874b0152 0x2e6c26a4205823e)) (q (w 0x14643dd874b040a 0x81608f87670a22 0x44e10281130f71 0x8163d982bf0f7d) (w 0x2ba43e082850e69 0x144c28d87bb0e96 0x81405681e30f62 0x2b608f87670f32)))) (q (q (q (w 0x20d456581350f01 0x33c22e87b501e2 0x1eec3d880a9024a 0x1ee425085110a2e) (w 0x163c3138631015a 0x14f433c86770bf6 0x1bc40a181130452 0xbf417f82fb00ca)) (q (w 0x12408f87670f32 0xb4463f40658f6e 0x27d42a787be815b 0xbfc17d87c108de) (w 0x44e3db804905fa 0x1284089851d0f69 0x1ec428887bb0092 0x812089c7b90a2e))) (q (q (w 0x22c31788db0802 0xbf417d83c704c2 0x1e6403287130272 0x1ab209ac1130f6e) (w 0x1c4c0238acb077a 0x33c4cd414380ca 0x78604581e10236 0x1e0409a81430f69)) (q (w 0xd8c0ec8462826b 0x1c4c09a81d28287 0x194304413580ca 0x1ec4569800283a7) (w 0x44c08f876703a6 0x16c2794135826a 0xbf417d85ef0862 0x1e6403287130272))))) (q (q (q (q (w 0x16e3da81130f6e 0x1f041e1890d0409 0x1ed40e987b100b6 0x7bc2e687b7026a) (w 0x15a41428ae880b7 0x26a421884d7015e 0x242209ac18d0bde 0x1d9c03287130dfa)) (q (w 0x16c3a58113023e 0x1ec409a87be83a7 0x189c340820503a6 0x8a429e8677128e) (w 0x1edc02482fd05fe 0x1d9c089805b0e96 0x19ac1024049823e 0x2e7414280e70c52))) (q (q (w 0x19438981390092 0x1d9c0c687b70f32 0x44c02d874b023e 0xc241f181ea8093) (w 0x1961b0814680b7 0x216445841138642 0x4d62a58358823f 0x18405780031619)) (q (w 0x6a40d680b3045a 0x1d240ba81c9030a 0x41c08582e505ce 0x298a030c0eb0ef2) (w 0x41e2b485670aa6 0x240ec84df09a5 0x42e51a8331132e 0x292c597837f02e9)))) (q (q (q (w 0x93c0a34185838a 0x7261b28616835b 0x9220e9c9d70235 0x286413b882f004e) (w 0x76602485b70bc6 0x22c20f1c0e103a5 0x28ea0f5c46f1442 0x816024846d08d6)) (q (w 0x146c6ad84f30f89 0x48c58a421197d2 0xd4c1088127154e 0xf84059850b0d1a) (w 0x7542178005078a 0x10c436f85bd0966 0x12744cb8331129e 0x1e845a5879e8423))) (q (q (w 0x93e04584008493 0x15342a2426182c2 0x33c0c242638452 0x239408d42a39432) (w 0x2be450b42ad84e6 0x2419881d4857f 0x70c2e442f98422 0x6641e042fb85ce)) (q (w 0x17ec2c782f305e2 0x124157896285fb 0xc2642c88fc85ff 0xcce61888c30159) (w 0x2aba060c0c10cc9 0x16c21b4c46f116e 0x93410243818412 0x18e42b384911162))))))) (q (q (q (q (q (q (w 0x16cc2d78335108a 0x286446f89e51416 0xcf410243878136 0x15a424888b1049a) (w 0x16bc42286390ace 0x46c4f282ad0b66 0xf0e02484348783 0x1612000c0490001)) (q (w 0x1242c343c78092 0xc160248304879f 0x23da1f1c0490c0d 0x1242df440b8092) (w 0x11de0248578886b 0x682180c0490601 0x12433341a18092 0x89602482248967))) (q (q (w 0x2fb226ac04917b5 0x124011450b8092 0x143602488e68047 0x4b228ec0491061) (w 0x1241ad412d8092 0x152e0248a5c86b7 0x38a03cc04900f1 0x12408640e38092)) (q (w 0x157e02485fe821b 0x2db20cdc0490335 0x1244b145798092 0x14e02480528b0b) (w 0x7a2157c049055d 0x12423f41e98092 0x12602483fc88ff 0xbc2030c0610fc5)))) (q (q (q (w 0x8a413943fd8be6 0x19142a385e30b0f 0x3fc24845bf8a9a 0x16bc2d086390176) (w 0x23c63381290b66 0x2ca07fc139051a 0x3ec61a41299286 0x172608b8bac8b43)) (q (w 0x2ca17dc16f05f5 0x138c28745958b2a 0x26c5d98a1889c7 0x173623e89528a1f) (w 0x17fe6ab8b190e4d 0x1ea43c88d591049 0x9da303c8270eee 0x31845d546098462))) (q (q (w 0x63407346178166 0x188e1ca849481cf 0x102a313c3e108c5 0x9cc4b2823108ee) (w 0x201409c87ae8463 0x1944059462b8e52 0x5a44e884e28c5f 0xed432788c9038e)) (q (w 0x159a0b4c361060e 0x28220e3c28f10a2 0x52e02a8b750296 0x3222183cb410165) (w 0x2bc18943619542 0xacc01682b489c7 0x19063ee82f2805b 0x15da324c0290ea1))))) (q (q (q (q (w 0x1242333c2d71a22 0x2384459841b1692 0x157a339c5f30bf2 0x124424a833f08da) (w 0x168c45980bd0176 0x9cc15680270bc2 0x122013c08f0266 0x46c248849501be)) (q (w 0x4cc2d185b51166 0x14d44f94049811e 0xc1411b80df08da 0x16642cd85d108ee) (w 0xd0c03783ff0106 0x93409980bd0176 0xcf4118807880df 0x124424a80df08da))) (q (q (w 0x16942d786450236 0x15a4126806f0b3e 0x12434485e112ce 0x111c099808f004e) (w 0x1260588c94804f 0x88c0a4838f0511 0x26943cd40498092 0x351c0a481270092)) (q (w 0xd543d340498162 0x2cc28c8149125e 0x1260588c950092 0x2c54037c1271111) (w 0xb1a041c049058e 0x12609380491112 0x20a058c49d0f39 0x169c059413386aa)))) (q (q (q (w 0x4cc625851b0463 0x1c3a099c0490106 0xbf211bc77f0272 0x2b34213424d83ba) (w 0x15a42b384d70a9e 0xa2625188cb0d02 0xab2163c4b90a71 0x145c63d42fd811e)) (q (w 0xbf21a1cd5b18de 0x1adc57442fd8526 0x12e64c2889687ff 0x237217ec22f05f9) (w 0x7a229ac993114e 0x22cc0278a130a3a 0x7a62378743102e 0x1e5461d8b2b0d95))) (q (q (w 0x166645989048abf 0x1a2417a8a630ac9 0x102a2ccc5990bf2 0x3843bf459b8c16) (w 0x2c3c059459f8f3e 0x29400b82648b47 0x109621281d48b4f 0x5e60bc88330a71)) (q (w 0x174622c8a7712dd 0x173e21685cf085d 0x31440938c1502e5 0x27146a38b15002e) (w 0x5d419383508d0b 0x18c01f803d028e 0x169c06280cb010e 0x2c5405280170d0a)))))) (q (q (q (q (q (w 0x27140938d4718a2 0x18e64e87fc807f 0x2c5211bc2370f11 0x5c6a34327938a) (w 0x15ba193c9c5064e 0x6a6105820d0352 0x49c0628087077d 0x2c546288327007e)) (q (w 0x21e4e28d47014a 0x351c043844b077d 0xfe01f89c5162a 0x312a043c8530165) (w 0x88c05940c58a26 0xd4618f8146864f 0x10862168421085d 0x339c50a89fd19c9))) (q (q (w 0x165c15b442f8f52 0xe9418a8d328adf 0x1252246c3a9091a 0x142c2bc841d066a) (w 0x22cc693459788f6 0x161e2c385468b4f 0x16fe24885bf1525 0x9da342c5e304e5)) (q (w 0x28c43f44277845e 0x1a3637b879f0fee 0x2ca10fc21f0165 0x2cbc05941bf837e) (w 0x21fc5d7853a8d5b 0x3f607e87f48d6f 0x19ba036c06d0f41 0x169c2f046cf85a6)))) (q (q (q (w 0x169e69a8ba50726 0x25c21dbc3b71161 0x812262c4bb098a 0x30444dd8259067e) (w 0x2ec05e84911162 0x23842d286390d02 0x24c6a789e10c52 0x2f615180b28177)) (q (w 0x2cc57288390545 0x6160c280b284b3 0x4d609a82e706b1 0x13b2151cae50e1d) (w 0xf342a783010982 0x18e44a388e108de 0x1fc31142e79162 0x236c0e3841a867f))) (q (q (w 0x1e1a0e3c8450b16 0x87449744c197f2 0x1864205421d8166 0x13043c444ed80ee) (w 0x2ba41ff81a88983 0x21243f44623831a 0xbae175855a8dbf 0x156e643833f0f05)) (q (w 0x1fe03f83950911 0x3f2260cc870981 0x2de207ec8db038e 0x216c57a42a5854a) (w 0x9da374c4d70ad2 0xb4c39842778136 0x10e42a782e70606 0x1bde04d8c4e8de3))))) (q (q (q (q (w 0x2d7c04d85110eed 0x356415146fd994a 0x321c0f587968547 0x18e2381c7890f0e) (w 0x21fa2dfc5bf1472 0x1c4e23783098612 0xfba38fc28f070d 0x10745888495066a)) (q (w 0x13c423d80dd1166 0x356415c8d2b0bf2 0x1ccc19ac28f05a6 0x33ec04d833f0f92) (w 0x22bc5f0864313de 0x1a4c47e41898312 0x26c18d8768867f 0xcd621c83348637))) (q (q (w 0x19fa2e2c5c510b9 0x22c311436786ce 0x84413c86fa8d27 0x6341b04279893a) (w 0x1bee24e896a86c3 0x1dec41682d31325 0x22c4af47258f5a 0x17262e48bb70e6b)) (q (w 0x1cfe401844f12f9 0x1022122c0a70489 0x16c42f4830f0bb2 0x33dc53f45d99082) (w 0x2cc1b0808d0bb2 0x146c05986930a36 0x3334614897c86c3 0xb7422285988d27)))) (q (q (q (w 0x11bc4a9831705b6 0x1e5469787970a9e 0x12d43c4872f0efe 0x2bd40ca85c48b33) (w 0x7a42fc85e105ea 0x14d415682cf059a 0x205c3be822f051e 0x146c4be846f0e86)) (q (w 0xb4c29a41e981c2 0x7a4402876f0e93 0x11bc4be41e981c2 0x1d4e3d087af0e97) (w 0x1664070873f03d2 0x11720f4c4b506c2 0x33dc20b8d250732 0x8dc20683cd01c2))) (q (q (w 0x7a401f8161162a 0x7a628d80b3022e 0x38416987350bb1 0x1bec67d842706c3) (w 0x5821ccc0b30076 0xbe422ec7890ab6 0xe6428987910ec6 0x156e1c7851b03d2)) (q (w 0x16663b7874b0ef9 0x30fc371808f0781 0x10943ce45d9902e 0x23643f381770422) (w 0x205c402849d0782 0x26c10881608783 0xc3c1e044258116 0xf0614780e1084a)))))))) (q (q (q (q (q (q (q (w 0x1a4e289838f0d25 0x166434983c10ea5 0xe642ad80e10e7e 0xe661c7851b03d2) (w 0x40c61780170199 0x13840ba8011010a 0x12745ad805b0e16 0xfc0938d4719ce)) (q (w 0x7a41cc8b1518a2 0x146c0598513022e 0x2d1414e866e80b7 0x1722066c7f50daa) (w 0x16bc477847f01f6 0x17cc2fa84490886 0x33414e8aaf119e 0x153c16985db0daa))) (q (q (w 0x1fd43c387eb0fee 0x684285847e83d3 0xd041fa88ef0b42 0x233c4a985f50a6a) (w 0x153c6ac82d308a2 0x7a43b6828f0fee 0x1fd43c387eb0e6e 0x110e08b8c9a8733)) (q (w 0x311c22183990df5 0x146c059805b0f3e 0x35643ea405b871e 0x1e6c3c187d30ed2) (w 0x9161228c388733 0x1b2a188c2330621 0x244404783b502e6 0x17bc19584311486)))) (q (q (q (w 0x2a12221c7630f2a 0x23ac21c822f051e 0x166632b83a48ab7 0x9542eb82cf1a79) (w 0x1142fd8477078e 0xef424486a70c8a 0x1cb404b85990752 0x1bdc627876f0ee2)) (q (w 0xf3407081170ab6 0xd8429a8768808b 0x1f4c3ea821d05a6 0x45c3cd87831aaa) (w 0x5cc1b785ba84ab 0xc5c16d8cb30536 0x7ac237830303be 0x1cbc2f784310f12))) (q (q (w 0xc020efc4e50f2a 0x1cbc3c48c8708de 0x12d427281df02c2 0x33fa0efc7950a9e) (w 0xc540b0846f09d2 0x2bc43c48c870e06 0x1e44647818d1a02 0x1e5c2a781df0946)) (q (w 0x16c12a877f0f2a 0x303c1b080b286df 0x156e3d6882d08ef 0xe942d0c3bd17e1) (w 0x23e22e4c0b3181e 0xd842d580af07fe 0x1724195818d122a 0x2bc4f543ff8656))))) (q (q (q (q (w 0x1ebc12483c50b93 0x17bc21880e107fe 0x188c2d080b287ff 0x1bc4627808b0b32) (w 0x16861e680e10872 0x16843d084771009 0xffe27283ff02c2 0x16863d48477104d)) (q (w 0x128c2d08bf3191d 0x9541b7855b07fe 0x26c260436f80b6 0x77c251844302c2) (w 0x1dfc3b18d2f0f2e 0x77e1b7805b04aa 0x16d4420887f04c1 0x3843bd87250bda))) (q (q (w 0x5cc2118a6c84c3 0x110e37183ff8896 0x110c3a483ff0d99 0x17bc195805905fa) (w 0x1d9435b87ae87ff 0x225a022c161008a 0x1b32144c28f0512 0x2bc40bb82890db2)) (q (w 0x164251822f05fa 0x1142f783ff0862 0xdbc0ef80e104c2 0x237a0efc05b04aa) (w 0x20943bb87ff0872 0x1e6c23b87d484ab 0x8246ad87c684c3 0xc3c2fa84250f9e)))) (q (q (q (w 0x9843b48ced0732 0x1e0c6aa87d505a6 0x77c02d81170f36 0xa2624e875e84c3) (w 0xbf60ef82610c1a 0xdbe3c48c871161 0x2d414280e70c8a 0x1e4417e8c8f0f2e)) (q (w 0x77c13082890efe 0x10d40b28a5e87ff 0x11ac23683b3040a 0x159c2b484910912) (w 0x205c416834d100a 0x39c36086450d16 0x2d401d828506c2 0x58425a81ef19ee))) (q (q (w 0x59464785a082cb 0x98414483ff05fa 0xe14298416583be 0x83c26b8423073e) (w 0xbd42b4844b02e6 0x9c2fd88450d96 0x22c411586450c7a 0x1e24397878b0862)) (q (w 0x1e543cb87631a5e 0xc3c40242058efe 0x29044f5808b13ca 0xed4211817307ba) (w 0x17bc21889110752 0x2ff42ef42fd81c2 0x244423783c50752 0x17bc21887a10492)))))) (q (q (q (q (q (w 0x81417e87af01c2 0x9840ef85ef0656 0x6742c1420582ca 0xb7417a883f1842) (w 0x155c2fd85e3108a 0x191431e82b901b6 0xdbc23783871526 0x1e2c0b08789190e)) (q (w 0x34bc124c7950e5e 0x77c3bf87970ec6 0xf043be42fd82ca 0x12743004361905a) (w 0x201438f877c870b 0xe1e4168817069a 0x1dec227838110fd 0x82431d438181c2))) (q (q (w 0x23ac3b7846f1162 0x26c187420981c2 0xe04104828f0783 0xc5412a838705a6) (w 0x1e8212ac0e1074a 0x1d943d787ad0e26 0x58412ac2550703 0x8141c282fd02ca)) (q (w 0x1dda1ffc1df04c2 0xdec47942098412 0xb4c104809b061e 0x2792104c0e1070e) (w 0x1eb43d0809b0872 0xffc1d482090eca 0x58417e80e1070a 0x59413081df040a)))) (q (q (q (w 0xe046078360870b 0xea41048b0286c3 0x58417e836104aa 0x77c1c280b3040a) (w 0x3320b2c16504c2 0x19120efc7e90db2 0xef424486b306e6 0x1fd43f4893f0752)) (q (w 0xb4c0ef81610166 0x77e3fb81e90f0e 0x186404b83d915ad 0x11e420582ff0c16) (w 0x122447e83b10766 0x1fac39b87e90276 0x16bc30681610fea 0xbc431486450be6))) (q (q (w 0x2d4359828501ce 0x1fdc16984b519ee 0x1f140ef82890f0e 0x77c14487f1191e) (w 0x5943cf805b0f8a 0x10c40bb86e881cf 0x77e2f78af1159a 0x17bc21886a50fd1)) (q (w 0x1f5c19a87e883d3 0x17e445981e902c2 0x39c3b687f71ab2 0x1f143c3879f0fea) (w 0x16c0b287370fd6 0x59608b8c4a81cf 0x45c0f4c3551629 0x16e073805b02ca))))) (q (q (q (q (w 0x24e4073c2230cc5 0x8260738c8e840b 0x95621885ef190d 0x10c421c85ef02c1) (w 0x44e1f5811284c3 0x15e2144c6230165 0x11ec24942fd8b12 0x306c1df43618756)) (q (w 0xf60a9803d00ce 0x322a033ccf716b9 0x1e0c28d80b319ee 0x14ac005891686e7) (w 0x2c6c0c686230416 0x218a105ccf7022e 0x187c2cb83818932 0xadc08c81a10c9a))) (q (q (w 0x22cc2ba847903fa 0x179c470894711de 0xbcc2f985f50bf2 0x7e416984e508aa) (w 0x1ccc3e386250faa 0x82c059851b0f92 0x82e02d84b506e6 0xdce26e84d50ca9)) (q (w 0x172a1c2c0d9078d 0x21720dec1bd078e 0xeae2e3884712ae 0xa3c3a481191a6d) (w 0x319408b87551866 0xe1208cc20b1916 0x1f543a4861501ba 0x319408c87330ed2)))) (q (q (q (w 0x322c10584e5096a 0xd04477847e8233 0x4621c2c5f507ea 0x18641c041199816) (w 0x11041f1840b0c96 0x22cc2b383611426 0x17e42098947108a 0xbd422e85f30bee)) (q (w 0x1e2c02d8455096a 0x1e542a787890f06 0x11140ce837287b3 0x153c337895308a2) (w 0xfd6285849286e7 0x284c0278395079e 0x2114466863d012a 0x86c0ce81950aca))) (q (q (w 0xb6c397878b00aa 0xdcc28d879705ba 0x1e243cb854f07b2 0x1e0c3ca87631a5e) (w 0x82c27284b50f16 0x23ec29e43d98232 0x13942348463078a 0x75c1d6822487ff)) (q (w 0x15d4019849307ee 0xacc1b083ff1202 0x179c4a388ef1166 0x17e406780dd01b2) (w 0x2ac432085f30bea 0x75e169822f09ca 0x1a440ee83ff0aed 0x17ac2f3821b0cea))))))) (q (q (q (q (q (q (w 0x13940cc82eb050e 0x37406782d3045e 0x7440de43ad81b2 0x37406c83ad1152) (w 0xeb60eb822f09ca 0x187c23c849907a9 0x2541e784930c9a 0x46c50c804f072a)) (q (w 0x17ac2da88b30cea 0x11541d687250bda 0x20b43a0881309ca 0x1f4c028877b045e) (w 0x192c30d8380875b 0x21c426a83050872 0x196c1b08a1308f2 0x251c47788451166))) (q (q (w 0x17cc2fa85f70bf2 0xfd2182c54f0ee2 0xadc50983950342 0x1a6c34c858f1166) (w 0x86c0ee81d10ae6 0x9445588aaf0332 0x1df4169854f060a 0x115425a87710e5a)) (q (w 0x50c264419989ca 0x33c5b381408287 0x1c1c15f82570286 0x2b40bb808b02c2) (w 0x179c44b8ba5107e 0x8bc17a85f31196 0x11a408840ad851e 0xe5401e849311f2)))) (q (q (q (w 0x284c0838c3f02a6 0x178446588b30d02 0x86c0c9819515ea 0x12d416582cf059a) (w 0x205c3a1828f00aa 0xf60698707019e 0x6540e883c70755 0x232c2f388970566)) (q (w 0x36401e88dd0be6 0x8bc27284b501ba 0xf640b8743051e 0x17a40a0804f0379) (w 0x86c0ca8af50bba 0xab416782cd012a 0x205c056803d0a6a 0x88c02a84e50e86))) (q (q (w 0xf6147822f0166 0x129c027c3cf0a15 0x37406c815d088a 0x22a4337845112a6) (w 0x2b6169854f0e92 0x664117828f007a 0x1541ec83ad00a2 0x12d402d820b0232)) (q (w 0x111423d83ee807b 0x19bc4a980dd12de 0x8bc1698749128e 0x33b431287d50be6) (w 0x1f2439983990ed2 0x15425a83ad007a 0x16c105811907b2 0x254c0698384807b))))) (q (q (q (q (w 0x1d246ac866f08a2 0x1dbc47982d30a9e 0xf43fc8803100a 0x16c22a820b07b2) (w 0xa742ed86d0807b 0x10e4122816080ab 0x1bec5ae41078fa6 0x1bec0594111807a)) (q (w 0x19cc06789768233 0x50e0fc82f303fa 0x1874003805f028d 0x28c4379819103aa) (w 0x22c0fc849d0b7a 0xa1414e86d10286 0x1f4c3ea843905a6 0xddc2cd8ad680bf))) (q (q (w 0x122447e83c5067a 0x2114459815f0ad2 0x17e42a6855511c2 0x2abc46785f30bee) (w 0x50e21c82d3096a 0x50c676805f0231 0x2a8c10987d502c2 0x1e0c3e4849d00b6)) (q (w 0xf408887c70fa6 0x17e06785b8807b 0xea443d84d70e55 0x1df2088c54f1596) (w 0x54e21c8ba10572 0xf601e876100b5 0x576402809b1a6d 0x21e20afc09b038d)))) (q (q (q (w 0x22c0bb86790bc6 0x125c21684d30a72 0x137c2268a8f064a 0x153c01186ef04ae) (w 0x8bc3d187310f5e 0x6b2011c77f0eca 0x153c4a281b30cc2 0x8c23083db0f5e)) (q (w 0x1d9411787ad00b6 0x4544f240238efe 0x10e404d865f019e 0x1d94036802302c2) (w 0x16c08b8c4d011a 0xf43cd87a10f5a 0x42e0b9810a8047 0x42c0b0843900fd))) (q (q (w 0x3134046876500da 0x16c08b802306c6 0xf43cd87a10f5a 0xec03f87648047) (w 0x84c0b08439189a 0x1e843d6805b0046 0x16c3b0803d0f36 0xf61ef80b08047)) (q (w 0x45c62580671629 0xdf41e140678046 0x15cc2b381d10756 0x22740ce865b0566) (w 0x18ac08782d30a9e 0x17a447785f30d02 0x20fc28d85dd1196 0x19c20b88f3045e)))))) (q (q (q (q (q (w 0x58427284b51896 0x1ce401f840d046e 0x8c08b81390ff2 0x1fe19083a080cf) (w 0x1b0c00a80170039 0xd9403f825710ce 0xfc093805b00ce 0x8c58a8c511a8e)) (q (w 0x1334561401d822e 0x5c11389f71772 0xefc194893c80cf 0x2a8c033803d028e) (w 0x16c00b849d01ca 0x2c546288d47024e 0x740118139022e 0x5c09987a0802f))) (q (q (w 0x340405940178046 0x11e40ee8224803b 0x196c2b983611426 0x17ec47788b31562) (w 0xb4c34586830d12 0xeec36e40238a9e 0xa1414e843915d2 0x144c01185650ac6)) (q (w 0x153c251863509ae 0x2e7411481da8047 0x1b3c2b182850d06 0x153c01187cf020e) (w 0x63426b842705a6 0x33ec32184a30c6a 0x13a011cbd10166 0x109a027c80b0e7a)))) (q (q (q (w 0x27bc117828f015a 0x190c6668cfb0046 0x3146734023802e 0x5c08b802300cf) (w 0x77a011c01717c2 0x1fe2f78059051e 0x9da046c4a30ebd 0x37446583c7072e)) (q (w 0x2b617986410be6 0x15dc1bc850505f9 0x31634d86450926 0x83c10b86630d7d) (w 0x165c062849081cb 0x16bc2db88db0c72 0x16242c082af0b66 0x20943a0881301ca))) (q (q (w 0xa2c41682d30136 0x2b2062c77b050e 0xa2c062864101b2 0x20b4169877b0e82) (w 0x58404d882d1a6e 0x1dec28a8c8f129e 0x12d43ca8803104a 0x5c011808d0946)) (q (w 0x5cc14c8a42815b 0x31664885ef0656 0x26c41788bf0b2d 0x22cc17a80c502c2) (w 0xea427885fb0bc6 0x215418b868b0d12 0x1e5c2a7866f0ace 0x1e2412a87631a5e))))) (q (q (q (q (w 0x234251878b0e5e 0x2b402d80170046 0x23f42468488818b 0x39604d815f0c7a) (w 0x1ddc083c601191d 0x8c056808d051e 0x1df2085c0170946 0x39621c86cf01ca)) (q (w 0x42c072815d0edd 0x2b4062807f02c2 0x5c011808d0946 0x2c541048022811b) (w 0x23400b811719ce 0x5cc1d48c90811b 0x8c2518106815b 0x8e04680170f52))) (q (q (w 0x190a046c2091629 0xf842e440c5802e 0x20945738c8e820f 0x2b4370410b802e) (w 0x10c406980ff13ca 0x17ec5e340ad8bde 0x95c248844d0c8a 0x15ea087c43108d2)) (q (w 0x45606789e50752 0x20b4169810f0c4e 0x27ac04580ad0e0a 0x1e542f783e10862) (w 0x4b2056c77b00b6 0x74c14581b70376 0x34c16883330256 0x33c0e940d38136)))) (q (q (q (w 0xf7c10384630366 0x24fc26984230a5a 0x25e412b818f065e 0x1c1441682d3191e) (w 0x2b40b0809b01a6 0x5c41287951026 0x42c062805b0ef6 0x8c08b840d1006)) (q (w 0x31600b8cfa815b 0x16c069c3e11551 0x33dc059410b8046 0x245c6a986bc821f) (w 0x1dac47e84d708d2 0x15342f388e11166 0x233c2f985f90bf6 0xa1421382d3155e))) (q (q (w 0x10e45e880b3016a 0x314011801700b6 0x3334056810b02c2 0x103c2d1410b802e) (w 0x5c08b810b0272 0x33c66c8d2a8217 0xa3c21382d30ad6 0x109a095c86d07c2)) (q (w 0x31409581610312 0x8c00b805b022e 0x5c666810b015a 0x19e00b811700ce) (w 0x238420e83150621 0x26e424440c58c72 0x2ef2062c439018a 0x31404886dd1662))))))))) (q (q (q (q (q (q (q (q (w 0x5c57380b3191e 0x16c08b810702c2 0x3145738938818b 0x19c0568023002e) (w 0x932062c0670036 0xcfc480864509d6 0x902083c2d311fa 0xdc2a6841104be)) (q (w 0xea426b83df0e56 0x21cc49f84d3028e 0x11a4197818f132a 0x1640b08c8f020e) (w 0x1dc43bb88eb0efa 0x45201bc86d0ec6 0x41e04585ef0862 0x41c1a489ab1351))) (q (q (w 0x23f2083c3e113d6 0x42e04d84390b7e 0x33c01cc0391431 0x26c01c411588c6) (w 0x4ae211893e8073 0x33c231812d87be 0x42c23484390072 0xdc147810702c2)) (q (w 0x2b40628067002e 0x161a01bc05b0046 0x27ac2b3808b0a9a 0xe62f783e10862) (w 0xc740cb843d0ad1 0x187c2e383ed02fa 0x3640d083c70c1e 0x26c50c882f01ba)))) (q (q (q (w 0x2384422803902c2 0x17cc2fb85af1196 0x23cc28a88051ab2 0x1ffc3c487390ede) (w 0x5c22a84b5006e 0x2b40628067071e 0x2c5201bc05b0046 0xdc09c8117040a)) (q (w 0xea01bc01700ce 0xdc00b87a90a2a 0xdc00b8be080cf 0x8c3d08107015b) (w 0x95a062c03700b6 0x1bbc18a83a50772 0x16dc4708c31083a 0x11a447e86450c72))) (q (q (w 0x26c09681150872 0x8c06281610872 0x1d943d087ad0efe 0x16c056803700ce) (w 0xdc3d480ad011a 0x1922011c017022e 0x179c44b82bb02f6 0x179c25c40379196)) (q (w 0x9f4059405b9196 0x5b456e839880cf 0xa3c21c85fb02c2 0x196c4a98ba10d36) (w 0x357c2a78bf50166 0x2366578c6f05a6 0x16a421c80550cdd 0x2cc636816d02c2))))) (q (q (q (q (w 0x32bc63782d317ea 0x75c147837280ab 0x145c403873b0eea 0x232c44b40ad85a6) (w 0x212c2f9822f097a 0x2b41cc87cd0ed2 0xb4c046834300aa 0x31bc6af8c6d0a9e)) (q (w 0x2ac202ac023195e 0x354466f40ad89ee 0x179c45e88ef0812 0x31616985f30bea) (w 0xac19d837107e1 0x2954458849317ae 0x179c31888b30d22 0x31405687250bda))) (q (q (w 0xe3c3fa8ab701c2 0xae3ca882d05a6 0x23bc15b8a750aed 0x41e2f985f50bce) (w 0x119443580cf0615 0x16d4348857708d2 0x1dec17585ed0bce 0x41c5578ab1015a)) (q (w 0x13ec28085030366 0xb4c059802b06ca 0x207c3ca882d0a32 0x139401184a11026) (w 0x58464382e68057 0x22c64c410b8e5e 0x15941e284bd04ea 0x178c45e884508ae)))) (q (q (q (w 0xdd432286390c7a 0x15c42a582250926 0x11bc18b84450882 0x12cc1d8821a822b) (w 0x2114249856509b6 0x45434c86971166 0x11bc18b84410a32 0x22cc2a58492822b)) (q (w 0xbd42fa85f911de 0xb742208445022a 0x34bc4a9831705b6 0x11bc085816d0ec6) (w 0x2cc2a7872f0f16 0x2d02085c78f0a32 0x106a08acacb0a4e 0x26c36484f1190a))) (q (q (w 0x34bc3b18161190e 0xd9427d811510d6 0x1464059810b0f0e 0x12843cb878f0a9e) (w 0xac1c784e50046 0xb2c530412d80aa 0x25dc0428469076a 0x27cc2cc86e30e0e)) (q (w 0x13bc1ab81b302ea 0x16ac1078221079a 0x5841a6820d1542 0x5b40c580f91682) (w 0x21661e87f7022e 0x17ac2c581f5112d 0x8bc28081b30282 0x5040ca864881f3)))))) (q (q (q (q (q (w 0x8bc2f1858f112e 0x4ce29a82cf059a 0x18cc52a835301f1 0x17ca07cc4e50266) (w 0xde14782f5006e 0x59c10c812f0d81 0x12cc2b4844507c6 0x3e4345846d08d6)) (q (w 0xb3416780370266 0x1df4117828f0a6a 0x14640598085008a 0x208461e88170e86) (w 0x139401184a10fee 0xde09680550056 0x33428c80a30b29 0x5c40b086f10fde))) (q (q (w 0x116169838f09ca 0x744128829b0ea1 0x3144a987710052 0x11bc45c874901d2) (w 0x216169854f01c2 0x11442f984bd08a5 0x1fbc3b6828f1ab2 0x212062c2d30a9e)) (q (w 0xdc02280c5181e 0x15401584e50046 0x21ac0b04037825a 0x582022c28f01ca) (w 0x11a4264833f135e 0xadc06784650916 0xb4c2b9869b0b1e 0x6cc022877d006a)))) (q (q (q (w 0x13ec2808503022a 0xdc551861706ca 0x8c250802b025a 0x2b8c035402b80aa) (w 0xb4c2a780e90366 0xb4c44340378166 0x1d243b7828509ee 0x14643f486df0166)) (q (w 0x200c40280230ffa 0x892022c02b0f12 0x15cc2b28d1109b2 0x17dc2f388ef108a) (w 0x11455785f30bea 0x1b7c01b847508e6 0x200c2a784e50fd2 0x14643c4880505a6))) (q (q (w 0xde011802b0ffa 0x41c55780ad11e5 0x13ec28085030366 0xb4c059803706ca) (w 0x1e243fe88050a32 0x8c25080550056 0xde0118bfb0057 0x116011802b0995)) (q (w 0x3641a081db009d 0x1b3c4a985f501ba 0xa3c6ac874908a2 0x153c1fc813d045e) (w 0x31cc01b82d3008a 0xac2e080230056 0x29cc178402b8046 0x11601587ae806f))))) (q (q (q (q (w 0x13e06785b90b3d 0x19fa02ac4790965 0xac0118c9f009e 0x15c40148a70809f) (w 0x18c434882bb13da 0x19e433b89470b1e 0xa443a8402988de 0x27b42b280318062)) (q (w 0x17a448588450576 0x10a2042c5b10b66 0x3160f58431065a 0x2bd415d803113d9) (w 0x18e42f1858f117a 0x197416b82d50c8a 0x892018c46f045e 0x124c24883790676))) (q (q (w 0x46c04580c50062 0x14e426184b7010a 0xf141e983cb0052 0x19742e882d505ae) (w 0x5840b68765045e 0x1e8c398846f0de2 0x144433f854f0efe 0x1e9c28c80b30a2e)) (q (w 0x11a42f38a2a8053 0x1d9411789450576 0x13ec0d98503022a 0xa43cf83650a02) (w 0x153c3bf84a1009e 0x327c33f87ad008a 0xac3d385190166 0xa601587a10046)))) (q (q (q (w 0x6a2015c17b112d 0xc633582810476 0xa7467e80a30da1 0x3fc0134045850a) (w 0x1cbc3c586cb1876 0x19f449440278f2a 0x62c018404f8b12 0x2160598031815e)) (q (w 0x31667e818b0351 0x62c062823b0505 0x33611d8a96818b 0x200a072c2ed0911) (w 0xb4c42085b104de 0x338c125827281f3 0x1e4015858081ff 0x37c06d80ff0a3a))) (q (q (w 0x36e06280b28057 0x37e25584a90ae5 0x2d04297857b0189 0x124c1d4894a820f) (w 0xaa08ac46f1166 0x1784178825105ba 0x454657402b8bf2 0xac459836f0f12)) (q (w 0x1d8c397878b0f0e 0x1e3c28c80b3020e 0x33c2dc8795195e 0x3fa015cc73195e) (w 0x16cc16e807d0b16 0x46c69582ad176a 0xe8c18f806480fb 0x19641584230842))))))) (q (q (q (q (q (q (w 0x9c237807d0116 0x1e243ca872f0f16 0x34bc01587630492 0x1e3c28c80b3020e) (w 0xa43cb8caf18e6 0x216407240278046 0x1e2443581611432 0x34bc01580270f0e)) (q (w 0x2cc3cb81070ec6 0x1e3c6578c730a32 0x9e01480230f2a 0xae1478add19d9) (w 0x1f6210882b06a1 0x3fe61e811b0116 0x236467184bd009d 0xc4a027c58b108a))) (q (q (w 0x16cc02781158116 0x31bc1478743102e 0x13e16782cd1042 0xff207fca5b01fd) (w 0x30f407f85af009e 0x2cc083877d051e 0x31bc5fd88210a32 0x13c1c38160809f)) (q (w 0x1fdc61e88050bb2 0x2cc083877d051e 0x20b463788210a32 0x13e0118029004e) (w 0x72207fc0cf0ce5 0x45c096c59101e6 0x3160f080c48267 0xa3c46e86b51431)))) (q (q (q (w 0x16dc2f180c50efa 0x201407286450bf6 0x1464059813302c2 0x13c4108c6f17f6) (w 0x9c0148023105a 0x9bc2fa8398809f 0xa410e82d30062 0x9c46a80e112fa)) (q (w 0x31602780230686 0x10e43b48045076d 0x25f406281610572 0x8746af82d30686) (w 0x8c46a80e1009e 0x3160118c6d004e 0xea4099c69d028d 0x2684249831f1056))) (q (q (w 0x22c2fa863b0842 0x138c07c826f0ef6 0x314013804f05a6 0x2b207cc7f50052) (w 0x1fd4169826f0bea 0xdc42dd8576815b 0xa2c143806b03a2 0x78c2ef89e311de)) (q (w 0x21fc04d85b1061e 0x3e40b080ad0ef6 0x113c28c80e10166 0x1d0440f87f51006) (w 0x13c16980290046 0xdaa035c4e5004e 0x74410d40ad8a32 0x124c2b0805701d2))))) (q (q (q (q (w 0x17d431d8ab11162 0x1dc4396846f04de 0xa3c14b8c190eda 0x124a02bc2d30536) (w 0x1114220850b05fe 0x9d425e81a10b86 0x22cc2f988cb0b5e 0x17d447780df0bf2)) (q (w 0x37402982d3155e 0x1fbc1c7811501b2 0x17d4137876d0e6e 0x45c0568057155e) (w 0x193c1a8405385a6 0x324c0d9882b0842 0x14c69582b70116 0x17cc2fa85e704de))) (q (q (w 0x2b41698057155e 0x108c0994053822e 0x1b5a02bc82b063e 0xc3c633808b00ca) (w 0x1fa436f876f11e6 0xb4c035803100a6 0x9c02780ad0166 0xa406281170046)) (q (w 0x356413785f480a7 0x31dc2e083f9027a 0xa401180530996 0x14e013804f05a6) (w 0xcfc4f883750695 0x1db4396846f13f2 0xb4c14d828f052e 0x1f5c19a40658872)))) (q (q (q (w 0xedc39b87eb0eda 0xf02032c43900ca 0x1943f4876f11e6 0xa4272806b020e) (w 0x9c02780ad0166 0x58406281170046 0xae409e406580a6 0x31dc2e0846f07f2)) (q (w 0x14c0b080650996 0x9c02782d30046 0x74c0d98b2480a7 0x5fc0ba4065819e) (w 0x1ae13f82810476 0x1b8403580cd0549 0x584032808b0122 0xd940e08117025a))) (q (q (w 0x164407940658b72 0x16242cb406b822e 0x2ac428181d10aee 0x236c2f9863909fe) (w 0xa2c14381b311de 0x74c2d885b30b5e 0x58404d8a191a56 0x33c032877b00d6)) (q (w 0x14641b280b30b72 0x207c2658d5f1006 0x19616988130e82 0x1dc24486190b09) (w 0x17e42aa88e11166 0x2abc46784bb0be6 0x1f2402286af0b86 0xc40b085a90f9a)))))) (q (q (q (q (q (w 0xb4c0c5881d1542 0x2932018cc6d08aa 0x8a4313854708d2 0xf846958273019e) (w 0x95c08088ce808b 0x1eac4e580f30862 0x21b4022808b0962 0x232c169811707c2)) (q (w 0x17d447785f30bce 0x3fc6954045955e 0x58418d843900d7 0xc40158aaf008a) (w 0x14c03282d318da 0x8c0148027009e 0x46c067865e8057 0x406e82b68063))) (q (q (w 0x8d444985d503a2 0x2ac46468031012e 0x19142fd85b70b1e 0x1dc439688eb01ca) (w 0xa6c147829711e6 0x61b284e505a6 0x3943b7805f1431 0x17cc2fc85af1166)) (q (w 0x21ac0b08001155e 0x1940f7802b020e 0xa4013804f00a6 0xef441b40018046) (w 0x2cc5fa85191596 0x601180530002 0x58421c86fd00d5 0x4f43728d59051e)))) (q (q (q (w 0x424f85c107f2 0xb4c011811700ca 0xa40298027009e 0x278a013c7af0003) (w 0xae237837b0c5a 0x23c21080570d99 0x582015c02b0116 0x41c3b2802b0612)) (q (w 0x11bc33f85190166 0x1e843cf87a70efe 0x401187ad004e 0x8c0008c9f0052) (w 0x2b2c18c8422804f 0x4014867f022e 0x464f80270046 0xef468f40018046))) (q (q (w 0x146463680b30446 0x45c0318d47162a 0x409c81270046 0x116c5798576804f) (w 0x2a8400280688053 0x2c541de80b30446 0x9c3d3867f0a32 0x45c0118001024e)) (q (w 0x10e442c80308003 0x1fd2002c36501ca 0x8e29c87f70a9e 0x2c2013ca230b79) (w 0x323c217402b802a 0xf455181468063 0x27741d3403d893a 0x13e0bb825a808b))))) (q (q (q (q (w 0x1b52029c8fb184d 0x2d4c328405784b6 0x1e1c1b7879680cb 0xd7c1c487da80d3) (w 0x10e4173406b9922 0xadc0d98028812f 0x1fbc3c78c05118e 0x2b621c8c5c8053)) (q (w 0x8e1178c270045 0x23f2058c4bf0245 0x20f2062c7d31ab6 0x169a06cc4310bde) (w 0xea42c640dd8526 0x15a425e8af481c3 0x1b8c410882d0526 0x18f442286450bc6))) (q (q (w 0x1b8c45d87f681d3 0x1f5404980dc81e7 0x221206ec6e3105a 0xb1c2b240d981b2) (w 0x3e6117854f15ea 0x2ca07bc0f70241 0x63c05940ff838a 0x45611080b28203)) (q (w 0x2ca08bc1ef0395 0x2644059412d831a 0x4e63ab80b28267 0x2ca0a0c7450165) (w 0x2464059415d94ca 0x5f60c080b282f7 0x31820bfc7a50165 0x80c059418183de)))) (q (q (q (w 0x62e0f787d08313 0x19a20c6c3590165 0x253c059418f83de 0x65624380b28327) (w 0x2ca0cbc75b0165 0x2c8c059419996a2 0x6866b580b2833b 0x2ca0d4c4810165)) (q (w 0x164c05941ad934a 0x4de09b80b2836f 0x2ca0ddc6d30165 0x25ac05941bd8402) (w 0x7165ab80b28383 0x2ca098c1310165 0x2d405941a38346 0x17602e80b2816b))) (q (q (w 0x2ca0e5c6010165 0x198c05941d19142 0x8601080b283a7 0x174a0ebc5590165) (w 0x18fc05941db83de 0x4d609a80b283bb 0x2ca0b4c1ef02d1 0x7bc01841df8546)) (q (w 0x7860f783108063 0x2ca032c0650165 0x41c0594045808a 0x5b60b680b2820f) (w 0x2ca073c0e70165 0xfc0b0405b80b6 0x68c34585668167 0x125c613849c8347)))))))) (q (q (q (q (q (w 0x38e071816683c7 0x13ec0d98503069d 0x2ca0b3c3650a02 0x1c646a489530ce2) (w 0x5820f5c72905a6 0x17e4459886b01ca 0x1c3c6ab8727155e 0x2c520f7c0010e22)) (q (w 0x438d81ef0672 0xea44a5871683df 0x1c646ab83690bfe 0x7d6388871b05a6) (w 0xef428c83271a3d 0x1b140fa8127162a 0x1c6c0f78d490102 0x1ca416987210e4e))) (q (q (w 0x246c00087110e1e 0x2f22040c00104da 0x14fc02d400d801a 0x145c3cd41ef974a) (w 0x52444481aa83eb 0x22cc07241ab824e 0x80607685b883fb 0x1bbc063825d0049)) (q (w 0x22c4fd8a670d56 0x12f412d82750d9a 0x1e7c1c7877f0ad2 0x1aaa101c5190352) (w 0x1bbc063825d0ade 0x80c5208a6702a2 0x178c2c788ef108a 0x191431d863d0b5a)))) (q (q (q (w 0xfa40b0843911fa 0x6b40d4879f08de 0x204272826d0a32 0x1dfc3d787a10f4e) (w 0xec425940c78cfe 0x1b042a884950ad2 0x299c6708c97187e 0xb3c16686390d02)) (q (w 0x33c29a805b04ba 0xa3c13680ab024a 0x16e3cb822f0e86 0x248c060853f0a69) (w 0x23f2060c28f0e0e 0x3a40498d27091a 0xd340608a670dc6 0x1e5c147805b02c2))) (q (q (w 0x7f449d405b9042 0x248c33282b90bf2 0x2ea074c28f0e0e 0x1b8c10087f7098a) (w 0x5841a680e914ce 0x1e5c410805b07d2 0x16e04080c7051e 0x2b2c4bf848f0019)) (q (w 0x1394250810b0f0e 0x12ec05d400d871e 0x80436587870bca 0x1e1411586ed14ce) (w 0x1e3c00683e902c2 0x16c04080c7051e 0x59c5eb87ee801b 0x1284117854f01f2))))) (q (q (q (q (w 0x299c25e80568217 0x3941db893b0fde 0x58421c82b91842 0x232c42288b307d2) (w 0xb4c2f985f70bf2 0x20402d800d1ab2 0x2b62006c0c7051e 0x1f6c37f80cf08d2)) (q (w 0x15e1b285910392 0x22c441e80a100f9 0x5840b480570fde 0x3941db87ee80af) (w 0x146408580570872 0x251c47788451166 0x17dc2fc88cb0bce 0x356416985f30bea))) (q (q (w 0x2040068cab195a 0x31bc006c0c7051e 0x111439d83ee80af 0x3e4016896f08f6) (w 0x8bc04687490d9e 0x251c2f388cb051e 0x37c2fb88450be6 0xb4c6ac85f511de)) (q (w 0x310c05581e680b7 0x3e61f0875901da 0x89468880cf0eb1 0x15dc1bc8441088a) (w 0x1f146ad83691162 0x3e616984e501f2 0x3b437f881d0455 0x338435c410b8eb2)))) (q (q (q (w 0xd0c2498029075e 0xa607c85170216 0x1dc25d83930f99 0x11e419e840b0c32) (w 0x122461083b708f6 0xa40b0843911fa 0x211445980df00b6 0x179c47088bd11de)) (q (w 0x17cc2fa85f70bf2 0xa3c02b8d5905a6 0x204063800d195e 0xfec47084ec801b) (w 0x237415c88cf0be6 0x6cc27a4029851e 0x15e1b285b9008a 0x210c07b80251609))) (q (q (w 0x139453386f91276 0x170a02dc7e90f12 0x1b5c290825b097a 0xfa40b0805700b6) (w 0x179c63685190a2e 0xb4c2f985f51196 0x1e243fe88051ab2 0x204063828f001a)) (w 0x1b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,117661637238967),(2,4766908537161725260207902129643542),(6,8671005644820486479904),(8,1058472920119418994),(9,12215115830),(10,14161666199),(11,129208119935007),(13,13893034017),(14,1040455772025577518),(16,127008022716462),(17,111833681612737175081148471),(18,4649849668905177246855952763819621033412083729),(19,1058472920589451378),(20,90553363750259384712343385261445972170757882067214368),(21,71032915230468907488960626),(22,1414163272303001611),(24,15703859233),(25,37782916774043986778521632),(26,819723859510845494),(27,37783211994006760236449824),(28,62480003920862672815812206777862651959),(29,127005874454574),(30,71032915284519799867490418),(31,1761313),(34,113813010858030),(36,10671104033),(37,10470228001),(39,11437733493363985276953),(41,503637012845616319352831089184252593586186),(42,20771641865699894035115444214281109538),(43,94909347795865155578322990),(44,14564114486),(46,1967621539120206919593305221365786),(47,129207314800667),(48,842273747042017394),(49,126454441230369),(50,1053944578124800046),(51,12282109998),(52,12987489730270518001696),(53,8523382168583600185458),(54,8670789456647290773568),(55,10671562785),(56,927841589400092719),(58,127007486197961),(60,4206118886174890352650),(61,117661637206080),(62,7933032308978427805810),(63,4685796232328693435870563699007547),(64,1058472368752803895),(65,9664471073),(66,118209781841966),(67,11409694766),(68,66498779238556251163148428),(70,569514684613691842565683814432),(75,20771641890459601515178759533948583968),(86,309521584070576445207083221021),(88,127008760922271),(89,704545),(90,1040432681274196014),(91,58654213782778251633642296189116481565),(92,128655074705455),(93,164715609056293214608402239853931062886425),(94,708172733762614003680923615263),(95,240186664156269352916145791007),(96,3225289401754037674122418844000288),(98,106393515834298360130027552),(100,777500097263769103972054827067),(102,824258247879999602),(105,1040451924875731058),(107,981870488727281691),(108,113809654857817),(109,100615381205038),(110,34230704124765228720330415447747256352),(111,208915598712892),(112,1418748788097122336),(113,247615513096422299863840210971),(114,871580820129416288927610495008),(115,13892722734),(116,319899821844436034226771980979230912995360),(121,846816878936737813310948958263),(126,1042411403778606690308607893526),(127,129205167022126),(128,15503515694),(129,124257230561394),(130,529884280459922632698105167897),(131,113811735330862),(132,995415378846400626),(134,17780392065163277217872536828129804305),(135,127005875118126),(136,319903810806420710790350677079479454203936),(137,8671010159970490048597),(138,11879653422),(139,128654404575279),(140,129208119345198),(142,69823362131476081516896302),(143,10588994101595125514272),(148,11140472878),(149,15503884495),(150,127005875298350),(151,14430101649),(152,932347938612379694),(153,11409891374),(154,68613440102104832433602606),(155,129205972459566),(156,1022419931562860590),(157,119852807954519),(158,128658296979510),(159,10470162465),(160,8670987648019868377134),(161,21468381204529357244437259084054586359679738642464),(162,83572547919905),(163,14228750536),(165,510068776465049429567603081233),(169,3691698164114307475834812584394784),(171,14228775063),(174,11812397102),(175,1042382087327481035551121268767),(176,1753174),(178,113254932422687),(182,968376186747904046),(184,981902930159788147),(185,119311441690777),(186,12081004712),(188,276895188119542529707702894009510433681369394770706466),(189,127005875322926),(190,11812544558),(191,8670956121171933675566),(192,8670987648569691291695),(193,12986944725439192760337),(194,129205166882862),(196,100616723832878),(197,8670956116773820063791),(198,6936818037214422122542),(199,1053945129088532527),(201,127008761372718),(202,127558852730926),(203,15503532078),(204,15503540270),(205,29233222134314316329594321042099601097795785900042),(206,851283145722650670),(208,842260001468039198),(209,29245470366067040034424402698817691694),(212,986402128518447150),(213,87417684500513),(214,113810192195630),(215,8597025012095827361942),(216,12987543773460409483296),(219,12081045550),(220,8633913962000344662043),(221,1053962173465051182),(222,6752305562130656182318),(223,102815948431406),(224,15503999022),(226,129205166858286),(227,1042382087327481035551121268758),(229,127008761307182),(232,12550774830),(233,113811265822766),(234,1058472919313989746),(235,118210050646062),(236,8782565635006407006921444039057430),(237,86869069389854),(238,15503843374),(239,435600478936107654096075691201383096385566),(240,1053956125546111007),(241,916146661986501892092209881143),(242,36573843362474465589395478),(244,127007485837345),(245,36224667805472887099430480198324641822),(246,1058448728380383377),(247,562197980963429750360708189828344537563182),(248,6369444173129812637842476311650351),(250,13825269824),(256,1058466322848145565),(264,1058472920454709362),(265,1058472920723677298),(271,11879686190),(274,4021867635813772754988),(277,4612122915974116999197),(278,842273746773524594),(280,15503335470),(281,13893157009),(283,102265185058849),(286,102816485367922),(287,102816619585650),(289,100067639189619),(295,127008023109655),(296,11806479223652350337056),(297,126457662865432),(298,1040445325859037242),(299,121510733349021),(300,4766829272729370187430001906024479),(301,11437526309087280939033),(302,12483526717),(304,1040445321497026649),(305,124252666609715),(306,7969808679346279465096),(307,102816619053134),(316,8671010164367395594354),(324,127005875159086),(330,117269494144196338226946082),(335,37781330205425513064038426),(336,2028399433919380983149711151349784),(339,103916265455784),(344,106390084357094681826557981),(348,299610809352780439751368302624),(364,940939013525403961419945697309),(371,170161290366645055612344402610657182367776),(373,52174531574135881825906638357912756270),(380,129208120172658),(381,8670811987840976789619),(384,156547503123621811077211596800599508926496),(385,37783211944481459865616416),(387,12282363950),(393,14430101654),(395,36574286124867380446691360),(401,1277980),(403,11879456814),(412,129207314800785),(418,120410416431258),(419,1058466323519627468),(422,14362312793),(426,15503843473),(429,34712057819312087065533747433459632737751801389090),(430,12175328513094859710474),(435,15791448868271919063071),(436,309514329630138468605683499040),(447,102816485294234),(449,1035913683047817277),(451,35560540592837951690526592687690473498),(453,1062978719843835950),(460,11806844050964147191840),(461,124258908258418),(462,1058472920455176306),(463,116562125734086),(475,309514329630174497402702463008),(483,222653386473482),(484,130306021048497),(488,12766079194713517867079),(491,128658297241686),(494,118211795902578),(495,120410819158130),(497,1824012830304206920),(498,8634062632476034154611),(499,981902930159517811),(500,14430101663),(503,247616118444883924500303011850),(505,128657491878086),(512,127008023109782),(513,986403230916870298),(514,1103511116020621519),(515,8523382168583801094294),(517,1747451636638908488),(523,12214255649),(529,14228791503),(531,15705161852),(535,15704342561),(538,1769969634775760968),(551,14630715485),(559,842273747646120104),(563,986405979695562867),(578,53497365842395795596451862),(580,12987052816778589241376),(582,34396107108227596510252867912024383510),(588,194620672491619),(589,36573585072016539659739153),(590,129208120270962),(591,15705358563),(592,15436898419),(593,15705333875),(598,8523238036351483216022),(599,12987489691780497276944),(601,299613227610234533879222730786),(611,8670960626971792859293),(612,986399382491603098),(613,15705358456),(625,14430101687),(627,8080516178031825715357),(632,849264650346164774728439889952),(633,29319845736440270149992480),(644,2454458790730544387276827103854623),(646,1823983689890258962),(647,26297162157928485549760538),(665,4422075361466498960470792552775712),(666,299616248522722925113529073690),(667,8670956116774760177821),(669,916113412467674390415538610231),(672,3579439765654531617179110517549393493321203744),(673,126457662898204),(674,134155586650226),(675,134154512908402),(676,1099002567986659442),(686,134704470073458),(687,460559638075388343017011601440),(693,8634062633025789968498),(694,8523418198480667705551),(700,15052993577442018517068),(701,13960339607),(702,128655344197678),(703,12282290222),(708,15089887040847405711394),(711,3547451),(718,128658364383439),(722,3547417),(727,3383583),(730,3514655),(731,3547423),(732,129207314800794),(736,15705358432),(738,421967084667289578646179748031015021772834),(742,309520072249075010235386822685),(743,981902929555538035),(753,3547447),(754,309521583664748077784295014425),(755,3383611),(759,127008090284239),(760,1022601344229814078840305811543),(765,3547457),(766,3187043),(769,129207784562893),(770,1765469334891249710),(771,11806970151753713795104),(772,11437499269896189689875),(776,3187019),(777,711652310518538270),(782,127008761258150),(784,1017933926604423282),(786,113257550340174),(789,10604216353),(791,128655344058414),(795,10201276503),(801,15705161848),(803,127008761258167),(807,129206509478058),(809,11585118278274758623261),(812,1058473471284658290),(813,14020088512500852293692),(819,114859537981668596111482906),(822,120410483581133),(823,309521584070535900715876286496),(825,794823699591872109683300106262),(829,299610809168213914324107051039),(831,15436726336),(834,1950089428668399638),(835,124259109585010),(838,981870486714253360),(839,13355974815),(842,1040449725315334227),(847,109413957820530),(848,1040433780786192499),(854,102815948292142),(856,128657491878055),(862,777500097263769101223275757627),(867,9003029041347177382002),(871,309521584070535900715809177632),(876,127008023109785),(882,8338914727845095194738),(888,20771641890459601515178759533948788768),(890,9664659489),(901,129208187412594),(931,963220717485135060304172531784),(932,309521584070432314625576140826),(934,27808651550416138681237526),(935,1017933376915914866),(938,927841588460568607),(940,14429708442),(944,129208120205519),(949,15939040835254534996024),(1008,15385102504420222361626),(1009,842273747041992818),(1017,1058473471284396146),(1024,842273197286178931),(1041,1040451924875460722),(1045,968391028141899890),(1047,11437373169657520111647),(1055,11437373169657520209951),(1058,3449209),(1063,284755528881373903497283764246),(1066,36574286124865180886564896),(1070,767611684168065468537604784168),(1071,2892091),(1074,36574286084320138245832736),(1076,13023964332520536506428),(1088,13960339527),(1089,130869429999517199419834399),(1090,14362542169),(1092,10738720921),(1093,127008090284185),(1094,106389936675052952448819232),(1095,871575682010008341325995057232),(1096,284755831075917288663650066470),(1099,11437526296992653131814),(1102,11806479192865622130736),(1106,127005942538393),(1107,2629947),(1110,118208171581593),(1111,128656685604951),(1112,12987070831177367224352),(1113,3514721),(1114,2892097),(1116,309520072249192106574746091552),(1118,3383643),(1120,118761685901495),(1122,29319845686888028321480733),(1125,3383607),(1127,36574286084320138514333728),(1128,2629943),(1129,19647073926779507122053142),(1130,126458468614234),(1131,2810167),(1134,11806461178467179749408),(1136,3383639),(1137,16443408573),(1141,117659958714422),(1143,3416445),(1144,6442917943),(1145,12214599737),(1150,12987052816778924843040),(1153,15503843511),(1165,126457662914590),(1166,8486484121853924925523),(1168,128656686170142),(1170,8486340029205837258813),(1174,13824950319),(1176,963870386419859479),(1179,15704260655),(1181,14631010397),(1183,15503851727),(1187,3383667),(1189,14430109903),(1190,986375740105891990),(1192,12416630957),(1193,37783211921949166198521888),(1194,37783211921949165929889821),(1196,102816753819802),(1197,127008761372879),(1204,86869271273502),(1206,128649974456375),(1207,13651153631026661179442),(1208,4464580488031405129753),(1210,83567246254135),(1216,96718529974000387191210001),(1221,819742001720664094),(1222,79171280035871),(1225,11585073225236054728730),(1226,1695945),(1228,927808051544481870),(1230,1040455769877454919),(1231,1396207697464320022),(1233,11208482970),(1244,15503843409),(1246,15828346860562681626656),(1260,11806479192865420607517),(1269,1040449725517127830),(1270,12765709902292852490266),(1271,128656686366774),(1276,309514329630174497402702397472),(1278,10671562897),(1280,102815075917981),(1281,120407261962397),(1288,127008761110697),(1292,10551929453568162258970),(1300,309521584070549411513952895005),(1303,15975443353523779272733),(1304,4612122915974116933661),(1305,10671570977),(1312,12215058489),(1313,571996609764109550677930729494),(1319,15571149026),(1320,15503999081),(1321,1666447868389384290),(1329,31738066224962816346259490),(1331,10671595673),(1333,12282232991),(1344,972895731106177177),(1353,36574286124867380379582496),(1358,87421711761553),(1361,129207784661197),(1365,127008090284215),(1367,11806479192865622130720),(1368,11806479192865622065184),(1372,129207784399021),(1376,259998238514953939953316651042),(1381,129207314809039),(1385,1058472920723677391),(1391,126457663111222),(1402,11437499272096421175334),(1408,127005942538399),(1409,15703998511),(1414,113260302041135),(1415,113260301647919),(1417,85770296361021),(1418,10604380193),(1422,113260301385775),(1435,102816753819818),(1443,1053962723422486682),(1446,11812552750),(1456,981871586695684126),(1457,129206509478086),(1460,1058472916629209118),(1464,981886984019738774),(1466,927820696397815889),(1467,106393072887286448926679072),(1488,309521584070576447957808676896),(1489,1040418382992457758),(1490,11437499272096421175318),(1493,15705358383),(1504,10671571097),(1508,11812519982),(1509,12282224794),(1511,777516413555760094553181634604),(1512,15705161775),(1518,927827290380312637),(1520,15705161792),(1530,15436726319),(1531,106393515834328600525152288),(1533,15705358460),(1535,128653061644312),(1545,215421213946507966182341214239),(1547,240186664156269352916145717279),(1552,113643491624268673533354039),(1553,927841584031473721),(1554,65289853400915678606860438),(1556,1053962166686457949),(1564,927825092632322126),(1565,837753100084912186),(1567,83571206004825),(1568,85769960824925),(1570,127558852591662),(1571,128657491869786),(1572,106393515591103980252037152),(1573,113260301500449),(1576,10604478497),(1579,113260301246494),(1580,126454440779806),(1581,102264782405665),(1582,309521584070576445756839034909),(1585,126454038126616),(1590,15436726368),(1591,15436726396),(1593,128658297012282),(1594,128658296766492),(1595,128658297274458),(1600,15705358542),(1603,117660227149882),(1609,8043600154838469697559),(1610,10201727009),(1614,1035914782559707169),(1615,15705358400),(1618,128658296782878),(1622,126456319918127),(1623,126457663143994),(1627,15435563055),(1629,6862837367098044964922),(1631,8486150848332190588975),(1632,11806713413031996907552),(1633,1053968767111405629),(1635,711652308370792478),(1638,15705161824),(1639,15436021807),(1642,11585253399457786454071),(1645,129205166981166),(1648,118208171581585),(1653,571996609764109550677863374870),(1654,113261912113209),(1657,15200680130468276559932),(1660,11806735945873540644896),(1661,128656686399546),(1667,12765664862997775466522),(1669,11141259310),(1670,11409866798),(1671,819738700904136727),(1673,1012665177679242374300435759121),(1674,12765664863547799822362),(1677,96722736381093845670412320),(1684,284755528844462396549617623062),(1687,102266795671609),(1691,309519768837001462063827255318),(1697,8670956117323575574586),(1699,10604445729),(1700,119857371389982),(1703,12618009843414642122777),(1707,100066161795102),(1708,96718677800160054364004384),(1709,981897974974750798),(1711,15436726392),(1712,128657491943631),(1713,8043428983966091583535),(1714,100615985537169),(1721,11843372698607375024160),(1722,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c09381ad03e9 0x3404087a70a32 0x16e040800d0356 0x145c19381d30f8d) (w 0x1ff43d0806f028a 0x3402d87fd0a32 0xfa46af400d8102 0x16e006808102c2)) (q (w 0x299c11280d70ccd 0xcec219863706f2 0x113c1b488b10aee 0x23bc45980570fea) (w 0x17d42fc8d5f0bce 0x200c27282f10be6 0x15a03bc82d05a6 0x15e202bcacb01c2))) (q (q (w 0x17d41d88ab11a26 0x35c05b80250926 0x54435f80570fea 0x299c3828c411112) (w 0x200c2728d5f0a2e 0xb4c40f88130e82 0x15c06b4025905a 0x357c5338c4100ba)) (q (w 0x25d41458287004a 0x2040d5805b00ee 0x20b43ca82d31006 0x207c28c800d0f5a) (w 0x129429c400d801a 0x335409240258956 0x34dc2f9808b0bce 0x316a02bc2d3155e)))) (q (q (q (w 0x107a02dc1271112 0x18e447088bd07a2 0xa34049868480bb 0x1de07986e30c52) (w 0x1b34687843b109d 0x2dc2040c6ef14ce 0x234441f40b78af6 0x6a438840c785e2)) (q (w 0xacc45382ee81af 0x34345e481b3041e 0x1c9c4b481ea81c3 0x3de367872881e7) (w 0x9b4393898b04c2 0x3400b87110e1e 0x10c4445861281f3 0x1c9c4c587290d9e))) (q (q (w 0x42e38d871104da 0x58207bc43901ed 0x1c9c4c580f70216 0x3de38d871104da) (w 0x1ca44b482d30345 0x2cc58a8439064e 0x1c9c4c5871b01ee 0x2f3a07bc71104da)) (q (w 0x171c2e5885d02c6 0x3dc387410b878e 0x1e1a07bc00d002e 0x11bc1d483af1a86) (w 0x299c61d855f10aa 0x1e543c48ce10d52 0x32ea0a2c26d1a5e 0x2b2c0768783153a))))) (q (q (q (q (w 0x215423783a90f0e 0x5140b08c871526 0x9b469787950f12 0x9742e686ec828b) (w 0x34bc3cb854f028a 0x9b43c487950efe 0x2e945338d0e828b 0x10e42b3868b0bc6)) (q (w 0x843d781610a9e 0x299c520416384da 0x58e3d6826d02c6 0x843d780ad02c1) (w 0x1eb43d081630dde 0x58e07b8145001a 0x17120b3c0ed0eb1 0x191410b82190bc6))) (q (q (w 0x205c3a18bf70296 0x10020a5cc3f0d82 0x154c42a41698156 0x30fc0b48b750296) (w 0x59c02b828f096a 0x52e456828f045e 0xdf401683ef12dd 0x254c22485e7128e)) (q (w 0x1d2436785f3006e 0x20146ac854f05a6 0x52c36b87390ff2 0xa3c1178ce1115a) (w 0x37410080768297 0x8bc21c86cf14ce 0x15043674077851e 0x58403b88051ab2)))) (q (q (q (w 0x1de147822f0296 0xb40ad80730215 0x232c2f38af5174a 0x97446e85350be6) (w 0x12d4272828f00ee 0x3dc0a2822f001a 0x5dc070407382c6 0x2abc2f988cb15ea)) (q (w 0x1de41682d3045e 0x1de03b8a6712e9 0x2314249885f05d5 0xe94089843481bb) (w 0xecc3e986050746 0x3741d483b1075e 0x15c4ba89fd0d7e 0x1dc382882d1882))) (q (q (w 0x58c03988131006 0x3425a84e5028a 0x1243d0407381ee 0x1bc1188c9480ef) (w 0x4fc4fe804a81bb 0x3406e807281c3 0x5dc4ce407381ee 0x225c20c81e31842)) (q (w 0x232c4708947108a 0x224206ec5f30bee 0xa542fe849903ee 0x37446e82f5059a) (w 0x8bc25a84e5079a 0xd9423340dd851e 0x7c444e40f781da 0xb4c2fd85e30b1e)))))) (q (q (q (q (q (w 0x44e24b81808217 0x18e42f1894702f1 0x22c416a82d70c8a 0x1ebc3cf854f0606) (w 0x1cc425a84e515a6 0x13220a2c22f0f46 0x52e1b280ed00ea 0x1bc462e879f0dde)) (q (w 0x9840a281610f5e 0x13943d0851b125a 0x1c443d6877f00e6 0x1e1a0a2c00d002e) (w 0x215423783a91596 0x9543cb854f062e 0x1e5469787890f06 0x1c6c07c871482c7))) (q (q (w 0x225a07cc00d002e 0x232c2f382b303f6 0xe643ea85f305a6 0x1a520b3c51b04da) (w 0x17cc4a3853d0156 0x8cc36041699302 0x10c424b86cf02d2 0x9b42f7832b00fe)) (q (w 0x1fda03fc28f045e 0xd3407480dd0296 0x5844028743102e 0x105433c896e81bb) (w 0x3743678d370216 0xa3c0b3807f02c2 0x146c07c822f001a 0x7cc6ba407f80e6)))) (q (q (q (w 0x10c43fa89f91162 0x146c3e985ef15a6 0xb402940dd85a6 0x17cc04c86790bce) (w 0x8bc5578d370216 0x141c019405385a6 0x17f41f18589052a 0x124a019c64b0c9a)) (q (w 0x1a44558809986b6 0x19dc4a385fb1166 0xcc24c80230cf2 0x10dc029828b050e) (w 0x1fd422783010866 0x20b406e81610316 0x1d0440988030fa6 0x9b40b1822f00fe))) (q (q (w 0x51400684b509ca 0x8da011c0730a36 0x1dc388403380b6 0x3cc19c8c4a80a7) (w 0x44c3f4405b962a 0x42c33c853b0a72 0x1243e388050a9e 0x8bc059828f00b6)) (q (w 0x1cc01980530a36 0x16e00680170046 0x16c39380491005 0x8e011800d002e) (w 0x127401e84df149d 0x12745288568807b 0x534612405b8872 0x1a1c11486530dde))))) (q (q (q (q (w 0xa14520809d0256 0x18f42c7884500b6 0x1e7c21c88b10c8a 0x1dfc3d0892d0f5e) (w 0xbe40138161093a 0xf400b8b690232 0x18f4422805a80e7 0xbe40b0878900d2)) (q (w 0x2944610405b807a 0x3424e82f902c2 0x7dc13840698046 0x1a2c2fd85e305ea) (w 0x1274343822900d2 0xa3c00680230232 0x2a4c0958d5a80d3 0x127403486c70a9a))) (q (q (w 0x146c01e82f902c2 0x34011826d0232 0x7ec1384069851e 0x8a446585e70566) (w 0xb4c6ac86870be6 0x1a43e388050256 0x146c039828f00b6 0x340118119093a)) (q (w 0x26e41b4405b84da 0x1a4404c82f280d3 0x38a039c5f30c72 0x179c15982b5036a) (w 0x1cc21b88b080ef 0xa2c14380770c72 0xfac343822900d2 0xb4c28d87d30256)))) (q (q (q (w 0x1d044098803105a 0x1fd422787950f5a 0x58424e803d00b6 0x34011811905f2) (w 0x98c2b3403d84da 0x18f42f1884504e2 0x135c3f9405b8c8a 0x6940ba406982ee)) (q (w 0x32c132895100ef 0x26646b827480ff 0x146c3e3802b0245 0x2da408c81270092) (w 0x34011803d002e 0x44b4400d84da 0x8e2b685ee802f 0x48c045899f0c5d))) (q (q (w 0x72a015c127001a 0x126006803d8946 0x7340bb84851699 0x7ba065c00d0c5e) (w 0x376147822f1196 0x1b2c04980991a9d 0xa3c02b40998f12 0x2fec00084cb194a)) (q (w 0x15e0068c73193e 0x20c64e89fd0db5 0x170464f85110292 0x15e0068057085e) (w 0xa3c4ba89fd0de9 0x1364014402b8056 0x308421c847b0976 0x115437281610572))))))) (q (q (q (q (q (q (w 0x21142e08057093e 0x17d447780df0bee 0x329403281271ab2 0x132c1368bab0002) (w 0x2fec64f8c7305a6 0xfa40b04083801a 0x206c0418c2911fa 0x35642fc88b30b82)) (q (w 0x46528065024e 0x327c5fd8c811756 0x20e00684cb18e6 0xa619e88810051) (w 0x308421c83a908f6 0x1b940b081b10572 0x170402b849f08aa 0x17e445985f7108a))) (q (q (w 0x35642fa88ef01be 0x46528065024e 0x132c1368c811756 0x2fec64f8c7305a6) (w 0x15e0418511001a 0xb6406c814d18e9 0x144402b8c771162 0x22f447788b30106)) (q (w 0x17cc2fa85f90bce 0x19409385c11ab2 0x2fec00084cb194a 0x32046398bab193e) (w 0x11bc0404057801a 0x8462e879f02c2 0x1e8428a826101ae 0x2f843d787ad0e22)))) (q (q (q (w 0x34136877f0f52 0x122040c00100ae 0x15c3c88cfb0a2a 0x24c2464049801a) (w 0x18e424488fd0dc6 0xa3c06e816114ce 0x20b439481930182 0x20e2518805084e)) (q (w 0x34251819300ad 0xdf421e83ee8183 0x196c367896f006e 0x940ad81b90a9e) (w 0x2bd44c982b3005a 0x232c2f3894711de 0x3455785f30bea 0x96169822f0002))) (q (q (w 0x94147803d0c85 0x3404180c102c2 0x124040800100ae 0x25b413086ce804b) (w 0x2f4449b8827104a 0x20402480250a2a 0x18aa012c057001a 0x34018812700ca)) (q (w 0x2c540738920805b 0x33c3f0403d8062 0xf401581210bba 0xcc029802d05a6) (w 0x3401281270062 0x13c31740258002 0xb643778a670d9a 0x178c2c788bd11de))))) (q (q (q (q (w 0x22c432286390c76 0x35c010879f02c2 0x1eb438887a104c2 0x1dfc3d48be10f5e) (w 0x860008057001a 0xae00683e919f5 0xcdc2f9825114c5 0x2644b888d31196)) (q (w 0x32c0bb81cf04b6 0xac0b080930c5e 0x8ac3768a670d96 0x34bc3c4870f04aa) (w 0x1cbc67d87970f2a 0x15c25a800d04da 0x15a015c0210002 0x34213802d83ba))) (q (q (w 0xea41bb80288067 0xe424a849102c2 0x211445987190ad2 0x17dc2fc83b71196) (w 0x248455782610be6 0x355c393871d0e36 0x402b800d04da 0xac01982d3004a)) (q (w 0xe441ae40298042 0x116422b802f09d2 0x2a0420583c50c22 0x10c4220844506f2) (w 0x11bc45883690aee 0x37c0508823188e 0x2ffc61c402f85a6 0x32201cc643088e)))) (q (q (q (w 0x1244623854d08d2 0xbc01c83b7119e 0x179c45e88ef1166 0x35642f985f50bf2) (w 0xfa46668643051e 0xe4c3a3402f85a6 0xf1419e84190816 0x22cc3b586bd0912)) (q (w 0x311c255854d0bce 0x11a4278847908f6 0x233c2f985f90bf6 0xa3c6ac82b9076e) (w 0xb46668643115e 0xb4c014802f02c2 0x34010802b0066 0x8602b8025096a))) (q (q (w 0x20942fc82611379 0x14545e889370c0e 0x15c006826d0042 0xc4080862e8043) (w 0x3602b800d0042 0x4006857d0e19 0xc1c0de8d0c8043 0x3400940258afe)) (q (w 0xae05482888053 0x4c00680010e19 0x17c38c402d801a 0x6cc39482e7053e) (w 0xc1c6868439041e 0xe3c271857f02c2 0x1c4439384e5005a 0x1c6c00087090e1e)))))) (q (q (q (q (q (w 0x92010c0210002 0xb401080258152 0x2da2010c02d020e 0x4b4000862f004a) (w 0x8400d8416805f 0x462c801b801a 0xc4a019c0290043 0x32b400d40398152)) (q (w 0x1b6c0a68924807b 0x85424d85fb05e6 0xef40d886b90c8a 0xe403d81230752) (w 0x6c28c87fd103e 0x12601080330152 0x20846b28cbf13f1 0x12456580b70fde))) (q (q (w 0x146440f87fd0872 0x1ec0b0801b007a 0x2eac01080330072 0x29ac01040338036) (w 0x340198127082e 0x2e840888b608043 0x1c6c130872905a6 0x1c3c393802116d2)) (q (w 0x4006870d0e22 0xe628a87228067 0xce000801b0066 0x5c16985f119e5) (w 0x98438c872916c2 0x2c5438d83bd0672 0x2cc388870f0e4e 0x40108b690066)))) (q (q (q (w 0x4c000801b0072 0x240c0104017801a 0x49c5354017802e 0x8600b892c8037) (w 0x246a019c0a901b5 0x1c3201ec001002e 0x146c0068001021e 0x401e80170e2a)) (q (w 0x1c3405382888093 0x3304394404f801a 0x122432285fb1792 0x1c6c1d7804f02c2) (w 0x1c54388870f0e4e 0x4b402486a3002e 0xf400680010e1a 0x1c4409482f4809f))) (q (q (w 0x14e006870d025a 0x22cc38d86130305 0x13c66380530bf2 0x1a8c00b87150e22) (w 0x2c34000803d0092 0x2c5201ec0170092 0x34000870d00ce 0x5c62b403d807a)) (q (w 0x592000c001007a 0x234636403d80a2 0x150a024c93b0cfe 0x357c6368c6f015a) (w 0x5b44a68161195e 0x13e014809f002e 0x5c0278a670091 0xb4c2a781048093))))) (q (q (q (q (w 0x32bc6af8c6f04a6 0xa40b680170cfe 0x5c5fa80010092 0xa435080008093) (w 0x2014c0490002 0xa400dc4170036 0x2fd40194029801a 0x5c0008029005a)) (q (w 0x12601480848067 0xa4019802f0059 0x18843238146805f 0xb4076849d1546) (w 0x2f4400080290066 0x2017c02f002e 0x2ddc3e3402b8056 0x17e428d81511166))) (q (q (w 0xa1408182f10552 0x12745088b010162 0xac010825d002e 0xa40698161005e) (w 0x2f44000802d0066 0xb4019802b002e 0x109c1db8cfa8057 0x27c4428c47199a)) (q (w 0xec08c8289050a 0x400b80b50092 0xb401580290066 0x2010c0210057) (w 0x50c0b040019602 0x1f1c000828504f2 0x1e0c3e987c90faa 0xac010851b17a2)))) (q (q (q (w 0xb40198029002e 0x4006801a8003 0x112006c2ab0003 0x5e00080ff06ca) (w 0x200dc1850001 0x8f400040218472 0xae17280008053 0x2016c1c30001)) (q (w 0x3bc000402f81fe 0xee07880008067 0x2024c2c10001 0xb0c000404f81d6) (w 0x15e162800080a7 0x202fc2c90001 0x6fc0004065847e 0x1ee15e800080cf))) (q (q (w 0x2040c22d0001 0x50400040838272 0x23666d8000810b 0x2049c6ad0001) (w 0x2cdc000409992b2 0x2a622f8000813f 0x2056c4ad0001 0x3403c40b182fe)) (q (w 0x2ce0f6800080f3 0x205ac18d0001 0x3408640b79402 0x3260c780008183) (w 0x2065c7e30001 0x14dc00040d389ce 0x36e1c5800081af 0x206ecd1b0001)))))))) (q (q (q (q (q (q (q (w 0x67400040df84ce 0x3a6400800081c7 0x2075cab90001 0x68400040ed8d3e) (w 0x3c609b800081df 0x2079c1af0001 0x71400040038006 0x3fe1bf800081f3)) (q (w 0x2081c1310001 0x75c000410583a2 0x42e08e8000820f 0x2086c4c70001) (w 0x184000410f826a 0x3600681d880c3 0x205ec0bd0001 0x964000411185f6))) (q (q (w 0x61b380008227 0x3fc049813302e9 0x4761a9804481ff 0x1dec3be82b10dd5) (w 0x4ae27180028253 0x124c265886917f5 0xe9423183a908d2 0x5f2098c32d07b6)) (q (w 0x11f40a94115822a 0xc8c2658bfb193e 0x58408a81750056 0xd141af81470262) (w 0xb2c0178105132a 0xbc2e08c8100ae 0x11f414789548267 0x2fec63a8c9f0a9e)))) (q (q (q (w 0xcc2e0813d0996 0x4ce0178133026b 0x108c4ca866d028d 0xe6c1ef8c81026f) (w 0x4ce017849f0266 0x5d41ef855d0a91 0x330a09bc115026e 0xf6c098846304ae)) (q (w 0x4c61a2835f028e 0xa3c21c854f0a11 0x329409e84cb17f6 0x265464f813102c2) (w 0x32040998049005e 0x5f2098c02f0b82 0x4c401480b5036e 0x4c6099804900f6))) (q (q (w 0x36e06d85251699 0x1c42099c1310942 0x16dc17987651432 0x44c3d041398bf6) (w 0x2ddc3b7871b11e6 0x2c40b081390c8a 0xcc071820f064e 0x14c02f82cb019e)) (q (w 0xa40db8b4c8163 0x5c09980b101c7 0x4d407f40178262 0x3202058c0170262) (w 0x38c24f8105026e 0x5e09880170162 0xbc043c0871629 0x10bc28880628163))))) (q (q (q (q (w 0x9ea00bc0170162 0xba404f80f90afe 0x2d3410f80a900a6 0x14e017818901a6) (w 0x14c640812b002d 0x1ac45e44017802e 0x27e052831280a7 0x10b2054c0cf0035)) (q (w 0x2a408d40b181e2 0x159423d805481a7 0xb6c47788450ae2 0xdc2fa85f705ba) (w 0x1e7c2a7828f01ba 0x1db439b87ef0fee 0xd4c054845a80ab 0x2d3419683c88153))) (q (q (w 0x1ebc147811302c2 0x22f405440e3805e 0x153c23785710d22 0x2a4071877c8153) (w 0x13f4280850300aa 0x15601781030942 0x34c045807d1925 0x44c2f981610b5e)) (q (w 0x1db43cf828f01ba 0xc4a054c02f0c9e 0xe1c3d740e381f2 0x2f42d786391162) (w 0x33c07181610872 0x40c02a80a901fe 0x27b2098c017005e 0x23f431c88bd023a)))) (q (q (q (w 0x1df423780e302c2 0x3fc06780a90262 0xbc081801700aa 0x116444688b080ab) (w 0x17cc2fc88bd1166 0x33c6ab871103be 0x1c645b0872901fe 0xbc08180550e1a)) (q (w 0x11cc2594055802e 0x21142b8856508ea 0x17dc16e82db11de 0x1e8406e80370bea) (w 0x13f42a7850311e6 0x201439c87fd0942 0xde01781030fd2 0x22c047807d0dad))) (q (q (w 0x17cc0b085af01a6 0x23cc3d080dd0226 0x1dbc017864f006e 0x21c00b80550e36) (w 0x10c40584037805e 0x22cc06988b10116 0x3742f985f90b5e 0x23546af867f051e)) (q (w 0x18e400080c480ab 0x58405e85af0b6a 0x246c56f8c6f00aa 0xdc6368017006e) (w 0x362000c02f010e 0xf5a01bc6dd0a22 0x327c1478a931ac2 0x31dc5fd854f08de)))))) (q (q (q (q (q (w 0x27c01b40558996 0x132c21c844707ae 0xbd41078052806f 0x31dc45886450bf6) (w 0x2fec64f8037051e 0x4f400080170996 0x2c5400085c10002 0x60008c8101ce)) (q (w 0x128404280378256 0x18407a4053802e 0x5c01780530196 0xdc64040018002) (w 0xbc07440018002 0x71c31e40178076 0x6a4265843911fa 0x54009846308d2))) (q (q (w 0xec0b081250116 0xf940008107002e 0x408380170076 0x28cc00080170b82) (w 0x36a00bc0010076 0x4a01bc4a1005e 0x400b803700aa 0xdc64080370b82)) (q (w 0x15634783f280a7 0xdc02981271902 0x5d200bc001002e 0x541cd8029022a) (w 0x6c24f81250126 0x320400080170076 0xde000803b0036 0xd4c49d845b0d19)))) (q (q (q (w 0x18e445e802f008a 0x41c0b08439111e 0x83c02780cf006e 0x48c081801b169a) (w 0xe941d4802f01f2 0x116a029c00101e2 0x1e8417b85fb0c66 0x23c4402893b1626)) (q (w 0x1141a980530fd2 0x13c0678013006e 0x400d8b4d041e 0x10e45184045805e) (w 0x31bc33f8d5f0a86 0x2d34107804518da 0x584017801b009e 0x1d3a00dc001020e))) (q (q (w 0x2c092849f0092 0x6c0dd83f3020e 0x32040008017006e 0x3e402a40178036) (w 0x6c07c8c808037 0x5c09380370246 0x23464040018002 0x6000812b0afe)) (q (w 0x5e03d88e30a89 0x1dba00dca190ea9 0x11f45d040378252 0x1df437588eb0ede) (w 0x4ec34640458ef6 0x128c0e5800080a7 0x65c0ba4055805e 0x21606086a280fb))))) (q (q (q (q (w 0xbc00084a30381 0x2361188b14810f 0x2043c08701fd 0x2904063409383ba) (w 0x30c068807917c2 0xc5400580070a1e 0xbc041852b188a 0x9a40aa89ef0646)) (q (w 0x5d4153810f048e 0x15c165892100ce 0x4046858161005e 0xf141ef8017032e) (w 0x24c0008b470ad6 0x1e0438057005e 0x14a4020838d028d 0x65468584df0a3e))) (q (q (w 0x9ac2a383dd0202 0x1f403380010056 0x15c03380010212 0x5e017836d010e) (w 0x27bc32182b91999 0x1f2020c93b17c2 0x5c0b080410056 0x402b82cb000e)) (q (w 0x1e0498067005e 0x403d81970169 0x39c2898164802f 0x1c2178b1501de) (w 0x3fc043802f002e 0x15943738a62800f 0xb744ec82f5087a 0xa3c0af88dd0a9e)))) (q (q (q (w 0x2f8421388450be6 0x16cc2d789ef0c86 0x5d412389210036 0x72c6858161032e) (w 0x12d401981010326 0x1c03380cf0002 0x200bc02f0946 0x10601784a30326)) (q (w 0x26c2d988af01f9 0x1c6a03cc9ef1432 0x1e46ab8d491526 0x2f8432184270a9e) (w 0x5c02a804102c2 0x2340178007019e 0x14ac04140178002 0x8aa020c1c1032a))) (q (q (w 0x109c66688af051e 0x1564f7864317c2 0xcc191804102c2 0x4049802f000e) (w 0x106020800080f3 0x109c66688af023d 0x1c6a00dc01b188e 0x1c6438a8d49010a)) (q (w 0x342c00d87091746 0x1c06780fb0202 0x400b8093005e 0x1e020816100f2) (w 0x58400380550645 0x23401780930082 0x14ac62240078002 0x14c49d8d14802f))))))) (q (q (q (q (q (q (w 0x1c0cc80008037 0x7400580f2800f 0xbc03384a3099e 0x5ec0008007025a) (w 0x57200ec001000e 0x7404080ed002e 0x1e0008007025a 0x42a00ac0150249)) (q (w 0x40038107020a 0x4033807c802f 0x15200ec0010332 0xa41358547002a) (w 0x5ac05a802b0646 0x46400e810702c2 0x560038001002e 0x13c19181dd00a9))) (q (q (w 0x58400b8119002a 0x9400381070002 0x1e58e8001800e 0x200ac5190ee9) (w 0xef425740179756 0x1464000401d8752 0x582017c063004b 0x16e4417801d1296)) (q (w 0x2fd439081ff008e 0x22cc2f988cb0002 0x207c14782f50bf2 0x10600081f90f4e) (w 0x102029c0950c11 0x400a80010a32 0x14640314017802e 0x5e01780168083)))) (q (q (q (w 0x582017c91d0a1d 0xe9418a802f025e 0x11c35c83bd1596 0x33c00080510f9a) (w 0x31640008519002e 0x2eac00080150002 0x234467c40178002 0x25d40ff81f904ea)) (q (w 0x1560388000805f 0x192c215849914a5 0x159c286808b0862 0x251c422805304ea) (w 0xbd42f985f71196 0x139425a879b19da 0x14e02887d30e66 0x5843cd8ced1825))) (q (q (w 0x18940ff81f900a6 0x315c000801700a2 0x14e0008bd10002 0x436c802f00d9) (w 0x5c127801700a6 0x1d8400b402f80a6 0x19ec416406380a6 0x1eb2033c7af100a)) (q (w 0x1cc43cf87a1012e 0x1fa433d87f480db 0xd4c18a874c80f3 0x17400e83a3074a) (w 0xa3c609401d808e 0x1e41e6801d089e 0x26c1c7806700da 0x7e4017816100c6))))) (q (q (q (q (w 0x14c272800103fe 0x1761aa86be803b 0x305a033c19f0ac5 0x7e449b87a912da) (w 0x1e60b0851503fe 0x7400084a312b6 0x1c9a00ec01700a6 0x14c1c7871b012e)) (q (w 0x1c5c27287290e12 0x740318719005e 0x76000801d0072 0x19c150402f80aa) (w 0xb8c17088451526 0x24431e847d05be 0x1407286eb008a 0x1dec01a88eb01ae))) (q (q (w 0x1dc4396836500ea 0x1642f781610efa 0x25c3bd40058ede 0x1cb43b780050eda) (w 0x17bc0b0838f0efa 0xbc05c84e500b2 0x400b801d0e1a 0x5e0288000800b)) (q (w 0xa1414e88a50da1 0xb40ba401d8f36 0xa0c02f8099030e 0xf14203402f84fe) (w 0xbe017822912de 0xbc2b380a71871 0x17cc2fb8947108a 0x743e9879b05ea)))) (q (q (q (w 0xbe3ea87d31332 0x19cc01ac01d05e9 0x1e6c01787c30872 0x6400740458fa6) (w 0x5d40c88331015e 0xb2c05980570042 0x35445c81610646 0x33c02287c5012e)) (q (w 0x26643ea84e503f2 0x4399879b0fa6 0x16bc2f98034801f 0x7e4586800f0236) (w 0x5c3e9879b0002 0x7e4000400f800a 0x2f74218866e8033 0xbc0198aab003a))) (q (q (w 0x863ea87d30f36 0x1f0c21c801d10c9 0x1f4c4cc879b0042 0x14cc2188aaa803b) (w 0x1abc05980ad050a 0x28a40b080470646 0x6400e87c5012e 0x4272800f0116)) (q (w 0x1f543e9879b0e66 0x45e88005002e 0x45fa80170f8e 0x3c62b8000801f) (w 0x23041a38170801f 0x1456981708033 0x180c00c401d801e 0x3c002801d0942)))))) (q (q (q (q (q (w 0x7619581e08033 0x400780191756 0x8603687ae8033 0x1400780190005) (w 0x5cc66383168033 0x2b4c5b184311a92 0x1c6c393832b0bde 0x6438889690006)) (q (w 0x462c800f000a 0x400c80390032 0x1401e8000800b 0x665fa8000801f) (w 0x10400281e9001d 0x315a007c0050002 0x2c54007800106aa 0x3c0008c59000a))) (q (q (w 0x3e19885ce800b 0x3a4121816f022d 0x2ac1f3402f8192 0x2ac01d800e806b) (w 0x27444280fc801f 0x1d6400240398116 0x1aba01ec005001e 0x1bcc10a8a03029e)) (q (w 0x1f54312822b10ca 0x2f2c3e98c230a66 0x24b401e87c30872 0x1f1c5fa80050fa6) (w 0xc02022c0010a36 0x13c3e286f308e2 0x1f0c21c80450076 0x1ccc3e387d3007a)))) (q (q (q (w 0x145428c800517ea 0x1db201ec0010a36 0x3124427863d0072 0xe60b0809d0116) (w 0x1fa440183cd03c9 0xac04484690072 0x8426b84e102ea 0x268c26880d91482)) (q (w 0x1d6400181610116 0x2740ac857b0752 0x8cc18680430242 0x1b6a015c1250016) (w 0xac3f787fd1a52 0x3a407b811109f2 0xe9c1d48159005e 0x2c2bd81610466))) (q (q (w 0x4840458157013a 0x1409287590006 0x428d85150a32 0x341c6b1400b807a) (w 0x2604401401b8036 0x18e401b84af0926 0x6c31988bd0bf6 0xd4c0b0893b0042)) (q (w 0xea41de83a70006 0x33c49f832f001e 0x146c005804f0076 0x1401e80010a2a) (w 0x1401d8034801f 0x22f40398a2e8037 0x20841c184370c66 0x1f7c3ba83011a2a))))) (q (q (q (q (w 0x51c1f5801b0006 0x1ff437f860308e2 0x1fbc403873b0f4e 0xec067800f0942) (w 0x146c0058995009e 0xf400085190a2a 0x16745d54003800a 0xf4005803b0006)) (q (w 0x382001c0050002 0x140018a33009e 0x5d4270870a8007 0x12740758011000b) (w 0x1ccc0cd86d08017 0x17ec2db85a50f92 0x106c314804d00a2 0x2214003800b078a))) (q (q (w 0x2da40008d471482 0xc17c893102c2 0x146c06f400b8032 0x460008003001f) (w 0x2e0008bd10016 0x6e09380b70095 0x15a2010c04f1465 0x178c340827500d2)) (q (w 0xc546a7862911c2 0xae21d849d19d6 0xc00082f917e9 0x1c2a017c00117a2) (w 0x1884551814709be 0xd6001849d0076 0x1d3c002c0290009 0xc24e80eb006a)))) (q (q (q (w 0x2c0178bf5006b 0x2f44000400b8002 0x2005c00b005f 0x7e405f40379606) (w 0x7e40ff88d28073 0xc1ce8036807b 0xac3d040438016 0x10c0b085150f52)) (q (w 0x23c3d68a410002 0x2c1c780df0eca 0x32dc38886cd0006 0x69c0ba402b8002) (w 0x1d3c32c81d50052 0x10e0758029865e 0x4001839d0039 0x1b7401e8776803b))) (q (q (w 0x1d8402140458a2a 0x744988045093a 0x2c1c780df0002 0x40ed80030056) (w 0x23c01e401d8006 0x428c87750db6 0xe3c06f801d0056 0x200ec0030016)) (q (w 0x74015c00303b6 0x14a432c401d9a8e 0xf6001893f065e 0x2a7435d89b90935) (w 0x24dc1158701009e 0x1b74412882701b2 0x290401e85150f52 0xe3c06f8001096a))))))))) (q (q (q (q (q (w 0xf600e80030016 0x32da021c03b0b71 0x2022c001007a 0xfa400e404b999e) (w 0x2b0467c404d8016 0x191419b85570bf6 0x179445880bb1526 0x1cec41087ef08de)) (q (w 0x1ff421f80030002 0x10c0b080010a32 0x114025801d009a 0xe3c06f803d1482) (w 0x463180030016 0x37c00e8013007a 0x2eac001800b071e 0x7400d8001007a))) (q (q (w 0x5e00b87d28017 0x43200dc0030425 0x18a420e401d8906 0x10e45218883062a) (w 0x127400b809b051e 0x40038b0f0006 0x6c0b0800316d2 0x1e00c800100e2)) (q (w 0x101427f80490a8d 0x108c291840307be 0x1c1b283a30772 0xc000800f0006) (w 0x5e01287a6800f 0x16a00dc00305f1 0x1f4c21c80c503fe 0x58402887c719da)))) (q (q (q (w 0x127400380010036 0x6e00080710006 0x3ac00d895b0051 0x6e0038003093a) (w 0x4bc35c40298032 0x6c0008519008e 0x7fc00640298052 0x208421c88b10c8a)) (q (w 0x9440f87fd0fde 0x5400180010136 0x400d802902c2 0x4007802b000e) (w 0x2403f40078006 0x18840a3861d003e 0x49c0058033003a 0x9c24e8b1518a2))) (q (q (w 0x260018007007e 0x14001849d0e9d 0x314401f80b30012 0x1040038b150006) (w 0x2a002c0070002 0x33403b40098146 0xb4004808104fe 0x2c001806500c2)) (q (w 0x160038c51000a 0x5ca003c00117a2 0xc00385ef00d6 0xe400040098016) (w 0xdc02e8937051e 0x240b08047000e 0x405c80050002 0x30a42794009800a))))) (q (q (q (w 0x4bc4c685150fe2 0xd4c05289eb078a 0xcac218844b073e 0x2c00080070bde) (w 0x403c80050012 0x1400080b9000a 0xac00280011756 0x1400080310022)) (q (w 0xd40508210800b 0x1e002800b0006 0x256a004c8b51301 0x1c01b400d8046) (w 0x20ac006802e8023 0x3600580030142 0x2f0200ac9fd0015 0x23f200dc00b0076))) (q (q (w 0x209461486bb0012 0x5400d8515126e 0x1c008800d02c2 0x1bc00280010026) (w 0x12003c00b000a 0x1c00c4009802a 0x3600380168017 0x1fbc21c8d731301)) (q (w 0x207c3fe88210d72 0x58402185190eea 0x14000800d07d2 0x2eac0058009000e) (w 0x4fa003c0070002 0x1400480070042 0x18001001e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h67 h69 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4138 u112 112),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1156,(R u98 Z2145 98),Z3633⟩,⟨(R Z483 u2 2),(R (R Z1392 u95 95) u123 123),Z2362,Z3858⟩,⟨Z694,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u67 Z949 67),(R u98 Z1932 98),Z3323,Z4051⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4157 u126 126),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u120 Z1215 120),Z2198,Z3716⟩,⟨Z545,Z1415,(R (R Z2538 u81 81) u97 97),Z3896⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1778,(R u120 Z2898 120),Z3975⟩,⟨(R u18 Z986 18),(R (R Z2006 u71 71) u111 111),Z3434,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1282 u73 73) u81 81),Z2235,Z3762⟩,⟨Z609,Z1490,(R u55 Z2606 55),(R Z3917 u126 126)⟩,⟨Z792,(R u34 Z1813 34),Z2958,(R Z4013 u124 124)⟩,⟨Z1053,(R u120 Z2056 120),Z3495,(R Z4101 u126 126)⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨Z634,Z1519,(R u120 Z2680 120),(R Z3938 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z3087,(R Z4033 u126 126)⟩,⟨(R u82 Z1103 82),Z2102,Z3578,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4142,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3641⟩,⟨Z504,Z1398,(R (R Z2379 u112 112) u126 126),Z3863⟩,⟨Z701,(R u98 Z1736 98),(R Z2776 u56 56),Z3961⟩,⟨(R u67 Z953 67),(R u98 Z1942 98),Z3328,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4165 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1235,(R Z2218 u111 111),Z3724⟩,⟨(R u67 Z555 67),(R (R Z1446 u96 96) u124 124),(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨Z778,(R u67 Z1782 67),(R u128 (R u120 Z2902 120) 128),(R Z3980 u126 126)⟩,⟨(R u82 Z1007 82),Z2011,Z3452,(R Z4074 u96 96)⟩⟩,⟨⟨(R u7 Z309 7),(R u18 Z1290 18),Z2243,Z3769⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),Z2630,Z3923⟩,⟨Z796,(R u98 Z1828 98),(R Z2963 u125 125),(R Z4019 u96 96)⟩,⟨(R Z1071 u81 81),Z2067,Z3521,Z4106⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1331 82),Z2329,Z3823⟩,⟨Z643,(R (R Z1552 u96 96) u126 126),(R u55 Z2703 55),Z3943⟩,⟨(R u82 Z906 82),(R (R Z1901 u69 69) u97 97),(R (R Z3096 u59 59) u64 64),Z4038⟩,⟨(R u82 Z1115 82),(R (R Z2116 u73 73) u97 97),Z3591,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4148,Z158,Z158⟩,Z1184,Z2166,Z3661⟩,⟨Z519,Z1403,(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨Z720,(R u98 Z1742 98),(R u63 (R u55 Z2817 55) 63),(R Z3966 u96 96)⟩,⟨(R u67 Z963 67),(R u55 Z1961 55),Z3341,Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1251,Z2223,Z3739⟩,⟨Z565,Z1464,(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨Z783,(R u67 Z1792 67),(R u120 (R Z2908 u119 119) 120),(R Z3987 u96 96)⟩,⟨Z1021,Z2026,Z3462,Z4079⟩⟩,⟨⟨(R u7 Z320 7),(R u18 Z1302 18),(R (R Z2274 u112 112) u124 124),Z3794⟩,⟨Z620,Z1503,(R Z2643 u119 119),Z3928⟩,⟨Z808,Z1850,Z2968,Z4024⟩,⟨(R u18 Z1077 18),Z2080,Z3553,Z4111⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1363 u31 31) u59 59),Z2333,Z3833⟩,⟨Z660,(R (R Z1629 u31 31) u64 64),(R Z2725 u61 61),Z3947⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),Z4042⟩,⟨Z1130,(R u34 Z2125 34),Z3613,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),(R Z4152 u126 126),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3697⟩,⟨Z528,Z1411,Z2511,Z3878⟩,⟨(R u7 Z735 7),Z1754,(R u63 (R u55 Z2824 55) 63),Z3971⟩,⟨(R u18 Z981 18),(R u55 (R u7 Z1974 7) 55),Z3412,(R Z4065 u96 96)⟩⟩,⟨⟨Z262,Z1262,Z2229,Z3758⟩,⟨Z587,(R Z1472 u61 61),Z2598,Z3912⟩,⟨Z787,(R u34 Z1803 34),(R (R Z2934 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨Z1038,(R u120 Z2043 120),Z3488,Z4091⟩⟩,⟨⟨Z379,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3801⟩,⟨Z630,Z1510,Z2655,Z3933⟩,⟨(R (R Z829 u96 96) u112 112),Z1866,Z2989,Z4028⟩,⟨(R u18 Z1087 18),Z2089,Z3561,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z423 1),Z1370,Z2341,Z3841⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 (R u1 Z1663 1) 34),Z2745,(R Z3952 u112 112)⟩,⟨Z922,(R u34 Z1917 34),Z3317,Z4047⟩,⟨(R u55 (R u7 Z1139 7) 55),(R u34 Z2132 34),Z3618,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z4139 u112 112) u124 124),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z2148 98),Z3635⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),Z2364,Z3859⟩,⟨Z695,(R u34 Z1723 34),Z2753,Z3958⟩,⟨Z950,(R u98 Z1936 98),Z3324,Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4159,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u120 Z1218 120),Z2200,Z3718⟩,⟨(R u67 Z546 67),Z1423,(R (R Z2539 u81 81) u97 97),Z3897⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u67 Z1779 67),(R u128 (R u120 Z2899 120) 128),Z3976⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3437,(R Z4071 u96 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1285 u73 73) u81 81),Z2239,Z3763⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),(R u55 Z2607 55),Z3918⟩,⟨Z793,(R u34 Z1815 34),(R (R Z2959 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨Z1058,(R Z2059 u112 112),Z3496,Z4103⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3818⟩,⟨Z637,Z1520,(R Z2697 u124 124),(R Z3939 u126 126)⟩,⟨(R u18 Z890 18),Z1886,(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨(R u82 Z1107 82),(R (R Z2112 u73 73) u97 97),Z3579,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4143,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3642⟩,⟨Z512,Z1399,(R (R Z2381 u112 112) u126 126),Z3864⟩,⟨Z705,(R u98 Z1737 98),(R u120 Z2782 120),Z3963⟩,⟨(R u67 Z960 67),(R u98 Z1948 98),Z3333,Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4166 u126 126),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1236,(R (R Z2219 u111 111) u123 123),Z3733⟩,⟨(R u67 Z556 67),Z1447,(R u34 (R u18 Z2561 18) 34),(R Z3903 u96 96)⟩,⟨Z780,Z1789,(R u128 (R u120 Z2903 120) 128),Z3981⟩,⟨(R u82 Z1009 82),Z2013,Z3456,(R Z4076 u96 96)⟩⟩,⟨⟨(R u7 Z310 7),(R u18 Z1293 18),Z2253,Z3773⟩,⟨Z616,Z1500,Z2636,Z3924⟩,⟨Z797,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4020⟩,⟨(R (R Z1072 u69 69) u81 81),Z2070,Z3524,Z4107⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1332 82),Z2330,Z3824⟩,⟨Z647,Z1617,(R u55 Z2704 55),Z3944⟩,⟨(R u82 Z907 82),(R (R Z1903 u69 69) u97 97),Z3194,Z4039⟩,⟨(R u82 Z1119 82),Z2117,Z3593,Z4125⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4149 u124 124),Z159,Z159⟩,Z1187,Z2170,Z3670⟩,⟨Z522,Z1404,(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2820 55) 63),Z3967⟩,⟨Z970,(R u55 Z1964 55),Z3352,Z4062⟩⟩,⟨⟨Z249,Z1256,Z2224,Z3741⟩,⟨Z571,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨Z784,Z1799,Z2912,Z3993⟩,⟨Z1023,Z2029,Z3463,Z4081⟩⟩,⟨⟨(R u7 (R Z323 u3 3) 7),(R u18 Z1303 18),(R (R Z2275 u112 112) u124 124),Z3795⟩,⟨Z621,Z1504,(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨Z814,Z1852,Z2969,(R Z4025 u112 112)⟩,⟨(R u18 Z1081 18),Z2083,Z3555,(R Z4112 u124 124)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2335,Z3835⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1630 u31 31) u64 64),Z2732,Z3949⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R (R Z3199 u61 61) u64 64),Z4043⟩,⟨(R u55 Z1133 55),(R u34 Z2126 34),Z3614,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4153,(R u67 Z175 67),(R u67 Z175 67)⟩,(R Z1205 u56 56),(R (R Z2193 u47 47) u59 59),Z3703⟩,⟨Z531,Z1412,Z2513,Z3879⟩,⟨(R (R Z747 u31 31) u47 47),Z1763,(R u63 (R u55 Z2826 55) 63),(R Z3972 u112 112)⟩,⟨(R u18 Z982 18),(R u55 (R u7 Z1977 7) 55),Z3417,(R Z4067 u96 96)⟩⟩,⟨⟨Z263,Z1265,Z2230,Z3759⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),(R u55 Z2600 55),Z3913⟩,⟨Z789,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨Z1043,Z2044,Z3489,Z4093⟩⟩,⟨⟨Z395,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3810⟩,⟨Z631,Z1513,Z2656,Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2990,Z4029⟩,⟨(R u18 Z1088 18),Z2091,Z3572,Z4116⟩⟩,⟨⟨(R u1 Z424 1),(R Z1388 u95 95),Z2343,Z3848⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z926,(R u34 Z1918 34),Z3318,(R Z4048 u124 124)⟩,⟨(R u55 Z1142 55),(R u34 Z2134 34),Z3619,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z4140 u112 112) u126 126),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3637⟩,⟨Z497,Z1394,(R (R Z2376 u112 112) u126 126),Z3860⟩,⟨Z698,(R u34 (R Z1729 u2 2) 34),Z2762,(R Z3959 u124 124)⟩,⟨(R u67 Z951 67),(R u98 Z1937 98),Z3325,Z4054⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4160 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u120 Z1224 120),Z2211,Z3719⟩,⟨(R u67 Z547 67),Z1428,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1780,(R u128 (R u120 Z2900 120) 128),Z3978⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3439,(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z1286 u73 73) u81 81),Z2240,Z3764⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R u55 Z2613 55),Z3919⟩,⟨Z794,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨Z1064,Z2064,Z3498,Z4104⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3820⟩,⟨Z638,Z1532,Z2700,Z3940⟩,⟨(R u18 Z891 18),Z1892,(R (R Z3093 u59 59) u64 64),(R Z4035 u96 96)⟩,⟨(R u82 Z1109 82),(R (R Z2114 u73 73) u97 97),Z3582,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4144,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2160 98),Z3644⟩,⟨Z513,Z1400,Z2446,Z3866⟩,⟨Z713,(R u98 Z1739 98),(R u120 Z2783 120),Z3964⟩,⟨Z961,Z1955,Z3337,Z4058⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4167 u124 124) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,(R (R Z2221 u111 111) u123 123),Z3735⟩,⟨Z557,Z1453,(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨Z781,(R u67 Z1790 67),(R u120 Z2904 120),Z3983⟩,⟨(R u82 Z1010 82),Z2016,Z3458,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),(R u18 Z1297 18),Z2258,Z3774⟩,⟨Z617,Z1501,(R (R Z2641 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨Z804,(R u98 Z1837 98),Z2965,Z4022⟩,⟨(R (R Z1074 u69 69) u81 81),Z2076,Z3525,Z4108⟩⟩,⟨⟨(R u1 Z411 1),Z1341,Z2331,Z3825⟩,⟨Z648,Z1618,Z2706,Z3945⟩,⟨(R u82 Z909 82),(R (R Z1904 u69 69) u97 97),Z3196,Z4040⟩,⟨Z1126,(R u34 Z2119 34),Z3595,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4150 u124 124),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1190,Z2174,Z3672⟩,⟨Z524,Z1406,(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨Z723,Z1746,(R u63 (R u55 Z2821 55) 63),Z3969⟩,⟨(R u18 Z971 18),(R u55 (R u7 Z1968 7) 55),Z3385,(R Z4063 u124 124)⟩⟩,⟨⟨Z251,Z1259,Z2226,Z3745⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),Z2594,(R Z3909 u112 112)⟩,⟨Z785,(R u34 Z1800 34),Z2922,Z3995⟩,⟨Z1025,(R u120 Z2040 120),Z3465,Z4083⟩⟩,⟨⟨Z353,(R u18 Z1305 18),Z2276,Z3799⟩,⟨Z622,Z1507,(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨(R (R Z827 u96 96) u112 112),Z1854,Z2977,Z4026⟩,⟨(R u18 Z1082 18),Z2086,Z3559,(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2337,Z3837⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1631 u31 31) u64 64),Z2733,Z3950⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1911 34),(R (R Z3200 u61 61) u64 64),Z4044⟩,⟨(R u7 Z1135 7),(R u34 Z2128 34),Z3615,(R Z4131 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4155,Z184,Z184⟩,Z1211,(R (R Z2195 u47 47) u59 59),Z3704⟩,⟨(R u67 Z543 67),Z1413,Z2525,Z3881⟩,⟨Z751,(R Z1769 u3 3),(R (R u55 Z2829 55) u56 56),Z3973⟩,⟨(R u18 Z983 18),Z1985,Z3420,(R Z4068 u96 96)⟩⟩,⟨⟨Z287,Z1268,Z2231,Z3760⟩,⟨Z590,Z1478,(R u55 Z2601 55),Z3915⟩,⟨Z790,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z1046,(R u120 Z2047 120),Z3491,Z4097⟩⟩,⟨⟨Z396,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3813⟩,⟨Z632,Z1515,(R Z2670 u56 56),Z3935⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z3001,Z4031⟩,⟨(R u18 Z1089 18),Z2093,Z3574,Z4117⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),Z2345,Z3849⟩,⟨Z674,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R Z940 u3 3),(R u34 Z1922 34),Z3319,(R Z4049 u126 126)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R u34 Z2135 34),Z3620,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4141,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R Z1178 u71 71) u119 119),(R u98 Z2152 98),Z3639⟩,⟨Z498,Z1395,(R (R Z2378 u112 112) u126 126),Z3861⟩,⟨Z700,(R u98 Z1735 98),Z2773,(R Z3960 u126 126)⟩,⟨Z952,(R u98 Z1938 98),Z3327,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4161 u126 126),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u120 Z1227 120),(R (R Z2217 u111 111) u123 123),Z3722⟩,⟨Z548,(R (R Z1442 u96 96) u124 124),(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨Z777,(R u67 Z1781 67),(R u120 Z2901 120),(R Z3979 u124 124)⟩,⟨(R u82 Z1000 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3445,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 Z308 7),Z1288,Z2242,Z3765⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),Z2624,Z3922⟩,⟨Z795,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨(R (R Z1070 u69 69) u81 81),Z2065,Z3505,(R Z4105 u112 112)⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3821⟩,⟨Z639,Z1534,(R u55 Z2701 55),Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u69 69) u97 97),(R (R Z3094 u59 59) u64 64),Z4036⟩,⟨(R u82 Z1113 82),(R (R Z2115 u73 73) u97 97),Z3589,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),Z4147,(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,Z1182,(R u98 Z2163 98),Z3651⟩,⟨Z518,Z1401,(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨Z719,(R u98 Z1740 98),(R u120 Z2795 120),Z3965⟩,⟨(R u67 Z962 67),Z1958,Z3339,Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1248,(R (R Z2222 u111 111) u123 123),Z3737⟩,⟨(R u67 Z558 67),Z1455,(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨Z782,(R u67 Z1791 67),(R u128 (R u120 Z2905 120) 128),Z3985⟩,⟨(R u82 Z1011 82),Z2020,Z3460,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u7 Z315 7),(R u18 Z1299 18),(R (R Z2270 u112 112) u124 124),Z3793⟩,⟨Z618,Z1502,(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨Z805,(R u98 Z1839 98),Z2966,Z4023⟩,⟨Z1076,Z2077,Z3546,Z4109⟩⟩,⟨⟨(R u1 Z414 1),Z1344,Z2332,Z3830⟩,⟨Z654,(R (R Z1628 u31 31) u64 64),Z2710,(R Z3946 u96 96)⟩,⟨(R u82 Z910 82),Z1905,Z3197,(R Z4041 u112 112)⟩,⟨Z1129,(R u34 Z2122 34),Z3596,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4151 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1196,Z2179,Z3675⟩,⟨Z525,Z1407,Z2488,Z3876⟩,⟨Z724,Z1751,(R u63 (R u55 Z2823 55) 63),Z3970⟩,⟨(R u18 Z974 18),(R u55 Z1970 55),Z3399,(R Z4064 u126 126)⟩⟩,⟨⟨Z261,Z1260,Z2228,Z3756⟩,⟨Z581,(R (R Z1471 u31 31) u61 61),(R u55 Z2595 55),Z3911⟩,⟨Z786,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨Z1032,Z2041,Z3467,(R Z4085 u112 112)⟩⟩,⟨⟨(R u7 Z363 7),(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3800⟩,⟨Z628,Z1509,Z2647,(R Z3931 u112 112)⟩,⟨(R (R Z828 u96 96) u112 112),Z1861,Z2978,Z4027⟩,⟨(R u18 Z1083 18),Z2088,Z3560,Z4114⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2339,Z3840⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1632 u64 64),Z2736,Z3951⟩,⟨Z917,(R u34 Z1916 34),(R (R Z3201 u61 61) u64 64),Z4045⟩,⟨(R u55 Z1136 55),(R u34 Z2131 34),Z3616,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4156 u124 124),Z185,Z185⟩,(R u120 Z1212 120),(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨Z544,Z1414,(R (R Z2537 u81 81) u97 97),Z3895⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,(R u128 (R u120 Z2896 120) 128),Z3974⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3432,(R Z4069 u96 96)⟩⟩,⟨⟨Z288,Z1274,Z2233,Z3761⟩,⟨Z591,Z1481,Z2604,(R Z3916 u124 124)⟩,⟨Z791,(R u34 Z1812 34),Z2947,Z4011⟩,⟨Z1051,(R u120 Z2053 120),Z3493,(R Z4099 u124 124)⟩⟩,⟨⟨Z399,(R u82 Z1322 82),Z2320,Z3816⟩,⟨Z633,Z1516,(R u120 Z2679 120),Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R (R Z3017 u124 124) u126 126),(R Z4032 u124 124)⟩,⟨(R u18 Z1094 18),Z2096,Z3575,Z4118⟩⟩,⟨⟨Z459,(R (R Z1390 u95 95) u123 123),Z2351,Z3854⟩,⟨Z690,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z948,Z1929,Z3321,(R Z4050 u96 96)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R u34 Z2137 34),Z3632,(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
