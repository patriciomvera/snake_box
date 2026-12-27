import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2567231 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335360) (lf 155655) (lf 155655)) (lf 10773348927599370633250) (lf 120410416439435) (lf 7852679219)) (node (node (lf 113810124972175) (lf 15704342592) (lf 113810124972175) (lf 113810124972175)) (lf 11611234445) (lf 16309199059) (lf 3547567)) (node (lf 30238650327047) (lf 12416622771) (lf 68725987057693) (lf 3277139)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 136905372803241) (lf 113259361976336))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 783718705347707014) (lf 14027432077) (lf 139104933028083)) (node (node (lf 44533509398537) (lf 15369617486) (lf 44533509398537) (lf 44533509398537)) (lf 97318524477583) (lf 2007253) (lf 3490079)) (node (lf 12416393365) (lf 1515577) (lf 139103053652125) (lf 3195235)) (node (lf 855771900802187414) (lf 614467) (lf 1071985919098699946) (lf 10201071640))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 1712209) (lf 8121032761)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 1646745) (lf 3457327)) (node (lf 87421711769739) (lf 1414163272303001642) (lf 123709823778976) (lf 3408241)) (node (lf 35736342732825) (lf 13893181639) (lf 9298240007368016167116) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 12482797626) (lf 1171471) (lf 1171471)) (lf 129204227498123) (lf 132505178595473) (lf 139104597278908)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 120410684874907) (lf 3506497)) (node (lf 8043492070650799079562) (lf 1548349) (lf 16040878279) (lf 3219847)) (node (lf 123705863938201) (lf 1712329) (lf 62129722695761) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 1417385) (lf 981897982156300426) (lf 134706483716307)) (node (node (lf 113811198697611) (lf 16912449600) (lf 113811198697611) (lf 113811198697611)) (lf 12684992653) (lf 14698569875) (lf 3522833)) (node (lf 87421443301511) (lf 12685090997) (lf 123709890977949) (lf 3391835)) (node (lf 1302559) (lf 851282596235411612) (lf 59930564976683) (lf 128652524994576))) (node (node (node (lf 11208417415) (lf 11677384750) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 8707854109071898132620) (lf 139104664576181)) (node (node (lf 79724190736521) (lf 136353267253326) (lf 79724190736521) (lf 79724190736521)) (lf 8781505959783715651750) (lf 1728711) (lf 3227941)) (node (lf 50029859676187) (lf 66524816023607) (lf 9298167940976811278492) (lf 3178857)) (node (lf 1318945) (lf 696393) (lf 68727060930605) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 548918) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 62128917192783) (lf 136905574121656)) (node (node (lf 3422740499) (lf 15705350250) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 16711852185) (lf 3162419)) (node (lf 120407060603027) (lf 105016045559987) (lf 1089999767986790562) (lf 3539313)) (node (lf 53330676293661) (lf 13893165191) (lf 9298240007367613317292) (lf 123155772080156))) (node (node (node (lf 43432789811215) (lf 12483076154) (lf 43432789811215) (lf 43432789811215)) (lf 129205167022219) (lf 132506252353737) (lf 1958079)) (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 120960977551514) (lf 3293509)) (node (lf 51131384569877) (lf 68723839311931) (lf 127558517047462) (lf 3473789)) (node (lf 1008894837821505688) (lf 1646729) (lf 1657386792259289136) (lf 15369224222)))) (node (node (node (node (lf 89070240874630) (lf 1335397) (lf 89070240874630) (lf 89070240874630)) (lf 1876141) (lf 1679437) (lf 134156727894194)) (node (node (lf 113811198828687) (lf 15704342595) (lf 113811198828687) (lf 113811198828687)) (lf 1433647) (lf 6241820755) (lf 3490073)) (node (lf 10671546503) (lf 16443220149) (lf 121510733389981) (lf 3318163)) (node (lf 88521357615247) (lf 12819226783) (lf 1630361895557480490) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 113261375242286) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 1504246261309063182) (lf 9298262528114529304756)) (node (node (lf 114908697059465) (lf 15369715802) (lf 114908697059465) (lf 114908697059465)) (lf 8781505959233624260750) (lf 14094483606) (lf 3162407)) (node (lf 50029859659795) (lf 35737953443865) (lf 193520556802128) (lf 3359083)) (node (lf 53328528793629) (lf 1876169) (lf 132507057873069) (lf 131951596797976))) (node (node (node (lf 1155085) (lf 827446) (lf 1155085) (lf 1155085)) (lf 58827026554891) (lf 62128917192721) (lf 1711436585663037500)) (node (node (lf 10134659219) (lf 16242221170) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 1117015867118911640) (lf 3506491)) (node (lf 102815008776339) (lf 103916399648923) (lf 958565) (lf 3211639)) (node (lf 53330676293649) (lf 5436416071) (lf 16175194287) (lf 136349911810076))) (node (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 8633913991695749628042) (lf 8265082710607389065360) (lf 3195139)) (node (lf 117108525703317) (lf 1089970077883973778) (lf 53332555817037) (lf 3293511)) (node (lf 103914386186389) (lf 68723839311925) (lf 66528037642281) (lf 83572547584016)) (node (lf 352291) (lf 99739700883462732043010058) (lf 1085498367919587536) (lf 136350046027806)))) (node (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 10846928731713944436742) (lf 15906480331) (lf 68727597867123)) (node (node (lf 7600842271574581174410) (lf 16912449603) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1360113478899384334) (lf 1745107) (lf 3359007)) (node (lf 10330428900450345598984) (lf 3825655831) (lf 139103322218701) (lf 3490145)) (node (lf 105014032031895) (lf 1441187618913452064) (lf 1071986469458690250) (lf 10939990040))) (node (node (node (lf 900812294652502150) (lf 15369355310) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 936862535504150670) (lf 942135)) (node (node (lf 7674638247921714299016) (lf 136354072559706) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 1843401) (lf 3309867)) (node (lf 50031738707987) (lf 101716906541208) (lf 1585320401323032608) (lf 3539307)) (node (lf 35736342749201) (lf 125358554317000) (lf 139104396091597) (lf 86871887822876))) (node (node (node (lf 112709673787531) (lf 16241279030) (lf 112709673787531) (lf 112709673787531)) (lf 102816082665643) (lf 123709085573321) (lf 139104664395965)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328744) (lf 1558296054712582170) (lf 3375425)) (node (lf 120409073901723) (lf 855787295844221082) (lf 2007269) (lf 3424633)) (node (lf 88521357598865) (lf 7047028745) (lf 1958095) (lf 95668115193886))) (node (node (node (lf 87420906365063) (lf 13825065024) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 1728595) (lf 3326211)) (node (lf 17044108140563) (lf 4094107701) (lf 51133398229021) (lf 3408207)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 16175145129) (lf 9664118800)) (node (lf 1400995) (lf 129207314784459) (lf 1085498367650955440) (lf 442403))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 548899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 129206509461643) (lf 7718330451)) (node (node (lf 113811198713999) (lf 16107044928) (lf 113811198713999) (lf 113811198713999)) (lf 15906218155) (lf 14295916691) (lf 3383707)) (node (lf 10256632912558071889926) (lf 12685058227) (lf 123709890978005) (lf 3293523)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 9150666052578913616040) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 15906611405) (lf 136905641320661)) (node (node (lf 82209907356971112272592904) (lf 128656685744206) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 105015240155279) (lf 1745045) (lf 3522847)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 9298167940976811344076) (lf 3228003)) (node (lf 855771900802187406) (lf 680003) (lf 1941613) (lf 10201096216))) (node (node (node (lf 10403045515) (lf 138550143057966) (lf 10403045515) (lf 10403045515)) (lf 15637881001) (lf 53331750412365) (lf 1693419988130267192)) (node (node (lf 1812111379) (lf 133055940280416) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 2039961) (lf 3506479)) (node (lf 102815008792731) (lf 1414163272303001626) (lf 1859683) (lf 3457393)) (node (lf 53328528777241) (lf 1646791) (lf 9298240007368016167084) (lf 10469507100))) (node (node (node (lf 17043571204103) (lf 113262180548666) (lf 17043571204103) (lf 17043571204103)) (lf 102816082649227) (lf 132506252353741) (lf 139104060407996)) (node (node (lf 14161436819) (lf 138554572243056) (lf 14161436819) (lf 14161436819)) (lf 32439284441139) (lf 120960977617098) (lf 3522881)) (node (lf 8043618171440365453450) (lf 35738222026805) (lf 15235342503) (lf 3375485)) (node (lf 123705863938193) (lf 15638077641) (lf 1657386792527921232) (lf 113260301500446)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 1482921) (lf 1053955576194228362) (lf 134706483716275)) (node (node (lf 96217938911367) (lf 13825065027) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 16309182611) (lf 3211543)) (node (lf 10671562903) (lf 12416622741) (lf 139103053766869) (lf 3473755)) (node (lf 1288047087694594070) (lf 1135011022429913260) (lf 1630362445917470794) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 102266258800686) (lf 13355901063) (lf 13355901063)) (lf 3825606697) (lf 1695823) (lf 134706483601589)) (node (node (lf 97316511015053) (lf 138552290541646) (lf 97316511015053) (lf 97316511015053)) (lf 8781442908838841073806) (lf 1728663) (lf 3260709)) (node (lf 32437539397643) (lf 66524279136281) (lf 9298154428528259072156) (lf 3211625)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 13825065014) (lf 13624369291) (lf 13624369291)) (lf 58827026571307) (lf 53331750412305) (lf 2072701)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 97318524526737) (lf 16711950537) (lf 3211577)) (node (lf 102814874558603) (lf 105016045559979) (lf 827491) (lf 3277173)) (node (lf 35736342700049) (lf 13893165191) (lf 16175194347) (lf 128653330300956))) (node (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 6862972516324592599178) (lf 123709085524113) (lf 1949886)) (node (lf 99516339626131) (lf 133603213598867) (lf 120410617757850) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 130857454583974) (lf 3506557)) (node (lf 1008894837821472912) (lf 15638012041) (lf 132507057856721) (lf 128653464518686)))) (node (node (node (node (lf 1006706695) (lf 1876131) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 6241787981) (lf 134156727763122)) (node (node (lf 6420178585566483398790) (lf 16107044931) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189349391) (lf 7852433491) (lf 3522841)) (node (lf 711652314142883974) (lf 16443154581) (lf 139103053766813) (lf 3375457)) (node (lf 88521357582479) (lf 105015844126878) (lf 130307900334283) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 119858445107246) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 1504246261309030414) (lf 9298276040562678857908)) (node (node (lf 97317584773263) (lf 128657491050586) (lf 97317584773263) (lf 97317584773263)) (lf 1450033) (lf 1843413) (lf 3211559)) (node (lf 32437673615371) (lf 66524816023593) (lf 193520556802080) (lf 3391851)) (node (lf 18144022437905) (lf 1745101) (lf 139104127639757) (lf 133051108442136))) (node (node (node (lf 9887797121271134789642) (lf 1876022) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 58827831861259) (lf 123709085573325) (lf 1711436585662906428)) (node (node (lf 10403094675) (lf 16643981413) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 1794139) (lf 3522875)) (node (lf 120407194820755) (lf 105015911276715) (lf 1876195) (lf 3252619)) (node (lf 88521357631641) (lf 7047028807) (lf 1958123) (lf 138548935098396))) (node (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 3288703019) (lf 8855446076609906966672) (lf 3227907)) (node (lf 954862087250813074) (lf 1482805) (lf 68725987057755) (lf 3342663)) (node (lf 103914386186381) (lf 35738221912093) (lf 13282196222757233557544) (lf 85771570872336)) (node (lf 417827) (lf 120410416455883) (lf 1085498367919587504) (lf 138549069316126)))) (node (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (lf 11745435815) (lf 13758980237) (lf 68727329415221)) (node (node (lf 7600842271574581174406) (lf 119860592590926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360112928808026126) (lf 14832804051) (lf 3408159)) (node (lf 12416393367) (lf 3691405351) (lf 123709890863261) (lf 3514795)) (node (lf 105014032031887) (lf 1441187618913386528) (lf 1071986469458690218) (lf 95667712540696))) (node (node (node (lf 5033271307) (lf 128654538260526) (lf 5033271307) (lf 5033271307)) (lf 12416589993) (lf 1071971074416656526) (lf 205616728391734)) (node (node (lf 7674638256168252850316) (lf 138553095848026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 2040033) (lf 3326251)) (node (lf 50031738707979) (lf 136351858458792) (lf 15101305041) (lf 3244397)) (node (lf 53328528793617) (lf 1630279) (lf 139104396091565) (lf 10940022812))) (node (node (node (lf 112710479093899) (lf 16643981366) (lf 112710479093899) (lf 112710479093899)) (lf 129204361732267) (lf 132505178595529) (lf 139104127525053)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (lf 1080961229026328720) (lf 1558295504352788506) (lf 3408193)) (node (lf 120409073868947) (lf 855787295844155546) (lf 16040927459) (lf 3449251)) (node (lf 123705863954585) (lf 1646791) (lf 1958063) (lf 10603642910))) (node (node (node (lf 96216999387271) (lf 14630469696) (lf 96216999387271) (lf 96216999387271)) (lf 7315365933) (lf 63228026183699) (lf 3350935)) (node (lf 17044108140551) (lf 7852204085) (lf 68725718605853) (lf 3457359)) (node (lf 121508719730829) (lf 103916399665309) (lf 16712016073) (lf 102264245534736)) (node (lf 1466531) (lf 120410282221707) (lf 1085497268139327664) (lf 1335350))))) (node (node (node (node (node (lf 1138823) (lf 1335363) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 129207314768011) (lf 7718330419)) (node (node (lf 96217938911371) (lf 16241279040) (lf 96217938911371) (lf 96217938911371)) (lf 12685025453) (lf 133605361361107) (lf 3195149)) (node (lf 87421443301523) (lf 12148170901) (lf 123709890977997) (lf 3342675)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 1925227) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 14832738445) (lf 136905641320629)) (node (node (lf 82209907429036952849072140) (lf 131955220676686) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 105015105904807) (lf 16443482325) (lf 3178789)) (node (lf 1269787) (lf 35737953558569) (lf 8265136760400524181660) (lf 3309923)) (node (lf 855771900802154638) (lf 811075) (lf 68727060930667) (lf 113259898847256))) (node (node (node (lf 11476787339) (lf 12482723894) (lf 11476787339) (lf 11476787339)) (lf 15637749897) (lf 53331750412361) (lf 16712114409)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 16711950549) (lf 3522863)) (node (lf 120407194837147) (lf 1414163272302936090) (lf 13060808269526108487714) (lf 3482023)) (node (lf 35736342732817) (lf 13490512007) (lf 8855504637150434525356) (lf 113260167282716))) (node (node (node (lf 43431850270727) (lf 119859250413626) (lf 43431850270727) (lf 43431850270727)) (lf 129205167055019) (lf 123709085556881) (lf 1139544861982818492)) (node (node (lf 7748434236364146507923) (lf 136355683172466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 990912328639266970) (lf 3547567)) (node (lf 1286173) (lf 35738222026797) (lf 130857454813382) (lf 3391869)) (node (lf 123705863905425) (lf 14027399305) (lf 1657386792527921200) (lf 119857371365406)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 1876137) (lf 1053962173263995018) (lf 133605898215603)) (node (node (lf 113810124955783) (lf 14630469699) (lf 113810124955783) (lf 113810124955783)) (lf 15906218125) (lf 133605361344659) (lf 3375385)) (node (lf 10268893319) (lf 16443187381) (lf 121510733455517) (lf 3490139)) (node (lf 1288047087694594062) (lf 12819325103) (lf 1630362445917470762) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 11677466670) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 44535523139599) (lf 139104933028021)) (node (node (lf 114908697059469) (lf 123159932829786) (lf 114908697059469) (lf 114908697059469)) (lf 8781505959783715651726) (lf 1630359) (lf 3309861)) (node (lf 50031738724379) (lf 35737953542169) (lf 9298167940976408625308) (lf 3309929)) (node (lf 18144022470673) (lf 1679561) (lf 139104396091627) (lf 15369175064))) (node (node (node (lf 13624500363) (lf 14630469686) (lf 13624500363) (lf 13624500363)) (lf 58827831877675) (lf 62127843434513) (lf 68727329366109)) (node (node (lf 5570256915) (lf 16108003440) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 15101141145) (lf 3359035)) (node (lf 120407060603019) (lf 105016045559963) (lf 860261) (lf 3342709)) (node (lf 53328528744465) (lf 1630343) (lf 1974511) (lf 131951865233436))) (node (node (node (lf 43432789794827) (lf 128655343566906) (lf 43432789794827) (lf 43432789794827)) (lf 8633859947400709554314) (lf 132505178546321) (lf 3162371)) (node (lf 117108525670547) (lf 837768498751226002) (lf 1810525) (lf 3162439)) (node (lf 121506840682651) (lf 68723570860061) (lf 130857051930790) (lf 3539325)) (node (lf 1008894837687255184) (lf 1663051) (lf 132507057856689) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 1026919682631073954) (lf 14027432139) (lf 133605831098546)) (node (node (lf 7600770206283894702214) (lf 16241279043) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360113478899417126) (lf 5704933397) (lf 3244315)) (node (lf 31337759301653) (lf 3825655859) (lf 139103322218709) (lf 3408225)) (node (lf 105014166282383) (lf 35738221944865) (lf 130307900137643) (lf 86871619387416))) (node (node (node (lf 110511187435657) (lf 123156980039726) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 1504245711217672206) (lf 991347)) (node (node (lf 6493974569610265067656) (lf 131956025983066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 2040021) (lf 3326247)) (node (lf 50029859659787) (lf 66524816023577) (lf 1585320401323032608) (lf 3457387)) (node (lf 35736342749209) (lf 1876173) (lf 139104127639725) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 15704342582) (lf 86321394720907) (lf 86321394720907)) (lf 90067113590792198824411146) (lf 132505178595533) (lf 1711436585126035516)) (node (node (lf 12013707411) (lf 16644874360) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 1558296054712647754) (lf 3277117)) (node (lf 102815008776331) (lf 105015911276699) (lf 1908965) (lf 3277175)) (node (lf 88521357631633) (lf 7047094345) (lf 16040943823) (lf 10603487262))) (node (node (node (lf 87420906365067) (lf 138550948364346) (lf 87420906365067) (lf 87420906365067)) (lf 4094009387) (lf 8855446076609906933904) (lf 3260675)) (node (lf 954862087519273109) (lf 3825639475) (lf 53332555816989) (lf 3162443)) (node (lf 121508719730843) (lf 68723839311917) (lf 16712081641) (lf 86871082516496)) (node (lf 811043) (lf 129206509478091) (lf 8892402629997261095088) (lf 11677319203)))) (node (node (node (node (lf 10134560903) (lf 16241279011) (lf 10134560903) (lf 10134560903)) (lf 11342766215) (lf 14832771277) (lf 68727597867061)) (node (node (lf 7600842271574514024582) (lf 123159127523406) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 105015240155307) (lf 16443416787) (lf 3440927)) (node (lf 10805780629) (lf 3691405335) (lf 139103322218653) (lf 3539297)) (node (lf 105014031999119) (lf 1441187618644951072) (lf 1071986469458493610) (lf 10200989720))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 1071971074416623758) (lf 2039929)) (node (node (lf 7674638256168252850312) (lf 15369764960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688721) (lf 1843353) (lf 3359023)) (node (lf 85231410240267290920763402) (lf 1531963) (lf 15101304993) (lf 3285391)) (node (lf 53330676293663) (lf 1468213065706651654) (lf 132507057627309) (lf 95667980976156))) (node (node (node (lf 95118293082253) (lf 16912449590) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431499) (lf 114912858284177) (lf 139104597410012)) (node (node (lf 14161207443) (lf 138554169589866) (lf 14161207443) (lf 14161207443)) (lf 1080961229026295952) (lf 121510733439179) (lf 3440961)) (node (lf 120409073868939) (lf 846779546229620890) (lf 15638225095) (lf 3539321)) (node (lf 123705863954577) (lf 15638012103) (lf 16040714415) (lf 102265185058846))) (node (node (node (lf 113809185431687) (lf 15033172032) (lf 113809185431687) (lf 113809185431687)) (lf 11879686315) (lf 12470512450370236071954) (lf 3482023)) (node (lf 30238650343447) (lf 4094074901) (lf 68725987057749) (lf 3490127)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 16712016041) (lf 9664200720)) (node (lf 1859747) (lf 129206375243915) (lf 1990771) (lf 12482723875))))) (node (node (node (node (node (lf 1204359) (lf 13825064995) (lf 1204359) (lf 1204359)) (lf 1482915) (lf 1053962173398221003) (lf 7718199347)) (node (node (lf 113810124955787) (lf 16643981376) (lf 113810124955787) (lf 113810124955787)) (lf 15906250925) (lf 16309248211) (lf 3293453)) (node (lf 10268893331) (lf 16443154611) (lf 139103322218715) (lf 3359067)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 59930565173291) (lf 15369109520))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 15906480269) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 133054732320846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 105015105872015) (lf 14832803989) (lf 3195173)) (node (lf 32437673631771) (lf 35737953558553) (lf 9298167940976811344028) (lf 3342691)) (node (lf 855771350710796430) (lf 630857) (lf 68726792478765) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 524342) (lf 13624270987) (lf 13624270987)) (lf 8560118009301034123400) (lf 44535523123217) (lf 16712114361)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 15101239449) (lf 3211569)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 16309379299) (lf 3506545)) (node (lf 53328528777233) (lf 1695943) (lf 9298226494919463764140) (lf 119857237147676))) (node (node (node (lf 25840603766799) (lf 123157785346106) (lf 25840603766799) (lf 25840603766799)) (lf 129204361715851) (lf 132505178579089) (lf 1139544861982818492)) (node (node (lf 1220629) (lf 138554706460786) (lf 1220629) (lf 1220629)) (lf 133603213615283) (lf 120960977617050) (lf 3178821)) (node (lf 33537051025429) (lf 35738222026781) (lf 130857454813350) (lf 3416479)) (node (lf 725166411895472272) (lf 1908937) (lf 1657386792527724592) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 1053962173398212746) (lf 134156727894226)) (node (node (lf 113811198697607) (lf 15033172035) (lf 113811198697607) (lf 113811198697607)) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3424537)) (node (lf 10671546515) (lf 12685058197) (lf 139103053766861) (lf 3539291)) (node (lf 1288047087694561294) (lf 12819325087) (lf 1630362445917274154) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 1504246261309063238) (lf 9150688575524852891828)) (node (node (lf 97316511015049) (lf 14630559834) (lf 97316511015049) (lf 97316511015049)) (lf 8781505959783715618958) (lf 14161600663) (lf 3326245)) (node (lf 32437673615379) (lf 66524816023605) (lf 1843297) (lf 3342697)) (node (lf 35736342749213) (lf 1745097) (lf 132507057873101) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 15033172022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831894059) (lf 62128917192777) (lf 1711436585663037532)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 132503030849705) (lf 16711753881) (lf 3391803)) (node (lf 120409073885339) (lf 103916399648939) (lf 893029) (lf 3162487)) (node (lf 53330676293657) (lf 1646665) (lf 16175194319) (lf 133051376877596))) (node (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 8633913990596238000266) (lf 132506252353681) (lf 3187075)) (node (lf 99516339658901) (lf 1089973376486105250) (lf 53332555817045) (lf 3211591)) (node (lf 86322065875085) (lf 35738221977629) (lf 1908841) (lf 3383707)) (node (lf 319523) (lf 58829979639883) (lf 132506789224625) (lf 133051511095326)))) (node (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 1368103) (lf 14832738507) (lf 2007157)) (node (node (lf 7600842263877932630150) (lf 16643981379) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1360113478899417102) (lf 6241820693) (lf 3522845)) (node (lf 10330428900450345598996) (lf 3825655847) (lf 123709890928797) (lf 3473761)) (node (lf 87421577519247) (lf 1441187618913452080) (lf 129207851638955) (lf 10200834072))) (node (node (node (lf 900803498022609030) (lf 11677769774) (lf 900803498022609030) (lf 900803498022609030)) (lf 11342766217) (lf 1071971074416656582) (lf 991287)) (node (node (lf 7674566190327676371080) (lf 133055537627226) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 1745049) (lf 3244331)) (node (lf 50031738740763) (lf 94300641405253634983526424) (lf 193520556703776) (lf 3506539)) (node (lf 53328528793625) (lf 1876181) (lf 130307900154029) (lf 138548666662936))) (node (node (node (lf 95117487743115) (lf 16107044918) (lf 95117487743115) (lf 95117487743115)) (lf 90068884478223274941366282) (lf 114912858316945) (lf 139104664527037)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 1558296054712647706) (lf 3350935)) (node (lf 120407194820747) (lf 855787295844221098) (lf 1941733) (lf 3342711)) (node (lf 123705863954589) (lf 5436416009) (lf 16040943791) (lf 10940039198))) (node (node (node (lf 113809185431691) (lf 548928) (lf 113809185431691) (lf 113809185431691)) (lf 4094042157) (lf 8855446076609772716176) (lf 3293443)) (node (lf 1237015) (lf 4094074931) (lf 51133398294557) (lf 3359055)) (node (lf 103914654638229) (lf 68723839311901) (lf 16175145161) (lf 95667175669776)) (node (lf 1368227) (lf 113813212455051) (lf 1085498367919390896) (lf 11678277678)))) (node (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 11745419399) (lf 15906513101) (lf 112434528969722038816768052)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 105015240155303) (lf 1810645) (lf 3473695)) (node (lf 10268876937) (lf 3691307031) (lf 139103053717661) (lf 3162467)) (node (lf 720663361889681550) (lf 581699) (lf 1062978719843958954) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 133052584837166) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 1071970524325265550) (lf 8121131065)) (node (node (lf 7674638256168252833928) (lf 128657893703776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 2040009) (lf 3408175)) (node (lf 87421711769747) (lf 33539064422427) (lf 15101206689) (lf 3375473)) (node (lf 18143888220177) (lf 13893181639) (lf 139104127393965) (lf 10469425180))) (node (node (node (lf 112710479126669) (lf 12482773050) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 132506252353743) (lf 139104597409980)) (node (node (lf 12013756563) (lf 133057014022256) (lf 12013756563) (lf 12013756563)) (lf 1080961228892078224) (lf 121510733373595) (lf 3473729)) (node (lf 6862900449933387776138) (lf 855786745484361882) (lf 15637995687) (lf 3187075)) (node (lf 88521223381137) (lf 13490512009) (lf 1974385) (lf 10603724830))) (node (node (node (lf 96217938927759) (lf 1876032) (lf 96217938927759) (lf 96217938927759)) (lf 12684992683) (lf 14698586323) (lf 3514795)) (node (lf 30238650327059) (lf 7852236853) (lf 68725987057741) (lf 3539279)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 136905372803273) (lf 9664225296)) (node (lf 368681) (lf 129207314800843) (lf 7852679251) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ae3c282bd1069 0x23b615e82c71059 0x23b43bb82bb0ef9 0x23be224842e91db) (w 0xa5a478c3e10771 0x1dbc34c48f380ce 0x62c47ac6d90d33 0x23e63b786d891ef)) (q (w 0x62a47dc8f50735 0x1a0437148fd826e 0x1b82480c39d11ff 0x240e350839d0cfe) (w 0x219a3acc75b0eb1 0x151c2b24905826e 0x242626083b8920f 0x14da485c76f0d79))) (q (q (w 0x1a64389490d837a 0x1b32488c18f121f 0x11443ba49138ede 0x74429b49158fda) (w 0x246647c86bc922f 0x160a48dc3ff09c5 0x1054478491d8472 0x1cfa48fc43d11e3)) (q (w 0x11741dc49218ede 0xfdc1dc445d88ae 0x1a8e34086a29247 0x1cfa492c2650561) (w 0xaec1ce49279216 0x22d427a87cc9253 0x24b61b387cc9257 0x24be22881cd0a6d)))) (q (q (q (w 0x6f4498c1370319 0x247e48f843e9267 0x1e1249ac24f052d 0x4249bc1bd0372) (w 0x1b2249cc1fb05d6 0xb9435286c98ebe 0xda41cb493b8402 0x24fe00f8038927b)) (q (w 0x25060db80fd031d 0x1b624a1c30105d9 0x16b42f849459226 0x19f43608298928f) (w 0x23c24a4c18f0d3e 0x139c2a0894b8932 0x1884309494d89d2 0xe6c47a818e929f))) (q (q (w 0x1d943b3871492a3 0x255608581a492a7 0x1b844abc71b0e31 0xe6c4adc53512b3) (w 0x1bee3a286fa92bb 0x1b6434186bd0531 0x1a0c37b84328d7b 0x1c6c37e495f8e26)) (q (w 0x1f6a4b0c6c30dfb 0x14d24b1c7f10c6e 0x1d9c36d4965921e 0x1b841cd49678eca) (w 0x1c1a4b4c7190cfe 0x25b6389896b8ede 0x1b3a4b7c67f0da1 0x25ce34d89718ece))))) (q (q (q (q (w 0x424b7c96f0e19 0x25ac3b1480d901a 0x25de413801092eb 0x42400c8010021) (w 0x1ffc008480f901e 0x25e609f81410fff 0xee24bdc3c7086d 0x13a24bec5190a2a)) (q (w 0x24224bfc50f07e6 0x19f43604909896e 0x15641c4865e8d83 0x260610882130aae) (w 0x424c1c4530771 0xd0a409c3b91026 0x156432e498585c2 0x1a043a449878aae))) (q (q (w 0x212a371c6e30bd2 0x424c4c8a90c6e 0x1a0436247fb8ff6 0x262e2ed866a8d8b) (w 0x1d924c6c50f0771 0x19fc35047658ece 0x21f419488c48cff 0x1b9c1d546a1909e)) (q (w 0x155c2ac865e931f 0x235c41382149323 0x80433d86ae904f 0x1abe04388008cf7) (w 0x21e24c9c085034d 0x9942ce46af8d5e 0x211c31b8886932b 0x266631b88c4932f)))) (q (q (q (w 0x1884308499b909e 0x267e2a3859a933b 0x1c4c4d0c76f0ded 0x26963b387089347) (w 0x1a7a4d3c3c70879 0x26ae21989a98df6 0x15aa4d6c5b90bed 0x24a4d7c21b0af2)) (q (w 0x24e21e8437008e 0x1f4a4d8c40109c5 0x63a4d9c36906ce 0x1fdc00849b59206) (w 0x20264048010936f 0x183a4dcc51102fd 0x17e24ddc5530ab2 0x26f633482330472))) (q (q (w 0x26fe2aa85590c91 0x27061f083e70bf1 0x10fc1f0841508ed 0x19f43a149c3887a) (w 0x231c27d88ac938b 0xa2c2ce49c78f92 0x107c2e449c984fe 0x1dbc39849cb8aae)) (q (w 0x273e1e5843c939b 0x27461b6824f0689 0xe724e9c2b90739 0x105420646bd8d7a) (w 0x42c0e981a093ab 0x1cc647c873093af 0x83c19d49d98732 0x105c20549db8412)))))) (q (q (q (q (q (w 0x1d8a4eec4e709d6 0x155c2e349df939a 0xe644a2834293c3 0x27963af866c93c7) (w 0x279e10080030d4a 0x17da4f4c24b04a2 0x54c40049eb8566 0xa5c48c839a93db)) (q (w 0x19bc336800293df 0x19be3b287408cdb 0x203a3a0c02b0879 0x9f413749f182a6) (w 0x1b3c3b386be84df 0x27ce1b083988d9f 0x27d619383290f69 0xd124fbc9450731))) (q (q (w 0x93c42049f9928a 0xc9c42249fb90e6 0x27fe0ac84e693fb 0x1b4a500c45b0771) (w 0x244c3b146818d02 0x280e04681a48da7 0x2816024804b0b41 0x1942503c37710f9)) (q (w 0x11c2d04a098b46 0x16b42cd4a0b808a 0x1bde49086f6941b 0x19f63a1867d0dbd) (w 0x16b432e4743873a 0x142e285898c9243 0x56c273498d89c6 0x28463a28734941f)))) (q (q (q (w 0x284e33183110cb9 0x1cca50ac24f0b1d 0x168c33147338ece 0x15dc2f84a1786c2) (w 0x249e49382969433 0xfc4373875f0de9 0x2444db43f18756 0xae43c546f5811a)) (q (w 0xa4415d8a1b907a 0x286e4768a1a943b 0x221a50fc5a50ca9 0x121c275432b8656) (w 0x288e2d285e69443 0x28962ec83c7087d 0xee24bdc5d912f5 0xdb43e14a278a0a))) (q (q (w 0xa401684b09453 0x28b624f83b89457 0x10da517c41d07c2 0x2343574a31877e) (w 0x83c16f46af90f2 0x28ce25083b885bf 0x28d625984b90771 0x150251bc3c90961)) (q (w 0x132c1dc4a3983ae 0x28f61ed83b89477 0xee24f5c5a313d5 0x140c5134a3f8936) (w 0xb7410482da8a07 0xb7622c898285b7 0x195222cc7990021 0x1b9a341c6830ec6))))) (q (q (q (q (w 0x1b9e1d5800313ca 0x1e6632c83110c65 0xee2101c2030021 0x1d40d1446988d2) (w 0x27961f085409307 0x1972513c3610cc5 0xae44184a418942 0x290e50d85cf0f02)) (q (w 0x291603a81dd0345 0x14a2523c9690a65 0x14da293c5270766 0x1c6c3a3452988a2) (w 0x143c1fc84e88e8f 0x292e252860e9493 0x2e2526c3db0961 0x267a527c41d084a))) (q (q (w 0x164c2e2499f8ba6 0x197430784190516 0x243c29945938cc2 0x13ac20b84e694a3) (w 0x1d9e3b3869a94a7 0x6e41a189730319 0x151c307497386d2 0x295e145865c94ab)) (q (w 0x139c271804b0815 0x29661bb83988817 0x1c1a2e3c4230b8d 0x14c2341c4d50d06) (w 0x296e22484311346 0xe252ec5a50b15 0x17e21efc02107be 0x1d9c3844a5f8aea)))) (q (q (q (w 0x4dc26c88fd0e13 0x133426383b88ecf 0x28ee2628a3a94c3 0x1362234c46308d1) (w 0x171a531c3ef0252 0x29962fc85f1050e 0x135439a87450e15 0xd5a39ac3ef0b22)) (q (w 0x14da3a2c3070622 0x29a60c68a67921e 0x62a535c0690896 0x6b43c94a6d824e) (w 0x6c01c4a6f8ee2 0x12c200dc0bf0176 0x13cc26c4a71878e 0x12c021843a94e7))) (q (q (w 0x29de4b6853294eb 0x16cc2cc4a7989ae 0x29f60ec81a494f7 0x179238cc7470e31) (w 0x20ca2b8c571058a 0x268c2174747890e 0x299c0c54a7f8a6e 0x2a0e22485e29503)) (q (w 0x20a2542c4491079 0xe0c3de4a878c6e 0x13cc27a88431513 0x2a360e7882c9517) (w 0x1952375c6eb0755 0xda44154a8f92ce 0xda44164a91905a 0x2a5613489389527))))))) (q (q (q (q (q (q (w 0x2a5e176800b04d5 0x296254cc90f0315 0x10da54dc71d11fe 0x2a4254ec43b004e) (w 0x14ca548c7d9071e 0x1c642984a9b9536 0x12843074a9f8bc6 0x1f62551c5471543)) (q (w 0x11242f34aa58102 0xb454a8a96954f 0x18cc2be85650ace 0x18542d08307042a) (w 0x16dc2a385d30c1e 0x2a8c1dc84190b66 0x14d254bc8390fee 0x12a42b24aa992da))) (q (q (w 0x20c42248a9f0ade 0x107c421897b09e6 0xee441984190b66 0x168c41c8481090e) (w 0x20f42e98547152e 0x2aac25d88349557 0x2ab624083b89557 0x15b2557c3cb0ad9)) (q (w 0x2a5a48ec565123a 0x151c2e9891d0952 0x2ab2555caab1072 0x2a5c41c8aab0b5e) (w 0x2aae09b8a90952f 0x1972549ca930681 0x4dc1a34aad8c42 0x2ace0e887769563)))) (q (q (q (w 0x2ad61fc850509c5 0xeaa55bc13709b1 0x150c30743ab8dd2 0x185418386328dd3) (w 0x268c29a4ab98c1e 0x2af60348abb8862 0x20aa55fc44b0376 0x2a2609b81291512)) (q (w 0x20aa4afc95f0a6d 0xb8412483531526 0x2b0638d870c9527 0x1c1a561c15d09d5) (w 0x1022383c39911f2 0x23e62cd8599009a 0x189c562c5150cb9 0x13cc32e8842958f))) (q (q (w 0x25f432e4ac989da 0xd3c13f826a9597 0x198c25d8ab8959b 0x20e455083b9082e) (w 0x174c2cc804d159a 0x2a5c4cf85470c2a 0x2aac5394aa18fee 0x1c6c3b1870d0ca6)) (q (w 0x20ac36686d10ede 0x19ac27983531526 0x1b4c32946cd9086 0x20cc33186cc8da7) (w 0x2a8c1dc83f9082e 0x185c41c8aa1106a 0x13456683ed0c1e 0x151c30a85d30b32))))) (q (q (q (q (w 0x1b363fb8a97133e 0x632386c5750be1 0xc9c1ce476f80d2 0x1a44d5818c8fef) (w 0x24fe11b893e9057 0x18ba110c1f70441 0x1564318462f8ab2 0x15260fe85488c63)) (q (w 0x9aa178c1fb05e1 0x7e4136426b83f2 0xbbe0fd82ee84db 0x18ca176c1fb05d9) (w 0x7e413846338ab2 0x17162ab85c484e3 0x17222c1c5550b05 0x155c2e045c98aae))) (q (q (w 0x170e2ab85c28b83 0x1bd24a1c1fb1285 0x7e413746f5810e 0x1e66252879884df) (w 0x95a4d5c1fb1599 0xe7c1de425783e2 0x15ce2a68572877b 0xb9230fc5510c3d)) (q (w 0x153c2d542e583e6 0x11f61d1847c8b57 0x86212ac1f104a9 0x7d42a2421983de) (w 0x24ee0f9893a8a8b 0xa4f4c1f113d1 0x19e400146778cee 0x19c633880028cf3)))) (q (q (q (w 0xa339c6730005 0x1a9410040038cea 0x1a9635382008ceb 0x802353c6a90401) (w 0x1ab410046a98d56 0x1aae3aa863a8403 0x18ea356c7510c75 0x1d3c31d47518eae)) (q (w 0x1a3e3ad868e8c77 0x1a22348c71b0d21 0x1b9434946898dca 0x1a5e37286968d27) (w 0x1bb2372c75f0e3d 0x1d7c35846ed8ebe 0x18ee3af863a8d63 0x1a1238dc7610e41))) (q (q (w 0x1d8433846858ec2 0x1a963b086a48ce3 0x19ca38fc7530e45 0x1d4c35346738ea6) (w 0xe39e80028d4f 0x1a1a354c73d0d51 0x1c4437846878e22 0x1c0e38887028de3)) (q (w 0xeaa33bc7110ced 0x1b5c35a43ab8e22 0x1aee36b86ba8d6b 0x4233cc6d70cf1) (w 0x81c00841f783ee 0x7f60fe8010840f 0x420fcc1f90021 0x81400841fb83f6)))))) (q (q (q (q (q (w 0x1b5e4028010840b 0x42388c8110021 0x207c00847218fae 0x1cf640d80108e47) (w 0x423a7c7bb0021 0x205c00847539046 0x2600482148023 0x852006c00d0429)) (q (w 0xe942a2400f801e 0x154c2a442158a96 0x15262ac87988a8b 0xee23aac1bb14d5) (w 0x83c17647578932 0x1d6e071835304d6 0x12ec3afca871081 0x38c1e681fa8ec3))) (q (q (w 0x3400481fa8f33 0x1f5e1b383988f77 0x9b2402c4230bed 0x9fc13648118092) (w 0x38440bc35f06b2 0xcfc2c7481b8016 0xe6c33e85e6867f 0x208e24d8a4a903f)) (q (w 0x1276308849d0c29 0x10d4525c9a90319 0x2a4e2e6866a94d7 0x1032550c18d0fb1) (w 0x2a8e21e8437008e 0x17c42fc828713c1 0x2b3638484da9557 0x2b3e330828b0b89)))) (q (q (q (w 0xdd433d4ac5958a 0x19544ba84d895a3 0x2b4e1b684fb025a 0x1ba256ac4fb14c5) (w 0x150c2c546e988f2 0x2b6623c8a7095af 0x185256dca8f0735 0xc3c0794add8a86)) (q (w 0x6840bf818301a2 0x11940f1854081a3 0x25ec4184adf8a36 0xe6a570c3ed07de) (w 0x244db4ae38566 0x184a572c00d001e 0x2ba61708ae788f2 0x2bae2b782170ad5))) (q (q (w 0x1a4525ca4b0861 0x58e003816295db 0x2bbe034844d1495 0x2b76170847915b9) (w 0x2b6a578c57514c9 0x17c42fc85a30566 0x16945694adb8aea 0x2bd624384e295e7)) (q (w 0x198c2bc828505ad 0x17342dc85f10bee 0x2be61e684b095ef 0x1a0e2d283ef0d05) (w 0x17da57dc6391051 0x23d41cc4afd8b46 0xe0c3304aff8316 0x168414185c89603))))) (q (q (q (q (w 0x2c1601281f69607 0x692583c5ad11f1 0x2a744db4b0980f2 0x2552270c4e114ea) (w 0x16942f1495583b6 0x2c2e2e9866a953b 0x138a567cacf0cb9 0x1b8c1ce4b0d87da)) (q (w 0x4a427d84d68dc7 0x2c461888662961f 0x3ca317c3110c5d 0x2c4e0c3818301a6) (w 0x12c258ac3bb0961 0x18bc3314b17804e 0x105c2cc462f8cba 0x119c559839a9633))) (q (q (w 0x2ace2f985f10566 0x245a56bc5a315ad 0x119c370877712ae 0x2b9248bc5f11566) (w 0x110448b4ab39072 0x20b455985790be2 0x198c3148361070e 0x13b42e685b91592)) (q (w 0x291a48bc4f50f7a 0x2a2c3314ae58392 0x5c1de4a8b89da 0x2c764ab85309637) (w 0x2c7e28f85210771 0x4a454487bd0cc6 0xfb426a4a899072 0x151c2e984790b32)))) (q (q (q (w 0x23fc37f4b218d9a 0x10c458d842e9647 0xeec23c84b09637 0x290624f8a40964b) (w 0xe624ecc9d90b15 0x15dc2b24b27839e 0x1592594c3c30b9a 0x151c5944b2b8786)) (q (w 0x241e2e98906965b 0x2c6a597c5471571 0x1c04377847d0752 0x5c06680030ce2) (w 0x10c426c84d5007a 0x1c4c4d0896b085e 0x151c2cc4b318a62 0x183a59ac5d31667))) (q (q (w 0x2ce62508b378902 0x189c59b4b3b8772 0x2cf61e1856a966f 0x166259fc6290c21) (w 0x26da5a0c5af07f2 0x138c2748489029a 0x2d1620d80b69687 0x1cba4a3c5cb128d)) (q (w 0x254c299472f8cf6 0x14ca5a4c653168f 0x2d361cc8b4b92b2 0x2d3e1e183e7120d) (w 0x5345104b518d9a 0x2d561f6843096a7 0xf762b683dd0acd 0x2d5e335834d0cc5)))))))) (q (q (q (q (q (q (q (w 0x2b925acc1450725 0xc443194b5b86ce 0x2ccc20b88f896bb 0x25940c54b5f8a8e) (w 0xf841f3894696c3 0x2d960a5835a96c7 0x206a5b3c4690a81 0x12cc5b3481b81c6)) (q (w 0x17342bb8aaa96d3 0x19ec3a64b6b875a 0x144428683b88e9b 0x2db630b86488a1b) (w 0x1d941cc86530642 0x14d438e871511fe 0x95a56dcadb0882 0x20fa353c6a70d6e))) (q (q (w 0x15d456d46b795f6 0x10c437b85e695b7 0x254e4a9865495f7 0x2dbe280836d0a6a) (w 0x19725b8c02d0441 0x2dc42b24b738b72 0x1c5c29b4b718ace 0x2bc25bac4310df6)) (q (w 0x12fc3af4af18b9a 0x2de6190839c96ef 0xee25bdc5af0b31 0x12d41dc457f8afe) (w 0x15ec5954b7d897e 0x2de647f8b789657 0x132626784c90771 0x198a267c5cb0cd5)))) (q (q (q (w 0xee25bfc5b51392 0xda41cc4b818b66 0x2e160a484e69707 0x29fa5c3c3690735) (w 0x2c361dd84a9161a 0x198253dc3f914f5 0x2d5a5c4c62d06fa 0x2d5e52485b30ba6)) (q (w 0x198a5c5c56f0ac9 0x2e3e2da8b8d870e 0x2aca5c8c27d05ad 0x1f625c9c385070e) (w 0xda45234b959512 0x1ef45c98660972f 0x29fa5c9c4ed09ea 0x2e3c3de4b998776))) (q (q (w 0x14c25cdc4ed09ea 0x20f44d284490e2a 0x2e7654b85751642 0x2cd25cfc3e709e6) (w 0xee45cf883307f2 0xf9c3668a970932 0x12a43664b9f9072 0x2e7c366c90707b6)) (q (w 0x2e7e421875f0d6e 0x20d25d0c48d0c29 0x2b245ce4b9f973e 0x188436683e7152e) (w 0x142c55646cd906a 0x20cc5a78839152e 0x1d7c35b8b9f0d9a 0x2cc42ba8a848d9b))))) (q (q (q (q (w 0x2a7a542c7f5105e 0x20f254fc4490b4a 0x2b262b78a9f0aea 0x2e76279883b0ebe) (w 0x189438e8b790c91 0xb540e78ab30a66 0x17e441682b305a6 0x112c41e87770b9a)) (q (w 0x20bc59884410892 0x1d7c35b85fd0fea 0x1c1e1b487069663 0x2de62de82d30bf5) (w 0x1d7c2618b310f35 0x2e74279883b07de 0x2e7e1b48ada973b 0x210a5d1c3e116d5))) (q (q (w 0x2e7641a86cd173a 0x2a16542857d1725 0xe645c9c9590a6d 0xd84224882d039e) (w 0x13b448b8661107a 0x2a143248b310642 0x20e45be84c30f36 0x188441d83ef0bfa)) (q (w 0x20d45ce86b70ebe 0x2b2441d482d8d9a 0x187c1d48572950b 0x1aa4352874b0e56) (w 0x8bc17f874b84ee 0x1d942f3864f0caa 0x14c438b8715138a 0x17f422485a5153e)))) (q (q (q (w 0x2a4c1aa82ec953f 0x1924309830101be 0x2cc607e818a9593 0x1a8c3b286531522) (w 0x20a4299871d0e2a 0x138a548ca93151a 0x2aca5cec4230832 0x17ec3bb82d516f2)) (q (w 0x2a422fdc4410896 0x2a7c41e8ac90c2e 0x18f43fa8837150a 0x494261879b1076) (w 0x20e43af8b7d14a6 0x2ab2542c6b7090e 0x2a144218a918a1e 0x20e42438b7d173a))) (q (q (w 0x1b3441a86b70ebe 0x2a02366c82d1066 0x12c441e80f70892 0x1914307855d0aea) (w 0x2a16261879b036e 0x2c3454080f70961 0x17ea54fc4e7024a 0x112441e8ac90c4a)) (q (w 0x1f640db8a85153e 0x2e743cd8125028a 0x121c5be84c309ce 0x210c28087bd1072) (w 0x20cc41a875f0d6e 0x17ee36684ed105a 0x2a162438b9d16f9 0x1b3427685fb155a)))))) (q (q (q (q (q (w 0x20b4419875f1072 0x10741dc45fb8d6e 0x20b62248a9c8d9b 0x2a7e31282e70c25) (w 0x2a165be8a851521 0x1492548c38f0345 0x1884556865f0706 0xee42dc8aac9567)) (q (w 0x151c2e98b2a9593 0x2cae0028112961b 0x2a922fdc7610bf5 0xfd43cd843b036e) (w 0x175441c8b7d0986 0x2040ea81a2954b 0x2e962d783b896f3 0x2e9e2ec83c70ac9))) (q (q (w 0x2a8603086f51541 0x1b1a5d4c3f50771 0x26da164c2c90d4a 0x1f62363c07d00ee) (w 0x4945504bab831e 0x2ebe38c85e6975b 0x2eaa5d8c50d09d1 0x2eae03080f7033a)) (q (w 0x2ece1dc85b30c5d 0x2dea5dac0450875 0x2eb25bdc5d507ea 0xffc48d84e90912) (w 0x13a407084e0975b 0x13861ff85d51236 0x10f45dbc0250441 0x2ee611c83c70bb2)))) (q (q (q (w 0x19ea5ddc3af0a49 0x6325dec2c1058a 0x2a5c5904bbf824a 0x1adc5a88747161a) (w 0x10ea590c71312d6 0x2a944184b5187da 0x1ddc22085330bf6 0x20d4590853108a2)) (q (w 0x1ba426a4aa5907a 0x8bc3a546e994ba 0xbfe17f85e30bce 0x2df437483f31065) (w 0xbfc220897b07da 0x17f43fa88371072 0x1c4c4e6896b1082 0x185c32a8717138a))) (q (q (w 0x169438a87650c9e 0x210c2fd88311076 0x2a34261879a85ff 0xbfc3a5c5330dd3) (w 0x20f435b8835154a 0xfd459a42ff9082 0x2c3459b8a970772 0x20c43fac5471072)) (q (w 0x2b6426a48378bf6 0x1a8c21e8ae11756 0x1764389896b0e3a 0x2eac48f4a8d878e) (w 0x176441c8a71096a 0x107c5444a97878e 0xf8423b87d91513 0xfb421f86c70dea))))) (q (q (q (q (w 0x25ac54684d509ae 0x176433583c70e26 0x2a5c23c848b0e8e 0x1764335871d0d46) (w 0x17ec41888350dd2 0x210417f88371076 0x20d4420874b0d6e 0x11de20b8a2c85ff)) (q (w 0x247217fca8705fd 0x151c483874787ce 0x1d2e1e385d91072 0x183a30fc74d0c3d) (w 0x13aa3a6c4810c46 0x17c241bc48d02b6 0x15d44bd8a8d8832 0x2df454bc4550b9e))) (q (q (w 0xbfc2fd88311072 0x2a961fa843685ff 0x28c2500c4551401 0xbfc4204a3188b6) (w 0x2d8c52083b885ff 0x240438e4ad98b5a 0x2b861e38aa29203 0x68a17fca8705fd)) (q (w 0xefc5514a878096 0x2f0618182ec9643 0x12c2546ca8d1555 0x10f4363848b020e) (w 0x28fe20b8a3e8d8f 0x2f0e2f187190a6d 0x15b42b78bb90882 0x2e9a5dcc3c7174e)))) (q (q (q (w 0x20c431a88410aea 0x1a8c5d64bc58bf6 0x14dc1e4871d087e 0x13841ff84411686) (w 0x14043de84ed0baa 0x20d417f84f31066 0x2ee21ffc5fb1062 0x20ec2a285a50bb2)) (q (w 0x20d42fd883107fe 0xee21ffc843107a 0x246c22a845b08fe 0x20cc276883909c2) (w 0x20c441a82ff09e6 0x15145e2445b8bf6 0x210c41f83ff08b6 0x116e5be875e87ff))) (q (q (w 0x20e424384e307e6 0xffc2fd883109da 0xbfc42184f31066 0x12345c243ff906a) (w 0x1ef624c848e89c3 0x20ee07080d914e1 0x16642cd840304d5 0x173c2d68b9b1516)) (q (w 0x1d1e3a385649087 0x18be1d985b90c5d 0x88248dca2b0441 0x1fd43a54a8b8466) (w 0x17ec41885471086 0x1adc41a883305fe 0x189c2c9474b87fe 0x29c45d5843f123e))))))) (q (q (q (q (q (q (w 0x164e1e3866b1072 0x106455086f51729 0x2b844bd843d075a 0xee23fac3c71066) (w 0x120441c841516ee 0x1f6454483b89087 0x10fc55086f507c2 0x120424587f51086)) (q (w 0xf1c41988390b26 0x106455684d08b27 0x25ec36383ad0766 0x14a4220877715c2) (w 0x164c34c87130a6e 0x20d42fd8831078e 0x1adc3a582ff09da 0x116a2c9c83d07fe))) (q (q (w 0x20d441c8593122e 0x20cc1ff86b705fe 0xffe2fd88310bb2 0x10f422dc4411501) (w 0x26dc08880230fb2 0xf1c538883b01ee 0x26c427381250bb2 0xbfc2768835090e)) (q (w 0x17ec41883ff0d6e 0xffe38c85e885ff 0x67a2c9c4510a52 0x1ba43af45fb827e) (w 0xd6217fc83505fe 0x1d8417f46b79272 0x1b1e4b7834485ff 0x2a8a374c97d1765)))) (q (q (q (w 0x1bd61d683db16c6 0x19723a5c0fd0ecd 0x132c4be475f945e 0x1bf439b44cb8a82) (w 0xee421185f08ec3 0x1bd62e786f48eef 0x16e432e86450be1 0x18c625086308feb)) (q (w 0x20d62288baf0a51 0x163241cc3ff0a6d 0x4b426b483d8492 0x245e2a3891c9087) (w 0x216a4b7c111034d 0x13cc5cb49b78c6a 0x240648085369513 0x2a6a550c13f0ff5))) (q (q (w 0x14045234a9b8a02 0xcd442d4b4386ee 0x2dde1b3839a96c7 0x2e1a5c2cb87108d) (w 0x16825cac4f312b6 0xddc42e4b978a8e 0x10fc22b840c9737 0xf2424c891e9757)) (q (w 0x5045504bad946e 0x2ebe0e588469543 0x2d325d9c67d1445 0x246414b4bb9866a) (w 0x2f161b883989233 0xdc41cc82fb0ca5 0xad415b867485f7 0xda44fc8b86978f))))) (q (q (q (q (w 0x4c409a86769793 0x2f360de88469797 0x2f3e28d85170771 0x2d6a5e8c38f1525) (w 0xcb41cc4bd389ea 0x119c4d64bd586c6 0xadc10049ad8cd2 0x343fd4bd7856a)) (q (w 0x1efa5ecc853001e 0x2e6e28d85191736 0xa8601282a11515 0x2f625edc48b14e1) (w 0x150c5c54bd98012 0x2f760e788469717 0xaba5efc38306b5 0xae45ca407b80f6))) (q (q (w 0x151c59c4be183a2 0x2f96181866097c7 0x9be157826f0561 0x2f9e27480e109c5) (w 0x68a5f4c21b0acd 0x2fb60a18beb83ae 0x14ca5f7c0910879 0x25b426a4bf189da)) (q (w 0x214c5ec4bf38a66 0x2fd6175835897b3 0xf7a5fbc1470301 0xf7e05b80bb047a) (w 0x61a5fbc0eb17ed 0x6a069c18301a6 0x6e05f824507d6 0x2fe614282870cc5)))) (q (q (q (w 0x2fee03e80770ff5 0x2c0e59985471605 0x2e825fec3e70771 0x18425d0c7fb1272) (w 0xaa25ffc2e70c4a 0x37c1ab4c018436 0x2044254c0386b6 0x301622884490ef2)) (q (w 0x6324e8c12d13a1 0x130c3d44c078252 0x1a8619386a11813 0x10f2605c38d0cd5) (w 0x139a606c3c900fa 0x85c14c4c0f8a16 0x304e1bb87b89823 0x305606d802303f5))) (q (q (w 0x249e511824f124d 0x11c260bc2c710f9 0x127c2734c19882a 0x54c0d34c1b8772) (w 0x27e41cd4c1d821e 0x3086088880e983f 0x1b32611c0db03f5 0x126e27584e90936)) (q (w 0x1854307830705d9 0x27564ea843c8d9b 0x18524a5c94b0879 0xc1c30a4c25890e) (w 0x279a613c4870c1e 0xbb430a4c2984ea 0x306a615c487184e 0x2ecc5c34c1b94a6)))))) (q (q (q (q (q (w 0x7dc1584bb3858e 0x17744d342b183f2 0x444087880c934f 0x15b411c8220985b) (w 0x73c3d34c2f8aca 0x1a86350884e9863 0x27c2619c499146d 0x17644e749f182ae)) (q (w 0x1b3e3678340939f 0x15aa61ac10f0341 0x293460d4c3787ce 0x30e608784589837) (w 0x30ba61dc3c70ad9 0x1c6429c4c3d878e 0x108c29245399446 0xd4461fc6610cbe))) (q (q (w 0xaf43bd4c418c22 0x31164df88d49887 0x311e2a98555174d 0x29c2624c2bb0fed) (w 0x252e1e38a251296 0x312e24c84a9123d 0xa62626c3c70ad5 0x9c2b64c4f80d6)) (q (w 0xf845904c51804a 0x144c2744b21875a 0x11045a84c53828a 0x31562ba856696a3) (w 0xb8e171836b0681 0x25f21b5c32710f5 0x27045d24c578782 0x84c5fe8648974b)))) (q (q (q (w 0xbb24a1c2ed1286 0x105c181859f069e 0x2ff62d9865d0cbe 0x197c26e834f0b3d) (w 0x2ff45be44dd8cba 0x1884308860f01c6 0x2acc25e833898b3 0x155c62282ed09ba)) (q (w 0x2ce462c8213041a 0x183c0718bfd0c7a 0x172226ec6210c22 0xce4104823b0bf2) (w 0xee447883e70c92 0x166c2d085570992 0x13744a1835317fe 0x2ce4308860f01c6))) (q (q (w 0x10642d044c98cd2 0x12a461749438b36 0x15b2559c00504ce 0x19a40fc821f0f32) (w 0xd4c176820f04d6 0x19a44a18ab301c6 0x1326308860f0992 0x1e6603580730ee9)) (q (w 0x1e643f180670f01 0x2ff622685e89567 0x2dd25e1c4491785 0x6ec3be4b758892) (w 0x14ca622c87d0fbe 0x13245854c598a02 0x316e07e89b48993 0xee23a1c2bb0e85))))) (q (q (q (q (w 0x11242184c5d8e9a 0x21e403987de98bf 0x318e0ac835e98c3 0x3196084808b0349) (w 0x215a633c5db0559 0x31a6220844d0bee 0x240fc81f70551 0x10c5824c6b801a)) (q (w 0x300c582c2ad0552 0x31ae0078c6a98db 0x1c82636cc6d06b5 0x31be3f48009001a) (w 0x31ba37bc6f70861 0x2002637c7e9001e 0x21fc004800d001e 0x17e420f89e098e3))) (q (q (w 0x55440049e18be6 0x151c2b64c7382a2 0x31de2a3856698eb 0x166a63cc1d91611) (w 0x174c2a24c7b8b6a 0x2d5263ec56b0ad2 0x11444524b559342 0x13d43e94c7f8896)) (q (w 0x5444074c8189e6 0x2702641c86702aa 0x13d43e04c858b9a 0x26842184c8790ce) (w 0x322e2d685f29913 0x323633d87270429 0x10c2647c3ef085d 0x4fc61a4c9187de)))) (q (q (q (w 0x30d60a88c349927 0x22ea64ac15906b5 0x320664087c70a02 0x5540d1804506b5) (w 0x68c60a8358992f 0x3266310865e982b 0x288260acc971829 0x108c2e24c97808e)) (q (w 0x24962eb89249937 0x271a573c61715cd 0x16943f549c79902 0x197c64d8660993b) (w 0x119423583b89937 0x18b41c38c6e88cb 0x13d43f987b90cc6 0x142c292446b89e6))) (q (q (w 0x129458f841d12fa 0x327e0a684e8894b 0xeb423a4ca1880a 0xecc238447388e6) (w 0x11d6224853488e3 0x2dae1d7846916d5 0x24862d68b111241 0x16ec50cc5cd1431)) (q (w 0x197c25286629623 0x15d42e685f2894b 0x32962e685f69947 0x197a0afc04b02bd) (w 0x1f6a653c62d06fa 0x32ae3f78ca98c72 0x1f92656c5cd0bf1 0xfbc26c4caf87de))))))))) (q (q (q (q (q (q (q (q (w 0x32ce23683b89963 0x198265ac14f09cd 0xf41a24cb7870a 0x93c4858913052e) (w 0x32ee127858c9973 0x159a65ec4f30fc9 0x160c5b84cbf8afa 0x33062e9820904b6)) (q (w 0x330e1e6848b0e41 0xa5455982b30171 0x17e43f64cc58536 0x1dd43cc8433089a) (w 0x2a5413547998172 0x15f42b3802d0436 0x258c2a385d318de 0x33263228b70998f))) (q (q (w 0x250c663820904b6 0x188c2e987e90772 0x151c30a89630c4a 0x183a663ccc30786) (w 0x330e2a38cc71986 0x28f226ec54709b9 0xbb454a8cc79286 0x174c3f486230c4a)) (q (w 0x330c00580050a8e 0x258c2a384c912c6 0x1e644b08cc4952b 0x272c3ec8233046e) (w 0xa0c133804118de 0x8de10b87e30492 0x12742e987e9198d 0x8da3ccc547152a)))) (q (q (q (w 0x2cd450583c70776 0x31bc2be8567009a 0x1374661879904c2 0x258c54a86110c4a) (w 0x8cc5d285d30a8e 0x2cd4637857d0ace 0x18943cc804d04c2 0x330c54a8611093a)) (q (w 0x151c2e987e912c6 0x16bc2bb83b8846f 0x160c1d68b0284c3 0x30ba3ccc62904c2) (w 0x151c2e9800504ce 0x87c39049cb846e 0x183c308826b01c6 0x9aa54ac62517fe))) (q (q (w 0x38c1738721043e 0x1e62581c60f0c22 0x31bc54a8b030c56 0x8e43f482830b2a) (w 0x241c2a385d30ada 0x258a2cac9cb046e 0x151c2b6820f152a 0x18ae2e989cb046e)) (q (w 0x1c3a071c0e305d9 0x7c26a8cc50d8a 0x1f9c390846b18a2 0xfe43f284bb0916) (w 0xee451f83f5082a 0x184424e86330af6 0x85c3f4847901c6 0x2ccc1f689cb0492))))) (q (q (q (q (w 0x96c3ec82810b2a 0x18ac637864b04be 0x151c2e9856d0472 0x30ba140c237120e) (w 0x258a235c2ed000e 0x185414087f30c42 0x96c12f846b0c22 0x15b411c862b18de)) (q (w 0x8dc48385470ba6 0x241c2bd8c5c84b7 0x174c12d8943046e 0x8de4b187e90a8e) (w 0x19aa12dc57512c5 0xe1c33342818bb2 0xf8c2c1446b963e 0x14141fd84e487c7))) (q (q (w 0x165602282a88af7 0x269a315c5d70cd5 0x165415746678112 0x1e661d68a608b2b) (w 0xaba3ecc2370fdd 0xac24d3c23f0472 0x16044f049cb821e 0x2a560d58b30947f)) (q (w 0xd641ad82631845 0x1dd40e887e69607 0x16cc3314937926e 0x215c224884a9663) (w 0x1426284894c9667 0x14da4a6c0731095 0x107c5194ba58892 0xf8451784a50cc2)))) (q (q (q (w 0xd9c0e4895c98bb 0x31be25c850292bb 0x41608281090ff5 0x2d022e3c5570b8d) (w 0x175c4ca4b418b96 0x2fb61c78bec932b 0x3112386c5cd0e19 0xe3c64a4937926e)) (q (w 0x24961c68924988b 0x26ba61ac38f1869 0x175455249af8b9a 0x2fde1bd8bf6954b) (w 0x30023ddc00f0f75 0xe446324c018bb6 0x31e60848c7898cb 0x30ea645c5cb1915))) (q (q (w 0xf8437a4c3b8bb2 0x9862ab82608deb 0x30f255cc9bb1571 0x7245a14c3d8bb2) (w 0x11ae108846a9687 0x2b6a51fc209147d 0x1404d4adb8b9a 0x173c51840998132)) (q (w 0x28c62ec8ae08137 0x2d7a4a5c5d91295 0x73c5dc4ae18ba6 0x245e2e9891696bf) (w 0x2d5a5dcc38d18d9 0xa0c2e24b578a1e 0x127431986108b8b 0x2c5e0118b168c67)))))) (q (q (q (q (q (w 0x14ca0b1c00502c5 0x112c3c84c6d92ae 0xfbc5694c959156 0x331620a84089987) (w 0x17ca663c55711f1 0x287a2f9c5550aae 0x1f0a665c7150eca 0xf742c14ccd8386)) (q (w 0x1341354ccf8ace 0x9aa668c59b0b32 0x267c59a804d04fa 0x1cbe397857299a7) (w 0x227266ac3110c91 0x172266bc785089a 0xac22e4c59b1286 0x3c3a94cd9801e))) (q (q (w 0x336e46a8009001a 0x164266ec3ef09b5 0x109c5554cdf87de 0x3640894ce18be2) (w 0x2c3c4ba865299c7 0xfae1f5803899cb 0x28d2673c5bb0cc5 0x3c0fe4ce98a36)) (q (w 0x33ae2a98009001a 0x22e2676c00f03ed 0x1b52677c7d109f6 0x12c0b046d58d52) (w 0x21520b0cc0306b6 0x300e2d185a5132a 0x2ee613285d71771 0x11d2678c4870c1d)))) (q (q (q (w 0x3ec33c4ccb9996 0x33d60a784e899e7 0x288a67bc4051585 0xab2337ca1f0cde) (w 0x167267cc5d105a2 0xf6c5164cfb8ba6 0xf342b54a2d8962 0x137c0b04cfd8bb6)) (q (w 0x33fe2eb85a082c3 0x2b9e26b8ae70ca5 0x8de3f782370fd5 0x126024804d1441) (w 0x116261cc1111871 0x243d6800d001e 0x206c3094d018f5a 0x295e52b86609037))) (q (q (w 0x3c00680090021 0x240fc4d039192 0x244044d05801e 0x341e450800f001a) (w 0x24c4684c1270f8d 0x15d45b84d0b831a 0x2db62b78b6c9a1b 0x22b2687c6210c91)) (q (w 0x3422688c89d07de 0xfbc3b34d09826e 0x28362e58a0c9a27 0x3456422824f10a9) (w 0x340078009101d 0x71c0e187709a2f 0x4b409b87b89a33 0x2154648884a9a37))))) (q (q (q (q (w 0x6cc0db87849a3b 0x345e45e8d169a3f 0x348614b89610861 0x306a691c5cd0acd) (w 0xf9c23b4d25890e 0x349e24384e71442 0x34a623a80731221 0x2cfa695c0730869)) (q (w 0x97c63d4d2d85ce 0x34be15d839a98f7 0x34c619381b50731 0x2522114c2290ae5) (w 0x19c4da4d3380e6 0x23b44414d358572 0x24f44404a1d943a 0x2a3c49e4d3791ba))) (q (q (w 0x34e611d82d8951f 0x26ac69dc00b05d9 0x25f43148663069e 0x34f62ac8ab90c2a) (w 0x2ec05b823d05b1 0xddc27d8ce49a7f 0x1b1e36384d899cb 0x2ea346c6990d19)) (q (w 0x60a146c28d050e 0x23fc5934d4189da 0x2b461b88ad09a87 0x1baa60acc150341) (w 0xa52375c4ff09fa 0x187464646cf8d9e 0x87c55746198c32 0xa5c00a82188c3b)))) (q (q (q (w 0x113c29b4015852a 0x2abe0a18b78889f 0x13fc27e844907e1 0x287c511844f09e6) (w 0x1b843b289c512ae 0xfc61cd86db0dbe 0x5633a86b10029 0x283a227c0f70315)) (q (w 0x1f44e744fd891a 0x13fe03f81a280fb 0x2de633c86f30779 0x2d32646c1411305) (w 0x19b25a6cb490c7e 0x15d432441338266 0x32fe10d8cbe9a8b 0x27ae32a89eb0735))) (q (q (w 0x117c2fc855d0879 0x352623785f69a8f 0x2ff26a5cadf14c1 0x162426c4bfd858e) (w 0x26945734d4d8caa 0xc641cc4ae78eca 0x35461c8898a9a9f 0x354e09b84f316c1)) (q (w 0x34c26aac70914c5 0x210a6abc6990db2 0x87c1554d5989ea 0x13162628b669ab7) (w 0x11924aec4f512b9 0x19826aec541098e 0xc541a14d5f8c42 0xc6c1a04d618732))))))) (q (q (q (q (q (q (w 0x358e4858913052a 0x24f418a83170d9d 0x1b3e1b48d630db2 0x17dc4e084230771) (w 0x4be09781329383 0x28ea099c5a50bc9 0x19826b1c5410a36 0xf542b94d658c4e)) (q (w 0x9dc13d85e70bca 0x35a62e585f69acf 0x35ae0ee846f0a81 0x17e24e0c49f1381) (w 0x4dc5734d6d88be 0xfbc3634d6f89e6 0x4dc4c28d6e9ae3 0x35ce1f78ab69adf))) (q (q (w 0x16725b6cb6d0ca1 0x163a6bac27d050e 0x93c2d28cb907e2 0xaec1cd86d9139a) (w 0x16f42bf43f186d2 0x32ca2bfc5f70bf2 0x15fe2bf85bd88ce 0x326a659c24f0681)) (q (w 0x32e6107862d0606 0x17e26bbc46d1431 0x326a236c57708da 0x1ccc2c8462d8c5a) (w 0x35e603989309937 0x357250ac3ef1429 0x11a46b141e583ca 0x1ac14b44698a2e)))) (q (q (q (w 0x13cc45c4d5d8572 0x13cc5284d6391d2 0x2d961318b649af7 0xde26bec3bb0ad5) (w 0x13cc32943798daa 0x35fe1bb87c48dab 0x328a6c0c57510ad 0x1e2a6c1c28b050a)) (q (w 0x31fe63f87810892 0x19226c2c57d0ad5 0x112c44d4d878afa 0x3626299853709e6) (w 0xb2e12c82cb0559 0x1e724a6c94d0fb5 0x1e825b1c9f516c6 0x35f2195c9f50656))) (q (q (w 0x1cc0c74d7d842e 0x34160068d049b17 0x2e065c08ba90b31 0x2c7c1dc85b90cc5) (w 0xe041be8d169753 0xcbc1b982009b1b 0xaec494839b0666 0xb4c16a87ba8667)) (q (w 0x363e15d88c086e7 0xe6c6c8c5e71105 0x1c7438b88ff138a 0x1ac4f74d938a6e) (w 0xca43bc4d958572 0xe6c1cc82b90f1e 0x2a9e15d8aa68653 0x365e43c806b0ef9))))) (q (q (q (q (w 0x2a9c6ccc71908e9 0x11d438c8a829b37 0x367615d8c608e33 0xffe22483ff08e9) (w 0x1e0a6cfc3ef14e5 0x1fca6d0c79109e6 0xc7c14c4cbd997a 0x22d26d1c6d91216)) (q (w 0x24a26d2c7cd0252 0x1e3a6d3c47512b2 0x18dc4264da98c6e 0x18dc42e4dab9172) (w 0x35546034dad91d2 0x36be31b87d09aab 0x301a6d8c4ed0a69 0xae44ae4db38d46))) (q (q (w 0x15bc2c9495d8896 0x339e1c38ce69b6b 0x36de44d812d0f89 0x35ba6d4cda90ef1) (w 0xd126b7c97106d2 0x1b84368839b0526 0x36be6d787be9b73 0x60a6ddc4f312ed)) (q (w 0xb6405a405d80ba 0x31b663686c29b7b 0x23a26dfc3070f75 0xa3a6e0c7d106ee) (w 0x17c0bf428f86c2 0x1761c3805c9b87 0x371607783850301 0xc4632e83110711)))) (q (q (q (w 0x34ca6e3c9fb11b5 0x26d2699c3170632 0x34cc1ce8dc99b46 0x40e34581029b97) (w 0xa6a345c4f31699 0x35826e6c1f103de 0x1a6c34c89710db2 0x19cc34a813c9ac3)) (q (w 0x7443b940cd819a 0x20b43f6413d8392 0x1f6212dc56f04b6 0x326c35f46738c72) (w 0x1a5610b82950a86 0x326e45185a51149 0x1cf26e7ca2f02fd 0x37460068009001e))) (q (q (w 0x22ca6e9c1c90f89 0x5fa6eac8dd09e6 0xee26ebc38b0512 0x168c6cd4dd99286) (w 0x30643864ddb89da 0x37760d887c29833 0x1f0a558c24f1561 0x16e43864ddf89ea)) (q (w 0x378e27a8a629bc3 0x34126f2c14b1001 0x1c8a6f3c23f04fa 0x24006800f0c72) (w 0x36cc387472397b2 0x37a66f181b11b67 0x4a45774deb80e6 0x8846674ded87de)))))) (q (q (q (q (q (w 0x21bc12788d89bdf 0x1fac12d87f29be3 0x2b566d98ad484b7 0x29b2621cc4310dd) (w 0x19cc3ed4db38362 0x37ce2ab8cd08ce7 0x21146fac63710e5 0x91e10b82469bef)) (q (w 0x220a6fcc763143d 0x1e826fdc7b1039e 0x1e526fec1bd036e 0x23826ffc1bd039e) (w 0x31c2700c8570c6e 0x244064e03870a 0x3742702c00f001a 0x11245334dd1919a))) (q (q (w 0x38164588e0494cf 0x34643c981cd0ee5 0x1f1428088aa9a33 0x6ec0e687949c0f) (w 0x1dd40db87709c13 0x1ac3c14e099c12 0x13cc3db4e0b9136 0x38366d081cd0f4e)) (q (w 0x383e4558c9b0ca9 0x634708c7091961 0x60c25380f29c27 0x1eec4ce44a782fa) (w 0x172c2d68cd09c2b 0x21d409b88ba9c2f 0x386e20e85229c33 0x1e3270ec3b309a1)))) (q (q (q (w 0x2dd270fc8a70896 0x311c3a34e2180e6 0x93c46e4e23878e 0x15542b24e2590ea) (w 0x1c4c2258c889c4f 0x38ae13485a09c53 0x33b6006800919d9 0x38b625883db09a1)) (q (w 0x38be1e385d9123d 0x2a8a643cc8710c9 0x25ec6528e318832 0x1e92652c3c70b9e) (w 0x4a44324e338892 0x11445114e358f82 0x164e15e85929c6f 0xa3271cca1f1169))) (q (q (w 0xa362e185c1083e 0x34922e0c075150d 0x170e24381571376 0x2d405d83e50071) (w 0x1e3c03588a887cb 0xfae12283ea950f 0x30e250ec2911439 0x15546934c398216)) (q (w 0x2e5e2e98b969a4f 0x11b25b5c3b116d5 0xe34165446d8b9a 0x32360ea8c8c8597) (w 0x305228ac5151589 0xe345814ac5871e 0x1cbe2a6872e9607 0x206a0fac1f50c31))))) (q (q (q (q (w 0x6e469a461985d6 0x30560d68dec9037 0x359a69ac5cf1a8d 0x8442bf41ff83fe) (w 0x5860b0835a8aff 0x2fba69ecd3d0c1d 0xec43cc4bef8bba 0x145631385148f33)) (q (w 0x2a3a0fac55103e9 0x17346864a8f86d2 0x27062f989c09a1b 0x2a6a2bfc2d30afd) (w 0x17345cf4a9b8392 0x351e2258430973f 0x3412238c3af08e1 0x4b43e542838506))) (q (q (w 0x37b62d288be9acf 0x93c6f882bd0f11 0x38f6646880e9c77 0x1dca71fc12d0fa5) (w 0x29bc3ca4e418366 0x29b60d58a6c94df 0x390653781ab1c81 0x249a5b3c4c716cd)) (q (w 0x175c2cd4927889a 0x2c3e4b58b0e9c87 0xd12722c4511b41 0x2ba44214e478492) (w 0x210e489896b0686 0x249a711c5d91c45 0x111c1de4927857a 0x208c55c44478de6)))) (q (q (q (w 0x1acc00082188de7 0x60f986a51276 0x42a5854f1975 0xa6c13b82f7044a) (w 0x93c49a8ab1068a 0x25c439986c10003 0x7ce09b869b0d3e 0x29bc3dc81bf0ee9)) (q (w 0x9241a042259c82 0x11d44b68cb085ef 0x153e096854b89ea 0x35e2359c12d1961) (w 0x14a20f9c07303e6 0x2c1464b4a6f8376 0x1722558c049055a 0x37fc3ef4e4183f2))) (q (q (w 0x7343be4e499bfa 0xa546ce829a9c97 0x217c0e7879e9b3b 0x393e4ab8ba49c9b) (w 0x1b5253ec07f14f9 0x323a728c4f3168e 0x51c6f24e538892 0x31cc3ef81b10f86)) (q (w 0x19962d186648363 0x1d40228bdf03d9 0x2b125efc1a70342 0x37961c18c738286) (w 0x39560aa814b0f71 0x395e0a881430e9d 0x1c7432088ff1251 0x396615d85371072)))))))) (q (q (q (q (q (q (q (w 0x1f7a725ce4b0f41 0x13d423a4ddd9bba 0x39762ee843e9cb7 0x19061ce86410bd1) (w 0x21ea72fc4810c25 0x6f43dc4ddf9bbe 0x1f8a6eecddd0392 0x139a730c879037a)) (q (w 0x337443c4e638a26 0x1c82732c88110f6 0x6c40a38721837a 0x1c844004e679bba) (w 0xc1618281848e43 0x1d4a734c8ff1a5d 0x2ed2735c15102aa 0xda45a64bb5809a))) (q (q (w 0x28343194e6d89e6 0x7f40fc820703f6 0x283413f8e169cdf 0x2f961838be49ce3) (w 0x1852739ca01086d 0x1dc273ac0df01c2 0x1f8a73bc1d1039e 0x395a73cc7eb1962)) (q (w 0x6c60d881550392 0x395e6ee814b1ccd 0x148a733c1c90e9d 0x71c3be4e7b9046) (w 0x21fa09ec13d0f86 0x33ea0e3c7e9037a 0x28da2dbc25f0b6e 0x1fa60038c33091e)))) (q (q (q (w 0x2b2e1d685b31595 0x8462a982111be5 0xac62ee80910561 0x10f2619c6271cbd) (w 0xfec2714df3808e 0x15542ab85f09cbf 0xfec0ae84e89cfb 0x1d1e71387469cff)) (q (w 0x102a507c489141d 0x85c2b44e279cbe 0x3a061f98a349cbf 0x2be2741c2c70dc5) (w 0x93c2c84e8581ee 0x114c28a82dc9d0f 0x3dc5384e8988be 0x12e446a83b89d17))) (q (q (w 0x105c5184e8d8976 0x1ac4934e8f92f6 0x3a460e28770924f 0x29f2584c1111611) (w 0x12142054e938216 0x72c3b94e958766 0x2d8c52c4e978382 0x3a4674887929d33)) (q (w 0x3a6e3c581cb0f61 0x333a720c2051c81 0x390274ec1f70406 0xddc50f4e4183fa) (w 0x83419c89be9d3f 0x3a7c43a43398426 0x3a863e0886d10de 0x15d46918233147d))))) (q (q (q (q (w 0x1cc42c54a3f9a1a 0x5440aa873c9a47 0x3a96163877a9d47 0xe5a753c8cd0771) (w 0xda43374ea98cfa 0x3ab606b80f29d57 0x3a420aac1551489 0xcac4234e919d2e)) (q (w 0x22ac65888ba8657 0x38fc45d4eaf91ba 0x101e20b84069c7f 0x22ca4fbc9f70689) (w 0x93c6904e399c72 0x8ac3544eb187de 0xbec13985510e02 0x194c249847d170e))) (q (q (w 0x35e445145518732 0x1b6412786991166 0x353a354c39b1792 0x1694661470191fe) (w 0x21ec44088791112 0x27aa661c8830f86 0x1b6434d87651366 0x6bc3b949eb8d32)) (q (w 0x18dc46a47738372 0x3ace31b88da9a9f 0x288a75ac13709ad 0x11c470d46f78dee) (w 0x3ace75988549c37 0x14d275bc24f0d9d 0x74429a4eb98352 0x1f9a75dc8c71112)))) (q (q (q (w 0x22fc3d48d110e96 0x347c3f3474b909e 0x227268fce090f52 0x6f44cb4e099cc2) (w 0x22fc0de88809cc3 0x3afe0de887a9d7b 0xda455b8975143d 0x22b445f8d110fce)) (q (w 0x254a760c87d1182 0x1f924a9c5a506d2 0x3af43f54ebf9d7e 0x25ac3b28d4c9d7b) (w 0x27dc5c186d90db6 0x1e945e783351b6e 0x12f425c83691152 0x228444d88790976))) (q (q (w 0x13b444e88a31156 0x35364b58cb093ef 0x1dbc17f82d10ef9 0x2e1c3e187df13a2) (w 0x22224e8cd1b0566 0x1a044e887d316ee 0x32c438788ff0d46 0x1e0a4e8c2b31a36)) (q (w 0x1aa43b782ff05a2 0x21ec684836913d6 0x3b0e15987e51176 0x1dbc17f82d10f11) (w 0x22041b489eb0d52 0x346c4e887eb11ba 0x27045e782b31d86 0x13b429d84b91cfa)))))) (q (q (q (q (q (w 0x27ae4b38b8293a3 0x2f3c3d281c10f89 0x228443c84bd0972 0x287c7004ec3913a) (w 0x1b1a762c96b0ec6 0x1f1a763c3ef1a36 0x26cc76387e5035e 0x1e840d587de9d8f)) (q (w 0x93c76341ab8f86 0x1fac0d787ca9d8f 0xb4417f81ab1d8e 0x39f44e08bcf044a) (w 0x13b429d84bd0972 0xb4412782fe844b 0xda409b89c10d8e 0x34443f38937083a))) (q (q (w 0x231c45688bf10fa 0x127c27682250a46 0x6d43c942259d86 0x4b41b686c69d8f) (w 0x30c443d4ec987de 0x22040e787ae9863 0x220c22485389d97 0x169c30f45399512)) (q (w 0x8ac40c88cb0926 0x2e0c50f86d50caa 0xcfa249c36905f6 0x124c4418a1f0b4a) (w 0x32c41f784d50a72 0x27344b5871d11fe 0x14cc38a87650e26 0x21ec1b48e388927)))) (q (q (q (w 0x187e58e876a8a73 0x14e645a85390892 0x1f7a3b5c2c70fed 0xfbc2498ab71cda) (w 0x39b6299871312d6 0xda41a280cb0aa1 0x220409b88fd1d6a 0x1d9473687eb102a)) (q (w 0x23fc351868112d6 0x14cc38e87130e2a 0x112430f8a1e8aa3 0x187e1b481bd0fda) (w 0x112455b896d0a61 0xfbc30f88830fbe 0x14bc29c85511d7a 0x187e0358d208aa3))) (q (q (w 0x32c240acd7d0531 0x27344b583ef067e 0x39b60888c229afb 0x14aa75ec9a30a65) (w 0x2b842a384231046 0x3b3e2e882fe9d9b 0x1744768c3910cd5 0x3b561278ec89da7)) (q (w 0x1e0c12783691b29 0x2f2276bc8b310f6 0x21e409b824f1486 0x22ac44d87e31146) (w 0x4dc3ba4a4385fe 0xfbc1b486c71b2a 0x1c2455b4ed9849e 0xfbc76c87df1262))))) (q (q (q (q (w 0xda415c86a88e13 0x1fac4408789026e 0x1aa676b8ab30e12 0x1c2669880fd11ed) (w 0x2b9a47bc553198d 0xebc2914985930a 0x2b7426a4ae7875a 0xfbc1278cb30b22)) (q (w 0x2b764e6896b1226 0x112c0358e290a69 0x1ea40e58784998f 0x371c6b84e299cee) (w 0x3aec3c84d7191b6 0xbfa73bc8c7192a 0x1aa62e88a430d52 0x290e44e8b4d1151))) (q (q (w 0x2d3434d876f0f1d 0xda4521899b1ade 0x258c4cb8dab026e 0x1aa473e8af1126e) (w 0x1aa670d84ed126e 0x2b842a384231cf5 0x1b6c48989849487 0x25145c149858db2)) (q (w 0x25943b749458686 0x10744024d6f8896 0x39ee2a186f2900b 0x3aee20b8d751009) (w 0x3b5e43c83691c1d 0x35ca76cc3bb191d 0x35ce4b18eb31d8a 0x23643e68df11d91)))) (q (q (q (w 0x2b743b14df1867a 0x1c4c2984ec5943e 0x21f42d28d7d0892 0xda443c88831102) (w 0x20b41dd8b8a9afb 0x27344e28c8f0b16 0x11243b187691342 0x1da61f78a1f0b4a)) (q (w 0x25d650f89751961 0x3b6e0db80fd1a51 0x2ada64ecc9d0fd9 0x27da76ec1bd1552) (w 0x4b44c249f79d86 0xacc1b48daf127a 0x17344e0899716c6 0x16946b34edf89da))) (q (q (w 0x2d8c1cb8a8f130a 0x330c6f883690576 0x13b46a882ff1dbe 0x27dc25d84bd0a76) (w 0x274229dc52f1d9a 0x14bc4fb85cd044a 0x330c1b48d72844b 0x12ec276853b044a)) (q (w 0x36ac2978ecd13ee 0x173446642258976 0xda446486830aca 0x21fc57084790952) (w 0x155c45888a11376 0x89467485530aaa 0x6bc763422589da 0x1b5431f885a8a77))))))) (q (q (q (q (q (q (w 0x1b643b186cf127a 0x3acc1b48add049e 0x354417f899b132e 0x1aa41688392930b) (w 0x290c2768985067a 0x27041598a931312 0x894291841d0b9a 0xaec75546a9893e)) (q (w 0x266c4cb8eb30892 0x26166a882ff1c02 0x26142a8c5511d81 0x17f427689890d52) (w 0x1aa66d582251486 0x1e9476b81cf168d 0x23024c2c89d10f2 0x3b1445f49d19bda))) (q (q (w 0x37e46fd49f79182 0x124e2fe849315ba 0x220415d81cf1729 0x124c46c87af0892) (w 0x22b2249cd7d13ee 0x354417f45398a72 0x154429c849313ef 0x18f42618af1130a)) (q (w 0x17f42768a430d52 0x127c291841d076a 0x9ac2ce4225844a 0x14e62eb8ed08927) (w 0x1caa2a8c5a51429 0x112445a46858d0a 0xfbc52e46a99136 0x25ac7668eae8e57)))) (q (q (q (w 0xcd40e083990db2 0x38fc3e984ed1366 0x33a447487b71112 0x89446b84bb097a) (w 0x6f453b8ab6866b 0x26161128dac8fa7 0x11f253bc8d715e1 0x1c141938117092a)) (q (w 0x12c433c885d01ee 0x296c47783bb002e 0x135423c8a7711c6 0x3abc1f7813b0272) (w 0x226441285fd11ba 0x1c7434988bb1156 0x14cc389896b1342 0x13b426187b7039e))) (q (q (w 0x28bc44489851486 0xcd411288d7118e 0xcd61b38d94844b 0x36ac6d786b31d65) (w 0x2ddc6d7449592d6 0x7246d746b3932e 0x2dc2412c99b132e 0x8362a9820d0aaa)) (q (w 0x266a2aacecb117d 0x38046d78eb30a9e 0x4b41b386c68a9f 0x1f24688824f130b) (w 0x6bc3f34a77917e 0x2a3e6ee887d0f92 0xaba5a3ce6112c5 0xb4423642af85a2))))) (q (q (q (q (w 0x2ca456b8a1896ef 0x11045088e7d163e 0xfbc6588edd0e16 0x4dc27689971d66) (w 0x108c59b85249433 0x2eea56bcae10a8e 0x155c5704bbb875a 0x38a4725887c9acf)) (q (w 0x26246f589629ae7 0x35f64cd8eb31b5e 0x25f26cacd1b0685 0x2f4c3e24ddd8972) (w 0x1c7447f86b28f8b 0xacc547899b0a66 0x13b476985d11382 0x1ace19e8981145e))) (q (q (w 0x21e253bca7710f9 0x12543894dd39ba6 0x125641289890a66 0x1acc17f84ed14ee) (w 0xcf411289811bba 0x26046ee8ad71b56 0x266a359c225067a 0x8943598a778a3a)) (q (w 0x262450c89629bd7 0x15aa50cced30ba2 0xf6c59482b30d2a 0x28bc58f89c107ce) (w 0x173412783ef041a 0x286417f8eb31312 0x1a5635982251bd6 0x28662e588f715b1)))) (q (q (q (w 0x36aa6f5c9cd1975 0x1acc2908a190d2a 0x26046ee4695844a 0xcf4112899b0d67) (w 0x236415d8bd29303 0x220a6f6c8810f96 0x12544c0492d925a 0xcf411286b309da)) (q (w 0xcf411286b315ae 0x1ace1128a77092b 0x19c410a81f10b21 0x1bbc09d81390e36) (w 0x2c6c658839f002e 0x26844b589cd11de 0x112452d85310e26 0x3acc4c48e0107de))) (q (q (w 0x17f427684d1079e 0x122c1764139893e 0x154c2ac89bb0c22 0xcf409c89090426) (w 0x1254290851d0d2a 0x134209cc6b3044a 0x84e24f813b969e 0x4e41098d671211)) (q (w 0x89424a85210a3a 0x2d8c1ce41399b56 0x3544547874a8427 0x4b4363824f05fe) (w 0x12ec45f87c91a22 0x107438644958986 0x12ec24f85250846 0x36dc1a246958272)))))) (q (q (q (q (q (w 0x1c74389868115ba 0x11246fd46b3849e 0x1bbe29985311ba6 0x135a359c6b31bd9) (w 0x1a0468d8d9515d2 0x3544389896b0e3a 0x1a5437786b305fe 0x30fc1b084950986)) (q (w 0x4e425d8621093e 0x210a24ac4ed044a 0xc9c4264695825a 0x14cc38e88ff164e) (w 0x30fc1b084ed10f6 0x70c1128621093e 0x22b426187a70f8e 0x125609c84bb092a))) (q (q (w 0x135443f8d430e1d 0x11e419083ef06c2 0x26fc46487ad1322 0x22f445888a11376) (w 0x8942768495163e 0x4e425f84c30976 0xaec0e78a46892b 0x89456b84948d67)) (q (w 0x21fa377c1390976 0x175c1b082ff0d66 0x23dc3d689911d4e 0x148458f8a19117a) (w 0x130c25f84950dde 0x89424f81390976 0x3534759413989da 0x258c1cd81290db2)))) (q (q (q (w 0x3702112c9891b5e 0x89424acb9b0c6e 0x173440282b3132e 0x7043ca422589da) (w 0x8940d5853b1b5e 0x12f42958df717a2 0x8962938139093e 0x273455c85430e55)) (q (w 0x3a84341876308f2 0x1f0442f886f06ee 0x1ace431886d10ea 0x36ba377c38d1315) (w 0x36b47598e011d3e 0x2d8c1cc86db0eca 0x12544cb471b932e 0x89429584ed0e36))) (q (q (w 0x5543b844958a4e 0xe3c0e081c508b2 0x39545228e9682ab 0x6240aa87930e9e) (w 0x1a0c3d74155871e 0x1e474b8e9b0f6e 0x44425881a508f2 0x30d41c78155079a)) (q (w 0x1e540e087b88a57 0x265c29d852b0e37 0x69403c8e908a57 0x30d41c781550222) (w 0x1fca3a5c99702ab 0x1d2c4cb853b1826 0x14ec38d452b8a56 0x14ac76141ab8356))))) (q (q (q (q (w 0x149c297853d092a 0x13b409c82250d66 0x12566bf88aa844b 0x12cc29384bd0449) (w 0x8966d58ecd0a4e 0x187a295c5d11815 0x220c3be83ef089a 0x1b6229dca1d1102)) (q (w 0x34ba29ec06b1912 0x12ec11246b392ce 0xfbc66342258a4e 0x148c1da8af08a4f) (w 0x1c6e573849f09a2 0x96617382590f75 0x1ada173c44b1579 0x14cc4cd46b796ca))) (q (q (w 0xee4295886a8e97 0x14ae28b851b16d6 0x32c401e80650199 0x26844b5843109aa) (w 0xfbc22585350e26 0x21cc4028b7c80cb 0x1dec16888450c6e 0x13b476987dd05ce)) (q (w 0x14ac433886b0b9a 0x3a4a066c86d07de 0x7443ee877b0722 0x219c0668e4d037a) (w 0x894295886310be 0x1943ba40cd8272 0x1963f587e10faa 0x36a417383ef1d65)))) (q (q (q (w 0xb9e4cd898900ca 0xe341ad825906b1 0x59427682e684b3 0x4e4112852b1da6) (w 0xb9c73e8af085cf 0x89429585cd1c36 0x87c03d42e78272 0x51c0fc8b0480f7)) (q (w 0x184a3a7c38d0296 0x16541a781f90916 0x16561c6821b1802 0x336c6388b4d1a2d) (w 0x13b42a48595104e 0x1adc1bf837b06c2 0x328c3e3c38d0e9e 0x1d3c35b837f0b8e))) (q (q (w 0x173417382d100f6 0x3341c681390a56 0x71c68b42e7844a 0x328c2a4859518d6) (w 0x1adc1bd837f0b8e 0x24dc168807b0e9e 0x3341c68ed305ce 0x4e4112852b0b9a)) (q (w 0x386c5788daa819b 0xd8456d41c79162 0x1ec3a787c70d6e 0x3b4c75f81c705a2) (w 0x2194456887b071a 0x13b429580cd1176 0x3362e682250272 0x146c5b5820d0771)))))))))) (q (q (q (q (q (q (w 0x1e220e3c5cd0a2e 0xb9e6b7818d1c22 0x21e444085270ef9 0x14ae09c8df68a4f) (w 0x14ac2caca2f15e1 0x205a295c13910d6 0x1bb41de45c79272 0x2f1c07d8445077b)) (q (w 0x84c6c58431086a 0x1c4c47f86a31342 0x1cc3ce85330e3a 0x2c52376c8510ff2) (w 0x26846c5843501ee 0x1c7438984790d46 0x3acc1f7853317e6 0x258c27682ff00e6))) (q (q (w 0x71c5e8899b1312 0x14ae11280cd0a56 0x130c291841d0e35 0x71c295871b893e) (w 0x36aa295c0cd044a 0x14ae29588b10b2a 0x258a2cac1c71335 0x2f445a3474f837a)) (q (w 0x14ac09c8df70b2a 0x71c38d8225019a 0x2fca066c225019a 0xe3c4eb41c788f2) (w 0x15c40fa452b8286 0x28443b1872b0c9e 0xdd4385896b138a 0x16941f7868309aa)))) (q (q (q (w 0x112458e873683eb 0x15c473d872a8ae3 0x7d423c8ce910ce 0x21d442f886f10e6) (w 0x13b4435886310da 0x23340fa88d48ae3 0x33a20fac8c910fe 0x7d467445958aa6)) (q (w 0x11e427689891b5a 0x7d628b85951572 0x15c228bc14703f9 0xfbc5ba45958dde) (w 0x1cc327ceb31c02 0x266c4cb874f12c6 0x127c268852b1312 0x7d4573859505fe))) (q (q (w 0x4e411280cd0ae2 0x15c622488d883eb 0x1cfc23a83951445 0x112439b89cd12ae) (w 0xfc6a6873e872b 0x1aec5de82551446 0x29742c782150e4e 0x11241ba8371072a)) (q (w 0x219c1f787690b4a 0x21a443a885f10de 0xa443fe886310da 0x277c50f42558bb6) (w 0x231c45f88c10e56 0x12ec377825486eb 0x163212ac4ed0bfa 0x163645588a31936))))) (q (q (q (q (w 0x3612173c2e700c9 0x15b22cac5db0436 0x1a0e2ed83cd043e 0x24e40a381f906ad) (w 0xe345b286b70d77 0x1c6e2ed8cbe8d6f 0x7d4066813904a9 0x11241ca866e84ab)) (q (w 0x219c17f872b0576 0x21b443a885f10de 0x2d2c624472790c6 0x212c3d281cf0e9f) (w 0x1f1e44e8879114a 0x1a8439587311251 0x231c45f887d1182 0x236462487ae8e63))) (q (q (w 0x273466f888110aa 0x14cc38e871311fe 0x129c12481a90e62 0x150c0fe814b06b6) (w 0x1f540a38bf48fab 0x145e0a58516828f 0x10d421983ef0ae1 0x1fb464e8d9a8ae3)) (q (w 0x15c40398c610fe6 0x1cc429987131342 0x129c25881a90776 0xa5a3eac7c70226) (w 0x2acc398857112c2 0x293c1dd8a1d126e 0x82411080390ad6 0x1914124826d04fa)))) (q (q (q (w 0xbac04e861306ba 0xe3c28b87d50016 0xbfc3e381470cd2 0x2a7c2a184bb09da) (w 0x154c5be84250986 0x2acc1738730813b 0x4940b680b7126e 0x1fb20a3c16509da)) (q (w 0x362c3f987eb0e56 0x1c7438986a3139a 0x129c0d487310a66 0x7417f87c7028e) (w 0x2c5c25880f70222 0x109404e8007079a 0x2a7c2618b7d145e 0x150c393855315ce))) (q (q (w 0x8940fa84bb04aa 0x762768139019a 0x215446c8edb0f5d 0x1cd445f87eb013b) (w 0x22fc2aa8532828f 0x9b64e888c682db 0x162c1368e490a65 0x2844389816d07de)) (q (w 0x50c26b870b12d6 0x9240a3416d824a 0x5b41ac835d071e 0x183417f84c30f8e) (w 0x150c393801d08f2 0x8940fa84bb04aa 0x762768139019a 0x276658809d1cf1)))))) (q (q (q (q (w 0xe3c0d08c8d1871 0x31fc6978e09039e 0xaec3b6866f11fe 0x228c45288311c1e) (w 0x51e44e88ab10f2 0xfbc18b83971101 0x268414c84311a3a 0x1c7438988ff0d8a)) (q (w 0x323450e8c7f0a62 0x30d40d181fd00c2 0x337c5a488dc82db 0xd7c30982490c2e) (w 0xb9e2998713139a 0x12c403083bb0ae1 0x24e41a78113009e 0x26841b082e705d6))) (q (q (w 0x2362173c5330e26 0x2fcc1f788811a5e 0x1c7447f82e708f2 0x150c0b68e490a66) (w 0x34bc471416d86c2 0x8d42b542e79112 0x184c32484a9069f 0x23fc1738b490c2e)) (q (w 0xd2472485330e3a 0x15f41b08669071e 0x1f1c1ba816d0986 0x5d41b084070986) (w 0x33ac17f817902f6 0x1c9c00e837f06f6 0x33411284bb0a86 0x9540fa84ed0272)))) (w 0x2db 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787850139144829966806031745038),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,50180385215554181418736295569766285346),(13,70427603630808318149271692),(14,5111768929709849906328957397467227),(36,133605361016971),(46,76472675437228434505547921),(50,318530550611822324992321901941454901854236),(61,8781505959783715446919),(62,114363102011527),(73,589322330480304826479157575814),(76,927837191354318991),(77,132505044336841),(78,3858355629302139348732740801743244960196845594),(102,76171292838837628738158798),(104,4462655056809904600462088117354636),(105,8117414157133615882380),(113,116010960453811),(129,14462490561363849658374),(130,716156463526002742),(151,117570471193471488694116358),(153,13577366650333239771184),(156,1094496220117319739),(157,9150679564477039018136),(158,85771571437601),(163,23021327195927062637004820368747772562496811548732),(170,557129540864162369318439886881),(175,7490215850328657715346),(176,547230857360093051491351511196),(177,981886983818403975),(182,5111768929709849906328957397024859),(213,86871888822305),(216,6899798441129268748321),(227,7784962898852928110624),(242,1026944424863801489),(249,2312459641490674747247342876098591),(250,623996742166819349204303462491),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(255,13578425000094364835885),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(262,15973785774),(264,1071985919299895470),(265,11807033183448947097632),(266,23757471843),(268,1324087979945549830),(272,95668787273862),(274,9298253509369731334300),(276,1621361843598065703),(283,86869069873182),(291,8560118009301033877543),(298,623995230677444889145834332251),(299,10994736874783114616842),(300,73450656103665879947215002),(301,911200039874801256040938201118),(304,1085497818096672980),(309,837765199746654346),(310,9298240005718076661856),(311,589330187870888980417432633482),(312,1053944579064422538),(320,1695934),(321,1067478468093370536),(326,76171182140358783877128334),(327,8707655931444491026493),(336,11879637135),(343,72846562137740641131700366),(344,62568921716022425183928454),(356,2271877479334687806636249575604240),(357,8781492448434943303822),(365,131953275027600),(366,1026944424327389391),(367,1080963428250878096),(369,11585118260682304167978),(370,11289920813158069854226),(371,96723363809115567907266592),(374,102266662445202),(375,133053390684339),(376,133052988022930),(379,1414224295265525810),(381,114859759342597481028821024),(383,1425454),(386,66497856869826268782346380),(392,76473265944723920562520220),(404,96723215802784978410266656),(405,136349642915897),(409,67132504457827065467285634022837059613),(410,195614173428586314130256011281),(412,16711983256),(415,109411771653769707727052827),(423,1071984267952070825),(437,981834200615673881),(441,8892357563211104788625),(442,41875550224953368244822292220655296572),(444,2515266397298923014271456770277404),(458,7362824205291480153206371719323709),(469,14942313105852063088706),(478,213859844022278),(494,130857051955366),(495,62871485144761566481203340),(497,1117024664621293736),(498,435805674616520401644369838214),(501,128103306305670),(504,20771479611373918284407259527203119136),(511,34155991763780352463994912),(515,1053963823470985419),(517,8634067138824709456076),(547,15052907999152285294598),(551,1288112508703596570),(556,684627416971264024),(557,7711175889568714145814),(558,1026937277300465809),(562,1026944424327389329),(564,75264524628598619060306077),(565,9335151509361906786461),(566,132504641470609),(568,1008923428546789520),(569,1080987069898670224),(570,12987016787981905813536),(571,125359158288584),(574,1522279351851835410),(585,589330793994077818007768629386),(586,9298086840439994327101),(589,8412701700842472407194),(590,133605831123122),(594,9335115476167445512380),(595,465519862336850895076083253388),(610,9187564041576979857568),(612,1121530463943221474),(613,9335174022963675136160),(615,16175161534),(622,139104933011691),(624,1094495670428213395),(638,1094495670428459155),(639,7010550965916021244049),(641,1026944424931451080),(644,8412728727934975844506),(645,1139536064883155144),(646,1026942225773822109),(650,76473524289237686672859340),(659,4746593922075585044735062975045664),(660,1585329197751205905),(661,102815008792729),(668,15772016799),(669,594281946330502151987746168874),(670,11843170026727397515281),(674,16242262243),(676,136355885326525),(677,279806791223248854756226211866),(679,5030631863654896539083273448939552),(680,896306371543924372040243961903),(682,1053965468308422689),(696,827016490425324027076103684110),(697,1621361843598065704),(701,8302021236950171861131),(703,9187564047073665196177),(705,1117024664621220008),(710,896344759624742151614636867626),(713,4169432588349073522705),(714,136902486646953),(725,13429788193594314162220),(731,1058458625931436205),(734,1085492868750647441),(736,7490233865826880069771),(737,1094495116645810315),(738,1080994218401956011),(739,601709588263747286215490093190),(740,76171182144862937689718954),(761,132507124932784),(765,5903674262249538740366),(780,73753441168058981459280019),(782,1071980970021085319),(783,24181431311148993462222865),(789,15772139695),(790,76473745650166568704188588),(791,9335169527061703000269),(792,138554908754100),(793,9298276039463032750258),(797,213863065600054),(800,911220587444230069240163860512),(807,614090803668238619793454006286),(818,1139544860908814445),(819,114363102257291),(822,14351864145614343323654),(823,37783101309053563100954672),(824,14499438098204019736582),(825,15771877406),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3023169),(831,3514655),(832,3547451),(833,15168036999),(834,2957581),(835,3318029),(836,3547409),(837,37783396411922195417628704),(838,2351385),(839,3449113),(840,3514649),(841,3547417),(842,1022612225890252600466699935773),(843,3547421),(844,3383583),(848,123151745294393),(849,3547423),(850,14499591230488700059682),(851,2150183021712667094620374800023562),(852,8855419053355559501905),(853,219910379552822),(854,215512333041718),(855,716152614697943104),(856,3186983),(857,14056927926662726017056),(858,3350823),(859,8965964399368870273158),(861,601696290005944539653948391558),(862,19647110820272602746191886),(864,3481903),(866,3547439),(867,27808651491857247890653210),(868,3186995),(870,1094498968359354514),(871,37781330205429361757511722),(873,1418702609883824188),(874,14020088509750865256508),(875,80273610948675),(881,34155991687204313848217632),(882,3187043),(883,2028448957264014187361744988487686),(884,626472622208501129055070486728),(885,123315045737123898500644930),(886,2765499312415640826328749443280285721201737759),(887,1532079),(888,3318087),(889,9298276039463033086162),(890,1139543211507310793),(891,309519165923712745178675937294),(893,3481935),(894,3514703),(896,15975173134797290864663),(897,3318099),(899,12802603372845937917984),(900,19647258425742143007178777),(902,136905372827856),(904,80273610948709),(908,34156139369260889183739936),(909,136904365695145),(911,3252579),(912,5829828728713110102049),(913,1089996466230231208),(915,343044507442818025305902130698882233622586),(919,36271648728982117673140258),(921,3416427),(926,1080944184179867760),(928,8781587041617827709063),(929,13614206068893428342816),(930,1103486374861250730),(931,1117024664956977350),(933,1585403423309398048),(934,136905506963669),(935,279803768724115270662749421593),(936,224308426063926),(937,1116972981198831736),(938,436892596644823057),(939,125358487208136),(940,3449209),(941,7785386285052227575946),(943,1139544861982884049),(944,2974031),(946,3416445),(947,27808651491856696322809878),(948,4827523004835021350212966113992764),(949,96718234826095206831693841),(951,10551893412126692425745),(953,702640711069343775),(955,596759038582136555363808968904),(972,15101141145),(989,1026919683100868776),(990,133055538421906),(994,510078447871619864547312492592),(995,72543814246047864658182191),(1001,29319845736432572427624479),(1003,11806208973589243494429),(1004,129203220398110),(1012,1089990970483851399),(1018,76473745654672369502519501),(1019,11806208971389683367961),(1021,80273610948662),(1023,837749804301860922),(1024,80273610948672),(1026,1085498366912733360),(1028,927821796849270862),(1030,981864992377716826),(1031,1008886590141939808),(1032,1053937981860438171),(1033,7822338331537795268742),(1034,91282681075957737871237134),(1035,70729171052474814881284234),(1037,2398328957001978265617),(1039,34156139261156903793066016),(1041,133605831188693),(1042,136354475507745),(1045,24181431293125797785845777),(1046,111225787599529900205940815),(1050,4169450602747650113553),(1051,1094495119531794579),(1052,4169432588351288246304),(1053,13892804755),(1054,1630397080600928354),(1141,8264925050529462878257),(1142,95667176218673),(1143,12322934001327489499206),(1144,125358554357963),(1145,11142049619144025038865),(1146,2629919),(1148,71939794188743398680805580),(1149,1292568831210160160),(1150,10551947470165694996502),(1151,3547457),(1152,3579028674007729045536),(1153,1292568830941724704),(1154,8264979067335235330075),(1155,133606435258566),(1156,15302492313),(1157,3383599),(1158,1585320400517603359),(1159,2892063),(1160,1589788262728384526),(1161,3383611),(1162,8855148803293056737310),(1163,74962367014719950161510598),(1164,1445681871819456526),(1165,115460399235239),(1166,74962256325244460224544966),(1167,8781677116362912743566),(1168,1139543212648267957),(1169,8412670174545636294795),(1170,1058448728514674830),(1171,37783101309046414865981457),(1172,11806425149669892284448),(1173,8855419025868775497821),(1174,1080949679992578107),(1175,1585329197751148561),(1176,10551947470165694996494),(1177,86441775180659589822799886),(1178,11142315338119512449038),(1179,123155906691105),(1180,1094477525801844870),(1181,282280554095039643588122443794),(1182,11806479192865622130736),(1183,109962371203209),(1184,10551974489564368805902),(1185,1071985919098724522),(1186,309504657079788838461712367642),(1187,1139543212648366288),(1188,14508844000472858901004302),(1189,125358218330254),(1190,927828388281180175),(1191,1139547611231568050),(1192,19647258394216945615552526),(1193,106692315775975039995224123),(1194,1013414380434563214),(1195,3514721),(1196,2892097),(1197,1445708812874547232),(1198,240187873598638336204790276113),(1199,3579028681705249832974),(1201,16644292638),(1202,1292586425543950368),(1203,3121473),(1204,1589806406616612896),(1205,3383643),(1206,2892123),(1207,855771350710730887),(1208,3416379),(1209,309504657042854804172140847118),(1210,309519165923766794971609792538),(1211,1134987379708313724),(1212,6862904954082770862138),(1213,13960339658),(1214,1139536065151606984),(1215,1139531116141191322),(1217,7010483411371519254667),(1218,27808651491859996669722653),(1219,16980418780),(1220,16644685902),(1221,1556655),(1222,9335079442422691348680),(1223,14315123807345938333762),(1224,16980418748),(1225,7010550965365929853067),(1226,1062978718233223343),(1227,2031680),(1228,136354475016247),(1229,16644833376),(1230,1139547611231699122),(1231,133606502391978),(1232,3383631),(1233,2892111),(1234,3416411),(1235,8781699622264273969294),(1236,2744607),(1237,851278747542053002),(1238,9335137981519990489233),(1239,132504440135849),(1240,990912328639307915),(1241,1134992872366907451),(1242,19647110820264355939139598),(1243,16643940406),(1244,66196252509633430609363084),(1245,16309330130),(1246,1085481872224755879),(1248,1085498366912757936),(1249,72544330835976965502140558),(1250,3481969),(1251,1135030266030686301),(1252,1071985917487980717),(1253,589316889133349286899535134854),(1254,3383659),(1255,114363101986951),(1257,11806208971939372072977),(1258,589330188904001239532652576906),(1259,855771350912155801),(1260,267427390867211971266286649376),(1261,16644513965),(1262,8634062630277010899082),(1264,76171219038350535755694252),(1265,19647258443769736931311642),(1266,123709823721632),(1267,2028404384168011861222355525255174),(1268,2170465435547780508135207559380998),(1269,14056981969858187427872),(1270,8080390061846948790336),(1271,19647258394225192691040270),(1272,8265127720761850642528),(1273,1441255788969918496),(1274,1116976274834137143),(1275,1302574),(1276,1445688469694529562),(1277,9150422825756194070571),(1278,837705268711596057),(1279,990912328639144095),(1280,1085492868750647503),(1281,7637807818416556523655),(1282,1071985919098314891),(1283,1008875042450677789),(1284,1711498158918238268),(1285,1071985919098216587),(1286,1139543212648317098),(1287,120960977428627),(1288,3481963),(1289,139104060407989),(1290,109411771653779054783848495),(1291,139102985756733),(1293,1080959577744744497),(1294,131951059410991),(1295,14020088508102268911676),(1296,133605361270938),(1297,13577366650333239574576),(1298,13893189774),(1299,139104060407869),(1300,702630265642000443),(1301,14094229639),(1302,1026942225169875094),(1303,15302631633),(1304,1053962173532463308),(1305,134705476894920),(1306,15302664396),(1307,115462613680263),(1308,1013430876397363357),(1309,136904500322508),(1310,125358554316999),(1311,76171514199768713148514478),(1312,16980476117),(1313,76171292811810533415796942),(1315,3579082717203525926944),(1316,1139539913039519898),(1317,24181431311140196295327758),(1318,14094508182),(1319,8154384215269987958920),(1320,157786428899360),(1321,120410617782426),(1322,134156727967954),(1323,139104597278893),(1324,11806479192865420607517),(1325,4169401060405050687502),(1326,13356005721448725102666),(1327,1121528814340014256),(1328,125359426732185),(1329,104576031414278396255133725),(1330,623994626362167588914137374928),(1331,1292595221972508704),(1332,3579028655864109285390),(1333,23879015370781403396653070),(1334,10551803339584254976022),(1335,1585329197751197713),(1336,14094557334),(1337,12765709902292852490266),(1338,1071971074416271499),(1340,3579082731498653351962),(1341,9335124487216131956941),(1342,7010550965365862744209),(1343,3579028681705518579744),(1344,3579028655864109285398),(1345,13577312604388730871887),(1346,1139547611231715547),(1347,9150512881256066572303),(1348,37782510941170765541015584),(1349,97318457368710),(1350,76171219038350535755956427),(1351,123155906789409),(1352,842261101920075918),(1353,1974462),(1354,10551785325185745502233),(1355,136905372590285),(1356,1589788262728417302),(1357,563003284097794077),(1358,13577366650333239771216),(1359,1121529911972421813),(1360,716158662817660982),(1361,71939720325196013834436806),(1362,1058460275534569670),(1363,111225344855148633803726895),(1364,1562802403186180128),(1365,76171219038350535755956428),(1366,1139547611231781084),(1367,7637807833259963555985),(1368,601710798259491569019621884043),(1369,927828394320977935),(1370,1058469622188753101),(1371,12765561280205473407007),(1372,9298276039463033012434),(1373,29319845686895725909377038),(1375,3579082724901046706193),(1376,3514715),(1377,986403780672577675),(1378,846779545021571226),(1379,1139544312227045589),(1380,626472924476876542457211945160),(1381,9335151508814030446797),(1382,1292583126337929242),(1383,9335151511563212128460),(1384,123617277192009961460531234),(1385,4612172457219889520669),(1386,309517351944682983435171766286),(1387,626471110792922650292006797468),(1388,1139543212648333516),(1389,616566981956874076480680198176),(1391,123708816728209),(1392,8966180598542350631118),(1393,1441249191900184608),(1394,3579082717203525926941),(1395,1135030266232520905),(1397,130855172120615),(1398,24181431311140196295327761),(1399,34155069322960886986653713),(1400,76171514199766513722564816),(1401,37783101309053012942479389),(1402,133605428519114),(1403,76473450412175104293585040),(1404,14094090375),(1405,34156139261164601313984526),(1406,1085498366040080493),(1407,19647258430245742634549270),(1408,1139544860908806301),(1409,6936818041062713122950),(1411,626470506440742849764356899020),(1412,855771900802113671),(1413,1925310),(1414,136905507037385),(1415,15237573604870793191453),(1416,1139543210836172973),(1417,544757697290793403921059741836),(1419,14094033031),(1420,8781713157805590683853),(1421,12323893258702270578760),(1423,1139536064882999453),(1424,1071985368806056137),(1425,2744641),(1426,10067009607),(1427,11806353092076122865689),(1428,16175087817),(1429,711652314142883979),(1430,133606837936329),(1431,76171477315286115313942738),(1432,1139539913106628796),(1433,1080977166776803382),(1434,133606502392010),(1435,139104530219221),(1436,16309305557),(1437,1094500068944871624),(1438,130857454608550),(1439,1139544311555596466),(1440,1085496717980950733),(1441,563003284097728541),(1442,62871706699349633019265160),(1444,4612208489316651335712),(1446,37783396411922745173442592),(1447,16309379273),(1448,1071970520297775179),(1449,1094495119531548811),(1450,1860098251903590414),(1451,1139539913039519931),(1452,8080534194079870984347),(1453,3579082717203458818077),(1454,1135043461982617789),(1455,4464548965583463874585),(1456,29319845686869884500394006),(1457,136349642924089),(1459,8892357587952867737753),(1460,1085492869623152800),(1462,114857140170669537115316284),(1463,37782916796570231252451357),(1464,1071984269831028904),(1465,1139544862318362829),(1466,4169401053257889218574),(1467,132504641462417),(1468,21763284487978060213207046),(1469,1085496717980852429),(1470,16711975116),(1471,9335124487215729164461),(1472,626469599635666149152424321224),(1473,11806479192865622130720),(1474,11806479189566751637536),(1475,11806479192865622065184),(1476,1139547609687875765),(1477,130855172120675),(1478,1139540462862180509),(1479,1139539913106366621),(1480,797232803033186448),(1481,176478126473248),(1482,309514329630138468605683433504),(1483,133606435012778),(1484,7342241034486023798816),(1486,130306826453197),(1487,616566981956874076480680189984),(1488,73450582456301171074187318),(1489,138554640253129),(1490,1585329197751590944),(1491,15571108047),(1492,76473450448206100000374941),(1493,4827792907501651959242183459061898),(1494,8781677113610308010119),(1495,29689028747281),(1496,8412701696994047139994),(1497,309519165923712737481087778833),(1498,1071971074416402571),(1499,95668787273871),(1500,1058449279075877039),(1501,1008927827197239452),(1503,1288114707726852110),(1504,103916332540050),(1505,4169450606599229530144),(1506,11806479192865420779552),(1507,117269494144196338226946082),(1508,37781330205425513064038426),(1509,122407096840658888262115334),(1510,53329938096159),(1511,1026944424931295389),(1512,16174768287),(1513,3579078213603831447581),(1514,11806208973589042167833),(1515,122105197422654854925770786),(1516,98967590600758),(1517,133604555538579),(1518,53329938096153),(1519,5132004284292348697757275902886027),(1520,309514329630138468605683425297),(1521,16309379285),(1522,139102986346675),(1523,120960977551507),(1524,1071984269831037097),(1525,8301890604520210382990),(1526,1013412731167154318),(1527,936862535235526815),(1528,193528878342176),(1529,3579082731498653696032),(1530,8965973407118686109843),(1531,8117409665079062012051),(1532,139102986313901),(1533,932325396946477110),(1534,13577312602188029632529),(1535,1121529913046163637),(1536,855780697969082537),(1537,61057653761021002545733686),(1538,5866708692315268587574),(1539,10551947455322220896270),(1540,136904230830104),(1542,1071971074416189575),(1543,9335079442422691332250),(1544,1360178899908419598),(1546,34156102417216046910119953),(1547,1008868445380812817),(1548,616566986052623280678301663376),(1549,1026941125657837718),(1550,986392782670291086),(1551,19647258443765338347929626),(1552,8264857500385557954656),(1553,98416425255046),(1554,133605831172274),(1555,133605831172277),(1556,16616688737389691836617105506075492358),(1557,1094498968963334290),(1558,981872140075745370),(1559,1071980969417097350),(1560,981868288160776225),(1561,139104530112690),(1562,102815075917971),(1563,130855374209190),(1564,87421308977176),(1565,15168299174),(1566,124258706899078),(1567,76473561110659443088392348),(1568,42041784876348427154792627861454028955),(1569,8855274904080005603375),(1570,986391685037899935),(1571,1876175),(1572,96718234826095207838384153),(1573,1071982069801410702),(1574,130857454657702),(1575,11142189231282564939793),(1576,130857051480199),(1577,1139531115805270173),(1578,1121528814340161702),(1579,9335079445721964470471),(1580,1585335794820972573),(1581,160949132097932079029763121166),(1582,139103523446972),(1583,12322934001327489499150),(1584,927828388952268815),(1585,8080529691030267969695),(1586,788217906391621767),(1587,855780697969082510),(1588,71939793922951296743555089),(1590,166582521921568),(1591,125359426871515),(1592,98967590600768),(1593,846779545021571229),(1594,1094505567106941094),(1595,1094505567107219622),(1596,855771350643646599),(1597,9335124487216131694765),(1598,133056477839526),(1599,1080977169931051089),(1600,1135026963334570077),(1601,8264857502583775559738),(1602,16174882992),(1603,8265123232005697019962),(1605,1139543212648366256),(1606,855771350912082059),(1607,12322906976431257542726),(1608,12322906976431257542670),(1609,855771900802211987),(1610,9298086833846011830353),(1611,1094495116310208651),(1612,1139547611231781052),(1614,8855491084563197567006),(1615,990912328102027403),(1616,1058466873409249419),(1617,136905372827824),(1618,8892384605701536342192),(1619,1139547610761617589),(1620,10604142622),(1621,16241639454),(1622,132506722107568),(1623,8043492043707663343646),(1624,12765628834750780792858),(1625,11585037196439035723823),(1626,990912328639144093),(1627,1139544860908757149),(1628,9335174029561348661427),(1629,13355929156955920621615),(1630,9298140884736309698590),(1632,74962256311732560085754027),(1633,623994323983066660774645071931),(1634,981899631557959818),(1635,29319845682389375690997777),(1636,9187582061473114210472),(1637,309519165923789313519502458912),(1638,702614872478982169),(1639,9150666055327558205606),(1640,71939794188743396533059756),(1641,8966180598540001484974),(1642,1121523863249158325),(1643,8265069165717538734161),(1644,39549157734462502847207220093920559238),(1645,1116991675178483832),(1646,12765628834200420999194),(1647,13355924648408021327914),(1648,76171219038350535755956365),(1649,711653963477475462),(1650,37783211917454912755327005),(1651,1139543211641249949),(1652,125359426871453),(1653,124806650757288),(1654,1026919682631073959),(1655,9150566931049000927325),(1656,134156727894235),(1657,1012654900665982928595003260938),(1658,990912328102273181),(1659,1058466323049701515),(1660,8892186423675881398414),(1661,129758144315562),(1662,127555094233223),(1663,1058470170803429546),(1664,810742502202212376),(1665,1053941280395296874),(1666,1026919682631098536),(1667,927840490828922958),(1668,981870484633411611),(1669,86446239585456102966550542),(1670,1121528813534429352),(1671,1139547611231748280),(1672,8265123242997524987979),(1673,264946977058585753522872246294),(1674,1053944571010342955),(1676,702645114417979425),(1677,711654509138894875),(1678,100953939941839588544659470),(1679,1008893188151312417),(1680,24181431311148993462222862),(1681,1445714861195280458),(1682,1094500068474699926),(1683,133606300934298),(1684,279803768724178316658479456278),(1685,12322780866295170981919),(1686,1139544311555645621),(1687,11806425149670160719904),(1688,11806208974138932191257),(1689,23878388113937700028153887),(1690,8892353084352368083086),(1691,96723363782084074471358512),(1692,1080965627274182828),(1693,102266662445195),(1694,41210997079242090569428466103955603627),(1695,594274089419844137426158207116),(1696,6936696433977169379421),(1697,15975317252734481530905),(1698,136905574195384),(1699,12322861933837510909966),(1700,8892402629996791070865),(1701,1026944420635943057),(1703,16644874295),(1704,1433759),(1705,309514329630138465305336471574),(1706,264946977058585738679398146062),(1707,10588723865274101784601),(1708,12765583798204147130397),(1709,8781442908838840877191),(1710,11142189240628413808657),(1711,1139547611231649980),(1712,86742825904327642453377050),(1713,9298276025712023183453),(1714,1139544311153205436),(1716,1085497268340654256),(1717,1085491220019667089),(1718,8892402627797768069296),(1719,29319845682366284873023505),(1720,337598991677406690229001257338119525982234),(1721,123155504037921),(1722,1071985917487882413),(1723,132506990485649),(1724,86441553765684210439553055),(1725,1292601819042373664),(1726,614088989911065245573691695151),(1728,136904834940982),(1729,136905372442797),(1731,136905573728425),(1732,106393515834313753963528209),(1733,10551893420373096783894),(1734,9335061411529963667552),(1735,8855446014478036377647),(1736,13577884561539796041776),(1737,72539534110490820092493856),(1739,927820692370874383),(1740,13614206086488030568480),(1741,279807093454708262015361998880),(1742,91281500151093737711550502),(1743,104576695564622343550132250),(1744,9298140877039728304144),(1745,11843057419692470886414),(1746,8855419025868774957083),(1747,279803768724178326555694850080),(1749,16644784218),(1750,16913465468),(1751,16644276252),(1752,1585388571379499040),(1753,10551974491763392094230),(1754,8596691698436079353873),(1756,1059696320886729280101571313679),(1757,76167713706561583562072155),(1758,4868209160000081284176490628481160),(1759,1103507265045233832),(1761,66498483964537087903039633),(1762,76472675473257231524511897),(1763,9150639005139001606187),(1764,6510814431904284138174343830298638),(1765,195614173281016867888986054670),(1766,166029410197518),(1767,68916483177718935928864908),(1768,1080962878159519856),(1770,9298212975316300472413),(1771,5111711970866114490478215791067284),(1772,71939757263730053467406506),(1773,586850375942205011821372760096),(1774,139103523578077),(1775,981870487184056384),(1776,1139547611097333965),(1777,104576031436796394391986205),(1778,1139513520800653469),(1779,1049464069583937707),(1780,32342344752912628957028366),(1781,15237497052474294886447),(1783,74962256325243357222994054),(1785,8781587041621317828747),(1786,136351924568119),(1787,16644522042),(1789,1080947480969617441),(1790,83569393541151),(1791,711652310518341665),(1792,16644964464),(1793,9334903776195881705536),(1794,981883686357368922),(1795,9298086840441269624910),(1797,8043708236831480209423),(1798,76170370100764090078830625),(1799,940910601039015841510602686524),(1801,264946977058585738679398121486),(1802,626472924476817994559859818664),(1803,76473450479738993033724076),(1804,9298140900131283918875),(1806,1117015866649149592),(1807,8929151952371149709393),(1808,34155733428288629485338655),(1809,136355549823183),(1810,9298212957725321977899),(1811,8634067138824709456011),(1812,1008889889078911009),(1813,8781708649256550097035),(1814,9150593983438795243670),(1815,125358554341518),(1816,589331096188711303208523882694),(1817,7600743167640612773912),(1818,8043618171433854951451),(1819,111225787599529899735777297),(1820,940906974040123966614305194044),(1821,594281947880267333963476230187),(1822,554654567443053818895821488224),(1824,76171182144862932320731270),(1825,1062978719843737770),(1826,76170370064718250629636177),(1827,1414224295265525786),(1828,86871619936289),(1830,837753100084658209),(1831,1932106369059119136),(1832,4612208489316584226848),(1833,100949475383920686996774982),(1835,6899793937529641377825),(1836,36574175444396339576037408),(1837,106389641527147222668673053),(1838,932356186829086862),(1839,127558517047335),(1841,1139531116342124698),(1842,104580717454789893650120730),(1843,47153494035810483368894497),(1844,15975389310328519385120),(1845,9150427321111833264248),(1846,98416962232458),(1847,74962367019223544285446278),(1848,76473450479738993235148974),(1849,72846562308897770688823494),(1850,133605830647955),(1851,106394770294020092881502300),(1854,132507124932816),(1855,990912328303599755),(1856,1026944424797135051),(1857,34155991687204313848086545),(1858,14093967383),(1859,13355924648406880313391),(1860,76473524262212790373720271),(1861,14094557207),(1862,123709286875256),(1863,1053963823471001807),(1864,702645114417717281),(1866,8966171583096624423118),(1868,96723215838846761113485341),(1870,74962256325243355343700102),(1871,114852565058373786924490781),(1873,8855279415932480438384),(1874,6862837375893064073265),(1876,1661864000654606384),(1878,954879131560116373),(1880,264946674421302480245042307086),(1881,16644915306),(1882,12765561280206010277919),(1883,37782879758955350617096239),(1884,1585355586030764112),(1885,8892402629446767059117),(1886,184174707965984),(1887,981871586695659553),(1892,309517351981630540618521722909),(1895,16175194158),(1897,16174669983),(1898,309517351981630540618521763869),(1900,12323321316393806856271),(1902,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567231,get4 s2567231 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567231 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2acc03289510a4d 0x68c07b8a1d126e 0x2c5c2588a2f1a7e 0x51c40b83750c1a) (w 0xf3410e856b0cd2 0x15f417f816d000a 0x5ec1bf817919d6 0x741b0817506f6)) (q (w 0x13b42a185530e4e 0x12ec06681650272 0x7612a822503ea 0x16946cd84c31c99) (w 0x217c437886705fe 0x196431886d10ea 0x187a0b6c6b3143d 0x23043c283ef19ae))) (q (q (w 0xc84123417b917e 0x23fc362839d052a 0x5ec63f8eb90e3a 0x97429d8d050afa) (w 0x287401b89390492 0xd641ad81a905b6 0xe3c2958ac503aa 0x1aea01bc2ff0286)) (q (w 0x25a429342478296 0x91c2e342db8a6a 0xaec0398c5a86bb 0x230435087e70f52) (w 0x362a1afc87d109e 0x1fb43d8837581fa 0xc5c00a439790ae 0x34bc2a682f904f6)))) (q (q (q (w 0xaec1ff8da71b36 0x3b64440401583de 0x367410b80150ad2 0x1a8c4d083970892) (w 0x1c7438988ff0d8a 0x88c2be835f0a66 0x92412e81a91a0a 0x91c005835b094e)) (q (w 0xbfc3e38bff06ba 0x3af42b841ef8986 0x13c0d4806106be 0xd541a98939094e) (w 0xeec254861505d6 0xdc0f78669185e 0x130c5ff82ff0f8e 0x1ea40da835e806f))) (q (q (w 0x2720f7c87d0fce 0x7bc724853312da 0x2763e381250286 0x1840bd8c6d052d) (w 0xd6c50e81a70492 0x6a41c781d50222 0x34a418f8d1c82f7 0x85c2b4825b00e6)) (q (w 0xacc52742478892 0x31442b7801f1072 0xd6c33485650ada 0x11241238d9d0492) (w 0x1a8c4d089c5072e 0x1c7438987170d8a 0x5ec0f781eb0a66 0x1f1c04e84a70352))))) (q (q (q (q (w 0xdc00383cd05fe 0x10941da84bb09da 0x39da01bc4c317fe 0x1b0c3b289570ca6) (w 0x15a410b82990d7e 0x183c50e857d0c2e 0x12b42558c8d001a 0x68c0d085c700c2)) (q (w 0x27617f8bff071e 0xe5c6978a1f1101 0x23fc351876505ce 0x3924299871d0e2a) (w 0x130c17f809d03de 0x8742b4409d828e 0x2741e680090afa 0xd840ba837f02f2))) (q (q (w 0xed40328bff006e 0x95400e88230a46 0x13b40fa84bb15ce 0x33420382250272) (w 0x2a0c75f8d98803b 0x15ac12c856f0286 0x1adc1e6821f0b2a 0x20f201bc5db1162)) (q (w 0x1c6c4e682a90a86 0x38143b182b30436 0xdec1bf8e390cde 0x176c1c6803706c2) (w 0x22d422488b30b4a 0x3afc2958c30806f 0x22b401b88331b36 0x22d42d28dab0976)))) (q (q (q (w 0x22ec432887b1166 0x4e4276801d1136 0x134200ec0cd044a 0x98c0fc4037821a) (w 0x2761c7866a80cb 0x892066ca430039 0x33409c886b19d2 0xe34315801c819b)) (q (w 0x108c20b8994828f 0x3360a380cc82eb 0x742e9820d19d1 0x745218225019a) (w 0x73c1938da6803b 0x51e2e58eba819b 0x4e400e886b1bb9 0xd841938d4282f3))) (q (q (w 0x14cc61f879f0e3a 0x724276849f0986 0x217c42288670f82 0x14845be417b8c42) (w 0x746fb817b03df 0x4e609c817910d6 0x5e600e8d4f1bb9 0x740bc88531bb9)) (q (w 0x5ee16389b482f3 0x1a3c36e41f580d2 0x24e46198524844b 0xb4403d8263100a) (w 0xe34030878f19f2 0xfbc4208de9157e 0x35f46d7863712c6 0x1734276899b1d66)))))) (q (q (q (q (q (w 0x5e409c801d17a2 0x2c92123cdab1312 0x134453f8bf30216 0x20941f78449093e) (w 0x36ac4cd8eb31c02 0x5e45dd84ed1312 0x18dc45c4255848e 0x11d44b68de284b7)) (q (w 0x3acc7008daf12c6 0x2a3c4c4825b1336 0x5e4276824704aa 0x98c49c8c32848f) (w 0x2014156807b0a4a 0x1de441482d1071a 0x37a455f806100e6 0x13b42e68bd10fb6))) (q (q (w 0x21341f7884f0f7e 0xaec377882880f7 0x1c5c47f89c50c82 0x215c22484750e3a) (w 0x215442381c900f6 0x212c42d87bf109e 0x4e400e84ed048e 0x2d3c1dc407b82f2)) (q (w 0x2cdc28c855702f3 0x742a38ad715c2 0x1dd203dc07b048f 0x230212ac7b9038a) (w 0x1ed212dc7cd0392 0x1cc52889411212 0x2f444cd86370fe2 0x13b437782ff1312)))) (q (q (q (w 0xf9c72f829484bb 0x84c30586d91216 0x9242e28a1b0cbe 0x2b141ad835903aa) (w 0xe0c0a1838f0a56 0x98e37782ff0786 0x1fc415d8d331b4d 0x98c4cc863711c2)) (q (w 0x1484276898904ba 0xe0c4c88b1f0a3a 0x1bbc17f801d00f6 0x1304376425d8272) (w 0x1f6c2dd8bd905e6 0x2f446bb846d05aa 0x1de41c18991163e 0x213c37782ff198e))) (q (q (w 0x1f6a154c4ed0a3a 0xaa413188571c42 0x212c427885507de 0x1bbc17f825d109a) (w 0x264458f851d0a42 0x7403d81390706 0xe0c4c88b1f169e 0x97600e807b0272)) (q (w 0x98e46281bd0fe1 0xaa642781bd0fb5 0x6a463982630c6e 0x147409c838304ba) (w 0x1ee4cb801d00f6 0x1f9a12eccaf0fd5 0x22fc4608785182a 0x4e2156c8ad0f92))))) (q (q (q (q (w 0x2f4409c42e78dde 0xc7e03c820285e7 0x34e412080b900ea 0xd762ad8ceb1a1e) (w 0x12ac0d38bdf063d 0x26743078c410f76 0xdf419c81ed06ba 0xe3c3108c3f0702)) (q (w 0x291c16d887a863f 0xb6e50e8d1918fe 0x3444714853d13a5 0x21f4460878519ae) (w 0xc843e382db117e 0xbfc2ad835d1a1e 0x310425581a086bb 0xbcc18f835d0c1e))) (q (q (w 0x13b41c7866b0c32 0xe041be836105ce 0x109420e8621187e 0x12ec09c849f0a4a) (w 0xab2179c01d00f6 0x9043e380bf05b6 0xbfc2be8d0f1a72 0x33468042ad83d2)) (q (w 0x36345ec8dd11a0e 0xab41c0837d18e2 0x107421282f30e1a 0x14941b0865b0702) (w 0x4e4276849f187e 0x7403d84bb0c42 0x3852156c2e705fe 0x130c15642db99d6)))) (q (q (q (w 0x16042f842ad80f6 0x91c15642e78b96 0xe0c4c881ee848f 0x7409c807b048e) (w 0x1ee2b78bc2803b 0x239209cc77304a9 0x21620f7c6370c72 0x18c2123c1ef136e)) (q (w 0x9566518d450b76 0x1f02156c9871591 0x2194431886d1aaa 0xc7e034818e85e7) (w 0x2df21aec3f312f5 0x2df21afc97b08ae 0xbfa1bfc8d107e6 0x1b8c15982bb0556))) (q (q (w 0x165c2b7857511be 0x6d419384410a8a 0x1ecc21e856d0ad6 0x8c01488851956) (w 0xdfc3f48111021a 0xdfe1e385d903de 0x32ac3c680fd02f5 0x15146178bef0106)) (q (w 0x1840e7832711be 0x23c43d98a9707ea 0x130c5be88c31c5e 0x7bc46884bb096a) (w 0x22141bf83c70bb2 0x20e4575829886ff 0x1fbc048883f057a 0x1c7436286a31282))))))) (q (q (q (q (q (q (w 0x237c3c681cd125e 0x230c73987b308ae 0x12ec25a84c316fa 0xf1c2ec81ef11a2) (w 0x2894030897b0882 0x3724494437f86fe 0x1cc15d8d330576 0xc7418c89e2880f)) (q (w 0x135e6d1839c894f 0x29f228bc4c303dd 0x12ec0f745258722 0x17e420f8b7c8a4f) (w 0x15d415985319946 0x1cc46f89b50b9a 0x229c0f788d1080e 0x6d419380fd06fe))) (q (q (w 0x14c229dc5170f66 0x7bc468857505a2 0x32ac29d82ff0bb6 0x59c0c287ce8a63) (w 0x34c408b836101ce 0x49438e88ff0d26 0x28bc54085370842 0x3f40f788d116fa)) (q (w 0x145c3d981b5064e 0x1b844ab890c82cf 0x279a2a6c4490a7b 0x1b403782fd0186) (w 0x1a8c3498941022e 0x3f454085370e3a 0xb04162854d1a62 0xc9c40e8895119e)))) (q (q (q (w 0x112428b87b3036a 0xdfc45385271186 0x153429e839c8a9b 0x145c3d981b5064e) (w 0x229c29388c30892 0x32ac29888df06fe 0x15d40b385f88a63 0x7d44da88df0566)) (q (w 0x14c43c68e1f00d2 0x230c29d82ff0bb6 0x7bc19381b50a4e 0x32ac07e837f114e) (w 0x59e44285170f66 0x20fc4428b931891 0x59c28b87b31aa2 0xdfe1bf88a70892))) (q (q (w 0xdfc293c4bb1185 0x176c17f437f83de 0x149a29dc66b0a63 0x7bc1bf8885039e) (w 0x237a1bfc5170f66 0x2a322a6c37f1526 0x11fc4788b7d07f2 0x1f3c0a284e709d2)) (q (w 0x13b42798501116e 0x173446888e7173e 0x110448045718aea 0x165e64589470566) (w 0x8cc5be85b91945 0x23442cb85450ace 0x15c419385750b9a 0x21c428b87b3039e))))) (q (q (q (q (w 0x237c2a68885071e 0x17160f7816706fe 0x171468685970a89 0x21c419381cf0ae2) (w 0x15341c8838f110a 0x15d40b385170f66 0x149c0f7837f11be 0x118c6f0416783de)) (q (w 0x24c447a8b8283df 0x145e03089b486ff 0x10f2293c4011449 0x1cc219454d80ee) (w 0x110c27885348ae3 0x165e5338d8a8887 0x125e24b80c30dcd 0x8964948225022d))) (q (q (w 0xfc00c82271851 0x63414c8297018e 0xbe435186c5031e 0x17162e68a5e844f) (w 0x31c00c803f0cf1 0x362c0c68299052e 0x6603986991216 0x182e38682870b89)) (q (w 0x18360a181d50341 0x1cba30cc63b0ce9 0x1844a5461f8462 0xe74113839a8c57) (w 0x30c0c5422791fe 0x2162061c0f9022e 0x107c67d416782ce 0x5fc08f80be8c63)))) (q (q (q (w 0x5fa320c05f0c77 0x63a32dc0550282 0x16cc67d465f8d46 0x160e10585828d43) (w 0xe62359c3e90071 0x11244af46b7864e 0x2a9c1b086648d77 0x1c5c47f89c50736)) (q (w 0x112415d85370e3a 0x1b8e1bb8d2e8ccb 0x1a82373c2bb044d 0xaf447946a187ea) (w 0x1c9e0d987a08ddb 0x3760ad80dd13b9 0x1cae088810f1001 0x1022397cd971269))) (q (q (w 0x2466c4731882e 0xa8c3354735801a 0x1d8e62b8aa28547 0x10a2195cb630655) (w 0x1502020c041009a 0x32c23b6c1dd08ca 0x16b4205477389da 0xa4c17f478d8b72)) (q (w 0x4dc56689308f67 0x166420a88f88f9f 0x51c13f86628fab 0x1c220a3c5bb141a) (w 0xb1c2f345bb836a 0x1fa60948a948e13 0x33ea37bc3ef0ded 0x146c6e147ef8492)))))) (q (q (q (q (q (w 0x1e645e78b668a37 0x201627985328f33 0xc36323830d0675 0x63219dc3ef157d) (w 0x1b6449446479206 0x20761598646902f 0x32b2412c0ad1b9d 0x3a40bf48278af2)) (q (w 0xbce64382f29063 0x3352419c54f1b55 0xc5c14a43098612 0x20f647f86c5073a) (w 0x372a26bc31909ad 0x83c16c483f80e6 0x13ec0b648418416 0x1cc48c484386ee))) (q (q (w 0x2ee242cc2bb1252 0x14a2143c28b050e 0xaf414c86c312ae 0x21ae27984748d87) (w 0x21c60f284cd12f9 0x38da316c20f0c59 0x7843cc4885858e 0x2256150843c8f33)) (q (w 0xd5a453c0810879 0x1f6a1abc3591022 0x38ec6214359831e 0x45a408c2990536) (w 0x32c062818b0d1a 0xbf44f340c588fa 0x45c116801304ee 0x63c08c839d0186)))) (q (q (q (w 0x10f41ed84768187 0x57c27340cb8876 0x6bc3eb415f89c6 0xdf41c08dd0835f) (w 0x30e0618398845b 0x9de45a813710dd 0x319a17ecdfd10f9 0x2e9c51285ef009a)) (q (w 0x10ee1c880850cce 0xa52346ca070f91 0x19f455348b18576 0x198c13f859a8cfb) (w 0x100c1338cfe8b37 0x230e20a8b44916f 0x316a33ec67d1a5d 0x7842a048cd864e))) (q (q (w 0x50c1ad41e18a3a 0x262467c38f0706 0x273a04cc5bd1402 0x17545c048d18882) (w 0xb1c47d876e91bf 0x239e51789c091cb 0x1ea43f381b505f9 0x259c36a42fd9c92)) (q (w 0xaec51148f38736 0x240656f8a3a91ef 0x3152318c4150c61 0x73c71949038b9a) (w 0x254665e87e69233 0x25866c589a91a55 0x21e444d82bb11e5 0x23ce45288ab113a))))) (q (q (q (q (w 0x259e63f8cd71181 0x1ebc3db82bb0265 0x15c1f241338f62 0x9947214057800a) (w 0x25a6279833a87cb 0x231c44e8ed50f91 0x271c43388ad117e 0x17941ea861e92db)) (q (w 0x1796030891087ab 0x178e1e883d30bc5 0x10fe21f84150879 0x23c1e483f31cb9) (w 0x25f62e885f89223 0x11fe1d7847f181d 0x39ca2c0c58112f9 0x155c141497d8b9e))) (q (q (w 0x189c24286128507 0x24e2a68092890b 0x2a3a2a6ccbb11b1 0x6b43be45579cc6) (w 0x4e609c87c30fbe 0x6b644481bd118d 0x183a4c0c4b31d19 0x174c63b49878c42)) (q (w 0x14561d985149333 0x264a317c50f0c5d 0xe4427f49938722 0x18361c7860c89ff) (w 0x196a4d4c5cf1ad9 0x78c28d465b83aa 0x26fe2ed8be88a37 0x389a1dac3b51595)))) (q (q (q (w 0x13ec76449b19362 0x27461d689089383 0x233206ec00b01b9 0xa1c1f248cd836a) (w 0xf962f988e6850f 0x11fa02bc20900ad 0x39f453243b7876e 0x12964c884a488ff)) (q (w 0x552473c1bb1add 0x7c435341558352 0x24e00280928d4f 0x22c2320c1df0c81) (w 0xec44e84015802a 0x7d60dc81f48763 0x952458c5cb160d 0x2c558420f841e))) (q (q (w 0x27462e68a3e84ab 0x1da2151c5db0545 0x4dc000476989e6 0xae447d818c8003) (w 0xdf467548fb80ce 0x108c64c49df8702 0xf340fe49e38cc2 0x170c69284b102a6)) (q (w 0xf343a345c3890e 0x281e22e8c0c93cf 0xd361a6865909cd 0x196661e8c511c5d) (w 0xeae27c84f70755 0x1dca27bc01d0cb9 0x110435f8541134a 0x350227cceb1126a)))))))) (q (q (q (q (q (q (q (w 0x1afe26d84d5024a 0x1dce3c288eb189d 0x1124506c5a516dd 0x344409b8aec9433) (w 0x28fe3c2842b115a 0x5aa521ce4d10cd 0x2f943dd4115822a 0x17dc6f385f082d7)) (q (w 0x29164a185af0faa 0x293e3d380fd1099 0x60252fc4f31b59 0x18dc3ce4a659bae) (w 0x26fc11f8c0094cf 0x1e445ca8782847f 0x1f7a53bc77b0efa 0x1f943ee87f3172a))) (q (q (w 0x2a0e09b8cdc94fb 0x632558cd3b04d5 0x1852559cd0b1c6a 0x219a55ec48b05d6) (w 0x1f9c44e88bf147e 0x2afe023840e947f 0x256003800b0129 0x2852562cd1d1099)) (q (w 0x1eea564ccb3142e 0x26746af8aad0516 0x98e13188869597 0x230256bca451161) (w 0x21663f3889d10b2 0xfbc3b4839514b9 0x36b44c48eb309e6 0x266c4cb8e011b56)))) (q (q (q (w 0x357c1458aac872b 0x2ba618c8b8295bb 0x262475983ef0b15 0x317c66b4aeb9b56) (w 0x23343d44b058862 0x162c3b08430960f 0x2c561b485ba8ec3 0x1dd258ec4f50fa5)) (q (w 0x2c963ef87ed058e 0x2c1c4274a7d94fa 0x2d1641e8738960f 0x193e4cd864f1b55) (w 0x265a5a3c4f31155 0x2d2e38e88ff073a 0x21f25b2c0611281 0x18a44744b67962a))) (q (q (w 0x151c1ca4b6b8c4a 0x41c07243958a86 0x1f041bb887496df 0x18a465b4b819366) (w 0x2d1e5a3889a9727 0x23a443983690da9 0x60a36ac8871172 0x168245cc1df00be)) (q (w 0x27b2141c5990506 0x28bc3bb459982ae 0x7143c245a1893e 0x4f609e87c910fa) (w 0x1dde441844910f1 0x217a4f6c40516a5 0x11244374b539702 0x2d6e1598b5a9737))))) (q (q (q (q (w 0xb9a2c0c2cf0b01 0x189426442e78b5e 0x2f943ab86129777 0x127440947578c52) (w 0x1eec0048ceb001e 0x1c72004c757001a 0x1114375400d9cd2 0x19d2007c5330a6e)) (q (w 0x8ac32a82fb04f2 0x1a9a222c39b0732 0xd0c1a0803f04e6 0x28046f9809a8dd7) (w 0x28d204dc5cf077e 0x2794519475795be 0x12ec4b148138a3a 0x15d42e685a093cb))) (q (q (w 0x4a468d87c09467 0x1ed25decd0910ca 0x1e9a5efc8871a62 0x6e4472436b86d6) (w 0x2fa606a817e91cb 0x1c225f7cea90bcd 0x21c44624709889a 0x7140e487b50f1e)) (q (w 0x72600c8d50382 0x7543c74c0b9442 0x294c5be4c0d8fa2 0x19a42da859a981f) (w 0x328c20f85c48b37 0x304e2a38e748b6b 0x27e61b389f9035d 0x1b6228fc51f1ac9)))) (q (q (q (w 0x168c1ce82ff1bd6 0x150c159829f039e 0x236c46285f10ad6 0x15dc5948c8507c2) (w 0x2ea41e18b2d0972 0x1f44474866b0a3e 0xd8446a836706d2 0x72596c5cd110e)) (q (w 0x198c287841712f6 0x28c400e4c158b72 0x30a4243891a9853 0xa7c67586290cc2) (w 0x3214588856b137a 0x2b641e185771652 0x19ac62e8c150772 0x29122bbc9910b9a))) (q (q (w 0x17344e8891b9682 0x73c5a28cde9323 0x389442e88dd1156 0x290a56cc8bb0f6e) (w 0x1e8249ec39d127a 0x2c463c987a90392 0x125a5a0c1c10f91 0x1b4c1a243d787ae)) (q (w 0x1b4e5e78a38892f 0x349251cc639108d 0x31d25a2c87f0e56 0x325c5a24c158ba6) (w 0x16662438b170b32 0x30525a2c487162d 0x140a013c025004e 0x2c6445844cd899a)))))) (q (q (q (q (q (w 0x3432281c5cb0b5a 0x8ce4818ca30466 0x5c01e847b16f1 0x32442178cb109aa) (w 0x5e1f789a112d6 0x21fc3be87990e4d 0x1dc43c3879888f7 0x11ee23d81b50372)) (q (w 0x67a0bccbe302f1 0x60a084c0790212 0x2c02a80f3061e 0x1e1e09b84da8e4f) (w 0x1e664418a1d1445 0x19e15c8067044d 0x23f2458c62113c5 0x1d0247acb8311ea))) (q (q (w 0xacc14747418046 0x220a147c39d0732 0x278e43e877d0a52 0x20e24e4c9c90925) (w 0x295c1c44b198576 0x12f40d54b798cc2 0x2ed40274c29951e 0x1dc53a83f700b2)) (q (w 0x2ed62b7899880b3 0x2e9216fc20b05bd 0x172261fc92912b2 0x3ec19b4287850e) (w 0x24ec33b86cb0c6a 0x32417a82010d4a 0x1a44a5884a866f 0x94c19b897300c2)))) (q (q (q (w 0x21243fc885310a2 0xafe15f82c301ee 0x1dbc0c6862b1095 0xafc1a286d10cfe) (w 0xafe07b885306d2 0xcdc33883310205 0x6341a180630192 0x94c12686991226)) (q (w 0xafc1cd8bc90db2 0x21243fc885106d2 0x184429894a80c7 0x1a643b7818d1096) (w 0xe62064c0f70db2 0x18e1b480c900c6 0x91c2ba820f13c1 0x18f435640c98bfa))) (q (q (w 0x192c19085d10192 0x2c5c15541038b0a 0x121c4d887fb043e 0x162427684db109a) (w 0x216c31f86510ca6 0xb9406080cf0206 0x1b242e880c902ce 0xc8433a86a510ae)) (q (w 0xbd415982c3058e 0x2e1c1cc8249049a 0x1d9436c83450686 0x1a6c34c8971134a) (w 0x21443fc80630316 0x23ec17f864b0b0a 0x129c0c5406386d2 0x18e1b480631ac2))))) (q (q (q (q (w 0x326088810f0ea5 0x170c0a981591855 0x15241ad40cf9a4a 0x139c3668cf1071e) (w 0x3344cb4103890e 0xbfc47089811336 0x42c3da8d5117a2 0x22a427384ed14a6)) (q (w 0x55c24384eb0802 0x18dc46a80cf0192 0x221a107c63902ce 0x176c12a82b30426) (w 0x23fc4e6859113f6 0xfb4085871d0e26 0x40c2a1840511b6 0x6a4107810f0092))) (q (q (w 0x55c27580470346 0x235406780c9090e 0x93631b863902ce 0x93429989811335) (w 0x13b452981a30352 0x121c275804709ce 0x235406780c902ae 0x93631c81670c6e)) (q (w 0xe646248b2d1c01 0x18dc443863902ce 0x1f443ab878e84ab 0x73c0e081cb1336) (w 0x1ce447f82550557 0x371c443832b0b22 0x21cc126839105fe 0x236c0818543041e)))) (q (q (q (w 0x12427583ed080a 0x43c06487b502ae 0x59c24380cf0216 0x83e31b88d50c72) (w 0x93631b88d50555 0xaae0a08075033d 0xafe0748dc31211 0xaac46a81090ea6)) (q (w 0x182452b42c38216 0x16f448e82d9072a 0x17c10e80b5016e 0xec448484b1005e) (w 0x4fc3a983cd0062 0x235400e82c30336 0xaac25b83910cd2 0x7243e881d10f1e))) (q (q (w 0x42c10784bd1336 0x18dc443824d0f6a 0xb9631c81670352 0xb9419bc0811295) (w 0x12f44cd81d10f1e 0x235412687b50216 0x1b52126c637110e 0x1a543b289ad0c2e)) (q (w 0xaec38987151c02 0xd9c5e985330566 0xb0c6d7890909ea 0xe3c4398dab0336) (w 0x934443839105fe 0xcdc00e84bd1336 0x83c31b88d50216 0x21ca161c63902ce))))))) (q (q (q (q (q (q (w 0x28143a942e59ae2 0xd9c1728c130a8e 0x59c6d7816309ea 0x18dc4398dab0c72) (w 0x2e3416c4163824a 0x29e42de841f1ac6 0x11e410e80b5016e 0x2424258802f00be)) (q (w 0x4fc3a983cd0062 0x67c09281630556 0xcdc454801d0586 0xe3c3348dab11aa) (w 0x93431b88870722 0x266c31c8167096e 0xb0e107810b097a 0x151c5c78e1713cd))) (q (q (w 0x4fc46d8dad0ea6 0x58c7588be10282 0x22a400e8a870896 0x18e40b3819b1296) (w 0x19a41078dab11aa 0x1e3c15c838f10e6 0x18dc443839105fe 0x1b0c2bb8e0082c7)) (q (w 0xd8436c89d3062e 0x24d44f78dad1216 0x59c46d8dc71d6e 0xae431b88730c72) (w 0x314404b42d985fe 0xb642a38a0b0cb2 0x1e3c0b1819f00c2 0x235425e899b0586)))) (q (q (q (w 0x221c1c8838f0cd2 0x59c25b824d0c6e 0x22a20b1c10b0c72 0x266c3c78daf12ba) (w 0x76c0ec81d31296 0x23540858163032a 0xe3c439820f1b56 0x18dc443839105fe)) (q (w 0x151c59c813a82c7 0xc6c564413b8a5e 0x65675b82951b5a 0x1cec5e382e30b55) (w 0x9e438f86e50576 0x337c50a8215032a 0x110c09d88db1b8e 0x221c6d5882111a6))) (q (q (w 0x1b644e689131216 0xcac12a86e112ae 0x21cc1c882ff049a 0x22a40b187b5071e) (w 0x59c107801d0c6e 0x1db43c7413b8c72 0x6542a182b91672 0x59c46d8dc719be)) (q (w 0x83c6d588d50c72 0x2734489890b110e 0x93419582550db2 0xe3c439839105fe) (w 0x65631b81630f6a 0x85c12483dd1bb1 0x2a1c15c86bd052e 0x151c59c876d0f1e))))) (q (q (q (q (w 0x7409d899b032a 0x18e40b3894b1152 0x221c334820f11aa 0xcac12a86d91216) (w 0x21cc1c882ff049a 0x18dc0b187b5071e 0x30bc25786cc8277 0x22a41f68a24832b)) (q (w 0x236c6e38cdf0b22 0x43c0ca85430a8e 0x18e40b3813b0222 0x2734334820f1b56) (w 0x93419582550db2 0xe3c439839105fe 0x4ee31b81630f6a 0xc6c7008b2d0681))) (q (q (w 0x371c49a829b0576 0x21cc31c816711b6 0x76631b888705fe 0x7404b876d09a1) (w 0x2ce432c8c51169e 0x1840ec85471416 0x1b6448589130276 0x58c3da832b04aa)) (q (w 0xe4443982ff049a 0x18e40b38669071e 0x4ee107863711aa 0x58e0878e75034d) (w 0x1d4a0ecc13b1615 0x19aa0edc141027e 0x20f4387424d8276 0x77426d8887143a)))) (q (q (q (w 0x371c366854f08f2 0x6a431c816710e6 0x18dc0ec88db07de 0x95617f820f1b56) (w 0x7744438a1d0425 0x1c4c5d2899b12aa 0x136c387896b11fe 0x6a41e684b108f2)) (q (w 0x4ec0d38125034a 0x23544a588a907de 0x83c6d581d911b6 0x95213cc63711c2) (w 0xbfc13c8e6b03b6 0x9342ed85cd02c6 0x252c0d388a9024a 0x235431c8167034a))) (q (q (w 0xf8a0b1c13b0c6e 0x30f433389a70876 0x95608885d9174e 0x7744cd84f50199) (w 0x36ac31b878f181a 0x1ac64840cd841e 0x1b644d080cd089a 0x236c1078dab1892)) (q (w 0x3360d4863703b2 0x173417f88e1132e 0x42c3da824d0bb6 0x58c06482551152) (w 0x1b32126c6370276 0x70c41942558956 0x59a13ccdaf1336 0x68c735863904aa)))))) (q (q (q (q (q (w 0x58c088810f049a 0x2a4a0b1c6370276 0x33417f424d8276 0x3361408d511152) (w 0x4ec4aa88870f6a 0x95631b824d11c2 0x1ed409d86370199 0x18dc443824d11c2)) (q (w 0x22a4092854a819b 0x74c4a581a71b5e 0x83c6d588d50216 0x23840ec88db0276) (w 0x266c0d48637049a 0x27ea066c0cd04aa 0x95631b8cdf1316 0x1e3c54382bd09f1))) (q (q (w 0x14546a8876d05fe 0x2b046588cef1b5a 0x7413c82550e6e 0x12c4398a251152) (w 0x3240ed8e6b0f6a 0x69409281110216 0x93447080cd0346 0x18e40b381630a86)) (q (w 0x4ec1078dab11aa 0x33631b81d911b6 0x221c6d78c010651 0x198c47f88cf06c2) (w 0x168c37f88730492 0x1d846488eb11a42 0x1db43c7844d057a 0x22a400e82ff07de)))) (q (q (q (w 0x235428a82811aa2 0x236c09d820f1b56 0x334030863703b2 0x58e2ef863902ce) (w 0x233c6d781c91cb5 0x1c4c66f88870492 0x317c37c89a10e66 0x83c6d588a907de)) (q (w 0x18431b81d911b6 0x68e0b1899b019a 0x2340438e6b0b8d 0x18e40b381a30122) (w 0x3340ec813b0c6e 0x3245ed87528347 0x27ea0edc08d010e 0x1be43998cdf1aa2))) (q (q (w 0x58c4cd81a318be 0x76c45483ef00c2 0x18dc0ec88db019a 0x18e40b3820f1b56) (w 0x1db46a8809682c7 0x39d40d081a90c9e 0x4ec46a80c90ea6 0x74454806103b2)) (q (w 0x83c31b80cd03b6 0x58c2a18b370bbe 0x34820d1c63902ce 0x113415e8afb0b0e) (w 0x21412ac78f05fe 0x952042c06100ea 0x2140d1868300f2 0xfbc03081630a86))))) (q (q (q (q (w 0x59c06681db1152 0x18dc0ec88db0c72 0x3802042c20f1b56 0x21609d80851526) (w 0x15442a18abd10e5 0x10d437c873314ba 0x1d4c24584b10776 0x1e403a82ff0192)) (q (w 0x22a41f7806100fe 0x18e40b380cd03b6 0x83c6d581d911b6 0x93447080851b5a) (w 0xb1c4cb40c98c6e 0x3243c7844d15f6 0x36b412688e10b4a 0x76c45483ef010a))) (q (q (w 0x76446d80cd00c2 0x18dc3f8820f1b56 0x28a0b1c63902ce 0x1e1402981a10352) (w 0x13cc27d8125007e 0xf6423e84d509b6 0x1ca42b983a70752 0x1c9437286870e06)) (q (w 0x163c10a822f04e6 0x169452e8a9d1446 0x296a01fc6390c6e 0xfc58588bf1baa) (w 0x1a244d287330e7e 0x2c1437f86f91342 0x134c06084bb12ce 0xfe32585df0856)))) (q (q (q (w 0x296a051c4bb12cd 0x1c2443e41a389e6 0x192c2ef878504da 0x10c44d0873f0976) (w 0x68c21585df0146 0x1a0c01f8e4083b3 0x168c17f80410722 0x740518afb1a42)) (q (w 0x177c239864b09a6 0xee44a182490856 0x151c45e84b5097e 0x12ec2e9863902ce) (w 0x1e1460b81d90346 0xfe0b181a30976 0x1062d188eb15f5 0x12ec4638aad1aa2))) (q (q (w 0x134c00e85df0146 0x766215863902ce 0x168c57d8d5111d9 0x2dd452d8e0d155a) (w 0x742ef80a30986 0x76e215863902ce 0x58c269803f03b2 0x17a41148298807f)) (q (w 0x134c0ed41d9857a 0x2ab425d804083b7 0x177c051863902ce 0x12ec46340418856) (w 0x740ed8d510082 0x10ac31c816709a6 0x85c5da88be8083 0x23ac3b98a230bd2))))))))) (q (q (q (q (q (q (q (q (w 0x12ec17f863902ce 0x76e21585df0146 0x22fc52e8b8b1539 0x12ec2568b0b0bb6) (w 0x1bfc36281db0722 0x268439f86f90e66 0x10ac2ef80a30862 0x58c01f80410346)) (q (w 0x19ac0cc8c0e807f 0x1062e68487019e 0x7546a2830b030d 0x27043e183090c4a) (w 0x93c75b8ceb19c2 0xce417f89d10b7a 0x15d416a82d305a2 0xacc25a84c30b9a))) (q (q (w 0x59c21584d3003a 0x1b1439741998c72 0x93c75b8cdf0e72 0x150c0cc82b30856) (w 0x7da0d1ced305fe 0x6940f68141027e 0xb42568391034e 0x159c2b289d10542)) (q (w 0x17342ba81990346 0x2222016c4c30976 0x14dc38e88ff0fee 0xacc3c88c95039a) (w 0x27442a18ad88333 0x664168888905fe 0x161401687b7118e 0xacc26184bb067a)))) (q (q (q (w 0x10ac269801d055a 0x12fc25a863902ce 0x2eec4c8402d849a 0x235c2a38b7d1da6) (w 0xf34545419991ba 0x68e48389991da6 0x22fc2aa8a891101 0x74156802d0332)) (q (w 0x130c25f84bb09a6 0x15d40d182b3096a 0x10ac31c8167049a 0x22cc4648040805b) (w 0x121c4dd80408333 0x255c6c487828083 0x2e1c17f86e105a2 0xacc43d8c311d6e))) (q (q (w 0x7445682ad1176 0x10ac01681990082 0x12d426184bf0976 0x59c12685750346) (w 0x73c544402d8c72 0x226c15688ab10f2 0x22743d280410b42 0x12fc25d85cd1142)) (q (w 0x15d415984b50986 0x2a5c6238b7c8083 0x68e2da8b7c8333 0x68a020c0411142) (w 0x10401681a38be6 0x173431c81670332 0x17340d1402d849a 0x33b467589028083))))) (q (q (q (q (w 0x7361c98a928347 0xcf40edc3930cd5 0x2a4a0f6c02d0b9a 0x1734254856b053e) (w 0x35141808613041f 0xb3419c81a30c4a 0x10426181ed059e 0x85631c81670aea)) (q (w 0x139c51a84ed0e95 0x4dc4ab8dab14a6 0x2e1c03186e1024a 0x8a60dc863711aa) (w 0x2f045f2849f0aed 0x36b45b5861305d2 0x1e3c66d88870452 0x59c16882cf059a))) (q (q (w 0x8543f8833d0c72 0x8a6159802d0c6e 0x83c62585ed09ed 0x4dc0318dad0546) (w 0x121c30481b91b56 0xb44114878f110e 0xb43f885cd03da 0x59c2a388db11aa)) (q (w 0x7b631b82150c72 0x2dcc2f68b3d0771 0x336c61986291426 0x2354167829f02d6) (w 0x5ae2e6866b17f2 0x83e2e6866b0726 0x6a40dd8b691335 0x2cea0ddc63711aa)))) (q (q (q (w 0x9246e382299286 0x8be59488d50b9a 0x36b411786cf132d 0xcf431c8167041e) (w 0xacc0168637042a 0x1bca107c2ff03da 0x1962117c4870a16 0x83c117801d093e)) (q (w 0x23542e6863902ce 0x7b45948637042a 0x30ec2f78894841f 0x8be2e683c7174e) (w 0x5ac6b083691b59 0x8bc454801d0ede 0x309c0dc8dab026e 0xb343c78cdb110e))) (q (q (w 0x7b410782d1059e 0x8543f8863902ce 0x35820b5c02d0c6e 0x83e4cb81ed86d2) (w 0x23f418e83191289 0x221c117c36903da 0x18dc3f88dab026e 0x93610a8dad005a)) (q (w 0x23540d48b6904c5 0x35843b742558c6e 0x26b4331878f06c2 0x2cdc1dc88870b72) (w 0x59c12a824d0cd6 0x5ac46a85cd0c72 0x1fc46d581371652 0x22a40168637042a)))))) (q (q (q (q (q (w 0x2eb2126c637042a 0x30ec61e8bb70052 0x3dc6a9899a84f3 0x10f44a5844108be) (w 0x235401687f10b9a 0xab61e38637042a 0xab4030820f1261 0x18dc3f88dab026e)) (q (w 0x83e016821504aa 0xa9c156c43f0771 0x83c6d6866b166e 0x2e9c61d857904f2) (w 0x18e40b3824d078e 0x18dc10a88d50b9a 0x39d4273420f9652 0x59c10784871856))) (q (q (w 0x17d2107c33d0c72 0x102c2ae88f1173a 0x36441d84b11d2a 0x138c27385470b9a) (w 0x2e742fb424d890e 0x138c74a840b11e2 0x266c68f8a808587 0x1d0469a844108c2)) (q (w 0x12c407b810d0586 0x9343a98b17079a 0x121c27389b1024a 0x18dc46a87f10b9a) (w 0x93631c81670a8e 0x347c5208d6316c1 0x11842f589091336 0x110422a8a0108be)))) (q (q (q (w 0x329431b88d50fe2 0x4dc31c81670a8e 0x5ac107824d1b56 0xb431b82150fe2) (w 0x10dc71885f48587 0x2a044848d1e859b 0xb34220845508c2 0x3dc16189a91336)) (q (w 0x23542e683c714e2 0x4dc31c81670a8e 0x5ac107824d1b56 0xb431b82150fe2) (w 0x6ee0dd8aec8587 0x6dc166c0fd1501 0x266c31b84b70f6a 0x6ec3c785bd08de))) (q (q (w 0x1fc409b88d50882 0x236c16188a907de 0x18dc31c81670a8e 0x5ac107824d1b56) (w 0x32b20ddc215005a 0x95447e42d982d6 0x5ac107824d1b56 0xb431b82150fe2)) (q (w 0x1ccc57e8aea85c7 0x12c407b82e30d36 0xb0c0dd82d90aba 0x59c2a385430b9a) (w 0x5ac107824d0c72 0x9520ddc215005a 0x2bf212ac215005a 0x28443c78aeb0b7a))))) (q (q (q (q (w 0x2a0c3e7870b00d2 0x1fc42e6842b07de 0x151c46d854311aa 0x83c1268dab0c6e) (w 0x11e410a802d02d6 0x18e40b381bb0902 0x1843e742c384aa 0x28044be843d07da)) (q (w 0x95416188a9078e 0x36ac0dd84790902 0x18e40b3820f049a 0x235401687f10b9a) (w 0xb60b58637042a 0x10dc7478b4f08ed 0x28bc0ddc01d078e 0x17341f2420f8b9a))) (q (q (w 0x1ada016c02d02d6 0x122c5e0416b86d2 0x85631089870c22 0x29c2126c0fd11f9) (w 0x337c2c64255821e 0x1ac3c442c3849e 0xb0e70582c31146 0xc9c1a1812d0f25)) (q (w 0x1a041cc831506d6 0x14cc4d9871d11fe 0xb6601689c71986 0x1c4c38c89cd0a99) (w 0x226a171c5330f8e 0x377c5e182bb0f8a 0xbfc2b782e31256 0x2de46a885a30612)))) (q (q (q (w 0xb643108aad1abe 0x12ec016833d003a 0x150c0c481630986 0xb8e31c81670a8e) (w 0x21c0fe848b04a9 0x21e2a98e2f011a 0x444087815703f9 0x154c24380cf14a6)) (q (w 0xbb45e0830484ab 0x1c4c0358b5485cb 0x14dc53b88f3009e 0x28741b0838b04fe) (w 0x61417f819312ce 0x3cc6a88a650cb6 0x253c30986170c4a 0x12ac26184bb005a))) (q (q (w 0x7f402d814105ca 0xb8c00e810f0222 0x21c2a98b7d04aa 0x59c0c48163096a) (w 0x34da027c33d0c72 0xb0c4088935062e 0x1c4c47f86c5139a 0x259c50e85370e3a)) (q (w 0xaaa0c2c02d067a 0x179c46c419383aa 0x168c4e689c51976 0x14dc55687130e2e) (w 0x64c4b38a1d030a 0xb40a0899305fe 0xb8c2a385430976 0x154c5be8255003a))))))) (q (q (q (q (q (q (w 0x6240b184b5010e 0xaae027863902ce 0x1e44b38a1d1b25 0x8743248241005e) (w 0x33ac1b082ff0afa 0x357c5c98d510b46 0x12ec0168aad15ba 0x2df412a801d05c6)) (q (w 0x58c25a80870aa6 0xf3425886090312 0x59c02782ab03fa 0x5ac471402f8c72) (w 0x23fc01681331632 0x14dc38b89c50e3a 0x8d41478dbc8267 0x19242b58321127e))) (q (q (w 0x25ac73281330ade 0x14dc38e871311fe 0x49433484290882 0x1e40cf81a5051a) (w 0x9c40c281d500be 0x18240178d5105fe 0x7f41e684b108f2 0x12fc25d802d067a)) (q (w 0x7417185430986 0x21c155840f009e 0x2df412a8547096a 0x59c0c481630aa6) (w 0x257c479402f8c72 0x184c21486170882 0xd841c5828b00c2 0x60c0cf80eb01aa)))) (q (q (q (w 0x6140ea805f02fe 0x150c25d802d067a 0x151c155840f003a 0x2df412a82e3027e) (w 0x58c25a80870aa6 0x122c25883bb0312 0x18e40b3804f005e 0x27141cc8d908267)) (q (w 0x14dc38e871711fe 0x5fc0ea8967143a 0x109c1b080d50642 0x357c4a78d0f0b46) (w 0x12ec0168133155a 0x954171813f003a 0x12d4043855316fa 0x12c42ae818902c6))) (q (q (w 0x59c027802f0916 0x1dac3c041338c72 0x10cc45287a510f2 0x1c7438988ff1342) (w 0x18403f89670a6e 0x4cc17f839104de 0x12c41dd85630ac2 0x13c155802f0916)) (q (w 0x18e40b38547010e 0x130c25d802d067a 0xbe0c48163096a 0xe7447182c70f21) (w 0x2ecc3b8404f9706 0xc9c3d887b70f5e 0x21ea027c02d009e 0x220443c80cf191e))))) (q (q (q (q (w 0x4fc16c40cf90fe 0x130c25d81a7183a 0x58c01789871616 0x122c0878a710312) (w 0x33a099c63902ce 0x1c4c47f89a1009e 0x1fc4b385370e3a 0x261c53883bb0266)) (q (w 0x122c08784b11616 0x12ec016863902ce 0xbc0c481630986 0xcfc3b440cf8722) (w 0x21ec2d283ef14e6 0x220c444888110f2 0x23fc4b589cd009e 0x259c29b871d0e26))) (q (q (w 0x2447174133805a 0x8546af416b988e 0x25dc1b48768830b 0x1cf4008880d1002) (w 0xb640998c8d1012 0x5ac00e8b0b030a 0x176c34180cf1856 0xcf431c81670722)) (q (w 0x12d426184bb005a 0x33e017818902c6 0x1b5c00883f11001 0x4ce4bb873d0e22) (w 0x122c09f8be90c29 0x2d442082ec834f 0x191449f80250c22 0x12a42b2856d185e)))) (q (q (q (w 0x2df402f81a70d9a 0x130c25f833d041a 0x17c0d3420d83aa 0x2c2419c8b7d0266) (w 0x7541068669191a 0x18e40b3801d05b2 0x58c26184bb005a 0x33c17f802f0312)) (q (w 0x26ec0878c1a8267 0x69e2438c2b02a6 0x1914558820916e1 0x295430a89430c4a) (w 0x4cc2e9821102f2 0x1c2458c3d130e 0x69c067818902c6 0x18e40b3833d005e))) (q (q (w 0x159432284c8841b 0x8562e986cd0952 0x8d662385d90cb1 0x61410682150265) (w 0x12d40678235003a 0x6240b1802f034e 0x4ce31c8167067a 0x9ac52a82091991)) (q (w 0x2df4005848b1286 0x8362e98211042a 0x13c44487991101 0x1c5c47f89c5041a) (w 0x4cc4b385370e3a 0x69c11a801d030a 0x59c01780cf05fe 0x12ec016833d0c72)))))) (q (q (q (q (q (w 0x6240b184b50986 0x23fc624887c805f 0x231c2a8804f8e72 0x8d444e801d030a) (w 0xb446084b505fe 0x22b445f84c30f52 0x18e40b3833d034e 0x6240b184bb005e)) (q (w 0x32344e581a4819f 0x1fe1c8807f03aa 0x259c3c28bb310f9 0x9b456987c900fe) (w 0x746888185118e 0x33c2ed868302d6 0x18e40b381a7115a 0xb446084b5067a))) (q (q (w 0x6240b184bb117e 0x13c2c8407f805e 0x34446a882ff049e 0x1fc2a1808704aa) (w 0x12d431c8167117e 0x130c3d4802d1182 0x12ec01788bd16fa 0x832017c18902c6)) (q (w 0x59c01785470a72 0x6240b1833d0c72 0xf1c62382ac805f 0xfe1f7803e809f) (w 0x184c2ae80db0961 0x33e322807f8c1e 0x4ce13285d7050d 0x2aea0b5c1df0c75)))) (q (q (q (w 0x13ac27383ed09da 0x1c4c6d884e2834f 0x634525869907da 0x1d120d3c1a7024a) (w 0x6cc18f420d84ca 0x8562ec8c4c8423 0x1ed2135cd830715 0x2b8a136c4bb14ce)) (q (w 0x168c38785f711fe 0x13ec569812d09b2 0xd44331426f86d2 0x26e1d7809a84e3) (w 0x59a143c6ef05fd 0x30540b3428d8c72 0x13bc278898e851f 0x2c2464984588557))) (q (q (w 0x1c9c32d42ad991a 0x196c25187268587 0x6a415642d98282 0xb96458816685c7) (w 0x1eb409d863916fa 0x37fc3ce82e31bfe 0xc0600e828c8277 0x2ab419085a317dd)) (q (w 0x343c48c82bb003a 0x18e42be87b102ce 0x1e746ff80c9005a 0x134c6ff83910f36) (w 0xe1468083610856 0x37fc171813b070e 0x37fc5888de51486 0x4ee0d48e290f52))))) (q (q (q (q (w 0x92458685470451 0xaec3b486cf0f5e 0xb431c87b102ce 0x290c3cd83690192) (w 0xb8c334838f0722 0x1e743d6813b0f6e 0x38a43d48dff1622 0x30e41fb8b7c8277)) (q (w 0x1eb4064894b144a 0xf7a114c0810f3a 0xb8e22b843f00be 0x11741dc83bf114d) (w 0x4ec11487a4860b 0x4ee71487a91bfe 0x67c244807908b1 0x8a63d68c391836))) (q (q (w 0x2782146c9ed0519 0x15c05a87b107d6 0x1edc75b82b30576 0xb0a02bc7af000a) (w 0xa3402b8513076e 0x290c114807500aa 0x1e6c1568669071e 0x4ec3d3814509fe)) (q (w 0x38a46ff8b110f3a 0x2df202bc7a90352 0x30940b342298a22 0x15e02b87a0851b) (w 0xc563bc80691095 0xc763c780691151 0x2da2194c5070ec5 0x3f4136433f9bba)))) (q (q (q (w 0xdae2ac8dbe86a3 0x59a1cac50709cd 0x2b840b343a78c2a 0xebe4a781668753) (w 0xca21f5c01d1559 0x125470743298a32 0x1dd40da877087e3 0x72c0dc8794880b)) (q (w 0xc6c1a34405880a 0x10de4cf81668637 0x59a21dc5471775 0xba40b34443890e) (w 0x1166312816685d3 0x59a243c61102cd 0x184c0b344958c1e 0x12be2a38166894f))) (q (q (w 0x151226cc93902cd 0x18240b344e38bfa 0xbc62fe82f089d7 0x59a247c5fd091d) (w 0x189c0b344f18c42 0x1206240816689ef 0x59a246c48d02cd 0x17f4177448b8916)) (q (w 0x13fe311816685df 0x59a175c2eb02cd 0x2ae40b345079442 0x151655681668a73) (w 0x59a2a3cac702cd 0x2cbc0b345158a2a 0x153659b81668a97 0x59a2a7c90702cd)))))))) (q (q (q (q (q (q (w 0x12740b345539046 0x15663a68166893b 0x59a2b1cb0d02cd 0x2a140b3456d966a) (w 0x163641b81668b0f 0x59a2d5c5fd0dd1 0x2ce40b345c3922e 0x17465f181668b93)) (q (w 0x59a270c4e102cd 0x309c0b345e99856 0x132626481668bd7 0x59a2f6cbff02cd) (w 0x2fd40b345ef9742 0x17d64ce81668be7 0x59a304c63302cd 0x32640b3460f99e2))) (q (q (w 0x184e59f81668c23 0x59a30acd0f02cd 0x34f40b34621953e 0x189636681668c47) (w 0x59a024c04902cd 0x34940b346279a4e 0x18ae69681668c53 0x59a319cd5f02cd)) (q (w 0x13740b3463b99a6 0x18fe5cb816689bb 0x1c8a27ec4fd02cd 0x29540b3464f8bfa) (w 0x194e61981668ca3 0x59a317c5fd0c5d 0x39d40b346679cde 0x91e2fe82468ce3)))) (q (q (q (w 0x59a00ec01d02cd 0x2bd40b346879d2a 0x1a5634a81668d4b 0x59a12cc25902cd) (w 0x17f463e45c78b8e 0x1ade4c381668d5b 0x1ef235ec99902cd 0x12140b345fd8bfa)) (q (w 0x1b0e56e8166890b 0x59a16dc2db02cd 0x2e4c0b346c99816 0x1b3656581668d97) (w 0x59a368cabd02cd 0x83c0b340098012 0x15de2bb8166841f 0x59a0c2c18502cd))) (q (q (w 0x2d3c0b3451f8a3e 0x6ee0dd81668dab 0x59a03fc07f02cd 0x21c0b3417982f2) (w 0x6560ca8166810f 0x59a36bce8902cd 0x40c0b3425584aa 0x16662cc81668207)) (q (w 0x59a067c0cf02cd 0x2d140b34027804e 0xfae1f581668dcb 0x7920b3c43b02cd) (w 0x24b443741e5899a 0x77e0ef89b88877 0x1962f9806506b5 0x268400b83d3191d))))) (q (q (q (q (w 0x14d42d287130e32 0x213442b885510ba 0x21243fc884f1096 0xe44158435b8c72) (w 0x133622189dc8563 0x128c0bb830f01e9 0x17cc24580e5023a 0x3d60878c3505d6)) (q (w 0x4760a984891835 0x5de1c2827f17b1 0x2a0a251c9d1048d 0x1d9432a45f388f2) (w 0xf561ea85e68dd3 0x4ea235c5bf08d5 0x2c2471e413b839e 0x1bce2248a7e8bcf))) (q (q (w 0x215a381c13b1471 0x394c42547118c72 0xd1a38cc85510ae 0x32c430388550fde) (w 0x143c426812d1ab2 0x1c7e20b842309da 0x215430082f719f5 0x21741b68a0d1692)) (q (w 0x215c42584490e3e 0x1c344bd868112d6 0x70c299871d0e26 0x1e742118417109e) (w 0x91c2618b7d0976 0x214c51784ed108a 0x1b8c42342f78f7e 0x1c7e0ba86e385fe)))) (q (q (q (w 0x1c7c42a8e9f108d 0x28bc42e870d10ae 0x23fc4298b7d0846 0x14cc38a87650e3a) (w 0x1efc261879d0386 0x1c7e25d884f09da 0x35441ff87b319bd 0x2fcc3ed83d30c06)) (q (w 0x34741f78a63002e 0x21243fc88550e32 0x1c4c4e6896b1342 0x215c42584490a66) (w 0x88c00a8846802f 0x33ec17f864f0492 0x212c00b81750b6e 0x2134386897b10ae))) (q (q (w 0x1b1438f850f194e 0x70c299871d11fe 0x1e742118417109e 0x13b42618b7d0976) (w 0x26dc3df8853145e 0xddc2808ada802b 0x12a4334856482eb 0x16fc5ce864506ae)) (q (w 0x283c17886630cc2 0x2df45ab84e31712 0x25ec42542f190a6 0x106432b88570cca) (w 0x1ab21abc5b9083e 0x197432283cd043a 0xbc41c08bd906ae 0x283c73f87fb108e)))))) (q (q (q (q (w 0x2e2425d884f05fe 0x215a178c85316fa 0x34bc15983578b6a 0x23fc1b08847148e) (w 0x5a1ffc5330e3a 0x16e420f841912f6 0x13d41ff86630b66 0xbfc00a82f1109a)) (q (w 0x70c4298b7d0dde 0x130c3ce84bb109e 0x5d442340158f7e 0x70c00a885d10ae) (w 0x130c3ce84bb109e 0x1c7447f86e30f7e 0x70c00a885d18b2 0x130c25d879d109e))) (q (q (w 0x211a00ac6ef0f7e 0x5412340178382 0x70e2dc8232802b 0xbc642e824709c6) (w 0x255c4bf8ba51095 0x307c370884d024a 0x215c15d8d2f17a6 0x1efc1b381c905e2)) (q (w 0x5468a885d108a 0x12ec12342f185fe 0xbc42dbc84f07ff 0xeb425d85aa85e3) (w 0x4b46dc45ab8766 0x2e945ba884d12ae 0x212c1f683f910ae 0x1a8467d8631128e)))) (q (w 0x19741c4827f0c8a 0x91c2d98a130cc6 0x21143df83670392 0xacc15d835684ff) (w 0x91c13f84ed15ca 0xbfc17885ab109e 0x21143df836710a6 0x13fc85d002a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436016862688577876807376910),(1,14794586003383372562438),(4,626466576767606689680808280178),(6,13023910258534991126560),(7,1010265462141132823406800551968),(8,1053922586415644778),(10,102814807121974),(11,29689028780057),(12,8377647825138995449960361045000223),(13,70427603630808318149271692),(14,121510666289266),(19,129202213937266),(22,16173719607),(23,87415134281760),(27,9150593983438124146823),(31,3225259687868032204142832422993934),(32,16712081584),(36,120407999996018),(39,1071973273439895694),(43,123155503128600),(44,8781587041621451612299),(46,76472675437228434505547921),(49,309517350985362219609727647761),(50,57430913249735948511527026),(51,8782530966338704681682979587874833),(61,8596691704486682026016),(62,114363102011527),(63,1099006416277102706),(66,139104865214519),(67,1022433677538484338),(73,71938761044959085263569035),(74,927828394523099279),(76,72846193301957050977468559),(77,1085492868415037579),(78,15973441695),(81,1121528262436192337),(97,29233222134314315883381309761762851770956257607690),(98,6855736721753726293639469788774425),(100,136350113341495),(101,8781677121310782251150),(102,136350113316919),(103,1121524414413955186),(104,4462655056809904600462088117354636),(105,8117414157133615882380),(110,8634062628076712550547),(113,116010960453811),(122,7010605008561458274418),(129,614086571874796446541283475570),(130,716156463526002742),(132,5903674260600472608903),(138,5760432126540293277546574053056535),(142,1026941122235252883),(151,117570471193471488694116358),(153,9298240006267967332527),(156,86871888756769),(157,8264825945497660825633),(158,123155772473377),(163,9335137998015013953709),(170,68008977151764571309482017),(175,66499000698567076326113426),(176,547230857360093051491351511196),(177,16643448862),(179,136904969724018),(181,544756487922148345432622899340),(182,309519165923766780676683456544),(186,75264524164657478226935837),(187,9334903775646125891638),(188,129207918755954),(189,279794095989244148338743451662),(194,9335174021863827783794),(201,716158662482206859),(202,589327769871621742178396586098),(204,16712081615),(209,9187564041573959565480),(211,542281209391555010140188172302),(213,86871888822305),(214,1135030259721445407),(215,11806208973589243486237),(216,6899798441129268748321),(221,8781677121311453347954),(225,9335174030110567801006),(227,7784962898852928110624),(230,132503634821278),(236,61151790221315500427210358911792193550),(237,130854367379614),(239,542279700448223087761007190156),(240,1139534414742790297),(242,1026944424796692625),(246,86745039536134485736423450),(247,1139547611097473229),(249,2312459641490674747247342876098591),(250,34155069282441684479819793),(251,91819019944070),(252,94018043199622),(253,98416089710726),(254,124804368777350),(255,13578425000094364835885),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(262,9039963046496267837615),(263,1085492869354700914),(264,10551893411576533925905),(265,11807033183448947097632),(266,15570952358),(268,1324087979945549830),(272,95668787273862),(274,279794095989311702883111190548),(275,71946493676246668789299004826024402958),(276,1121521666373673117),(278,9335133469124001595504),(279,309512515282083773737479692314),(281,1121528814205943982),(282,124259042713774),(283,86869069873182),(287,1017917981135814825),(291,2031731),(294,86441553675610017862246425),(298,1022437525694963826),(299,10994736874783114616842),(300,68915708536074926610923634),(301,8855446047466539458593),(302,8634058098081557733406),(304,1085497818096672980),(305,1117015863494377505),(309,9298280541960665514164),(310,15100739608),(311,40047821101527098401009962182148096029),(312,9335115471767922434203),(315,8855419042361449373723),(316,8781677124059493941416),(319,61963868424817115436425270),(320,1695934),(321,8781708649256550039720),(323,1531950),(326,124259512238194),(327,129205905178738),(336,11879637135),(337,11879702671),(340,1008893182312103969),(341,117269494288334069109948482),(342,57429880105957135471484952),(343,72846562137740641131700366),(344,7637740263871517638790),(351,564567154737877463359827370129),(353,4462655047742924050855373231497355),(356,2271877479334687806636249575604240),(357,8781492448434943303822),(358,29319402852422124786892825),(364,66496823753066854281781387),(365,76473745596093685287944306),(366,1026944424327389391),(367,131953543487632),(369,589322028174891800394934132878),(370,1139547608681250930),(371,9187564045424129581225),(372,99517816004722),(373,102816350888050),(374,102266662445202),(375,102266662445171),(377,38884462676264130927638662805811617806),(379,995397782700187702),(381,114859759342597481028821024),(382,123155906756641),(383,1425454),(384,121510666289207),(386,71939498937244981598085265),(388,136904768463029),(390,16443187368),(392,76473265944723920562520220),(394,927820691699654671),(397,11584821020907001929754),(398,9150512881256066441231),(399,10551893412126692392977),(404,626469599598772660455853392079),(405,16644243513),(409,67132504457827065467285634022837059613),(410,195614173428586314130256011281),(411,1026934525165486225),(412,16711983256),(413,32342344757422828875407377),(415,1139543212178546848),(422,76473597981625192914854075),(423,1071984267952070825),(424,1013393482733314071),(427,1121509018969178166),(428,10552249208591949676558),(429,41875550224953372672536278514409275424),(430,120410483581133),(431,1121521665434009745),(437,134702188298408),(441,8892357563211104788625),(442,86441110935733452277014553),(444,2515266397298923014271456770277404),(447,309512515282083774287235506190),(458,1139534415481421978),(459,708174243850270131006313193504),(467,124258908258418),(468,8707921670214006718578),(469,122407429003680743806222365),(471,1139547609016713330),(472,1646745),(474,1139544861915750605),(475,139102919499930),(478,213859844022278),(490,7464223873909382364845528995692578),(491,136128400686889749762659555718424179056646),(494,130857051955366),(495,62871485144761566481203340),(497,1117024664621293736),(498,132507124867248),(501,9335174027361251868786),(504,7707939643711617773690042519765057),(511,1843315),(514,711652313672458273),(515,34155069282441135797829663),(517,8634067138824709456076),(539,129758144053362),(541,1080966175620202557),(543,1071970524526592142),(545,14698569842),(546,64475265903537215234865257122017591328),(547,15052907999152285294598),(551,1288112508703596570),(556,136905640812658),(557,7711175889568714145814),(558,1026937277300465809),(562,1026944424327389329),(564,75264524628598619060306077),(565,9335151492319476555933),(566,132504641470609),(568,1008923428546789520),(569,1080987069898670224),(570,12987016787981905813536),(571,125359158288584),(573,8892344039765488967711),(574,1522279351851835410),(575,76171219038350535756062928),(576,14295916658),(578,1139531116543623282),(579,134155586650226),(581,14161174642),(582,120410684416114),(583,981901281160478835),(585,589330793994077818007768629386),(586,134155586912370),(587,37783211921946417352228890),(589,8412701700842472407194),(590,124259109585010),(593,9298244509317838782579),(594,1139540462124204220),(595,134154512908402),(599,15772442738),(610,9187564041576979857568),(612,1121530463406276722),(613,9335174022963675136160),(614,8634062628074497851506),(615,16175161534),(619,19647073926784454924361742),(620,842271545871089778),(622,139104932946034),(624,990912325082046578),(625,15705333875),(629,134705409843314),(632,139104933027954),(635,139104664330354),(636,37387782831934017577006319188285014030),(638,990912327095312498),(639,136905641074802),(641,76473450479738995382894798),(643,120410080493682),(644,8412728727934975844506),(645,1139536064883155144),(646,1026942225773822109),(650,9335133493865563725938),(651,43221496380180544797007894),(653,8301958157414907936913),(655,1139527816330846322),(658,788217356233130129),(659,120410415939723),(660,1585329197751205905),(661,102815008792729),(664,1957934),(668,9298276030116244635762),(669,1556526),(670,1445708812069117983),(674,1139547610761887858),(675,1139540463198052466),(676,136355885326525),(677,76171477279253468930523250),(678,139103389261938),(679,129208187142258),(680,896306371543924372040243961903),(681,124259646742642),(682,1053965468308422689),(683,76472823218374094898806817),(684,136904366006386),(689,136904969887858),(694,129758144315506),(696,12322785372643577421855),(697,1621361843598065704),(699,1139543211104501874),(701,8302021236950171861131),(703,9187564047073665196177),(704,1121528812326477993),(705,1117024664621220021),(707,1139547610225008754),(710,986399381619105906),(713,4169432588349073522705),(714,136902486646953),(715,34155733428273785071722518),(716,986375739166048320),(717,9335110971469044637869),(720,8892402627797969510600),(725,9335110972568891924595),(730,136905372573872),(731,7718305846),(733,2398346975798534291481),(734,1085492868750647441),(736,7490233865826880069771),(737,74962256311733659597586546),(738,136905372598448),(739,579413369261855658112780910706),(740,15168348274),(744,15772328050),(753,1657386792527667271),(754,1589849285690908694),(755,554654567479956320289876484192),(756,1017933924792418418),(757,124259512262770),(758,1121520564580032626),(759,68312389324379838768627766),(761,104579868404599722252656671),(762,1139547610090455154),(765,5903674262249538740366),(766,119860928594035),(772,9298276030114096889970),(773,136905372598445),(774,842260552030011537),(775,134155586986098),(776,1139547610761625714),(777,1139534962686836850),(778,1139547610493157490),(780,297140067503942320619312709666),(782,1071980970021085319),(783,36271648728984866989113378),(784,1121511768487010418),(785,41210855077615761510948630702914363506),(786,1017928976990093426),(787,128107802738802),(788,1026941121899708530),(789,1139534963089514610),(790,9335174029561348718773),(791,9335169526510470668403),(792,129206643695786),(793,1139547609687883890),(797,8707921650969801506930),(799,129206173646962),(800,544756488992145071750031548561),(803,19647110820264355939172366),(807,1026919682631073907),(808,134156190892146),(809,139102516559986),(812,8781677124059829756078),(813,8117283551094550700171),(815,1950076232918024206),(819,74962293205176722878677106),(822,14351864145614343323654),(823,37783101309053563100954672),(824,124255217016946),(825,15771877406),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,279807093454649707523289243680),(831,3514655),(832,3547451),(833,15168036999),(834,2957581),(835,8634067138824910782578),(836,3547409),(837,37783396411922195417628704),(838,1008892086827352125),(839,3449113),(840,3514649),(841,3547417),(842,1022612221130992629449635618845),(843,3547421),(844,3383583),(849,3547423),(850,120960977551474),(851,262473513392659557448776220682),(852,8855419053355559501905),(853,219910379552822),(854,127556637737075),(855,716152614697943104),(856,3186983),(857,92369178402950),(858,3350823),(859,1139547610090717298),(861,4169401053257620783118),(862,129208186880114),(863,856711332602670283501880361034),(864,3481903),(865,1139547609687761010),(866,3547439),(867,27808651491857247890653210),(868,995408780903792754),(869,1139531664151781490),(870,626472923923406661850783613042),(871,37781330205429361757511722),(872,124257364500594),(873,8412728721890346262685),(874,15772229746),(875,76473192193796215496368242),(882,120406120915058),(883,71946757431751741791064576996849999886),(884,1878069771338743868),(885,52174349017582079009859655311515041832),(886,11142342353119804121105),(887,1532079),(888,3318087),(889,4169401053257889529888),(890,1139543211507310793),(891,309519165923762285324668370958),(893,3481935),(894,3514703),(896,15975173134797290864663),(897,8264825955393668341793),(899,12802603372845937917984),(900,13577312604387052888081),(902,136905372827856),(904,16107069552),(909,136904365695145),(912,5829828728713110102049),(917,87421308977216),(920,995415378242396298),(921,3416427),(922,589328374482132536876309217422),(926,1080944184179867760),(928,1071971074416238727),(929,13614206068893428342816),(931,1117024664956977350),(935,279803768724115270662749421593),(936,224308426063926),(937,1116972981198831736),(938,436892596644823057),(939,125359426347153),(940,3449209),(941,7785386285052227575946),(943,1139544861982884049),(946,3416445),(947,27808651491856696322809878),(948,589297241801150067164601507900),(950,8412728728488221335697),(951,10551893412126692425745),(955,1080977166776803392),(963,12765556771658043711519),(966,76473450488742895968469198),(989,1026919683100868776),(999,27506087995559712257204238),(1001,29319845736432572427624479),(1002,71939794188743398680830158),(1003,11806208973589243494429),(1004,129203220398110),(1012,10551947467966604615705),(1018,76473745654672369502519501),(1021,80273610948662),(1023,837749804301860922),(1024,80273610948672),(1026,1585335794821455904),(1028,927821796849270862),(1030,981864992377716826),(1031,1008886590141939808),(1033,76473598022165836770574493),(1034,91282681075957737871237134),(1035,15200626059232449781792),(1037,2398328957001978265617),(1038,53497365846896096621838350),(1039,34156139261156903793066016),(1042,564563830191873523129261367439),(1043,132505111232681),(1045,24181431293125797785845777),(1046,111225787599529900205940815),(1048,66496823744058005826723980),(1050,4169450602747650113553),(1052,4169432588351288246304),(1053,13892804755),(1054,130868618297737561342558240),(1055,23878683261842879380979743),(1057,309519165923762277076183547933),(1068,39881383643377746458808254021031510048),(1077,106390084321065885076414496),(1080,1139536065151049873),(1090,111225787599529899735916561),(1115,1058470171138973835),(1116,66498484090637877469454481),(1121,7564079388915934544008),(1126,2398324453952106733582),(1127,1139513521471742109),(1128,113808984039505),(1135,76473229087284912872612040),(1138,34155069282443883503108113),(1139,3579082724898160984081),(1143,12322934001327489499206),(1144,125358554357963),(1146,309512515282083774287235506198),(1147,111225787599529898595065903),(1148,71939794188743398680805580),(1150,10551947470165694996502),(1151,3547457),(1152,1121521666641600657),(1154,8264979067335235330075),(1156,15302492313),(1157,3383599),(1158,1585320400517603359),(1159,2892063),(1160,986402131606364295),(1162,8855148803293056737310),(1165,596759038692817022554442670260),(1167,8781677116362912743566),(1168,1139543212648267957),(1169,8412670174545636294795),(1170,1058448728514674830),(1171,37783101309046414865981457),(1172,11806425149669892284448),(1173,8855419025868775497821),(1175,1585329197751148561),(1176,10551947470165694996494),(1177,86441775180659589822799886),(1179,123155906691105),(1182,792349331851415206456375836720),(1183,109962371203209),(1184,10551974489564368805902),(1185,1071985919098724522),(1187,1139543212648366288),(1188,14508844000472858901004302),(1189,125358218330254),(1190,927828388281180175),(1192,9298167939323516395550),(1193,106692315775975039995224123),(1195,3514721),(1196,2892097),(1197,1445708812874547232),(1200,23879015370789649801011222),(1201,16644292638),(1202,1292586425543950368),(1204,37782879903088132489469969),(1205,3383643),(1206,5111746643766496111482519551737903),(1207,855771350710730887),(1208,3416379),(1210,309519165923766794971609792538),(1211,1134987379708313724),(1212,6862904954082770862138),(1213,13960339658),(1214,8892357580805170086086),(1215,1139531116141191322),(1217,7010483411371519254667),(1218,27808651491859996669722653),(1220,16644685902),(1221,1556655),(1222,9335079442422691348680),(1226,1062978718233223343),(1227,2031680),(1229,16644833376),(1232,3383631),(1233,2892111),(1234,3416411),(1235,8781699622264273969294),(1237,851278747542053002),(1238,9335137981519990489233),(1239,132504440135849),(1240,1053963273782313099),(1242,19647110820264355939139598),(1243,16643940406),(1246,1085481872224755879),(1247,127558516859049),(1249,72544330835976965502140558),(1250,3481969),(1251,1135030266030686301),(1252,589330793994077819657841393802),(1254,3383659),(1255,114363101986951),(1256,9298280541963685740718),(1257,11806208971939372072977),(1258,589330188904001239532652576906),(1259,855771350912155801),(1260,267427390867211971266286649376),(1261,16644513965),(1263,1139535512979595432),(1265,12987588814957059768352),(1266,15100788766),(1268,2170465435547780508135207559380998),(1269,14056981969858187427872),(1272,8265127720761850642528),(1273,1441255788969918496),(1274,1116976274834137143),(1275,1302574),(1276,19647221536763092773609498),(1278,837705268711596057),(1279,990912328639144095),(1280,1085492868750647503),(1281,7637807818416556523655),(1283,8781677116362912309383),(1284,1711498158918238268),(1286,309519165923789306921090285597),(1288,3481963),(1289,139104060407989),(1291,139102985756733),(1292,309519165923789306371334471709),(1293,1080959577744744497),(1294,131951059410991),(1295,14020088508102268911676),(1297,13577366650333239574576),(1298,13893189774),(1299,139104060407869),(1300,702630265642000443),(1301,14094229639),(1302,1026942225169875094),(1303,15302631633),(1304,1053962173532463308),(1305,1121528813669032136),(1306,15302664396),(1307,115462613680263),(1309,136904500322508),(1310,125358554316999),(1311,38884462676264130927647717288361721888),(1312,16980476117),(1313,1008908581313396769),(1314,4888650044971557048772591491850420),(1315,3579082717203525926944),(1316,1139539913039519898),(1317,24181431311140196295327758),(1318,14094508182),(1319,981868287690530839),(1320,157786428899360),(1321,120410617782426),(1324,11806479192865420607517),(1326,13356005721448725102666),(1327,1135043452049530971),(1328,125359426732185),(1330,623988277582909994478114914452),(1332,3579028655864109285390),(1333,23879015370781403396653070),(1334,10551803339584254976022),(1335,1585329197751197713),(1336,14094557334),(1337,12765709902292852490266),(1338,1071971074416271499),(1340,3579082731498653351962),(1341,9335124487216131956941),(1342,41875550185327804406229248822024077342),(1343,3579028681705518579744),(1344,3579028655864109285398),(1345,104576031409769848825667615),(1348,37782510941170765541015584),(1350,76171219038350535755956427),(1351,123155906789409),(1352,842261101920075918),(1353,1974462),(1354,10551785325185745502233),(1355,136905372590285),(1356,1589788262728417302),(1357,563003284097794077),(1360,716158662817660982),(1361,71939720325196013834436806),(1362,1058460275534569670),(1363,111225344855148633803726895),(1364,1562802403186180128),(1365,76171219038350535755956428),(1367,7637807833259963555985),(1368,6862999541770848927915),(1369,86446239720617418101612558),(1370,1058469622188753101),(1371,12765561280205473407007),(1375,1053962173398212751),(1377,986403780672577675),(1378,100953939995946005991702542),(1382,1292583126337929242),(1383,9335151511563212128460),(1384,123617277192009961460531234),(1386,309517351944682983435171766286),(1387,5132046388762565434281209823346868),(1389,616566981956874076480680198176),(1391,123708816728209),(1395,1135030266232520905),(1396,96718677547955176427749399),(1399,34155069322960886986653713),(1400,76171514199766513722564816),(1401,37783101309053012942479389),(1403,76473450412175104293585040),(1404,14094090375),(1407,19647258430245742634549270),(1408,1139544860908806301),(1409,6936818041062713122950),(1411,67705454140998943064186894),(1412,855771900802113671),(1413,1925310),(1415,15237573604870793191453),(1417,544757697290793403921059741836),(1418,37781330205429360616488985),(1419,14094033031),(1420,34155991763773754454695968),(1421,12323893258702270578760),(1422,29319808766378283138015261),(1423,1139536064882999453),(1424,1071985368806056137),(1425,2744641),(1426,1080950781651591198),(1427,11806353092076122865689),(1429,711652314142883979),(1432,1139539913106628796),(1433,1080977166776803382),(1440,8264843959344669401113),(1441,563003284097728541),(1443,9298140911124588765262),(1444,4612208489316651335712),(1445,1589907011662118944),(1446,37783396411922745173442592),(1448,1071970520297775179),(1449,1135009371148230714),(1452,8080534194079870984347),(1453,6530584301838933647389),(1454,1135043461982617789),(1455,4464548965583463874585),(1456,29319845686869884500394006),(1457,136349642924089),(1458,10552181678238582693913),(1459,554634920073753925085416341529),(1460,1085492869623152800),(1462,114857140170669537115316284),(1463,7748434236364347834515),(1464,1071984269831028904),(1465,1139544862318362829),(1466,4169401053257889218574),(1467,132504641462417),(1469,1085496717980852429),(1470,16711975116),(1471,9335124487215729164461),(1472,1135009371148263485),(1473,11806479192865622130720),(1474,11806479189566751637536),(1475,11806479192865622065184),(1476,1139547609687875765),(1479,1139539913106366621),(1480,797232803033186448),(1482,309514329630138468605683433504),(1484,7342241034486023798816),(1485,8855274878243026100282),(1486,130306826453197),(1487,616566981956874076480680189984),(1489,138554640253129),(1490,1585329197751590944),(1491,15571108047),(1492,76473450448206100000374941),(1493,4827792907501651959242183459061898),(1494,8781677113610308010119),(1495,29689028747281),(1496,8412701696994047139994),(1497,309519165923712737481087778833),(1500,1058449279075877039),(1502,8043618172539943247899),(1503,1288114707726852110),(1505,4169450606599229530144),(1506,11806479192865420779552),(1507,117269494144196338226946082),(1509,122407096840658888262115334),(1510,53329938096159),(1511,1026944424931295389),(1512,16174768287),(1514,11806208973589042167833),(1515,122105197422654854925770786),(1516,98967590600758),(1518,53329938096153),(1519,96723215838844011999059999),(1522,139102986346675),(1523,120960977551507),(1525,8301890604520210382990),(1526,1013412731167154318),(1528,193528878342176),(1529,3579082731498653696032),(1531,8117409665079062012051),(1533,932325396946477110),(1534,13577312602188029632529),(1537,61057653761021002545733686),(1538,5866708692315268587574),(1539,10551947455322220896270),(1540,136904230830104),(1543,1121521666239381658),(1544,1360178899908419598),(1548,616566986052623280678301663376),(1549,1026941125657837718),(1551,19647258443765338347929626),(1552,8264857500385557954656),(1553,98416425255046),(1556,10604478497),(1558,981872140075745370),(1559,1071980969417097350),(1560,981868288160776225),(1562,102815075917971),(1563,130855374209190),(1565,15168299174),(1566,124258706899078),(1567,34155733428283682287116320),(1570,986391685037899935),(1572,96718234826095207838384153),(1576,130857051480199),(1577,1139531115805270173),(1580,1585335794820972573),(1582,139103523446972),(1583,12322934001327489499150),(1584,927828388952268815),(1585,8080529691030267969695),(1586,788217906391621767),(1588,71939793922951296743555089),(1591,125359426871515),(1593,846779545021571229),(1596,855771350643646599),(1597,9335124487216131694765),(1599,1080977169931051089),(1600,1135026963334570077),(1601,8264857502583775559738),(1606,855771350912082059),(1609,855771900802211987),(1614,8855491084563197567006),(1615,990912328102027403),(1616,1058466873409249419),(1618,8892384605701536342192),(1620,10604142622),(1624,12765628834750780792858),(1625,11585037196439035723823),(1626,990912328639144093),(1628,9335174029561348661427),(1632,74962256311732560085754027),(1634,981899631557959818),(1635,29319845682389375690997777),(1637,309519165923789313519502458912),(1638,702614872478982169),(1639,9150666055327558205606),(1640,71939794188743396533059756),(1647,13355924648408021327914),(1648,76171219038350535755956365),(1649,711653963477475462),(1650,37783211917454912755327005),(1651,1139543211641249949),(1652,125359426871453),(1653,124806650757288),(1654,1026919682631073959),(1657,1012654900665982928595003260938),(1658,990912328102273181),(1659,1058466323049701515),(1661,129758144315562),(1662,127555094233223),(1665,1053941280395296874),(1666,1026919682631098536),(1672,8265123242997524987979),(1673,264946977058585753522872246294),(1674,1053944571010342955),(1678,100953939941839588544659470),(1681,1445714861195280458),(1684,279803768724178316658479456278),(1685,12322780866295170981919),(1687,11806425149670160719904),(1688,11806208974138932191257),(1692,1080965627274182828),(1698,136905574195384),(1699,12322861933837510909966),(1700,8892402629996791070865),(1701,1026944420635943057),(1704,1433759),(1705,309514329630138465305336471574),(1707,10588723865274101784601),(1709,8781442908838840877191),(1710,11142189240628413808657),(1716,1085497268340654256),(1717,1085491220019667089),(1721,123155504037921),(1722,1071985917487882413),(1724,86441553765684210439553055),(1725,1292601819042373664),(1728,136904834940982),(1729,136905372442797),(1731,136905573728425),(1733,10551893420373096783894),(1735,8855446014478036377647),(1741,279807093454708262015361998880),(1743,104576695564622343550132250),(1744,9298140877039728304144),(1746,8855419025868774957083),(1747,279803768724178326555694850080),(1749,16644784218),(1750,16913465468),(1751,16644276252),(1753,10551974491763392094230),(1754,8596691698436079353873),(1757,76167713706561583562072155),(1761,66498483964537087903039633),(1762,76472675473257231524511897),(1766,166029410197518),(1770,9298212975316300472413),(1773,586850375942205011821372760096),(1774,139103523578077),(1775,981870487184056384),(1776,1139547611097333965),(1780,32342344752912628957028366),(1783,74962256325243357222994054),(1786,136351924568119),(1787,16644522042),(1789,1080947480969617441),(1792,16644964464),(1793,9334903776195881705536),(1795,9298086840441269624910),(1799,940910601039015841510602686524),(1801,264946977058585738679398121486),(1804,9298140900131283918875),(1806,1117015866649149592),(1809,136355549823183),(1810,9298212957725321977899),(1813,8781708649256550097035),(1814,9150593983438795243670),(1815,125358554341518),(1824,76171182144862932320731270),(1826,76170370064718250629636177),(1827,1414224295265525786),(1831,1932106369059119136),(1832,4612208489316584226848),(1835,6899793937529641377825),(1836,36574175444396339576037408),(1841,1139531116342124698),(1842,104580717454789893650120730),(1843,47153494035810483368894497),(1846,98416962232458),(1848,76473450479738993235148974),(1856,1026944424797135051),(1857,34155991687204313848086545),(1858,14093967383),(1859,13355924648406880313391),(1861,14094557207),(1863,1053963823471001807),(1864,702645114417717281),(1868,96723215838846761113485341),(1870,74962256325243355343700102),(1873,8855279415932480438384),(1874,6862837375893064073265),(1878,954879131560116373),(1880,264946674421302480245042307086),(1881,16644915306),(1882,12765561280206010277919),(1883,37782879758955350617096239),(1895,16175194158),(1897,16174669983),(1902,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567231 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6a178c01505ed 0xfe46a8884d163a 0x198c1c48b7f07da 0x5442282f11426) (w 0x16ac42785b30bae 0xc42178c7bf10a6 0xbde2dc86631b06 0x212c05a87550ef1)) (q (w 0x19142b38ba7054e 0x19745ec82850512 0x1c6c2ed8a130cc6 0x1592144cd510fb6) (w 0x25ec254884b00f6 0x168c20f8419173a 0x49c17b88570512 0x262c3ed81e90072))) (q (q (w 0x35442ed86830e36 0x211427684f5109a 0x14bc17884e3075a 0x91c26187bf0392) (w 0x4546d9407b802a 0x35443ed4115824e 0x1a8c34b8399022a 0x1ec299871d11fe)) (q (w 0x72412384c30f3a 0x5442287bf06ce 0x1ee42e827f0b6e 0x4564298b7d048d) (w 0xb0450f812b0d4d 0x1d941a083430576 0x186c30088570d02 0x8ac0ba871d0e2a)))) (q (q (q (w 0x2d0c1238c591692 0x21440e485011536 0x5442287bf06ce 0x562db811500f6) (w 0x211a03dc3ad1c39 0x21c43bc4015802a 0xee421080d08257 0x75c0a2850881a3)) (q (w 0x106c5be89b682eb 0x53c429818304ff 0x9fc0bf4289802a 0x1264144837b1d5a) (w 0x53c4298cf5196a 0x12fc123427f802a 0x54429827f0a1a 0xa26261824684ff))) (q (q (w 0x109c589427f84fe 0x12d429086631712 0x214c123838316fa 0x1a0c3fd42f1802a) (w 0x8340c384e300b6 0x16e1c68bf70626 0x4944bd876f1095 0x61c0c0841b0842)) (q (w 0x22145dc8854841b 0xc2c6a2885705be 0x19c17f805b041a 0x21243fc88510ef2) (w 0x16e42386a310ba 0x52c0c58e850ff5 0x16c02f8183024a 0x1a8c00a8bf70bfa))))) (q (q (q (q (w 0x201438b89c50e3a 0x213442e824716fa 0x214c1ff884f04fe 0x265450d884680b7) (w 0x28c1ad8315014a 0x17c386897b0ef2 0x14420d84270842 0x13cc00a805b1626)) (q (w 0x2df4402871d0d12 0x217412384b510a6 0x21343ce81b705e2 0x1461ff884f04fe) (w 0xfb46978c0305fd 0x17fc56d8bf310ae 0xd847288655108e 0x1c7447f824709e6))) (q (q (w 0x16e40287150eca 0x1de410b801b0d59 0x1bb414d83bb0566 0x9240398571052e) (w 0xd6c4ca8cfb05fe 0x25ec42b884b0892 0x108c20b84251466 0x12fc02d8051145e)) (q (w 0x91c36289a116fa 0x13cc402871d0e26 0x1e740db82f110ba 0x214c13f884d0512) (w 0x6e3ed83ff109e 0x3dc23c83df0961 0x23f475a8061062a 0x1094426897b1262)))) (q (q (q (w 0x130c5be8511082e 0x1c7438986a312d6 0xffc42780150a66 0x13b400d88450fb6) (w 0x213c5e68853145e 0x6e12387db07fe 0x14615982c106ad 0x211a02dc067108d)) (q (w 0x5c3df414b8576 0x2f74427851d002f 0x4ac427420d8f3a 0x211c42981c9038a) (w 0x4120e2c20d0257 0x9fe0cf80b700aa 0xa2642984c1163d 0x1efa14bc2a9108d))) (q (q (w 0x71610681c50512 0x8364298871052d 0x1e455088310ff5 0x67a056c0ad00ea) (w 0xb7e05682898216 0x214c16f817118b9 0x2f6411d812285bf 0x196c1c28387020a)) (q (w 0x2b405a82df030e 0x67c0b98c5c85bf 0x2b416f8055020a 0x8ec18640ad90a6) (w 0x5cc08281230cc2 0x2dc13f805502de 0x1fea056c0ad017a 0x1d403c8aa1057e)))))) (q (q (q (q (q (w 0x2f62056c853015a 0xcc550805d1b8a 0x6a410680ad0062 0x4ac3df4033838a) (w 0x5c3ce40338066 0x194428a40178066 0x35ac40983ff0932 0x73c4278adf0eda)) (q (w 0x7140d48853108e 0x5e00b80330f3a 0x5c3ed81b5108d 0x1e7200bc0330f3a) (w 0x72c4278033897a 0x5c3bc884703a2 0x213c0e08032802f 0xce3df88470392))) (q (q (w 0xa5a02ec27f052d 0x6a4056c123020a 0x2f40b7805c817b 0x2dc02f805514c2) (w 0x17601981a910a6 0x1fec42381090551 0x1540d4816f01d2 0x1540d480ad0066)) (q (w 0x214c2108a610066 0xaa432d8104815b 0x214c0918a2f108e 0xe2a05ec0330352) (w 0x42614281711522 0x124a095c1a90511 0xee442a841f1aea 0x13cc33483e10cde)))) (q (q (q (w 0x21346628c6518f2 0x4ac0a081451542 0x424639884506d2 0x16f442b88470552) (w 0x2f407880ef08ba 0x2d41598d4b109e 0x214c02e8441015a 0xcc00b885d0352)) (q (w 0x1d403c87fa80bb 0xa5c28d8a60815b 0x214c08287fb01b2 0x6a409180230066) (w 0x6c36440bd80ba 0x1dc023804302fe 0x6a405e807500aa 0xaa200dc05d0066))) (q (q (w 0x3a40568847097a 0x6e019805d0036 0x2d405b85bd1a71 0x77c0dd817e80bb) (w 0x324c09f8669104a 0xaa4292805d015a 0x17c31a884713b6 0x12dc261890910b6)) (q (w 0xcc0d48853097a 0x6e00d81210236 0x17607080df094d 0x18a4074801d02fd) (w 0x211c154810b015a 0xcc0d488530c6a 0x216c42382a90102 0x1dc550829680ef))))) (q (q (q (q (w 0x6c05480310066 0x1743fd40778986 0x131c0c3804316ba 0x2f3c08f824702d6) (w 0x2bc05480771202 0x5c0d488530162 0x6c01880350066 0x214c6a58032806b)) (q (w 0xaa4550828880bb 0xc401981a9108e 0x6e02e80350036 0x211c0e884bd109d) (w 0x1b4a00dc01b0ef2 0xb84253403190a6 0x1764298756806b 0x2ebc3bc40338066))) (q (q (w 0xce00d879d0066 0x1e740198bdd109d 0xcac061401b8036 0x19343214033908e) (w 0x1d7442e84d50b16 0x15bc580870f0e72 0x15ac2a184eb00ce 0x23c0128c511052)) (q (w 0x122c3e787fb108a 0x21243fc885108f2 0x9603085d90036 0xacc1638ca510ad) (w 0x9425880f7136a 0xfb474083f7109a 0x1b4c4bd88550fb6 0x38bc2298aa500c2)))) (q (q (q (w 0x28d467484b90966 0x91c1e388470656 0x1743bc801b10a6 0x254089402590b6) (w 0x6740cb80d080ef 0x2c5c03b81d70062 0x39c112407790a6 0xe4442b817f1052)) (q (w 0x2a845f58b690842 0x214c0eb80310222 0x2b1204ac0f70036 0x10642d780a10d4a) (w 0x176c23185f70232 0x215c159868f0df6 0x26d434e869f05fe 0xc5418f881b03ea))) (q (q (w 0x211c19580950fb6 0x1e7402e87790036 0x28d41ff80251096 0x3dc25c885319d2) (w 0x9402e84b100ee 0x12cc25c885319d2 0x2560358eb080ef 0x170c4148a1b10aa)) (q (w 0x211422088470722 0x2fb401881a516d2 0x2863bc885303ae 0x1afc0bf837b01e5) (w 0x1f3c4d28125108a 0x34741f786f91496 0x14fc21085c310aa 0x212c00d844108c6))))))) (q (q (q (q (q (q (w 0x214c6748a3507fe 0x84a054c4b30972 0x11341638d1d1646 0x6c42988570b86) (w 0x111c21a40ad9096 0x3ec37f80191a3a 0x274c40d80670db2 0x211437788290572)) (q (w 0x214442a83ef0f9e 0x212c00d88490ff2 0x35a414e8b908033 0x2c2c2d78943137a) (w 0x173400c84af051e 0x2a4423832b015a 0x1e7402e8779062a 0x12e44298a35004a))) (q (q (w 0x110c426848b08f2 0x211a00cc3ff00ee 0x2845b48061015a 0x213400c87db03ae) (w 0x1de403b84430956 0xffc012884b00ba 0x6625c885319d2 0x1de423832b13e5)) (q (w 0xc455084210306 0x20a2018c01b03ae 0x24c442286ef00b6 0x23fc35180310fb6) (w 0x1fe442884350dfe 0x1743bc801b1092 0x12e44298ce9146a 0xfbc00c83cd0776)))) (q (q (q (w 0x67a018c0251096 0x1f6c0eb805b9542 0x1fea034c06100d2 0xc442684e11362) (w 0x214c67483ff10aa 0xf3425680690952 0x1de4012884b0032 0x15bc741403180ba)) (q (w 0x215c423832b18d2 0x188c522829d137e 0x1b2c2d9866302ee 0x2ad42e9854b1286) (w 0x12a401884af1616 0x33a425c84b30032 0x1de400d8853146a 0xffc012884b00ba))) (q (q (w 0x96123801c8033 0x6625d84bd0031 0x4ca018cd511051 0xd24176405d895e) (w 0x37da034cbe50cc2 0x18e400b40a1805a 0x2a6086880e802f 0x2b60028a3d185d)) (q (w 0x1032057c3db186d 0x10e433485d50b82 0xefc040845d060a 0x2c2440040b18772) (w 0x2da05ecc93191a 0x43c61040d187d2 0x39e31c801a81c3 0x21f2077c1cf1681))))) (q (q (q (q (w 0x3be02b80ef199a 0x1b9401fc03f10f5 0x1840c480271102 0x18e442386af00f2) (w 0xfc4404027908e 0x62431c863f0b32 0x11c0228075108e 0x18435780271002)) (q (w 0xfe1ca8556804f 0x116429850f02f1 0xa3433880db0c51 0xdcc05c40db8bd2) (w 0x112422588570ef2 0x9c452940f190a6 0x28d429c8505173a 0x172414684430976))) (q (q (w 0x13441f3856881e7 0xa407985c90d6e 0x139c0ae85ef021a 0x110c258885301b6) (w 0x217454c8c58820b 0x1efc09287db020a 0x6c65a84e713fe 0x213c22184b101ee)) (q (w 0x41642980db01e6 0x4264298443181d 0x8418a81e9016d 0x3dc03084b1146e) (w 0x1f6c00d818b031a 0x14cc38981590d32 0x17bc20e84250986 0x4940a7815d0a5a)))) (q (q (q (w 0x110c00d85390212 0x13b4297885301b6 0x1a8c227411b8aa6 0x14cc287871d145a) (w 0x1f6c079884f0236 0x36c221801b02b2 0x15a208dc4ed10a6 0x18a43138a2b0056)) (q (w 0x2b2015c44310a6 0x12408181610cd2 0x144c01587fb1606 0x294c08485390a92) (w 0x183c22186290a0e 0x214c06d828d05d6 0x49408d402b8aa6 0x3c453f402b8056))) (q (q (w 0xee4425884f0836 0x842e480f311e2 0x17bc37283c50792 0x4141f6815d0776) (w 0x36c01586a509ce 0x214c00d828d0bd6 0x11245b040218886 0x1c3442e88570a02)) (q (w 0x6c29784d10a8a 0x3a64423402b8fb6 0x1dc33140ad8036 0x1a6436c80ad10ba) (w 0x213c25d801b0316 0x12c407b810d0056 0xfcc20a884b079a 0x1a941d683b3173a)))))) (q (q (q (q (q (w 0x32d43df84e7024a 0xae22189ff0fb6 0x12bc205845b139d 0x3dc03bc4e7024a) (w 0x1f6c37280210036 0x28d4427844313fe 0x29aa056c8530056 0x102c4928829129a)) (q (w 0x12c451b83bb1096 0x27fc3ed802b015a 0x49435283ed0036 0x110c51586e509ce) (w 0x2b62218af88057 0x212c3868ba510ad 0x1dc4e78b9d00f6 0x213c3898a810882))) (q (q (w 0x57c0c580190d32 0x3dc08681110fb6 0x1c372802b015a 0x139c09280210036) (w 0x18f4355402b8886 0x162c2f0864280ef 0x26844e68759085e 0xcac3eb86d90dba)) (q (w 0x216c379884f097a 0x17c4423885700ee 0x1574036806f0006 0x212c42a8a6b0ac2) (w 0xee45ce83f307f2 0xf6c30b84a111e2 0x12c43df84a70776 0x138406f88450fb6)))) (q (q (q (w 0x30427e815301b2 0x494025802b0ff6 0x1fe435284e707da 0x110c429801b1092) (w 0xd2001c0210a86 0xdb45a483430c2e 0xae42e801b108a 0x7f43ed8e8516c1)) (q (w 0xac2c6815d02b2 0x11dc3df86c9024a 0x84221850d0a16 0x1c74340844909da) (w 0xc637884f174a 0xd600d884b10a6 0x28ac67e85971051 0x5740ac81fd0fb6))) (q (q (w 0xccc414404b8036 0x44c3788d51108e 0x13341f680051636 0x11406e804b0a0e) (w 0x1fe442881650a5a 0x23fc224849f0042 0x2e9438989a10e3a 0x6c4258c6f109e)) (q (w 0x216c26083e7079e 0xeb451680f7097e 0x214c2218003006a 0x29740bc88548097) (w 0x53c42e850707da 0x150c02587bf0a26 0x2e9438989cd0042 0x6c4258c6f109e))))) (q (q (q (q (w 0xd44298003075a 0x297425788548097 0x1de42b854310ba 0x16443ed824f0061) (w 0x1143df885514da 0x842a180770a26 0x1c4c4e6871d0d46 0x212c637884f174a)) (q (w 0x3dc260879d0036 0xc01a83ad145a 0x12c42288530886 0x55c3fd403190ae) (w 0x3645b087db0222 0xc41f686c9024a 0xd41d68a2d01ee 0x110c00d88570892))) (q (q (w 0xc637884f09da 0x211a018c84b10a6 0x5143df83e516b6 0xc637884f09da) (w 0x1efa01ac5cd10a6 0x28b4288850f0056 0xd43ed818b01ee 0x1a043518443024a)) (q (w 0x31bc42785330e3a 0xc276801b10a6 0xacc109402b908a 0x2df448483e5108e) (w 0x23fc221802b14a6 0x31bc42785330e3a 0xc276801b10a6 0xca015c0310b9a)))) (q (q (q (w 0x1e740c5818f007a 0x18a45be890901ee 0x1fe442884df082e 0x1a4c35188ff1092) (w 0x31bc42785330e3a 0xc276801b10a6 0x1734015809d0fb6 0xe3415740338062)) (q (w 0x28ac3bc894d1052 0x7f4473818d0dca 0x1b242c68ac3024a 0xac04e87db0066) (w 0x110c42580310b9a 0x14cc38e86a30042 0x6c4298c6f109e 0xd62015c00309da))) (q (q (w 0x18a40fe80f7021e 0x1a8c01084df0802 0x31bc42785330e3a 0xc276801b10a6) (w 0xc637280610056 0x6340fe81530fb5 0xc4283812514ea 0x8406580610dca)) (q (w 0x14cc38e86a3145e 0x6c4298c6f109e 0x1764015800309da 0x192c25140038056) (w 0x18ba010c4e310ae 0xbe41bc402b8fea 0x34bc58c827b0462 0x23fc2248aa71252)))))))) (q (q (q (q (q (q (q (w 0x2e9438b89c50e3a 0x25fa019c8470063 0x45400a828116b2 0x174c249403590ba) (w 0x16cc6508b8f008b 0x29a2025c52107f2 0x2ec43ed894d024a 0x1de429801b18a6)) (q (w 0xd845d2800d108d 0x1064386866310ae 0x36290801b082a 0x1dc22481c310ad) (w 0x212c02584e3001a 0xffc4278015006a 0x21744148115075a 0x268c68e4035848e))) (q (q (w 0x212c225806b0a6e 0x20a400d84e3046a 0x110417388568097 0x1b844ab85370a52) (w 0xd8442382b90736 0x2e3c509866317b2 0x12c290801b0b66 0x12e42e88290766)) (q (w 0x213c2248de110ad 0x1de220811507fe 0xfd4056c4e30469 0x212c4bd81150766) (w 0x2174123844100ee 0xf1c55284e280ef 0x3061d9845d046a 0x16cc5c7800d0089)))) (q (q (q (w 0x1afa006c5211052 0x18143018cb306c2 0x215468a83ef19be 0x32a40ea82d9001a) (w 0x2734060884b1af2 0x1c4c351868112d6 0x17c03b85370e3a 0x91c261804b0ef2)) (q (w 0x6c4228035109a 0x20a41ff884f10a6 0x45400a885d0a42 0x1fe44288032801b) (w 0x212a019c33d0036 0x2ea442b8033015a 0x20a442983ad0766 0x16cc0b283ff109e))) (q (q (w 0x148400683830cc6 0x3608a885d002a 0x1b144d088150865 0x1de438e871300d6) (w 0x1c3422084670a6e 0x16d42d7884b0566 0x36040108a970b9a 0xffc427801b10ae)) (q (w 0x91c0068829022a 0xa5412486308043 0x20e42b7856b042e 0x11242e988290566) (w 0x6c5d2871d0d8a 0x2c642b786ac8067 0x75405a8847127e 0x10ac00d8061129a))))) (q (q (q (q (w 0x2c6442340358892 0xa62022c01b0ade 0xd42b582170296 0x174c41483ad0066) (w 0x6c5d2871d0d8a 0x75402d40338842 0xf342198061129a 0x11401983bb095a)) (q (w 0x20a408a801508e6 0x10ac2ef82470986 0x2e9438989a10892 0x6c01083ff109e) (w 0x2dc49f856a8067 0x24fc05f403587be 0x1aec1dd856b0542 0x1b9a01ac03500c2))) (q (q (w 0x75442387db129a 0x214402f8045006a 0x10ac1d688490ff2 0x6c5d2871d0892) (w 0x14c34281d8806b 0x351c1ec85a90076 0x20d403580a5014e 0xd43bc8593057a)) (q (w 0x1a244d089c50066 0x1c7438987170d8a 0x59400d8449174a 0x10441ff884f002a) (w 0x18f40068829022a 0x174c01082470986 0x1b1460882148067 0x164c15e871d0ade)))) (q (q (q (w 0x30403087790a52 0x213c429801b1c5e 0x20a408a83b307fe 0x23dc42340358042) (w 0xcc38b8855138a 0xd44258449174a 0xffc427801b0042 0x16d2006c00d1052)) (q (w 0x1bbc006402185a2 0x215c01087788067 0xd642584490896 0x181c2f18a170685) (w 0x1c7434084db0de6 0x1c5c4e2871312d6 0xd84723403b974a 0x21542d986630b3a))) (q (q (w 0x217401d83ed07de 0x214427684f30556 0x1c7434088451092 0x95a01dc01b174a) (w 0x181c1a1834704ea 0x1ae401d8eb51962 0x1a044b5866d0cee 0x2a0438e871301f2)) (q (w 0x8442b8449174a 0x212c18a806f00da 0x21243fc80611c5e 0x4dc1d988530036) (w 0x2114261879d0bb6 0x45414887db0066 0xee00683ff109e 0x212c3bc80831c5d)))))) (q (q (q (q (q (w 0x378442b844908a2 0x1104389880510ba 0xec4988a690d32 0x213c429801b026e) (w 0x3408a83b307fe 0xee01988450fb6 0xd6220835d0069 0x16d442e82b31709)) (q (w 0x54288801b0056 0xae00685db022a 0x2db2022c01b1709 0x1c5c4e2882d0b4a) (w 0x10a2025c7150eca 0x1bac1fc86011412 0x17c025885110aa 0xb1416383210ef2))) (q (q (w 0x211c5ea83691706 0x1e74148885d008a 0x1a0400a85110986 0xd7442587150eca) (w 0x1c7447f802b10ae 0x45400680350a6e 0x21341ff884f0036 0x11601988450076)) (q (w 0x29a40c780fb025d 0x19d402f80b900c2 0xacc16380510ef2 0x2144593839b0662) (w 0x2f5435188490ff2 0x6c29b871d11fe 0x18b42df864e8097 0x1acc02583610cc6)))) (q (q (q (w 0x214c27186830e36 0x1444261879d0fb6 0x23fc0158857002a 0x45401a85370e3a) (w 0x21141ff884f0036 0x213402288470066 0x10a2015c00d0076 0xfe42d98b3102e6)) (q (w 0x1444022802b1492 0xec4268115002a 0xe1c2ca8bd88057 0x284c4c684a50952) (w 0x9246ad404590a6 0xd143fd82b300c2 0x5345c3836914d2 0x126c5f38847024a))) (q (q (w 0x1a0447f85db10a6 0x217400d85370e3a 0xac20f8415008a 0xeb41ff884f006a) (w 0xcc42287db001a 0x213408a80150a22 0x3200ac2470076 0x1cd2006c0151aa2)) (q (w 0xc0c1774015934e 0xce73388008057 0x222201ac5db0c39 0xce201dcb811452) (w 0x13b423a40458986 0x18dc02288d48097 0x16946cd404590a6 0xe3c557405189e6))))) (q (q (q (q (w 0x16e022887080a7 0x25f203bc721101d 0x26e022809b1246 0x2b32052c2b31369) (w 0x2d4a053c8fd026e 0x368429a403b8076 0x283444440ad8f0a 0x21f4440888310be)) (q (w 0x396442d40b58f86 0x12b425b891e8183 0x354c42e40cb808a 0x6c427884d108a) (w 0x123c00e40d98fb6 0x3c60228b7c81bf 0x3ce5bd80451235 0x2422081c0450771))) (q (q (w 0x1145174105808a 0x456022850a8213 0x28d208dc04505b9 0x11448f411f808a) (w 0x4ae0228a3a8243 0x2bc2099c0450a95 0x1145b4414b808a 0x586022858682bf)) (q (w 0x1d7a0b5c0450a19 0x114265416f808a 0x5de02285c282e7 0x2c7a0cbc0451835) (w 0x1145d641bb808a 0x716022894a8387 0x11920e4c0450f75 0x11450041d1808a)))) (q (q (q (w 0x77e022847683b3 0x18a20f4c04518b9 0x11468241f5808a 0x85e0228e2e841b) (w 0x3a02112c04512f9 0x1146ee4231808a 0x966022825884af 0x2f3a138c04506e5)) (q (w 0x1142de4275808a 0x9fe022835e84f7 0x1172142c0450ed9 0x1144124289808a) (w 0xa6602288de852f 0x33b214ec045140d 0x11404c42a1808a 0xaa602286588133))) (q (q (w 0x1b32155c04505b5 0x1145d442af808a 0xafe02285a0857b 0x2216dc0451201) (w 0x1143ab4009808a 0xb7e0228ad685bb 0x5e2107c045041d 0x11413c4179808a)) (q (w 0x68e02281a284f3 0x1b5a170c045066d 0x11426242e7808a 0xbbe022833e85d7) (w 0x8a20f2c04503c9 0x1142344229808a 0xbde022832885e3 0x5d208ec0450239))))))) (q (q (q (q (q (q (w 0x1140584175808a 0x36e02280da8163 0x5217cc04518dd 0x107423f4015808a) (w 0x3ce2e580f2808b 0x18cc308842301e1 0x45c1eb8118860b 0x2b441cc430d8826)) (q (w 0x1f7c592839a8623 0x225c26187a28627 0x63c31b80fd062b 0xc5218fc7390d46) (w 0xc5643b8637119a 0x2a4c1c6802d10c1 0xcce25d888e8653 0x1f8415980730629))) (q (q (w 0x218444b838f0082 0x173401686370cd6 0xc56445832905fe 0xc5431b8199112d) (w 0x12bc5bd8178862b 0xe8c1d087868653 0xce61c78c62866f 0x6f43bf82db111d)) (q (w 0x21dc3f08c290372 0xf5204ec09d0373 0xe6c1ce824b06e2 0x273447f883d0e7e) (w 0xe8452e85a50e72 0x224c15d8803074a 0x2262125c637062a 0x21dc04e824b060a)))) (q (q (q (w 0x185219fc637112e 0xebc2be84a9069e 0xe041be83490556 0x27412543418cd6) (w 0x225c19f83411132 0x27631c88770c6e 0xf34125c21d051d 0x9a412f81f9041a)) (q (w 0x156436881031286 0x18dc44b85ed0ac6 0x27431c8891095e 0x7740b9409d905e) (w 0x1ac44784410efe 0x10d4477842f0fc2 0x5ce1d0839f1a56 0x162c2d1816107d5))) (q (q (w 0xe840b986f90e66 0xcca0b9c88b074a 0x297439b86fd11de 0x222c44881731132) (w 0x18dc44b85d90ba6 0xe841cf809d0c72 0xc54449882f074a 0x97e7438890813b)) (q (w 0x218475b81731131 0x224c41782bb013a 0x9244a14173862a 0x22642ac86cf0206) (w 0x174c26e8563095e 0x21dc15d81731122 0x224c31c8637112e 0x274430882f062a))))) (q (q (q (q (w 0x21c11a41738856 0x62431c8163096a 0x97a124c1731116 0x6dc03084af063e) (w 0x223c3d1843f046a 0x12ec26180f1096a 0x18dc2ec8897078e 0x20bc1d283a10c72)) (q (w 0x5cc445809d10c2 0xaa204ec2490fc2 0x5ce2ea84af0b92 0x8d604783c90241) (w 0x31ec11f82a1199d 0x17413284dd0c56 0x17625785db071a 0x222a11fc98b0139))) (q (q (w 0x3dc37d81c511de 0x1f3c053870b00c2 0x21843f081b9066e 0xe7c11f838d0722) (w 0xc5444983a30742 0x29e31b8897013a 0x130c4888ce314a5 0x222a11fca7101e2)) (q (w 0xe440dc823f0de6 0xc5444983a1073e 0x110c31b8897013a 0x29e31c80a7111a) (w 0x6e6257805d01b5 0x2742ed80a70cd5 0x27631b88970666 0x29e2788b7301e1)))) (q (q (q (w 0x25ea04ec09d1091 0x12cc090423f8212 0xf8a124c5d9078e 0x10244e7811b09fe) (w 0xa0c21b89430b62 0x189418383530392 0x153c11c8495074e 0x12bc6288007000a)) (q (w 0x36ba12fc28f0ba6 0x265c6d68dab19ca 0xe3c0f186170fb2 0x9f431d82d7090e) (w 0x57c13085f70eb6 0x40c0bb894308c6 0x1744124801d0daa 0x153c11c825f08f2))) (q (q (w 0x142e984af18a2 0x174c335828f043e 0x2484150421f8976 0x7436a859b02ee) (w 0x87c26e8b0b0492 0x8e425785d318a2 0x5e210fc28f0a9e 0x262c152825f9286)) (q (w 0x174c2578c2f051e 0x174c12f421f843e 0x16cc0bc425f895e 0x99608d87d484c3) (w 0x40a13ec4a9043d 0xc72141c3c107ea 0x2f7a183c18f0c6e 0x1a643ac86d90c86)))))) (q (q (q (q (q (w 0x1f641a883070d3a 0x7840f1832b0ade 0xe244df8d510032 0xd841a589ab0352) (w 0x15041d3861706d6 0x198c2a2859b1426 0x23e41d4827d076a 0x15b402682650506)) (q (w 0x174c58582610a8e 0x78612f821f095e 0x87c25484bb0265 0x82c5b841e183c2) (w 0x78e17684af0ba6 0x6320f0c5d103c1 0x33ca10fc06d026a 0x96212fc09d01f2))) (q (q (w 0xe344d3801506f6 0x96600e80a6802b 0xdd2130c27b0bed 0x25ba132c1b51aae) (w 0x222213ec159071e 0x6cc3ef4283836a 0x6ce20287a10efa 0x1e7a183c91514f9)) (q (w 0x23fc544839d13fa 0x1fca18ac8050e3a 0x29ec0bc42838506 0xcce2e9831f895e) (w 0x266c6d58a5f17e5 0x230c5c88d68866f 0x1f541f683370352 0x250c0bb85af0ada)))) (q (q (q (w 0xcde0f085d3095e 0x39c219fc6450991 0x133c2d686630696 0x37c19f8177066e) (w 0x7c10e84790886 0x153c14784b11286 0x1b542e88179042e 0x1c1e68c510d06)) (q (w 0x83200fc5d3095e 0x251c6608cd10436 0x330206fc5d30abe 0x26220a3c3ad028e) (w 0x6a44cd8e010de6 0x15e412282430246 0x37c35e8147041a 0x12c417480d50776))) (q (q (w 0x1ec24586d1074e 0xfd41fe83eb03f2 0x16cc2b683ed082a 0x5e40f083ad1286) (w 0x7c2e984af0666 0x48e2e4813281bf 0x78a099c4af0916 0x37ba0a3c2ed0b06)) (q (w 0x99c0a386090416 0x12bc0bc83ad1286 0x174c00f81331c82 0x16bc72084191c56) (w 0x4cc0bc85d3095e 0x7e4026856d003e 0x5e44a1801f0266 0x18920a3c5d3095e))))) (q (q (q (q (w 0x99c1348c2f0952 0x5e44a1801f0016 0x2ac20bbc5d3095e 0xba415282210412) (w 0x33c1d38b0b0d7a 0x5dc0fc848b0da2 0x5e44a1801f028e 0x33e06f85d3095e)) (q (w 0x1ec206fc1d50bf5 0x140c49041478986 0xf34147417785be 0x16ea00fc01f0052) (w 0xd841c188831b4a 0x743198e0083c7 0x28942ec89d48413 0x215c0f182088417))) (q (q (w 0x4443f6810d0f62 0x141e680230416 0x6dc1cb41e3803e 0x176c16e82ff1182) (w 0x220a106c7ed0f62 0x1fb43d88397036a 0x6d40c5421b914a 0xb2c00a8883024a)) (q (w 0x8342b5821b05fe 0x8443f4878b0f9a 0x1fb43d88857079a 0x6dc4024015914a) (w 0x1c4c70084bb1182 0x78c47180150d32 0xa43d887ed0416 0x3dc011810d0222)))) (q (q (q (w 0x7c1e68005116a 0x2fcc2618dfa802b 0x2fca011c4f31c02 0x130c5808dfb1256) (w 0x3804014c8b509e2 0x12c423c802311c6 0x22d41f783cd002a 0x10ac00e801f11b2)) (q (w 0x6d625d8e008047 0x2332011c0231182 0x130c3d88883143a 0x23417f87ed1c02) (w 0x176414e8061011e 0x120401188a5038a 0xf3442b80150962 0x20142a288e2802b))) (q (q (w 0x9fc38981df0832 0x23344a08a1b0d32 0x18444182fd0fda 0xf1c61e843f010e) (w 0x3c425f88c10bb2 0x215c26187b1096a 0x78e40288e28047 0x1a641b087130412)) (q (w 0x22d43f6839704ca 0x220c45288570f62 0x32343c542099bf6 0x13cc54d8cc70f9a) (w 0xe642a18d22841b 0x11e41b085a3092a 0xa431983eb09e2 0x3a8c2e3820d11c6))))))))) (q (q (q (q (q (q (q (q (w 0x220c6fd8209064e 0xbfc42b84c30f62 0x22d446c83ef003a 0x5433485d3114a) (w 0x380431981e28053 0x99434c83610e26 0x6f442b87b1072e 0x130c70041e38fda)) (q (w 0x19aa0f1c1e30413 0x740f1838f0052 0x380445a82ff0856 0x1cf2014c8831182) (w 0x16ea0aec15b02ba 0x1ec20f1c8830876 0x49442b81e30412 0x54c0a487ed02b6))) (q (q (w 0x123452980f082a7 0x54c42b86391c02 0x624261816282a7 0x43c067415b90ae) (w 0x13cc4ad8b8283c7 0x8360d48c928413 0x1c44108c48b14e1 0x6a4017421b821e)) (q (w 0x215c09f810f033e 0x1f340e0802e8443 0x7063d888571106 0x37ec460424382b6) (w 0x56c064802f05b6 0xe4410d809710ae 0x90c110800b000e 0x25c106802e812f)))) (q (q (q (w 0x25e0ad81c110ae 0xe3c0a8863901e9 0x25e42b809710de 0x3d643782771629) (w 0x54608f85190a81 0x18cc1b085bb1105 0x14cc40284ed11c6 0x3f40c586990e26)) (q (w 0x38040a3c147036e 0x1fb40a988b510ae 0x56e0da88c1012e 0x19e20e0c09d13d1) (w 0x274336420d813a 0x88604e8bca8437 0x89a097c09d025d 0x2740614227813a))) (q (q (w 0x90e04e83aa8187 0x19a007c09d001d 0x2741864067813a 0xe641908d86813b) (w 0x220c299871d11fe 0xd841c1822d1256 0x134c471830509e2 0xa62698028845b)) (q (w 0x5401480231149 0x1ec2011c4d30a5e 0x12d4261821716ca 0x1c743518d510fda) (w 0x8c42b822d100a 0x169c11582c88053 0xd8432a839b0732 0x220c032833b05f6))))) (q (q (q (q (w 0x4946a880150fda 0x229402e88d91962 0x8c148838d0052 0x1c5447f896b0eca) (w 0x13cc402871d0e26 0x134c40c88cb045a 0x8e0ae81f4802b 0x30c4a0803d0315)) (q (w 0x1c7447f86a30d26 0x215c3d8853313ea 0x3dc08684ed01e2 0x232c0fa84e714a6) (w 0xa60de84431032 0x1c4c08b81690a65 0x2a5434e86990d1e 0x6f419380fd0b76))) (q (q (w 0x1ec40868af8807b 0x4940a787cd007a 0x215c46088830052 0x9f43f640298886) (w 0x2382014c6e50052 0x1ec41b08b5f01e2 0x2304441810b188a 0x139c276802314a6)) (q (w 0x54c39e80490886 0x44a024c02902ba 0x8c5298049020a 0x54c221802902ba) (w 0x14ac3f64023836a 0x220c12d8dfb037a 0x5470040299182 0xa44608023116a)))) (q (q (q (w 0x177411a4015836a 0xa6044873c8047 0x4ea024c1891779 0x6c472b405d8a5e) (w 0x30e17882ea80cb 0x13a08bc5d905ed 0x11ec09c404f8bb2 0x10c293413b926e)) (q (w 0x100411f84e88087 0x2ecc3bc40438086 0x2154423884510ba 0x110c273415390ae) (w 0xa0c25e87b682bb 0x2720b4c7f3035a 0x14cc29b8013026a 0x255c08c818b1282))) (q (q (w 0x3f40db86910cfe 0x13cc4b289308027 0x466087811c813b 0x1c7208ec7131749) (w 0x4dc42f4135844e 0x41c05441ad90f6 0x6c631b82628153 0x2c244bb84f31019)) (q (w 0x6d66498da1191a 0x203a0dbcc930bcd 0xcf461a8c831306 0x6fc3e641bd9612) (w 0x32c0e241bf8f16 0x6240b1801a8197 0x9c0df422d8986 0x50c136815f02aa)))))) (q (q (q (q (q (w 0x6940d08d73003a 0x6a41c78b091406 0x9e1168111000e 0x21ec440844d1d61) (w 0x1abc42f877d1106 0x1e220a1ca1d00c2 0x1dec3c0878309f2 0xbfc50e81430396)) (q (w 0x184045826d02be 0x280c0d28d73003a 0x44400381a91612 0x332003c027045a) (w 0x1c0cd801b0976 0xf342588443024a 0x22e08880e7019e 0x1b14340831b0529))) (q (q (w 0x344415d84db0e1e 0x93c0e788ad1182 0xd841828888819b 0x28441a2855102c6) (w 0x3994387870b0d02 0x33443c888310f6 0x290c2aa802d049e 0x6c17f808b00ae)) (q (w 0x19a41c8819b0386 0x8b40c48125000e 0x110c01380cf08f2 0x39c08883cd0962) (w 0x9e25d8162800f 0x67c03c801b1ae6 0x4440c481a9000e 0xb740d94007845a)))) (q (q (q (w 0x3361d8816a8117 0x130c13186370035 0x5560038143897a 0x57e17e808b0355) (w 0x742003c00702aa 0x52427241558966 0x327c03b41a58912 0x3345478007034a)) (q (w 0x5a20d2ca8f05fa 0x2a3c2448149007e 0x5a61fd8104807f 0xbf4003803f00ee) (w 0x5a417e403f834a 0x6041818a6482d3 0x3a42448b6f019a 0x1c0d4816900ee))) (q (q (w 0x3363258a8f05fa 0x3340a6814900ed 0x1c54781a5007e 0xfc04584bd007f) (w 0x6ac0f2813880ef 0x200201fc03f00ee 0xbe4142857b1d22 0x46400384b3023e)) (q (w 0x1de0cb810b02ea 0x7f400d863901b5 0x1c03b81570117 0x39c22140778232) (w 0x1c045407780ee 0x7d2045c03f0232 0x342066c10b01ce 0x18e40ae816b07c2))))) (q (q (q (q (w 0x35cc03a80550036 0x1dc0d4808b019a 0xcc407408b807e 0x4f4085819f00ea) (w 0x464003808b01de 0x22e01f80770352 0x55c0a2803313e1 0xfc08c80770116)) (q (w 0x8b40774033800e 0xecc07880c8807f 0x30b402e872a80ef 0x1dc00d408b8216) (w 0x2c4334805880ef 0xb840458c8d0512 0xe202cc0330352 0xe605b80bb047a))) (q (q (w 0xe205bc1410585 0x5c2918ae7083a 0x1d402a80b7003a 0x1c0d4810b0116) (w 0x2afc31c81e2802f 0xe2c38183ae8117 0x38b404584290516 0x5fc18780d701aa)) (q (w 0x2f40cd83010306 0x30c402e80391002 0x64c00d80070352 0xcc03b8059002e) (w 0x22e01f805f075a 0x32205dc13f1061 0x61c1c586390556 0x6a066c01b0352)))) (q (q (q (w 0x93c00841398192 0x13cc1b48497019e 0x200409c85f512ee 0x149417f800703fa) (w 0x4430b84868023 0x2ec0fd81fd101a 0x1c0c981a900be 0x1ffc00d80330c72)) (q (w 0x64c0d4805f0176 0x18e42434011800e 0x250c20784290cae 0x6840c186690716) (w 0x7ec1028011024a 0x2ec0fe81f9040e 0x6c01980070352 0xc0402f819300b2))) (q (q (w 0x16400b801b0116 0x4601f803300ee 0x6a43ff80bb1485 0x67c0b886628117) (w 0x3ac475b806112ee 0x340c29282ff0576 0x1cf402e859f019a 0x202410382050406)) (q (w 0x203440081fd03f2 0x6c01980070352 0x1da444440cd8326 0x3542aa8879075e) (w 0x2724618805d00f6 0x19a41c8817f06c2 0x34c05d80970916 0x39c0668c93027e))))))) (q (q (q (q (q (q (w 0x105413d841f0116 0x17c0088441083a 0x5c0c980070352 0xfc019807700b2) (w 0x293431c848a8023 0x40a045c01b0206 0x41402e40cd949a 0x1c045880d1002)) (q (w 0x16400b81930066 0x4401f803300ee 0x203c03b808a8023 0xfc00880070326) (w 0x9ac6c78eb6802f 0x3541d788bf118e 0x5fc03d80cf061e 0x7424580bb01a6))) (q (q (w 0x4fc00b805f0c72 0x1c0c982e1101e 0x21f4433801b0066 0x440db839105fe) (w 0x2c200bc1a9007e 0x67405b830105c6 0x19a400b810b01c2 0x6c03b8011036e)) (q (w 0x4601f80330352 0x46008822d1ae5 0x4400bc189004d 0xaec75b40118036) (w 0x4416e8c28804f 0xcc25e81b28067 0x130c0d840338022 0x6c008803305fa)))) (q (q (q (w 0xce04182fe8023 0x6a01fc14302bd 0x68200bc03f002e 0x4f408581bd00ca) (w 0xe3c00381a901de 0x1e00b8011007e 0x35cc0db81cf0179 0x5c003852b00ae)) (q (w 0x6a4008803f071e 0x369c549873c800f 0xbfc1c78007036a 0x30d40fc88cf1aa2) (w 0x39b419c4011864e 0x14ac00882ac802f 0x27c02988090ff6 0x75461a81f9002e))) (q (q (w 0xe3c646860d0222 0x7541c781bd017a 0x7f41588c3c8023 0x2e544bb40179612) (w 0xaec224880d055e 0x36c00e82070406 0x32401686390e7a 0x7f43ff87fb000e)) (q (w 0x5c01fc2ff1012 0x2c246498c8d017a 0x7540db8d5103aa 0xe4401f40178022) (w 0x203c0fe8c3d1002 0xfe00b83910022 0x2e941b0857710ad 0x25ac3408713068a))))) (q (q (q (q (w 0x13cc26d885d0e1e 0x345442a8a7907de 0x212c00f84790932 0x34258884d109e) (w 0x4400383cd005e 0x19a40e1839105fe 0x67c0a28125002e 0xfc03c81d50222)) (q (w 0xc4053886e80a7 0x11e453c84f310ea 0x18e41e6801d0962 0x1ff408880071bee) (w 0x2194431884510d2 0x514029885f10ce 0x4440e1819f024a 0x7540b2803f00f2))) (q (q (w 0xe4417f86690022 0x1cc46e14031802e 0x108c0bf403f8812 0x17e41f3810300be) (w 0x5f2029c27b04c2 0x14c02f82710606 0xb540d14053819a 0x38b413d85c50afe)) (q (w 0x19a407480eb01da 0x2ac03f85f880af 0x12840c0817f0056 0x39414b8053093e) (w 0x19a400881d500ae 0x43c00b813f01be 0x218c017884a8057 0x219c017884e80a7)))) (q (q (q (w 0x12c41dd80530d76 0x27245984053800e 0x217442a81bb0b66 0xaec5ca8eb10206) (w 0x213c602884b097e 0xfc4238845109a 0x120c06b8639048e 0x4400380530916)) (q (w 0x5c1c882ff0cd2 0x18409f81d50232 0xc408780df0102 0x5e2dc81028023) (w 0x122c01fc6390019 0xc400880970056 0xae06880388023 0xac0ea810905b1))) (q (q (w 0x15403a800503aa 0x4600881930216 0x1403e83cb1755 0xae08381fc800b) (w 0x5da018c59505fd 0x24144564039895e 0x215450c885680a7 0x15642588450f7e)) (q (w 0x2ddc4d684b70205 0x239c3ce877905a2 0x216c27a836716be 0x266c4cb8daf1bee) (w 0x15e05085cd0cd6 0x265c42e8b4d10b5 0x2a3c4e3803b1336 0x213202cc0a10312)))))) (q (q (q (q (q (w 0x284024805900ae 0xe62e680388093 0x1f2c45f84f514a1 0x1ccc4b882f30002) (w 0x2acc34f86c10d36 0x652000c189151e 0x33c00f80390266 0xbfc2e68001095e)) (q (w 0x12417f8073109a 0x6123842b0142 0x209c4d784411731 0x1b2c6738bd9059e) (w 0x3acc4cd802507de 0x266a024c42b0072 0x216c6d683690d16 0x1246fb8057932e))) (q (q (w 0x605082470002 0x42e6818903b5 0x12645c81048003 0x1664338d9f10d9) (w 0x66d580070001 0x47c0f382d11359 0x19ac00c82ef097a 0x11bc137405d8b9a)) (q (w 0x641f787791b5e 0x265c6d68eb300c6 0x7842e6818900ba 0x7cc759405d826e) (w 0x2846fb805d05fe 0x176000824703c2 0x150428e8ba304e9 0x6a409d8c2908de)))) (q (q (q (w 0x62412381e100ba 0x33a000cdab0002 0x3f43da405d81ee 0x17e4628a81020a) (w 0x2902000c0011311 0x7640f480090516 0x7dc61d406388aa 0x10f41518ca480cb)) (q (w 0x1bd419489af00c6 0xe4c2e683c7041e 0x42e6866b0312 0x36ec55b4063848e) (w 0x29c44d281070152 0x1f3c49884790d36 0xfdc1f68061011e 0x28c44bd843d00f6))) (q (q (w 0x23d44634077878e 0xcac53880f71502 0x11540ec81050902 0xca42e680770882) (w 0xcac40e4077826e 0x92425e8ca500c2 0x4dc194807708be 0x18c1238df7132e)) (q (w 0x2c5c01540638002 0xaa43e7847914e2 0xecc03d83ed00c2 0x28c44bd8093087a) (w 0x2015c3c70312 0x62403183930502 0x187a000c0071b56 0xd8c4e28bfd07a6))))) (q (q (q (q (w 0x239434f864706ca 0x24c4163844d1056 0x208409b831d0f1e 0x11440308a6880c7) (w 0x1de462878f1386 0x380203ec0610195 0x2a044cd40818002 0x472045cdf7026e)) (q (w 0x1c1423e8a8312d6 0x292c277806d041a 0x3fc46d83ef1dba 0x216c045805d0202) (w 0x26244cd84491042 0x2a02036cdf7026e 0x17cc258408b826e 0x1bcc38983bb12d6))) (q (q (w 0x33c42a83ef174a 0x1b431b808b01ee 0x266c4c48df70892 0x1b604082471b56) (w 0xb7419581af0fa1 0x7b436c8dad00b6 0x1ed204bc85b0d32 0x18c04b824d097a)) (q (w 0x18e09b898910b6 0x13ec5b1805b1b59 0xd9c09b8d1315fe 0x2adc24880c4813f) (w 0x8344b587051506 0x3e407d86d904a6 0xcac3ce81af13f2 0x1fe409b83ef00b6)))) (q (q (q (w 0x217202dc0190f7e 0x1efc04f805b15e6 0x18c31b80190ef2 0x37dc1f7813715de) (w 0x7847598dab1312 0x16e123808100da 0x32c105800b0225 0x17640418005038a)) (q (w 0x1de42288a68800b 0x1dc4e1863700c2 0x2e4cd83c71c02 0x115c72c805f10b5) (w 0x1417f802b0882 0x17640c4899b0016 0x36ac09b83c71c02 0x1b6451383988017))) (q (q (w 0x3a3c34c8dad0832 0x46c498837f12f6 0x12cc08f80610656 0x12bc0058249097a) (w 0x36ac6fb83c70e8e 0x16c2ec82470002 0x2e04780288003 0x60038001132d)) (q (w 0xa6196867b001d 0xae2e9831f0001 0xac25784430245 0xd72015c2470002) (w 0x216a02dc1050882 0x1c0438e405f8142 0x49c1b38ba51502 0x112442d88730fa2)))))))) (q (q (q (q (q (w 0xf3401b84b080c7 0x102c4d88753075a 0xde221868709c2 0x144c23a895311d1) (w 0x21cc031803709da 0x238445488db118a 0x98c123800100be 0x1ed201bc02b0312)) (q (w 0x49c01e8a8100b6 0x1c7447f8bde807b 0x13b40b585330982 0x110c745803c80b7) (w 0x1b94468403d90b6 0x138409287531502 0x3dc02185131cc6 0x62a02fc44314e2))) (q (q (w 0x574092806383da 0x17c474836900b6 0x216c2218a7101ee 0x231401b803d0fa2) (w 0x91c0c4826310e6 0x18dc00140378002 0x16e080818e807b 0x1d0202fc0a10005)) (q (w 0x20ec54081fd0882 0x1b607b85d9024a 0x4123803d006d 0x91c02f4037932e) (w 0x12f41a840778002 0x2bbc3c780970316 0x1a940ae83ed024a 0xf4700800305f2)))) (q (q (q (w 0x91c01b89891bee 0x1de4cb80770002 0x20617c82310d49 0x1dc01b8001048e) (w 0x13d44c24001800e 0x4bc4578674806f 0x2d443b34077826e 0x1d52041c4f31aa6)) (q (w 0x231c45587911c32 0x25e25a827a811f 0x17144de829f05ad 0x291c4b6409f8c16) (w 0x5e2050c9c70076 0x59c25780a781e6 0x2bc15f80088153 0x17146f0809f0476))) (q (q (w 0x18542e6866b0c16 0xf8400b40098aea 0x13c4004847102de 0x271c01d86e88013) (w 0xc2c49e81870db6 0x116418486490642 0x160405082fe802f 0x5c13581a31626)) (q (w 0x33840a5860b03d6 0x1c342d185c50566 0x2a42e68aab0766 0x23c26185750012) (w 0x5e00080090312 0x2194431896910d9 0x23fc1598b870ef6 0x2434081871d0b6a))))) (q (w 0x11c451f8ba3011e 0x62400480170882 0x26000803f0152 0x6242e282d10399) (w 0x2404b80090002 0x98002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,14697775158),(2,70730204160225930347004049),(3,33),(4,596754806825159971654707970079),(5,8855369496720516964464),(6,942134),(7,123323420671525002857275424),(8,123155973906577),(9,8701401337294232373236341236031513),(10,131953945624688),(12,15100780598),(13,442401),(14,121510666289266),(15,15771689074),(16,1121528812125151377),(17,116562125512839),(18,136354274689230),(19,37783101309038718284652591),(20,3925101312742167678799194081404364583195639833),(21,136355213951007),(22,16173719607),(23,87415134281760),(24,136902486597678),(25,113809185431598),(26,124258706907271),(27,29319808766378283138105373),(28,9335137998014477090930),(29,138550948626493),(30,14697832562),(31,115),(32,16712081584),(33,14698537099),(34,76171219038350535756062925),(36,8117414155484147163281),(37,12987503185538090393632),(39,116562125717646),(40,2535581007247682051848164851703840),(41,8265123232001669980187),(42,4868357723081329061295083405885472),(43,76171477229638546214010912),(44,7018293146508572174869041974296602),(45,10551785325735635435527),(46,15771516951),(47,1117025213437395058),(49,309504657042877322720369131542),(50,1017927325038231686),(51,1072086299564918101250582765585),(52,9335151500565209833618),(54,562087345465898484130499526687),(59,4421711386238358975924283461820422),(61,136354475909272),(62,130855776493583),(63,1099006416277102706),(64,123709756661874),(65,39548731685001956782655182660901789718),(66,139104865214519),(67,1022433677538484338),(69,29319808793396580555415574),(73,71938761044959085263569035),(74,264946674421302480245042307089),(76,8892285521559649763471),(77,1085484072321990795),(78,309514329630138465305336471566),(81,1121528262436192337),(82,53497365846896096621805582),(83,1085496717980631154),(84,136905372819570),(86,871585958248666644077842006032),(90,5111761502069503355922785470251040),(96,614052415218981403631745884192),(97,1121528813467205789),(101,130855776493710),(103,15771811954),(108,623989487689348250317785317398),(109,124259512303730),(110,8634062628076712550547),(113,116010960453811),(120,2040012),(122,4868318102953192130084776423186457),(129,14228750536),(130,1671321),(138,139103053766856),(139,9335106467319728701647),(143,1843404),(144,1071973273439879310),(149,16711950540),(154,7159938197743712403565036066562062),(163,5050914236986641284683454893776922),(165,9298280541963685699792),(168,139103322112160),(169,623994323982922511496608399392),(170,15101206673),(173,1080944732324888602),(174,120960977158258),(175,10604445729),(176,139104932814962),(177,16643448862),(179,136904969724018),(182,309519165923766780676683456544),(185,129206509224050),(189,279794095989244148338743451662),(194,9335174021863827783794),(202,589327769871621742178396586098),(204,16712081615),(211,542281209391555010140188172302),(214,981886977643372571),(220,1080993117883457650),(224,264949393471234821048244518918),(227,7784962898852928110624),(228,98968060395688),(236,132505379938511),(239,14832722120),(240,129207717544050),(241,129203287777394),(244,16980254908),(246,86745039536134485736423450),(247,1139547611097473229),(250,120406859235442),(254,124804368777350),(255,13578425000094364835885),(256,14905419600110310195234),(260,309514329630138468605683499040),(263,132505983991922),(264,113809521008754),(265,11807033183448947097632),(266,15570952358),(267,14228775054),(268,1324087979945549830),(269,1751918947952836614),(271,10551947481160811274251),(272,14942272545964605792262),(274,1085484072322023622),(275,8782530966035846037480816169443342),(276,136904030511261),(279,309512515282083773737479692314),(280,123709756661963),(281,1121528814205943982),(283,86869069873182),(289,14942313110800872046621),(291,2031731),(292,15101190286),(293,1058454775425720434),(294,86441553675610017862246425),(298,1022437525694963826),(299,16980386013),(300,9335174030110030938226),(302,8634058098081557733406),(303,15089589791725851959306),(306,23878683284364725808521241),(310,15100739608),(315,8855419042361449373723),(316,1071980970021077160),(317,132505379938449),(320,1695934),(323,1531950),(326,124259512238194),(332,9335110971468507898056),(336,98967590600871),(340,1071980970356891822),(341,9335173996571838972018),(350,9335137985368885264541),(358,29319402852422124786892825),(366,15100780689),(370,1139547608681250930),(371,9335106467318923386994),(381,114859759342597481028821024),(382,123155906756641),(383,1425454),(386,139104932561010),(387,5111761497232397998807281349951518),(392,8296297847301297351307029624668192),(393,96722920717973624549802014),(394,460559638407429735794497421344),(405,16644243513),(410,195614173428586314130256011281),(416,9335174028458817183858),(422,76473597981625192914854075),(424,1013393482733314071),(430,120410483581133),(442,86441110935733452277014553),(467,124258908258418),(475,139102919499930),(478,213859844022278),(494,130857051955366),(501,9335174027361251868786),(504,7707939643711617773690042519765057),(515,34155069282441135797829663),(543,1071970524526592142),(545,14698569842),(546,64475265903537215234865257122017591328),(565,9335151492319476555933),(566,132504641470609),(576,14295916658),(578,1139531116543623282),(581,14161174642),(590,124259109585010),(595,134154512908402),(599,15772442738),(614,8634062628074497851506),(619,19647073926784454924361742),(620,842271545871089778),(622,139104932946034),(625,15705333875),(629,134705409843314),(632,139104933027954),(635,139104664330354),(638,990912327095312498),(643,120410080493682),(651,43221496380180544797007894),(655,1139527816330846322),(664,1957934),(669,1556526),(670,1445708812069117983),(674,1139547610761887858),(678,139103389261938),(684,136904366006386),(689,136904969887858),(697,1621361843598065704),(699,1139543211104501874),(733,2398346975798534291481),(739,579413369261855658112780910706),(754,1589849285690908694),(762,1139547610090455154),(776,1139547610761625714),(777,1139534962686836850),(778,1139547610493157490),(780,297140067503942320619312709666),(784,1121511768487010418),(789,1139534963089514610),(790,9335174029561348718773),(793,1139547609687883890),(800,544756488992145071750031548561),(809,139102516559986),(815,1950076232918024206),(819,74962293205176722878677106),(825,15771877406),(830,279807093454649707523289243680),(832,3547451),(838,1008892086827352125),(842,1022612221130992629449635618845),(844,3383583),(849,3547423),(850,120960977551474),(852,8855419053355559501905),(856,3186983),(858,3350823),(859,1139547610090717298),(865,1139547609687761010),(866,3547439),(867,27808651491857247890653210),(872,124257364500594),(882,120406120915058),(891,309519165923762285324668370958),(899,12802603372845937917984),(900,13577312604387052888081),(929,13614206068893428342816),(935,279803768724115270662749421593),(936,224308426063926),(946,3416445),(948,589297241801150067164601507900),(955,1080977166776803392),(966,76473450488742895968469198),(1001,29319845736432572427624479),(1004,129203220398110),(1026,1585335794821455904),(1030,981864992377716826),(1035,15200626059232449781792),(1037,2398328957001978265617),(1039,34156139261156903793066016),(1054,130868618297737561342558240),(1055,23878683261842879380979743),(1057,309519165923762277076183547933),(1068,39881383643377746458808254021031510048),(1077,106390084321065885076414496),(1115,1058470171138973835),(1126,2398324453952106733582),(1150,10551947470165694996502),(1151,3547457),(1157,3383599),(1158,1585320400517603359),(1159,2892063),(1171,37783101309046414865981457),(1172,11806425149669892284448),(1175,1585329197751148561),(1177,86441775180659589822799886),(1182,792349331851415206456375836720),(1184,10551974489564368805902),(1185,1071985919098724522),(1188,14508844000472858901004302),(1190,927828388281180175),(1192,9298167939323516395550),(1195,3514721),(1196,2892097),(1200,23879015370789649801011222),(1201,16644292638),(1204,37782879903088132489469969),(1205,3383643),(1210,309519165923766794971609792538),(1212,6862904954082770862138),(1213,13960339658),(1220,16644685902),(1227,2031680),(1229,16644833376),(1232,3383631),(1242,19647110820264355939139598),(1250,3481969),(1251,1135030266030686301),(1254,3383659),(1256,9298280541963685740718),(1259,855771350912155801),(1260,267427390867211971266286649376),(1263,1139535512979595432),(1265,12987588814957059768352),(1266,15100788766),(1269,14056981969858187427872),(1275,1302574),(1297,13577366650333239574576),(1304,1053962173532463308),(1317,24181431311140196295327758),(1319,981868287690530839),(1321,120410617782426),(1324,11806479192865420607517),(1326,13356005721448725102666),(1332,3579028655864109285390),(1333,23879015370781403396653070),(1335,1585329197751197713),(1336,14094557334),(1337,12765709902292852490266),(1343,3579028681705518579744),(1344,3579028655864109285398),(1350,76171219038350535755956427),(1361,71939720325196013834436806),(1363,111225344855148633803726895),(1364,1562802403186180128),(1383,9335151511563212128460),(1384,123617277192009961460531234),(1386,309517351944682983435171766286),(1396,96718677547955176427749399),(1403,76473450412175104293585040),(1411,67705454140998943064186894),(1413,1925310),(1415,15237573604870793191453),(1424,1071985368806056137),(1429,711652314142883979),(1433,1080977166776803382),(1441,563003284097728541),(1443,9298140911124588765262),(1445,1589907011662118944),(1446,37783396411922745173442592),(1456,29319845686869884500394006),(1459,554634920073753925085416341529),(1466,4169401053257889218574),(1473,11806479192865622130720),(1475,11806479192865622065184),(1485,8855274878243026100282),(1486,130306826453197),(1487,616566981956874076480680189984),(1490,1585329197751590944),(1491,15571108047),(1503,1288114707726852110),(1505,4169450606599229530144),(1506,11806479192865420779552),(1507,117269494144196338226946082),(1512,16174768287),(1515,122105197422654854925770786),(1528,193528878342176),(1533,932325396946477110),(1539,10551947455322220896270),(1540,136904230830104),(1548,616566986052623280678301663376),(1551,19647258443765338347929626),(1553,98416425255046),(1559,1071980969417097350),(1565,15168299174),(1566,124258706899078),(1567,34155733428283682287116320),(1570,986391685037899935),(1572,96718234826095207838384153),(1580,1585335794820972573),(1583,12322934001327489499150),(1584,927828388952268815),(1586,788217906391621767),(1597,9335124487216131694765),(1599,1080977169931051089),(1600,1135026963334570077),(1614,8855491084563197567006),(1618,8892384605701536342192),(1624,12765628834750780792858),(1628,9335174029561348661427),(1637,309519165923789313519502458912),(1647,13355924648408021327914),(1653,124806650757288),(1659,1058466323049701515),(1674,1053944571010342955),(1684,279803768724178316658479456278),(1687,11806425149670160719904),(1688,11806208974138932191257),(1700,8892402629996791070865),(1705,309514329630138465305336471574),(1710,11142189240628413808657),(1717,1085491220019667089),(1725,1292601819042373664),(1733,10551893420373096783894),(1741,279807093454708262015361998880),(1747,279803768724178326555694850080),(1749,16644784218),(1750,16913465468),(1751,16644276252),(1754,8596691698436079353873),(1766,166029410197518),(1770,9298212975316300472413),(1773,586850375942205011821372760096),(1775,981870487184056384),(1780,32342344752912628957028366),(1786,136351924568119),(1787,16644522042),(1792,16644964464),(1793,9334903776195881705536),(1795,9298086840441269624910),(1799,940910601039015841510602686524),(1801,264946977058585738679398121486),(1809,136355549823183),(1810,9298212957725321977899),(1813,8781708649256550097035),(1826,76170370064718250629636177),(1831,1932106369059119136),(1836,36574175444396339576037408),(1870,74962256325243355343700102),(1874,6862837375893064073265),(1881,16644915306),(1883,37782879758955350617096239),(1895,16175194158),(1897,16174669983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567231 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5e3628dcd044d 0x1da047c2c50739 0x2e6c43140778646 0xd842dd87a4812f) (w 0x112400e86330986 0x1aa404b8137028e 0x16ec604409f9666 0x14c427830506c2)) (q (w 0xc9c00987368143 0x168c3cf85430b16 0x741f584c3030a 0xfbc42287fd10d2) (w 0x2ae436886510c6 0x9cc17a88510c31 0xd0c115831903e2 0x1a041cd8399068a))) (q (q (w 0x2434540871d11fe 0x18f400e863306c2 0x34c2055c0ab026e 0x18cc3d383610a7a) (w 0x2ac426801d0986 0x27e26e80a1013e 0x10b418c870714e5 0x238c0f6893311fa)) (q (w 0x383a050c1370892 0x23f402e831913d6 0x22ac1b4813703da 0x1aa404b80a1168e) (w 0xc9404740a19666 0x8040ff8444811f 0xbec110821b0e5a 0x1bc02d40ab8262)))) (q (q (q (w 0x16402e8b6080b7 0x87c047805b0156 0x1a8c4b589c50eca 0x1c4c38b871511fe) (w 0x211427985350e3a 0x1ff443a886310de 0x33c42a405990d2 0x3dc1b484f312ea)) (q (w 0x36442e884b10ae 0x354a037c1370312 0x1eda047c2090632 0x23c04580fd0986) (w 0x28431e805900de 0x122c1d34059813e 0x250c133880d1846 0x33c00f85590206))) (q (q (w 0x1be2ed84af0ac6 0x1a8c5c1805b00ed 0x18c486871d11fe 0x169440f82c50582) (w 0x101c17f806f1166 0xda445a880b0002 0x130c527405b90ca 0x22ec426800100b6)) (q (w 0x27c05080591136 0x1660008009007e 0x14c463822f109d 0x27c02c8867115a) (w 0x260008009007e 0x2e7435280211831 0x19ac07880450726 0x58422185cd0aea))))) (q (q (q (q (w 0x8606d84af097e 0x294c07e81251501 0x130c078879f008b 0x1660018443012e) (w 0x16e52981250b75 0xda426180f10f62 0x18e0b0844311c6 0x130c07880450f6d)) (q (w 0x2a02022c1610886 0x1c7409288ff15d2 0x1140788ba514a6 0x11622180630892) (w 0x130c078805b0f49 0x16402288ab06d2 0x110c00181610042 0x401f80090312))) (q (q (w 0x14dc40286a88043 0x16610e82a0808b 0x13a02dc1fd00c9 0x179410b404f896a) (w 0x574276849f0a66 0x29c407b804300da 0x43402d40438886 0x308c1d34063820e)) (q (w 0x293c32f40658956 0x29a429b81370e3a 0xfcc20e86a480db 0x393c39b406f86ba) (w 0x22e25f804e80ef 0x23e2fa80e30d6d 0xe4a04bc1fd1d39 0xa9c17f409f8522)))) (q (q (q (w 0x2ae1c882fe8143 0xbfa044c08905fd 0x177417f40918122 0x2c61488af6815f) (w 0x30f205bc291185d 0x319417f40bb8522 0x31614889d0817b 0x171a064ced305fd)) (q (w 0x22dc17f40cd8522 0x24e148809281a3 0xaa204cc2910131 0xa4411940d38522) (w 0x35e148827881ab 0xbfa06cc2910329 0xa440b94035806a 0x3860dc82fe81bf))) (q (q (w 0xbfa011c02305fd 0x1417f400b8016 0x38e5548cb0800b 0x18ca072c4b30aed) (w 0x1df2073c4ed06c2 0xac0b140e98022 0x275c05e89788057 0x36205ec0ab03a6)) (q (w 0x174c00f80cf03c6 0xc1c3f340d9895e 0x3b62798b9e81d7 0x20c22880330ef9) (w 0x2224441887b1aa6 0x194067408390fa 0xd6257803501a2 0x219a032c63901be)))))) (q (q (q (q (q (w 0x21ea068c85f0042 0x22243bb8d5301c2 0x18e407040ef90fa 0xac26e80ef0012) (w 0x8dc03280d100ba 0x21ea070c6390b0a 0x22243bb8d5301b6 0x101c44e40ef90fa)) (q (w 0x38407780211182 0x8dc02e806501a2 0x12bc01584dd0b0a 0x3644fb805d8c72) (w 0xac25d863900ba 0x59c053405d800e 0xac31c84af00ba 0x1e7c19380128057))) (q (q (w 0x217c43487fd0986 0x7740aa815080bb 0x13c01989e280cb 0x17d465c808e809f) (w 0x37d2047c6390056 0xd8469840a78976 0x130c17286e10f3e 0x58443280f100ba)) (q (w 0x219c6fb89f70fba 0x17642f8639014e 0x1840198ea51199 0x130c25a81210f3e) (w 0x21bc42f80d1078e 0x3c2070c5311bee 0x14c404883c7087e 0x3be0a2815c8123)))) (q (q (q (w 0x13b428088650f82 0x24f2079cccb0ed2 0x1c24193874911fe 0x2f43bd879f058e) (w 0x218c079803b0022 0x219c07087dd0122 0x21d42d2885f0c72 0xac436886f00ba)) (q (w 0x37dc25d85311bee 0x19ac2ec80d080bb 0x1512048c09f0fba 0x1b842d189570096) (w 0x1842025cd2f0cfa 0x12c1b086331bb6 0x24404388630097 0x18e46fa808f096a))) (q (q (w 0x219c02e886f10be 0x2f618a88648123 0x344078806f0986 0x21d443382bb0c72) (w 0x174048863710e6 0x34a068c85f10de 0x3c41d980d3810e 0x3bc43240e18bb2)) (q (w 0x366c01d84ed09e6 0x1f7407088630cfa 0x18dc2d2887301a2 0x18e4433809110ea) (w 0x21bc42f802b10da 0x10c201dc0a700ba 0x1c24035844d0b12 0x1c01d405d9aba))))) (q (q (q (q (w 0x1ae00081628077 0xb9423580311c05 0x13c407883c7075a 0x24616687a08063) (w 0x1c4a053c7770986 0x377c02783610d2a 0xc41d682e50f86 0x21ec0d680a701e2)) (q (w 0x13c401d887d02c2 0x29ba018c06b0c72 0x13e1ce86e112ae 0x16c10a848b00fd) (w 0x8c21f80890142 0x58400480f1078e 0x14c42788031096a 0x8e03586390a76))) (q (q (w 0x1dd449789590625 0xb94002879506c2 0x1f9c07883c70986 0xd844ec403193ee) (w 0x1e5431985a3064e 0x130c00e83eb04ba 0x1fac0b080310fc6 0x27dc2a180230fbe)) (q (w 0x1ac31c802b011e 0x9dc0ad800a8047 0x1fb425a8161042e 0x23043f6802113ee) (w 0x18e44fb80231106 0x6b2005c00700d6 0x1ddc6308a6902c2 0x27c33585d90042)))) (q (q (q (w 0x18e4035800b0312 0x22fc12788588047 0x1854190802310fa 0x27c33585d90ab6) (w 0x23c01d86390312 0x8e005802b00d6 0x176433580e1013d 0xc6005806b0c72)) (q (w 0x1f9c3f6804b0fc5 0xc4017807f8fbe 0x1ac31c803b0046 0x231a005c0070016) (w 0x3f40414023804e 0x3c4261806f0f42 0x49404840278a62 0xc6114815d0986))) (q (q (w 0x21ec0d684f301c5 0x21e43bb80b50062 0x18e44fb87df004e 0xac440806b0076) (w 0x1c43e800b1112 0x2014487824c804f 0x130c03787a110f6 0x27443d408381e2)) (q (w 0x1ddc63080b50062 0x21f401381890106 0xac005806b1112 0x2d2018c6390076) (w 0x21e43bb892701d2 0x18e401887df01c2 0x2204441806b0076 0x21f400588890056))))))) (q (q (q (q (q (q (w 0x1e42013c007004e 0xc9c07e806102f6 0x1edc037843f000a 0x8426180f1078e) (w 0xc6298802b0fe6 0x25ec3c183ed0fa5 0x1b422084511c8a 0x1bc21f800500c2)) (q (w 0x8426180f1078e 0x9c00586390056 0xec4fb806b0a62 0x1bc00280ea80db) (w 0x18e401580f1078e 0x164fb806b0016 0x150c1f6807714b9 0x13b44a880db0d4a))) (q (q (w 0x8dc00287e31996 0x18e4018836900da 0x27dc013806b0016 0x1bc07a40058076) (w 0x130c07887b10063 0x1447187ed0042 0x1ac005863913ee 0x14c5b34005804e)) (q (w 0x130c07887a900de 0x231c035803b0c72 0x4945b340538016 0x130c07887a914a6) (w 0x1f9c02980090886 0x18e400288c713ee 0x9c035800b0076 0x10fc03088cc800b)))) (q (q (q (w 0x3c41e387b70fe6 0x262ec84c301c2 0x1c740048ba51155 0x2c31c8e25107a) (w 0x9c15d802b00d6 0x9344594053800a 0x3c43d787eb00de 0x228a036c4c301c2)) (q (w 0x1a644ab806d174a 0x2e1c75b86d90dc2 0xec31c82bb00a6 0xac002802700d6) (w 0x1ec401887ec80a7 0x18e426180e101e2 0x2c471802700d6 0x8401787ec8063))) (q (q (w 0x9c01d80530062 0x8c45f402f800a 0xac002802f1182 0x1c013800b0076) (w 0x2e25d8996800b 0x14011c4bb00d5 0x1f740cc8020800b 0x219c42f806b000a)) (q (w 0xbe055866a804f 0x9e0028ecf004e 0xc606a85b901e1 0x66401dc16104b1) (w 0xac013803109c6 0x14016806b000a 0x9c0f7812a804f 0x9e003806b000a))))) (q (q (q (q (w 0x217a029c1d70185 0x1f72036c005005a 0x219c0cc8021005e 0x1403585cd005a) (w 0x2f203bc00700da 0x1f7426180f104aa 0x66402080210566 0x1b4016887510ce)) (q (w 0x1403b80c509c6 0x1c015806b004e 0x8e00680058046 0x9e00280010fb5) (w 0x36d430a402b93ee 0x1de4163804f0642 0x215c423808b0066 0x140158023109e))) (q (q (w 0x1de42288152805b 0x22a027c00510ae 0x213c016804f0066 0x140158023006a) (w 0xb401787da805b 0xb600380af000a 0xb43ed84bb0001 0x2016c9f7000a)) (q (w 0xb400287db0332 0x37a000c0af005e 0xb60008005001a 0x21c22083b31461) (w 0x216c42b8e231cb2 0x29c40878068805f 0x34c24084f70ca6 0x15c335802f041e)))) (q (q (q (w 0x213c011803d109a 0x14423884510b6 0xb401385d90002 0x23404380ba805b) (w 0x431a82490966 0x1442d802d004e 0xa02016c0050036 0x382017c001013e)) (q (w 0xbc0168005001a 0x8442740018002 0x1442387db001b 0x4402a40218002) (w 0x4002885d009e 0x27dc010402d8042 0xce0028846805f 0x1401acb330181))) (q (q (w 0x13e01780330002 0x212c06c804b0059 0xcc0278001000a 0x215c0108023005e) (w 0x86002884f000a 0x213468a812d183d 0x1efc00180d906ce 0x211400c82470576)) (q (w 0xac0108005108e 0xae0028857004e 0xaa016c0050005 0xcd2010c0210976) (w 0x212c3bc87bf1a2a 0x1442388450032 0x1c010402b8002 0x4002800c8043)))))) (q (q (q (q (q (w 0x1f6c01384bb0066 0x252006c007000a 0x443bc844b0572 0x34541f780370f7e) (w 0x19ac01c80ab10aa 0x213c02f884d00ae 0x1442388451096 0x1734011800d0002)) (q (w 0x17c01040278042 0xac4fb402f8046 0xbc0f080251ad6 0x8c00680210002) (w 0x96002801b004e 0x32013c0230059 0x82016c0210192 0xbe01280230152))) (q (q (w 0x255c1cc80e70a65 0x337c39c873711fe 0xc430a85430642 0x34542ba80ed10ba) (w 0x2134016802f10aa 0x940118021004e 0x212c00d8845108e 0x8e002884f0002)) (q (w 0x34546b584ed0d8d 0x21541f7802d0056 0x9c426812d005e 0x8c02987bf06ce) (w 0x211c422801b1096 0x340108001000a 0x161be8001804a 0x2006c2690001)))) (q (q (q (w 0x53c000401b89b2 0x8e0ac80008043 0x2012c3830001 0xd540004027871e) (w 0xb61a480008057 0x2017cbd10001 0x33dc0004031988a 0xde31080008067)) (q (w 0x201cc62b0001 0x334000404f89fa 0x156715800080a7 0x202bc0dd0001) (w 0x277c000405f869a 0x1ae63d800080d3 0x2036c2870001 0xd0400040778da2))) (q (q (w 0x600a80008107 0x35a00ac1c10535 0x176461d8ba70472 0xcbc1b783988113) (w 0x16002862c811b 0xad415b80290621 0xa636c8713001e 0x97c10c82510535)) (q (w 0x52047c0fb0d6a 0xadc5e386b10432 0x541968bc4802b 0x23c007871d11fe) (w 0x362c06380fb056e 0x1cc0148699031a 0x152007c0291216 0x2c2a00ac5d50806))))) (q (q (q (q (w 0x271402e408f804e 0x2da048c90b1342 0x1b42e984af0786 0x1dc0894095807e) (w 0x7c01f84af019e 0x1e94193884a813b 0x27601f809c813f 0x217400c8a590f7d)) (q (w 0x1efc58786d88143 0xec3bb8536814f 0x1a64389803f132e 0x21e442387df06ea) (w 0xbf443e806d0f42 0x2014352887a8157 0x17342ba814b151a 0x265c29b84410eee))) (q (q (w 0x21f401f80ab1112 0xdd434c8713013a 0x1e8443c88470fbe 0x2c1a055c2fd00da) (w 0xec00082bb0096 0x12e0368073007e 0x101c01ac0351335 0xfc000806d0096)) (q (w 0x2be01f81608097 0x1b8405780131135 0x212c4c4809f1892 0x227c403889d0f4a) (w 0xfc03680010096 0x11b408a878c8027 0x112c15985f70f1e 0x1ed40d388cd0882)))) (q (q (q (w 0x1734001803d0886 0xfc01d898900e6 0x147c2bb404b80da 0x36ac6f48daf004a) (w 0x3acc4c480730096 0x1b4009803b1336 0x2ac17e809d007e 0x2ccc37b884c8027)) (q (w 0x215442e884f0006 0xfc00082bb080e 0x2012025c06d00e6 0xc00b884d0e3a) (w 0x20fc428885d109e 0x1cc01f80410566 0x1a644a0401780da 0x234c3da88210052))) (q (q (w 0xa60398637107e 0x3c4268b4b1009 0x1fe4428879d0006 0x266c7598dad0052) (w 0xfc02580170656 0x15c595400f80da 0x11400bc1f5099a 0x1a644ab818b024a)) (q (w 0x462486d90dc2 0x2ac17e803f00da 0x3f404e88ab113a 0x14ca014c84b0f4a) (w 0xdc4ab8443168e 0xb4c1ce8ceb0dc2 0x10406282b305aa 0x3f440d87810052)))))))) (q (q (q (q (q (q (q (w 0x1e944258989013e 0x274036800f113a 0x4c01f80ab05fa 0x1b401d807e801f) (w 0x1d0c5534013807e 0xfc0368c9d0002 0x845a187b88053 0x20143f24017802e)) (q (w 0xe743708957002e 0x1fcc01480410566 0x27401f89630026 0xc9c3f387e305fa) (w 0x3c3ca80ab0fb6 0x2009c00b001f 0x994203836101ca 0x2f5a00bc03f00da))) (q (q (w 0x90c42d8213011a 0x1a641e884bb0db2 0x301c5258a6b1c26 0x21343df83ef0252) (w 0x214442a80030032 0xfc03980170ff2 0x12ec4c4401780da 0x27400980170053)) (q (w 0x36ba009c00f04da 0x36b43c7837705ba 0x206c00082b30082 0x18dc203883f04ca) (w 0xfc0368351064e 0x213456a87be802f 0x215442e80030032 0xfc0368073002e)))) (q (q (q (w 0x9b4009800b0052 0x2794003800f013a 0xef4394400b801e 0x2f0c1e9857300e2) (w 0xaac53f822316ea 0xfac36183ef0b46 0x14057801d10f6 0x18f4003806d10f2)) (q (w 0x1ddc01f80011102 0xc41b08cca801f 0x574266804d09da 0x4e00380230a0e) (w 0x317c2c782931445 0x1c5c4d089cd138a 0x21ec1f7886b0e26 0x3c44485a50026))) (q (q (w 0x21e401f80010eee 0x23c440800700da 0x21f40058997005e 0x4e047800a801f) (w 0x3e4cb84bb001d 0x64403a807900a5 0x90411d80bf0172 0x207c2be80a30c2a)) (q (w 0xd841558427083e 0x168c33086c3159e 0x1405783eb003a 0xaec003802709e2) (w 0x16036803f0002 0x141c25f81df02b9 0x2b200bc03f0046 0x27144ab801100ba))))) (q (q (q (q (w 0x3754640890b1342 0x369c36c86df0dc2 0x7622480071252 0x1d442d28ad10cf9) (w 0x1fe4428885510ba 0x1c03683270662 0x1e9a014c03f0002 0xa43db87af00a2)) (q (w 0x18f40368017003a 0x1401f8001000e 0x271c011815c802f 0x44346816d09da) (w 0x26844e2805d0f0a 0x312436c86df1216 0x1ea442788bf118e 0x4003806d002e))) (q (q (w 0x3c0098005007e 0x381c1f840178016 0x27145118c7f0022 0x312436d86df0eca) (w 0x1e9442588ab1146 0x2c0028017113a 0x415d80070026 0x16036800f007e)) (q (w 0x266c4c48007187d 0x14195806d001e 0x2a002c03f0002 0x12ec002c005005e) (w 0xfc0b180028023 0x5e008800b0312 0x1b6436f80910ef1 0x24a40428eb31312)))) (q (q (q (w 0x1b401f800100ca 0x4c002800f0016 0x1efa00ec0110656 0x36ac6d680191086) (w 0x38040c481631d66 0x3c005806d003a 0x4400b8013000a 0x16005802f000e)) (q (w 0xf041ee8059016d 0x184c24e806b0532 0x175401f806d095e 0x7241e5824a8017) (w 0xe400a806b0036 0x175401f84af0016 0x3e01686528017 0xb92005c00b0009))) (q (q (w 0x176401f80f10106 0x13c372805a8023 0x13b45518093087a 0x255c29b85330882) (w 0x265c494899b0dc2 0x1b42ec800100f6 0xfc002832b078e 0x1a6440b89968027)) (q (w 0x12c44b180f7031e 0x18420c865d09d6 0x92408f825712f6 0x44195801305ce) (w 0x1b40028089078e 0x4601f80010016 0x19ac0ec800f03d1 0x266a007c5cf007e)))))) (q (q (q (q (q (w 0x28c400181630086 0x1b4044800b00f6 0x44007803f0332 0x2cc6524003800a) (w 0x544118840d0162 0x24c21e8003022e 0x1b41e3800f12f6 0x4400285cf0016)) (q (w 0x35ec0c7400382be 0x21f443d888901fa 0x2e3ef87a1108e 0x1e9c008c1351009) (w 0x23343d487ab0f2e 0x1bc25d806d0012 0x22c030803f01e2 0x213c008885c8013))) (q (q (w 0x243fc8851109a 0x3c403784bb00da 0x260458061007e 0x1f6c4a8874f0fcd) (w 0x2c15d80090f2a 0x22c000806f00c2 0x1403684bb01e2 0x140cc8003007e)) (q (w 0x2312005c9970013 0x22401e80810086 0x922008c06d007e 0x400982bb0a2e) (w 0x37c00580090656 0x4e002806d007e 0x1846a482b31199 0x28c421e841900f6)))) (q (q (q (w 0x1ed43c7846112f6 0x352200ac5d90c6e 0x106403d8061014a 0x11844bd8a31087a) (w 0x206c00980150ef2 0xf1c2ec800b0656 0x4401f806d01be 0x29a009c0050012)) (q (w 0x13441a880a10032 0x29c459084790902 0x446d5801301ee 0xc0368dad01be) (w 0xfc00580090656 0x244b180050bb2 0xa040024003800e 0x6a001c003004e))) (q (q (w 0x110c146801f0066 0x1de2002c03f095e 0x130c001400980ce 0x252418b89b48017) (w 0x40c00689428023 0x1dc2a68095012e 0x174c01f84af003e 0x4e1f68960801b)) (q (w 0x26246d684f31a51 0x33c06f800d01ee 0x1f644cd8e011b56 0x2c002803f00da) (w 0x3401f80a8801b 0xeec0098054802b 0x1dc07b80b70cce 0x1b44c480cf003e))))) (q (q (q (q (w 0x12bc00a800d0b96 0x1b42578089007e 0x782006c673007e 0x1c006803f000a) (w 0x3607b81f4800b 0x265a008c4d70021 0x176403e40138016 0x101c15d89890022)) (q (w 0x2c00180131c02 0x18c108401180da 0x25ec065804717f6 0x562ec8003007e) (w 0x110459984510ef2 0x213c42d88571cb2 0x1b40058011108e 0xb41db85768023))) (q (q (w 0xfc2e6866b0056 0x129c02f8576802f 0x19ac2218017090a 0x5e008803f0b9a) (w 0x329403482d50161 0x41425b8577001e 0x83c001806d0112 0x11b415e400f807e)) (q (w 0x1f443c78025096e 0x20fc6f482b30572 0x36ac31b898900e6 0x1b4007899b1d66) (w 0x4400580050006 0x15da00cc0170026 0x37a43df8025096e 0x1b4007894d1096)))) (q (q (q (w 0x1442a803f0006 0x644278017109a 0x2efc006400f8022 0x1c4c5f8815c801b) (w 0x31646d740178d32 0x1a6438980170042 0x346c540179b5a 0x266c4c48073002e)) (q (w 0xfc005800f00da 0x340378104801b 0x412006c003007e 0x49425b827b0c82) (w 0x384c15987d10f1e 0x1cc41f8de912d2 0x13cc31b800300da 0xfb40e38a70802f))) (q (q (w 0x12dc04d822500c6 0x13cc00b8989078e 0x266c7598dab1b5a 0x2c001820f132e) (w 0x3c0068011007e 0x4940244017800a 0x212c4b48e130ef2 0x13cc001806d129a)) (q (w 0x54004871c8033 0x32c25b8099100a 0xc01f820f0032 0x213442887f90b9a) (w 0xd841bb87bf00da 0x217442684f3169a 0x211c427885510b6 0x44007800d002e))))))) (q (q (w 0x2c4b1800b000a 0x12f40014005800e 0x222002c0050013 0x58c01a400d810e) (w 0x1b400084b7001a 0x140c48003007e 0x12000c0130016 0x240038001005e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h91 h96 h97 h107 h108 h111 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2567231 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3988 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R Z900 u2 2) 18),Z1893,(R u59 Z2916 59)⟩,⟨⟨Z335,(R Z4074 u96 96),Z335,Z335⟩,(R u82 Z1108 82),(R u107 Z2093 107),Z3339⟩,⟨Z529,(R u82 Z1316 82),Z2345,Z3703⟩,⟨Z720,Z1535,Z2691,Z3906⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z964 u91 91),(R u98 Z1944 98),Z2992⟩,⟨⟨Z372,Z4107,Z372,Z372⟩,Z1161,(R u108 (R u98 Z2157 98) 108),Z3465⟩,⟨(R u108 Z607 108),Z1394,Z2375,Z3767⟩,⟨(R Z773 u111 111),(R u34 (R u1 Z1666 1) 34),(R Z2752 u125 125),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),Z2011,(R u59 Z3080 59)⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,Z1197,(R u108 (R u107 Z2258 107) 108),Z3540⟩,⟨Z646,(R (R Z1469 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3827⟩,⟨Z789,(R u115 Z1778 115),Z2800,Z3945⟩⟩,⟨⟨⟨Z300,Z4051,Z300,Z300⟩,Z1059,Z2047,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,Z2320,Z3618⟩,⟨Z666,Z1500,(R u115 Z2632 115),Z3868⟩,⟨Z816,(R u108 (R u98 Z1836 98) 108),Z2871,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z906 82),(R Z1900 u97 97),Z2946⟩,⟨⟨Z342,(R Z4078 u96 96),Z342,Z342⟩,(R u82 Z1119 82),(R u107 Z2103 107),Z3399⟩,⟨Z543,(R u82 Z1325 82),Z2359,Z3735⟩,⟨Z724,(R Z1547 u96 96),Z2710,Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4017 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),Z1955,Z2998⟩,⟨⟨Z380,Z4112,Z380,Z380⟩,Z1177,(R u108 (R u107 Z2198 107) 108),Z3491⟩,⟨Z622,Z1401,Z2379,Z3793⟩,⟨Z777,(R u34 Z1720 34),Z2768,Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4036 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1023,Z2019,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4144,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,(R u108 Z2265 108),Z3553⟩,⟨Z651,Z1474,(R Z2539 u97 97),Z3832⟩,⟨Z793,(R u107 Z1790 107),Z2805,Z3952⟩⟩,⟨⟨⟨Z309,Z4057,Z309,Z309⟩,Z1069,Z2054,(R u127 Z3261 127)⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,Z1271,(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z690,Z1504,(R (R u115 Z2644 115) u123 123),Z3877⟩,⟨(R Z826 u96 96),(R u108 (R u98 Z1840 98) 108),(R (R Z2884 u55 55) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4003,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z912 82),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z346,Z4093,Z346,Z346⟩,Z1129,(R u34 Z2122 34),Z3437⟩,⟨(R u107 Z556 107),(R u82 Z1332 82),Z2364,Z3756⟩,⟨Z752,(R u127 Z1599 127),(R (R Z2726 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),Z3016⟩,⟨⟨Z386,Z4126,Z386,Z386⟩,Z1181,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3498⟩,⟨Z631,Z1411,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3801⟩,⟨Z781,(R u98 Z1737 98),Z2783,Z3936⟩⟩,⟨⟨⟨Z247,(R Z4042 u91 91),Z247,Z247⟩,Z1039,Z2031,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u108 Z2275 108),Z3595⟩,⟨Z656,Z1479,(R u34 (R u18 Z2561 18) 34),Z3852⟩,⟨Z797,(R u34 Z1800 34),(R u127 Z2841 127),Z3959⟩⟩,⟨⟨⟨Z319,Z4062,Z319,Z319⟩,Z1075,Z2059,Z3319⟩,⟨Z498,(R Z1285 u91 91),Z2331,Z3649⟩,⟨Z703,Z1513,Z2665,Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z1874,(R Z2906 u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z941 u51 51),(R u98 Z1937 98),Z2966⟩,⟨⟨Z350,Z4101,Z350,Z350⟩,(R (R Z1154 u31 31) u55 55),(R u108 (R u98 Z2145 98) 108),Z3460⟩,⟨(R Z590 u44 44),(R u59 Z1351 59),Z2369,Z3762⟩,⟨Z762,(R (R Z1629 u31 31) u64 64),(R Z2747 u125 125),Z3921⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4027,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),(R Z2006 u111 111),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1190,(R u108 (R u107 Z2254 107) 108),Z3524⟩,⟨Z637,(R (R Z1441 u91 91) u96 96),(R (R Z2461 u44 44) u64 64),Z3809⟩,⟨Z785,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793,Z3940⟩⟩,⟨⟨⟨Z277,(R Z4047 u91 91),Z277,Z277⟩,Z1051,Z2042,Z3222⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1230 u96 96),(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨Z660,(R Z1496 u125 125),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z808,(R u34 Z1815 34),(R u127 (R u115 Z2849 115) 127),Z3963⟩⟩,⟨⟨⟨Z331,(R Z4067 u96 96),Z331,Z331⟩,(R u18 Z1089 18),Z2064,Z3327⟩,⟨Z513,(R u18 Z1299 18),Z2338,Z3682⟩,⟨Z713,Z1525,(R u115 Z2680 115),(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R Z2910 u128 128),(R Z3983 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3989,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),Z1894,(R u59 Z2926 59)⟩,⟨⟨Z336,(R Z4075 u96 96),Z336,Z336⟩,(R u82 Z1109 82),(R u107 Z2094 107),Z3341⟩,⟨(R Z536 u43 43),(R u82 Z1319 82),Z2356,Z3704⟩,⟨Z721,Z1536,Z2699,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u98 Z1948 98),Z2994⟩,⟨⟨Z375,Z4109,Z375,Z375⟩,Z1163,(R u108 (R u98 Z2158 98) 108),Z3467⟩,⟨Z612,Z1395,Z2376,Z3769⟩,⟨(R Z774 u111 111),(R u34 (R u1 Z1668 1) 34),Z2753,Z3926⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4033,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1011 82),Z2013,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R u108 (R u107 Z2259 107) 108),Z3542⟩,⟨Z647,(R (R Z1470 u31 31) u61 61),Z2488,Z3829⟩,⟨Z790,(R u115 (R u107 Z1780 107) 115),Z2801,(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z305,Z4053,Z305,Z305⟩,Z1063,Z2051,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1236,(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨Z669,Z1501,(R u115 Z2636 115),Z3873⟩,⟨Z818,(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z907 82),(R Z1901 u97 97),Z2947⟩,⟨⟨Z343,Z4079,Z343,Z343⟩,(R u82 Z1120 82),(R u107 Z2106 107),Z3424⟩,⟨(R u107 Z545 107),(R u82 Z1328 82),Z2361,Z3738⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1548 u96 96),(R (R Z2721 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z981 18),Z1958,Z3001⟩,⟨⟨Z382,Z4113,Z382,Z382⟩,Z1178,(R u108 (R u107 Z2200 107) 108),Z3493⟩,⟨Z626,Z1404,Z2380,Z3794⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2779,Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4038 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1027,Z2020,Z3177⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1211,(R u108 Z2266 108),Z3582⟩,⟨Z652,Z1475,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z794,(R u115 Z1791 115),(R u127 Z2834 127),Z3956⟩⟩,⟨⟨⟨Z310,Z4058,Z310,Z310⟩,Z1070,Z2055,(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128)⟩,⟨Z491,Z1280,(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z694,Z1507,(R (R u115 Z2645 115) u123 123),Z3878⟩,⟨(R Z828 u96 96),(R u98 Z1841 98),Z2897,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4004,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z347,Z4095,Z347,Z347⟩,Z1132,(R u34 Z2125 34),Z3439⟩,⟨(R Z559 u91 91),(R u82 Z1334 82),Z2365,Z3758⟩,⟨Z755,(R (R Z1600 u91 91) u96 96),Z2732,Z3918⟩⟩,⟨⟨⟨Z184,Z4024,Z184,Z184⟩,(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z3017⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,Z1182,(R u108 (R u107 Z2250 107) 108),Z3500⟩,⟨Z632,Z1412,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3803⟩,⟨Z782,(R u98 Z1739 98),Z2787,Z3937⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4043 u91 91),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1043,Z2039,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,Z2276,Z3596⟩,⟨Z657,Z1484,(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z804,(R u34 Z1802 34),(R u127 (R u115 Z2843 115) 127),Z3960⟩⟩,⟨⟨⟨Z320,Z4063,Z320,Z320⟩,(R u18 Z1077 18),Z2061,Z3321⟩,⟨(R Z509 u66 66),Z1288,Z2332,Z3651⟩,⟨Z705,Z1514,(R Z2671 u51 51),Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R Z2907 u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4010,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z950 115),(R u98 Z1938 98),Z2972⟩,⟨⟨Z351,Z4104,Z351,Z351⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3462⟩,⟨(R u108 Z601 108),(R u59 Z1356 59),Z2370,Z3763⟩,⟨Z764,(R (R Z1630 u31 31) u64 64),(R Z2748 u125 125),Z3922⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4029,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1007 82),(R Z2008 u111 111),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1191,(R u108 (R u107 Z2255 107) 108),Z3525⟩,⟨Z638,(R (R Z1442 u91 91) u96 96),(R u108 Z2472 108),Z3813⟩,⟨Z786,Z1746,Z2794,Z3942⟩⟩,⟨⟨⟨Z282,(R Z4048 u91 91),Z282,Z282⟩,Z1053,Z2043,Z3223⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1232 u96 96),(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨Z663,(R Z1497 u125 125),(R u115 Z2621 115),Z3861⟩,⟨Z810,(R u108 (R u98 Z1827 98) 108),(R u127 (R u115 Z2850 115) 127),(R Z3964 u91 91)⟩⟩,⟨⟨⟨Z332,(R Z4069 u96 96),Z332,Z332⟩,(R u18 Z1094 18),Z2083,Z3328⟩,⟨Z517,(R u18 Z1303 18),Z2339,Z3684⟩,⟨Z717,Z1532,(R u115 Z2681 115),Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R Z2911 u128 128),(R Z3984 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),Z1898,(R u59 Z2927 59)⟩,⟨⟨Z340,(R Z4076 u96 96),Z340,Z340⟩,(R u82 Z1113 82),Z2096,Z3373⟩,⟨Z539,(R u82 Z1322 82),Z2357,Z3706⟩,⟨Z722,Z1545,Z2700,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),(R u98 Z1949 98),Z2995⟩,⟨⟨Z377,Z4110,Z377,Z377⟩,Z1166,(R u98 Z2160 98),Z3488⟩,⟨Z618,Z1399,Z2377,Z3773⟩,⟨(R Z775 u111 111),(R u34 (R u1 Z1669 1) 34),Z2755,Z3928⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4034 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1012 82),Z2016,(R u108 Z3111 108)⟩,⟨⟨(R u1 Z415 1),Z4139,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1200,(R u108 Z2261 108),Z3543⟩,⟨Z648,(R (R Z1471 u31 31) u61 61),(R Z2512 u51 51),Z3830⟩,⟨Z791,(R u107 Z1781 107),Z2802,Z3949⟩⟩,⟨⟨⟨Z307,Z4055,Z307,Z307⟩,Z1064,Z2052,(R Z3228 u125 125)⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,Z1259,(R Z2324 u111 111),Z3620⟩,⟨Z671,Z1502,(R (R u115 Z2641 115) u123 123),Z3874⟩,⟨Z821,(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z909 82),(R Z1903 u97 97),Z2958⟩,⟨⟨Z344,Z4083,Z344,Z344⟩,(R u82 Z1121 82),Z2109,Z3432⟩,⟨(R u107 Z547 107),(R u82 Z1329 82),Z2362,Z3739⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 Z1594 127),(R (R Z2722 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4019 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z982 18),Z1962,Z3004⟩,⟨⟨Z383,Z4124,Z383,Z383⟩,Z1179,(R u108 (R u107 Z2205 107) 108),Z3495⟩,⟨Z628,Z1406,Z2381,Z3799⟩,⟨Z779,(R u98 Z1735 98),Z2781,Z3933⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4040 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1032,Z2021,Z3194⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1212,(R u108 Z2267 108),Z3589⟩,⟨Z653,Z1476,(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z795,(R u115 (R u107 Z1792 107) 115),(R u127 (R u115 Z2837 115) 127),Z3957⟩⟩,⟨⟨⟨Z315,Z4060,Z315,Z315⟩,Z1072,Z2056,Z3317⟩,⟨Z492,(R Z1282 u91 91),Z2329,Z3642⟩,⟨Z701,Z1510,(R (R u115 Z2646 115) u123 123),Z3879⟩,⟨(R Z829 u96 96),Z1852,Z2898,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z348,Z4097,Z348,Z348⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),Z3445⟩,⟨Z568,(R u59 Z1345 59),Z2367,Z3759⟩,⟨Z758,Z1620,Z2736,Z3919⟩⟩,⟨⟨⟨Z185,Z4025,Z185,Z185⟩,(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,Z1184,(R u108 (R u107 Z2252 107) 108),Z3506⟩,⟨Z633,Z1413,(R (R Z2459 u47 47) u64 64),Z3806⟩,⟨Z783,(R u98 Z1740 98),Z2788,Z3938⟩⟩,⟨⟨⟨Z275,(R Z4045 u91 91),Z275,Z275⟩,Z1044,Z2040,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,(R (R Z2297 u47 47) u61 61),Z3602⟩,⟨Z658,Z1485,(R u98 (R u82 Z2583 82) 98),Z3855⟩,⟨Z805,(R u34 Z1811 34),(R u127 Z2846 127),Z3961⟩⟩,⟨⟨⟨Z328,Z4064,Z328,Z328⟩,(R u18 Z1081 18),Z2062,Z3323⟩,⟨(R Z511 u66 66),(R u18 Z1290 18),Z2333,Z3661⟩,⟨Z707,Z1515,(R u115 Z2678 115),Z3897⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z2908,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u115 Z953 115),(R u98 Z1942 98),Z2978⟩,⟨⟨Z352,Z4105,Z352,Z352⟩,Z1157,(R u98 Z2151 98),Z3463⟩,⟨(R u108 Z604 108),(R u59 Z1357 59),Z2371,Z3764⟩,⟨Z767,(R (R Z1631 u31 31) u64 64),(R Z2750 u125 125),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),(R Z2009 u111 111),Z3071⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1192,(R u108 (R u107 Z2256 107) 108),Z3536⟩,⟨Z639,Z1447,(R u108 Z2474 108),Z3823⟩,⟨Z787,(R (R Z1770 u43 43) u51 51),Z2795,Z3943⟩⟩,⟨⟨⟨Z287,(R Z4049 u91 91),Z287,Z287⟩,Z1057,Z2044,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4161,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1233 u96 96),Z2307,Z3616⟩,⟨Z664,(R Z1498 u125 125),(R u115 Z2623 115),Z3864⟩,⟨Z812,(R u98 Z1828 98),(R u127 Z2852 127),Z3965⟩⟩,⟨⟨⟨Z333,(R Z4070 u96 96),Z333,Z333⟩,(R u82 Z1103 82),(R Z2088 u43 43),Z3335⟩,⟨Z518,(R u18 Z1305 18),Z2341,Z3686⟩,⟨Z718,Z1533,(R u115 Z2682 115),(R Z3903 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,Z2912,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z903 82),(R Z1899 u97 97),(R u59 Z2928 59)⟩,⟨⟨Z341,(R Z4077 u96 96),Z341,Z341⟩,(R u82 Z1115 82),(R u107 Z2102 107),Z3378⟩,⟨(R u107 Z542 107),(R u82 Z1323 82),Z2358,Z3733⟩,⟨Z723,Z1546,Z2707,Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R u98 Z1950 98),Z2997⟩,⟨⟨Z378,Z4111,Z378,Z378⟩,Z1172,(R u98 Z2161 98),Z3489⟩,⟨Z621,Z1400,Z2378,Z3774⟩,⟨(R Z776 u111 111),(R u34 Z1719 34),Z2762,Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4035 u91 91) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1021,Z2018,(R u108 Z3113 108)⟩,⟨⟨(R u1 Z417 1),Z4140,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,(R u108 Z2262 108),Z3546⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),(R u115 Z2525 115),Z3831⟩,⟨Z792,(R u115 (R u107 Z1789 107) 115),Z2804,Z3951⟩⟩,⟨⟨⟨Z308,Z4056,Z308,Z308⟩,Z1065,Z2053,(R Z3229 u128 128)⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,Z1268,(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨Z677,Z1503,(R (R u115 Z2642 115) u123 123),Z3875⟩,⟨(R Z824 u96 96),(R u108 (R u98 Z1839 98) 108),(R (R Z2883 u55 55) u64 64),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),(R Z1904 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z345,Z4085,Z345,Z345⟩,Z1126,(R Z2115 u97 97),Z3434⟩,⟨(R u107 Z551 107),(R u82 Z1331 82),Z2363,Z3741⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 Z1595 127),(R (R Z2724 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,(R u18 Z983 18),(R (R Z1979 u47 47) u55 55),Z3015⟩,⟨⟨Z385,Z4125,Z385,Z385⟩,Z1180,(R u107 Z2211 107),Z3496⟩,⟨Z630,Z1407,Z2435,Z3800⟩,⟨Z780,(R u98 Z1736 98),Z2782,Z3935⟩⟩,⟨⟨⟨Z244,(R Z4041 u91 91),Z244,Z244⟩,Z1038,Z2028,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1215,(R u108 Z2269 108),Z3591⟩,⟨Z654,Z1478,(R u34 (R u18 Z2560 18) 34),Z3850⟩,⟨Z796,Z1799,(R u127 Z2840 127),Z3958⟩⟩,⟨⟨⟨Z318,Z4061,Z318,Z318⟩,Z1074,Z2057,Z3318⟩,⟨Z497,(R Z1283 u91 91),Z2330,Z3644⟩,⟨Z702,Z1512,Z2647,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2904,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,Z917,(R u98 Z1936 98),Z2965⟩,⟨⟨Z349,Z4099,Z349,Z349⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3458⟩,⟨(R Z588 u44 44),(R u59 Z1350 59),Z2368,Z3761⟩,⟨Z761,(R (R Z1628 u31 31) u64 64),Z2745,Z3920⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4026,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z999 82),(R Z2005 u111 111),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z401,Z4130,Z401,Z401⟩,Z1187,(R u108 (R u107 Z2253 107) 108),Z3521⟩,⟨Z634,Z1418,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3808⟩,⟨Z784,(R u98 Z1742 98),Z2789,Z3939⟩⟩,⟨⟨⟨Z276,(R Z4046 u91 91),Z276,Z276⟩,Z1046,Z2041,Z3221⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1229 u96 96),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨Z659,(R Z1495 u125 125),(R u98 (R u82 Z2586 82) 98),Z3857⟩,⟨Z807,(R u34 Z1812 34),(R u127 Z2847 127),Z3962⟩⟩,⟨⟨⟨Z330,(R Z4065 u96 96),Z330,Z330⟩,(R u18 Z1087 18),Z2063,Z3325⟩,⟨Z512,(R u18 Z1293 18),Z2336,Z3680⟩,⟨Z709,Z1516,(R u115 Z2679 115),Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R Z2909 u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z962 115),(R u98 Z1943 98),Z2989⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,Z1160,(R u108 (R u98 Z2154 98) 108),Z3464⟩,⟨(R u108 Z606 108),(R u59 Z1361 59),Z2374,Z3765⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4031,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R Z2010 u111 111),(R u59 Z3075 59)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,Z1196,(R u108 (R u107 Z2257 107) 108),Z3538⟩,⟨Z645,Z1455,(R u108 Z2479 108),Z3826⟩,⟨Z788,(R u107 Z1777 107),Z2799,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z288,(R Z4050 u96 96),Z288,Z288⟩,Z1058,Z2045,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1234 u96 96),Z2311,Z3617⟩,⟨Z665,(R Z1499 u125 125),(R u115 Z2630 115),Z3866⟩,⟨Z814,(R u98 Z1829 98),Z2859,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z334,(R Z4072 u96 96),Z334,Z334⟩,(R u82 Z1107 82),(R u107 Z2091 107),Z3337⟩,⟨Z524,(R u18 Z1306 18),Z2343,Z3688⟩,⟨Z719,Z1534,Z2690,Z3904⟩,⟨(R u18 Z890 18),Z1892,(R u59 Z2915 59),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
