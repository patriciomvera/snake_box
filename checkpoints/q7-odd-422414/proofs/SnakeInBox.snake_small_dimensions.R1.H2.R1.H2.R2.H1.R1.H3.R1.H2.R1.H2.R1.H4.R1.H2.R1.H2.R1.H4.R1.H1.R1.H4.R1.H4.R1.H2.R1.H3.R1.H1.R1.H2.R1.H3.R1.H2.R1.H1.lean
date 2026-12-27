import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2535147 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874371) (lf 90119) (lf 90119)) (lf 11879686315) (lf 53331750412305) (lf 1139544861982818492)) (node (lf 1466517) (lf 3825639475) (lf 16711950553) (lf 3408193)) (node (lf 14698127515) (lf 1414163272303001626) (lf 1013430876934635680) (lf 86871082516496)) (node (lf 88521223381137) (lf 15503794375) (lf 647215) (lf 12482723875))) (node (node (node (lf 2885804043) (lf 14630559834) (lf 2885804043) (lf 2885804043)) (lf 3154468879) (lf 1728595) (lf 3547567)) (node (lf 14295474325) (lf 1499191) (lf 121510733373595) (lf 3342675)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 7047274535) (lf 85772107743256)) (node (lf 1417385) (lf 15638012041) (lf 134706483716307) (lf 15369355310))) (node (node (node (lf 25840603750411) (lf 15704342629) (lf 25840603750411) (lf 25840603750411)) (lf 35737416605713) (lf 6241820693) (lf 3473695)) (node (lf 12282224791) (lf 66524279136309) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 87421510402190) (lf 139101174472877) (lf 136904835915945) (lf 138548666662936)) (node (lf 1384489) (lf 5167996941) (lf 139104664576213) (lf 128655075131446))) (node (node (node (lf 79724190736521) (lf 136355146301546) (lf 79724190736521) (lf 79724190736521)) (lf 1466419) (lf 118761350283414) (lf 3162419)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 9298167940976811344076) (lf 3375481)) (node (lf 53328528777233) (lf 106115288670369) (lf 1941613) (lf 95668115193886)) (node (lf 90068884478223274941366282) (lf 1695823) (lf 16712016089) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 62128917192777) (lf 2040033)) (node (lf 1728663) (lf 7852204085) (lf 16711884953) (lf 3547567)) (node (lf 1286173) (lf 846779546229620890) (lf 128658297356515) (lf 105562780467216)) (node (lf 123705863938193) (lf 5973352521) (lf 7584194609) (lf 15704342563))) (node (node (node (lf 15944059559947) (lf 133055537627226) (lf 15944059559947) (lf 15944059559947)) (lf 97318524477583) (lf 16309199059) (lf 3522833)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 120410617757850) (lf 3440987)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 128108608643239) (lf 102264782405656)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 134156727894226) (lf 133052584837166))) (node (node (node (lf 43433863667727) (lf 16242221170) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446929) (lf 16443416787) (lf 3195173)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 123709890977949) (lf 3309933)) (node (lf 35736342749213) (lf 9298010295745849426076) (lf 7315742795) (lf 102265050841116)) (node (lf 7046897705) (lf 7315628109) (lf 9150688575524852891828) (lf 138550679928886))) (node (node (node (lf 97316510998665) (lf 16912449648) (lf 97316510998665) (lf 97316510998665)) (lf 11289920815357093109794) (lf 14094483606) (lf 3424567)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 53332555800609) (lf 3506553)) (node (lf 53330676293657) (lf 614467) (lf 139104127639725) (lf 10603749406)) (node (lf 129205167055019) (lf 12322785372643846045710) (lf 1121530463204868280) (lf 123158187999296)))) (node (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 123709085573325) (lf 3162371)) (node (lf 945853788618670228) (lf 16443154611) (lf 9150593986187708924056) (lf 3260741)) (node (lf 103914386186389) (lf 102816283967642) (lf 860261) (lf 123154966773776)) (node (lf 123708011454617) (lf 14027399367) (lf 62129722499121) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 96768768655502) (lf 1794259) (lf 3522841)) (node (lf 12282175639) (lf 100617327796375) (lf 68725987057755) (lf 3318163)) (node (lf 1288047087694594062) (lf 139101174472891) (lf 127558852591782) (lf 119856968712216)) (node (lf 88859811084653856798556166) (lf 129207314800843) (lf 2007157) (lf 105565330604086))) (node (node (node (lf 113811198828687) (lf 16913309820) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 16443482325) (lf 3326245)) (node (lf 119309428007063) (lf 66524816023593) (lf 121510733389981) (lf 3359091)) (node (lf 53328528793625) (lf 1441187618913452080) (lf 130307900334251) (lf 123155772080156)) (node (lf 15637749927) (lf 15906480331) (lf 66528306077785) (lf 119859250413626))) (node (node (lf 114910844690577) (lf 12550840499) (lf 66526963769417) (lf 3359035)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 1585320401323032608) (lf 3375485)) (node (lf 106113677910173) (lf 1679561) (lf 925799) (lf 15369224222)) (node (lf 4094009387) (lf 114363102478534) (lf 1711436585662906428) (lf 128655746220096)))) (node (node (node (node (lf 1006739467) (lf 133054732320846) (lf 1006739467) (lf 1006739467)) (lf 3288719403) (lf 123709085573265) (lf 3326211)) (node (lf 10537345173) (lf 12685058197) (lf 1558296054712647706) (lf 3342667)) (node (lf 121508719763613) (lf 35738222026781) (lf 1908965) (lf 9664593936)) (node (lf 352291) (lf 14564335817) (lf 1666395641519816786) (lf 11677491246))) (node (node (node (lf 17043571204107) (lf 136354475212896) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622121) (lf 7852433491) (lf 3522845)) (node (lf 12282175639) (lf 101167352037526) (lf 68725718605853) (lf 3490145)) (node (lf 720663361889681550) (lf 139100906021037) (lf 66527500755017) (lf 128653061865496)) (node (lf 127005875364007) (lf 1679437) (lf 112434676557187076642734132) (lf 123157516910646))) (node (node (node (lf 113261375897743) (lf 136354877866086) (lf 113261375897743) (lf 113261375897743)) (lf 106114751733905) (lf 14564352151) (lf 3244331)) (node (lf 119309428007061) (lf 101717107974297) (lf 139103322218701) (lf 3539315)) (node (lf 18143888220177) (lf 12953559225) (lf 129758144512170) (lf 10469900316)) (node (lf 12416524425) (lf 14027432077) (lf 1693419987324829752) (lf 128655343566906))) (node (node (lf 7674638256168252850312) (lf 133603213631667) (lf 15101272277) (lf 3522875)) (node (lf 10671595675) (lf 9150449853405299277976) (lf 15101305041) (lf 3539325)) (node (lf 123705863954585) (lf 125358554317000) (lf 876623) (lf 133051511095326)) (node (lf 7315267629) (lf 1712209) (lf 16980549821) (lf 138551351017536))))) (node (node (node (node (node (lf 1161964990027087878) (lf 15704342595) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 12684992683) (lf 62127843434513) (lf 2072825)) (node (lf 1728661) (lf 7852171315) (lf 15101272217) (lf 3440961)) (node (lf 12550660251) (lf 1414163272302936090) (lf 1859683) (lf 95667175669776)) (node (lf 106113677893785) (lf 15503843527) (lf 13503521123394619293742) (lf 12885426211))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 3154436111) (lf 63228026200147) (lf 3383707)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 120960977617098) (lf 3211609)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 6913024039) (lf 86871619387416)) (node (lf 1482921) (lf 1663051) (lf 134706483716275) (lf 126455514972206))) (node (node (node (lf 43432789794827) (lf 917605) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446957) (lf 7852433429) (lf 3490079)) (node (lf 1253401) (lf 35737953558569) (lf 123709890978005) (lf 3359079)) (node (lf 1318945) (lf 139101174472861) (lf 1049465172316979368) (lf 86871887822876)) (node (lf 3288670247) (lf 6241787981) (lf 139104664576181) (lf 12214730806))) (node (node (node (lf 97316511015053) (lf 138554169589866) (lf 97316511015053) (lf 97316511015053)) (lf 32439284441139) (lf 14497235094) (lf 3309875)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 9298154428528259072156) (lf 3408249)) (node (lf 53330676293661) (lf 12953526449) (lf 68727060930667) (lf 100066161770526)) (node (lf 102816082665643) (lf 5436465227) (lf 16712016057) (lf 12885450816)))) (node (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 53331750363153) (lf 2040001)) (node (lf 1466523) (lf 7852236853) (lf 123709622493337) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 133056343867619) (lf 9664225296)) (node (lf 123708011454621) (lf 7047094345) (lf 7584161873) (lf 917539))) (node (node (node (lf 42333143965709) (lf 136354072559706) (lf 42333143965709) (lf 42333143965709)) (lf 96218744414351) (lf 1745107) (lf 3178773)) (node (lf 30238650343447) (lf 101717107957927) (lf 1810525) (lf 3490139)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 127008828350631) (lf 105563317338136)) (node (lf 125356406571176) (lf 120410416455883) (lf 134156727894194) (lf 136351119769646))) (node (node (node (lf 96217938927759) (lf 16643981413) (lf 96217938927759) (lf 96217938927759)) (lf 91882494582086001678942224) (lf 14295916693) (lf 3227941)) (node (lf 84628054252200188107194376) (lf 66524279136281) (lf 139103053766869) (lf 3244399)) (node (lf 53328528793629) (lf 9298023808193998979228) (lf 7315742763) (lf 105563585773596)) (node (lf 11879653543) (lf 7315496973) (lf 9298262528114529304756) (lf 105565599039546))) (node (node (node (lf 114908697043081) (lf 136355683172466) (lf 114908697043081) (lf 114908697043081)) (lf 102816619602099) (lf 1777753) (lf 3506487)) (node (lf 1269787) (lf 106115288604825) (lf 53332287299617) (lf 3539321)) (node (lf 53330676293649) (lf 680003) (lf 130307900154029) (lf 113260301500446)) (node (lf 102266259734699) (lf 114912858300615) (lf 2072701) (lf 12885729344)))) (node (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 114912858316945) (lf 3187075)) (node (lf 1220629) (lf 12685090997) (lf 1794139) (lf 3293509)) (node (lf 103914386186381) (lf 1548349) (lf 893029) (lf 15369109520)) (node (lf 8264866511433774596240) (lf 14564270279) (lf 1990771) (lf 100067235512366))) (node (node (node (lf 112161729937549) (lf 128657893703776) (lf 112161729937549) (lf 112161729937549)) (lf 96218677297294) (lf 1990867) (lf 3375389)) (node (lf 1253527) (lf 828762948696850582) (lf 53332555816989) (lf 3375457)) (node (lf 1288047087694561294) (lf 103916399665309) (lf 127008761233574) (lf 123155503644696)) (node (lf 100617059377319) (lf 119860593524939) (lf 68727597867123) (lf 12214362166))) (node (node (node (lf 95668115996815) (lf 128658296356966) (lf 95668115996815) (lf 95668115996815)) (lf 97318524493969) (lf 14832803989) (lf 3162407)) (node (lf 119307817394325) (lf 66524816023577) (lf 139103053766813) (lf 3391859)) (node (lf 35736342749201) (lf 1441187618913452064) (lf 130307900137643) (lf 15369207836)) (node (lf 12416589993) (lf 13758980237) (lf 1693419988130267224) (lf 123157785346106))) (node (node (lf 6493974569610265067656) (lf 133603213615283) (lf 53332287234073) (lf 3391803)) (node (lf 32437673615371) (lf 9150449853405433594008) (lf 1585320401054597152) (lf 3391869)) (node (lf 123705863954589) (lf 1745097) (lf 925775) (lf 126454441230366)) (node (lf 3020251149) (lf 114363102478478) (lf 1711436585126035516) (lf 12885819456)))) (node (node (node (node (lf 2885787659) (lf 136353267253326) (lf 2885787659) (lf 2885787659)) (lf 26941189316623) (lf 123709085556881) (lf 3350935)) (node (lf 12147957909) (lf 16443220149) (lf 1558296054712582170) (lf 3359055)) (node (lf 103914386137229) (lf 68723839311931) (lf 1941733) (lf 133050571571216)) (node (lf 417827) (lf 14027399305) (lf 1666395641519816754) (lf 113261375242286))) (node (node (node (lf 17043571204103) (lf 138553498501216) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622097) (lf 6241853525) (lf 3359007)) (node (lf 12282224791) (lf 100617260679318) (lf 68725987057749) (lf 3514795)) (node (lf 87971601793174) (lf 139100906021021) (lf 66527500754985) (lf 10201464856)) (node (lf 100067236446375) (lf 5436448843) (lf 139104933028083) (lf 12214640694))) (node (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 864788446912544936) (lf 14564253847) (lf 3326251)) (node (lf 119309428072601) (lf 136901614297269) (lf 123709890863261) (lf 3309941)) (node (lf 35736342732825) (lf 106115557105825) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 15637881001) (lf 15906611405) (lf 13872496542763149099064) (lf 12483166266))) (node (node (lf 7674638256168252833928) (lf 16308953267) (lf 16711885013) (lf 3326269)) (node (lf 102815008792731) (lf 1531963) (lf 15101272273) (lf 3383707)) (node (lf 106113677910161) (lf 1630279) (lf 876591) (lf 136350046027806)) (node (lf 4094009357) (lf 53331750412365) (lf 16980484317) (lf 13825065027))))) (node (node (node (node (node (lf 1006706695) (lf 917571) (lf 1006706695) (lf 1006706695)) (lf 11611234445) (lf 62128917192781) (lf 2072801)) (node (lf 1269911) (lf 4094107701) (lf 16711885001) (lf 3506497)) (node (lf 14698143899) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 123705863938201) (lf 126457663258823) (lf 7584194665) (lf 13825064995))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 1522279351851835458) (lf 3211529)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 120960977617050) (lf 3359067)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 13208337187768711561254) (lf 95667712540696)) (node (lf 1876137) (lf 58829979639883) (lf 134706483585203) (lf 128654538260526))) (node (node (node (lf 25840603750407) (lf 1876080) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 14564368595) (lf 3522847)) (node (lf 48932092846101) (lf 35737953558553) (lf 123709890977997) (lf 3211625)) (node (lf 18144022470681) (lf 139100905971869) (lf 1117020815994978472) (lf 95667980976156)) (node (lf 3825606697) (lf 7315529805) (lf 134706483601589) (lf 133053121708086))) (node (node (node (lf 97316511015049) (lf 16241279088) (lf 97316511015049) (lf 97316511015049)) (lf 63225878470707) (lf 118761350283414) (lf 3359031)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 9298167940976408625308) (lf 3424633)) (node (lf 35736342700049) (lf 12953526433) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 129204361732267) (lf 5436465167) (lf 16711884985) (lf 113262583201856)))) (node (node (node (node (lf 22541666230281) (lf 123159127523406) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 62128917192721) (lf 1843393)) (node (lf 1728667) (lf 12416622771) (lf 136903762026649) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 103366643826842) (lf 133056612303075) (lf 113259361976336)) (node (lf 106113677861009) (lf 5436416009) (lf 7584161841) (lf 16241279011))) (node (node (node (lf 95118293082253) (lf 138553095848026) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 133605361361107) (lf 3277077)) (node (lf 30238650327047) (lf 101717107957911) (lf 53332555817045) (lf 3539291)) (node (lf 1302559) (lf 106115557187757) (lf 127558852821190) (lf 10201096216)) (node (lf 1368103) (lf 129206509478091) (lf 134156727763122) (lf 138550143057966))) (node (node (node (lf 113810124972175) (lf 16644874360) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783085) (lf 14832836821) (lf 3260709)) (node (lf 101715094462613) (lf 35737953542169) (lf 121510733455517) (lf 3285391)) (node (lf 18144022437905) (lf 1581121) (lf 7181459531) (lf 113260167282716)) (node (lf 12416524455) (lf 14027432139) (lf 9298276040562678857908) (lf 12482797626))) (node (node (node (lf 114910844559501) (lf 138554706460786) (lf 114910844559501) (lf 114910844559501)) (lf 12282405043) (lf 66526963769429) (lf 3522871)) (node (lf 32437673631771) (lf 136902151184537) (lf 1585320401323098192) (lf 3187075)) (node (lf 88521357631641) (lf 811075) (lf 1135037413527748780) (lf 119857371365406)) (node (lf 128655344107691) (lf 114912858300559) (lf 1711436585663037532) (lf 15369502784)))) (node (node (node (node (lf 109962438246537) (lf 128656685744206) (lf 109962438246537) (lf 109962438246537)) (lf 8707709976289488486540) (lf 123709085573321) (lf 3219847)) (node (lf 1243039680132481045) (lf 12416622741) (lf 50033349713947) (lf 3342661)) (node (lf 121508719730843) (lf 35738222026805) (lf 958565) (lf 126453501706256)) (node (lf 8265006124671490523280) (lf 15638012103) (lf 64329148424243) (lf 102266258800686))) (node (node (node (lf 112161730035853) (lf 15033303136) (lf 112161730035853) (lf 112161730035853)) (lf 1450033) (lf 16309248211) (lf 3391773)) (node (lf 100615985504407) (lf 101167352135846) (lf 68725718605909) (lf 3408225)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 1908841) (lf 15369175064)) (node (lf 127005338443943) (lf 128656686547147) (lf 66528306159669) (lf 113261912113206))) (node (node (node (lf 113260302041231) (lf 15435956326) (lf 113260302041231) (lf 113260302041231)) (lf 106114751783057) (lf 16443416725) (lf 3211559)) (node (lf 101715094446217) (lf 94298575369917379513745432) (lf 139103322218709) (lf 3424627)) (node (lf 53328528793617) (lf 1441187618913386528) (lf 129207851638955) (lf 126454307012636)) (node (lf 11879653513) (lf 14832771277) (lf 1693419988130267192) (lf 12483076154))) (node (node (lf 7674566190327676371080) (lf 16308936883) (lf 66526963769369) (lf 3440955)) (node (lf 50029859659787) (lf 9150418326558640242840) (lf 15101305049) (lf 3416479)) (node (lf 88521357598865) (lf 1745101) (lf 925743) (lf 128653464518686)) (node (lf 7315234859) (lf 114363102445710) (lf 16980549869) (lf 133053792796736)))) (node (node (node (node (lf 5033271307) (lf 138552290541646) (lf 5033271307) (lf 5033271307)) (lf 3288719399) (lf 123709085524113) (lf 3449251)) (node (lf 14295441557) (lf 16443154581) (lf 1558295504352788506) (lf 3244369)) (node (lf 121506572181645) (lf 68723570860085) (lf 2007269) (lf 136349106503696)) (node (lf 811043) (lf 15638143177) (lf 1666395641519685682) (lf 119858445107246))) (node (node (node (lf 25840603766799) (lf 15435874405) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446959) (lf 7852466261) (lf 3408159)) (node (lf 1302679) (lf 1515577) (lf 68725987057741) (lf 3539297)) (node (lf 87971601793166) (lf 106115557138589) (lf 108807456308923179341512744) (lf 133051108442136)) (node (lf 126455515512999) (lf 6241755211) (lf 136905641320661) (lf 15369420854))) (node (node (node (lf 82209907429036952849072140) (lf 15704391786) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 797232803100295312) (lf 14161600663) (lf 3211569)) (node (lf 119309428007049) (lf 106115288719529) (lf 139103053717661) (lf 3342709)) (node (lf 53328528777241) (lf 12953559217) (lf 129758144315562) (lf 136349911810076)) (node (lf 15637749897) (lf 14832738445) (lf 16712114393) (lf 133053390143546))) (node (node (lf 1237141) (lf 16308986035) (lf 14564368537) (lf 3350935)) (node (lf 120407194837147) (lf 33539064487963) (lf 15101272225) (lf 83572547584016)) (node (lf 123705863954577) (lf 13893181639) (lf 843855) (lf 138549069316126)) (node (lf 7315365933) (lf 53331750412361) (lf 16980353213) (lf 14630469699))))) (node (node (node (node (node (lf 1543626759) (lf 16241279043) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 53331750395921) (lf 2072769)) (node (lf 1466519) (lf 3825639445) (lf 14564270233) (lf 3522881)) (node (lf 14698373275) (lf 103916399648923) (lf 133606435250403) (lf 102264245534736)) (node (lf 106113677893777) (lf 1646665) (lf 7584194641) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 14630649946) (lf 5033517067) (lf 5033517067)) (lf 97318524510351) (lf 14698586323) (lf 3457297)) (node (lf 1237015) (lf 1396146674501730326) (lf 120960977551514) (lf 3391835)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 128108608643271) (lf 100065759117336)) (node (lf 1482925) (lf 50033081278475) (lf 133605898215603) (lf 11677859886))) (node (node (node (lf 43432789794823) (lf 16241279077) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 14832804051) (lf 3178789)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 139103322218715) (lf 3244397)) (node (lf 18144022470673) (lf 9298023808194401697964) (lf 1925227) (lf 100066027552796)) (node (lf 7046832169) (lf 5436448781) (lf 9298276040563618513108) (lf 136351656640566))) (node (node (node (lf 114908697059465) (lf 16643981424) (lf 114908697059465) (lf 114908697059465)) (lf 11289920813158069854242) (lf 14497136790) (lf 3408183)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 1843297) (lf 3449251)) (node (lf 53328528744465) (lf 869298094524989600) (lf 139104127639757) (lf 105563719991326)) (node (lf 129205167038635) (lf 5302214671) (lf 136904835801273) (lf 119859653066816)))) (node (node (node (node (lf 9740205152083120300038) (lf 13825253454) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12684992653) (lf 101553901283135817486237712) (lf 138555109933248)) (node (lf 1728691) (lf 12685058227) (lf 123709622395033) (lf 3227973)) (node (lf 86322065875085) (lf 103366643761306) (lf 827491) (lf 119856431841296)) (node (lf 123705863905425) (lf 7047159881) (lf 7583965233) (lf 16643981347))) (node (node (node (lf 112710479126669) (lf 15369764960) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 16309248211) (lf 3293461)) (node (lf 10671562903) (lf 101717107859607) (lf 53332555817037) (lf 3244381)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 127558852821158) (lf 113259898847256)) (node (lf 56628540153895) (lf 129207314784459) (lf 133605831098546) (lf 102266795671606))) (node (node (node (lf 113811198713999) (lf 16912449637) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 16443449557) (lf 3309861)) (node (lf 101715094462601) (lf 66524816023605) (lf 139103053766861) (lf 3482023)) (node (lf 35736342749209) (lf 35738222010417) (lf 130307900334283) (lf 119857237147676)) (node (lf 11342766217) (lf 14832738507) (lf 2039929) (lf 113262180548666))) (node (node (node (lf 114910844559497) (lf 138555109113976) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 53332287332377) (lf 3211577)) (node (lf 50029859676187) (lf 136901614182553) (lf 1585320401323098144) (lf 3219847)) (node (lf 88521357631633) (lf 11953940565911115726914) (lf 925803) (lf 123155906297886)) (node (lf 3288703019) (lf 113813078204559) (lf 1711436585663037500) (lf 126456722931776)))) (node (node (node (node (lf 109962438312073) (lf 13825343566) (lf 109962438312073) (lf 109962438312073)) (lf 1433647) (lf 114912858284177) (lf 3293443)) (node (lf 1243039680132513813) (lf 16443187381) (lf 1558296054712647754) (lf 3162443)) (node (lf 103914654638229) (lf 35738222026797) (lf 1876195) (lf 128652524994576)) (node (lf 319523) (lf 13490512009) (lf 63228563054643) (lf 105564793733166))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 5973385299) (lf 3490077)) (node (lf 10671562903) (lf 101167352135830) (lf 68725718605901) (lf 3440993)) (node (lf 88521357615247) (lf 103916399599773) (lf 66528037642343) (lf 126454038577176)) (node (lf 127005875314855) (lf 128657491853515) (lf 112434676543674628493180980) (lf 119858981978166))) (node (node (node (lf 113261375783055) (lf 133056342933606) (lf 113261375783055) (lf 113261375783055)) (lf 106114751766673) (lf 14564352199) (lf 3309863)) (node (lf 119307280490633) (lf 106115288719541) (lf 123709890928797) (lf 3506547)) (node (lf 53330676293663) (lf 1441187618644951072) (lf 129758144512202) (lf 128653330300956)) (node (lf 15637815465) (lf 15906513101) (lf 1693419988130136120) (lf 126456320278586))) (node (node (lf 7674638256168252850316) (lf 12550856883) (lf 12691900403601361141784) (lf 3506491)) (node (lf 50031738740763) (lf 9150449853405433495704) (lf 123709890961569) (lf 3441021)) (node (lf 106113677910169) (lf 1876181) (lf 876647) (lf 10604118046)) (node (lf 3288702989) (lf 113813011087502) (lf 16980549853) (lf 136352327729216)))) (node (node (node (node (lf 1812062219) (lf 123159932829786) (lf 1812062219) (lf 1812062219)) (lf 3288719375) (lf 1008921229187940496) (lf 3514795)) (node (lf 12147990677) (lf 9002857885867424759956) (lf 121510733439179) (lf 3162451)) (node (lf 121508719730829) (lf 68723570860077) (lf 1892455) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1666395090623021106) (lf 123156980039726))) (node (node (node (lf 43432789811215) (lf 15436914790) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688721) (lf 5973385237) (lf 3440927)) (node (lf 1499287) (lf 35737953558581) (lf 68725987057693) (lf 3162467)) (node (lf 87971601760398) (lf 106115557073053) (lf 136904835915977) (lf 136349643374616)) (node (lf 126456052383911) (lf 7315497035) (lf 136905641320629) (lf 126456051843126))) (node (node (node (lf 82209907429036952849072136) (lf 133056611369066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 864788446778294416) (lf 14497235142) (lf 3244337)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 139103053652125) (lf 3252619)) (node (lf 35736342732817) (lf 12953559201) (lf 129207784521898) (lf 138548935098396)) (node (lf 1400875) (lf 15906480269) (lf 16712114361) (lf 136351925076026))) (node (node (lf 1269909) (lf 1482805) (lf 15101272265) (lf 3375425)) (node (lf 12550643867) (lf 1414163272303001642) (lf 15101206689) (lf 85771570872336)) (node (lf 123708011454623) (lf 127007486189767) (lf 843823) (lf 12214255651)) (node (lf 7315234829) (lf 62128917192783) (lf 139104664395965) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5a438c42f08bd 0x1c22439c23f0492 0x21ce4398703047a 0x21d62b885731025) (w 0x15d43d1804f0e29 0xe641bc48778ae2 0xfdc1fa83ad10f3 0xfdc1c883f290f7)) (q (w 0x21fe219845e90fb 0xeb41bc888186fa 0x21542ba87a29107 0x15c42bf87a6910b) (w 0x1b0a442c885110f 0x1bec31d46c38df6 0x4bc445c67f1113 0x223e0598462911b))) (q (q (w 0xde41d685570b42 0x17d428e85c106fa 0x14dc41c489188d6 0x11d439b48939062) (w 0x225e37d867e912b 0x219c41a84750e75 0x226e07b812e9133 0xfca44ec0850619)) (q (w 0x2286027889f8826 0xd5c343c6210d0d 0x216444a88309147 0xd5c30f8684912b) (w 0x15c444a48a58c86 0xe0c44888a79132 0x1b92448c6050c06 0x22ae34188a98dce)))) (q (q (q (w 0x2246235889110fd 0x4bc456c0f70fa5 0x2143b7830d029e 0x29c1d8881f017a) (w 0x22c61cc8490915f 0x155c1f885a108be 0x17042fa86050c06 0x22d6283852c9167)) (q (w 0x20d430185351126 0xe7443f48938c0a 0x22de2b8883090ff 0x21fc30288350a5a) (w 0x14742e083ad06f2 0x22bc23448b99166 0x18ec45c85a10b46 0x22cc2ed86e10c46))) (q (q (w 0x17e42d8873305a6 0x180c30288391122 0x2cc23445db9126 0x22be24383789127) (w 0x16842ab83ad1106 0x17042fa851d1126 0x4cc44486e09107 0x1b9c35b48938bae)) (q (w 0x22e627988b38dca 0x55c27948bb8bae 0x22fe2b88772917b 0x230641180f70fad) (w 0x11a4461c0870b5d 0x222435948c58866 0x22f4464c133118f 0x1f0c16385d69197))))) (q (q (q (q (w 0x188c370857110ce 0x23360ab81330c76 0x2334467c5710eed 0x234637d86e0919b) (w 0x1dcc0b482d31125 0x2fc46688590e6e 0x21ec0538037017a 0x141c2d0845f08d2)) (q (w 0x147444185db118a 0x22442e086030b62 0x21ee2b888668bb7 0x1acc338c6fb0ce1) (w 0x1c52449c3031107 0x1c02462c855081a 0x193a466c777081a 0x234e0cf86930d62))) (q (q (w 0x90418a88d586de 0xd5c1a9840b095a 0x7040b584f309de 0x79445081ab0e32) (w 0x187434186b7110a 0x1f6c16385d70dca 0x210c43388270f86 0x14742b8878b100a)) (q (w 0x235e1d683b90b62 0x1c54462816b09e5 0x187435b88851142 0x1efc16385d70dca) (w 0x180c2d888d710b2 0x128c2fa855d0706 0xdf41bc83ad0bee 0x7a444246e58a3a)))) (q (q (q (w 0xeb42ae83830dca 0x17d428e837d06f2 0x235e0e682b68dcb 0x7340d581e50379) (w 0x1b9405f82bb056e 0xeb42fa855d0706 0x1b9628e837d06f2 0x1b9446cc8b71069)) (q (w 0xeb42ab85a10b46 0x176c1c1837d06f2 0x17d4302851d1122 0x19922d1c5c30b82) (w 0xec425145db91a2 0x224615e82b68dcb 0x214a468c1d10a89 0x10bc25148db8ae2))) (q (q (w 0x237e1e6887891bb 0x21c23448e187ea 0x238c1c188da91c7 0x10cc2d1885d0b5e) (w 0x12941b883b691b7 0x117c05980850922 0x5ac46548e588d2 0x104c05b87170eea)) (q (w 0xfe41cc83790922 0x23941fb83f1006e 0x117c234846b014e 0x236c28485a10706) (w 0x180c28e85a31066 0x168e2e085f70c0a 0x105e209841706f1 0x232e058827b056d)))))) (q (q (q (q (q (w 0x9ec2d7852b0575 0x239604585ae91b7 0x8ca322c6210c89 0x9e418548e783d2) (w 0x23ae11e835691d3 0x23b641384b30eb1 0x1d62477c0f90279 0x21409e48f18632)) (q (w 0x7a43b248f3827e 0x29c15b48f58ec2 0x23e62b887ee91ef 0xde41be887f0a5a) (w 0x17d428e8557075a 0x168c3f887f30b82 0x141c47c45f58c0e 0x168c3f887f30bea))) (q (q (w 0x15dc42a45a38c0e 0x3dc09845f58ade 0xfda47dc15710ff 0x54c38848e191c2) (w 0x10641fa48fd82ae 0x24060be813e91ff 0x99c32386ed0cc1 0x3040a04267833e)) (q (w 0x240e16382a28cc3 0x1732482c31b06a1 0xe642334907852e 0x2ac09949098722) (w 0x19c433f490b82a2 0xc6c1a982ff121b 0xec43ab490f82ae 0x14ba488c74f0e9a)))) (q (q (q (w 0x16ec2d649138372 0xd5444581328b77 0x1bcc37a86b4922b 0x18543518476922f) (w 0x246605b813a8c2b 0x1d8248dc0b7027d 0x14409e491d9232 0x24860bc8918923f)) (q (w 0x248e3c980510f69 0x1ae2492c6230de1 0x249e34286b98d76 0x1874334492989e2) (w 0x18ea334c2a70c3b 0x231c278463b924a 0x1bcc37a86809257 0x1a92497c355125b))) (q (q (w 0x24ce35989318df6 0x19ca49ac61f0ced 0x24de31e86738dea 0x246249ac9350d55) (w 0x24c4378493982da 0x24f649483549277 0x67c31686cd0c99 0x10541bc464d812a)) (q (w 0x25061c183f0927f 0xde249fc4c5127d 0x22ba26ac4d909aa 0x18343fc44d988fa) (w 0x250e0bb8918915f 0x251640680510f3d 0x19924a3c41106f1 0x22ac2eb46658df6))))) (q (q (q (q (w 0x252e332867e9293 0x19aa4a6c2610601 0x253e32182a70c3e 0xaea4a8c61d0c7d) (w 0x133c1bc49538372 0x1bce37a86f2899f 0x20e230fc61f0c85 0x190e3dc87e9058e)) (q (w 0x8ba4aac0510281 0x1a2c1b7495780a2 0x214642881aa92b3 0x256e3bb85730ed5) (w 0x1fcc4aec5730fc9 0x67c30d865092bf 0xdbc14388d28c37 0xc3c045830a8ca3))) (q (q (w 0x24624b0c1e311a7 0x14742d549638206 0x259e493835492cb 0x8b24b4c43108c5) (w 0x7a42ae496b83d2 0x25be339866692db 0x4ea4b8c5070ab1 0x1bec34d4973820a)) (q (w 0x25d637a86a68d37 0xfd24bbc5070b5d 0x185434649798706 0x14c1fa461586de) (w 0x1ddc2b7877492f7 0x25fe0dc853092fb 0x1daa4c0c1b90465 0x1dd24c1c7730afa)))) (q (q (q (w 0x1d7a4c2c76b0af2 0x1d524c3c31b0632 0x1f724c4c7d70632 0x1f924c5c75b0632) (w 0x4ca4c6c7970b02 0x3bc40f498f914a 0x14742d449918ea2 0x15ac2ad49938a2e)) (q (w 0x118a2adc3ad03ca 0x265e23e89958856 0x26662bb857110b9 0x1f5c3b980ed0ea9) (w 0x267613b82b69337 0xf3420f499f8162 0x26861fa83f70732 0x268e42e857b0f4d))) (q (q (w 0x268c2ba856f0f49 0x20ec25c881e9347 0x8442ae49a58ea2 0xf5c2b649a78406) (w 0xdd420f49a98a36 0x68c17949ab86e6 0x69c17a42f385ee 0x8ec1ab42f78342)) (q (w 0x1b5637386d4935b 0xbc2373c6fb0da1 0xd4a37dc1a1034e 0x249436849af925a) (w 0x249607c813a8da3 0xc324d8c3f907e9 0x1b8a4d9c28d0526 0x243418046e38de6))))))) (q (q (q (q (q (q (w 0x1bb430849b586a6 0x67c0018647136f 0x26ee23a85d69373 0x1b4a4dec5b30ef5) (w 0xe7c00a46d38dea 0x26f64de877c937f 0x184630986110005 0xaa2309c5b30b39)) (q (w 0x17624e0c2ff12de 0x7b22edc2a70bb6 0xb1c39f41ed8402 0x243418149c3858a) (w 0x1e5a4e3c353138b 0x19e24e4c793058e 0xb2c4dd46218c42 0x142e28b850a8cf3))) (q (q (w 0xfda4ddc6710de1 0x22cc2ec49cb8762 0x6b40ef8232939b 0x27460f4822e939f) (w 0x167a4e9c2c70ecd 0x132c26749d584ca 0x12a24ebc4a3099f 0x11824ecc1070862)) (q (w 0x1292230c4d90166 0x82411749db820e 0x72c11749dd8406 0x277e13283008397) (w 0x1a7a4f0c42d0945 0x1a5a34fc68b0dda 0x16cc40e46978dda 0x24fe261893e93c7)))) (q (q (q (w 0x27963d3823b0e31 0x27924f3c217047a 0x158c2f949e590e6 0x27a616587f68ac7) (w 0x118c1be847906f1 0xdf423349eb88d2 0x12a24f7c47f13db 0x13dc23149f1885e)) (q (w 0x27ce27e813a89ef 0xfda46bc8d70379 0x13141bc49f58706 0x27e626284a293ef) (w 0xde24fdc3210e95 0x242423189fd889a 0x1441f949ff87aa 0x13de27b84a49403))) (q (q (w 0x1292501c39308c5 0x11fc1bc4a05879e 0x68417c4a0788f2 0x282e22383789413) (w 0x251a4fbc4c313ed 0x1441fb4415882a 0x283646b82ba928f 0x188c507c6f10be5)) (q (w 0xc4db868a8c47 0xa6c2e6468b86de 0x9e415d45ff8bfe 0x284613c8310936f) (w 0x284e3c982c50e49 0x13ba284c5170a11 0x1034279496792ce 0x285e2178462942b))))) (q (q (q (q (w 0x129450cc4510b51 0xec41f8442d885a 0x280e50184689437 0x12a250ec8c709dd) (w 0x14ac2854a05940a 0x288613682b6943f 0x4c2511c6f50c79 0x12042314a25926e)) (q (w 0xa944a88132944f 0x28ae19383529453 0x169614885a50b91 0x1a924a4c94906a5) (w 0x5a311c4970c46 0xc6c3e44a2d872e 0x28be30586030f62 0x226c353ca230d4d))) (q (q (w 0xde2511c0f70936 0x126a245c48f0916 0x13ca1d2c3a501de 0x28c6098848f918e) (w 0x4ba519c03f0802 0x22e42ec4a3581da 0x23ca45cc53708ea 0x109c1d94a3782de)) (q (w 0x5c03d4a3986f2 0x28f61c184689477 0x16b251fc4b10935 0x72c1194a418b46) (w 0x1834302834a8397 0x126449984ee9487 0x186433e86989267 0x155a522c0030752)))) (q (q (q (w 0x29261d68a478ace 0x16aa525c175027d 0x16f42a24a4d84f2 0x293e18687948b7b) (w 0x13ca247c48f025d 0x5443924a5187fa 0x295619d874494a7 0x295e25884b30f5a)) (q (w 0x1c9234ac69506dd 0x2fc2314a5981c6 0x297605c872494b7 0x17ca52fc08708c5) (w 0x220c2784a61925a 0x16bc2278a5e9107 0x1a243364a638b52 0x299619083008cdb))) (q (q (w 0x6ea533c5730f4d 0x141c2de852f0562 0xac40d0856c8563 0x113c3d0837508c6) (w 0x141c2d485c10b5e 0x22c21642b1910a 0x29a61c2845e8b7b 0x29ae381804d0ec1)) (q (w 0x13c4463c8c70261 0x29be235846294db 0x16bc2af827d03d5 0xf442b588850a0e) (w 0xac63d082b106f2 0x1b6a2b5c1570ec1 0xdbc2db86930d62 0x29ce04482b694e3)))))) (q (q (q (q (q (w 0x1e6a347c68f06dd 0xf5c4a08a758ae6 0x1e84442837907a2 0xac615887a70852) (w 0x234629688d10a65 0x1d8253bc5dd08c5 0x294e05e80b314a6 0x150a4fcc3af13f1)) (q (w 0x3dc24d454383a2 0x1a4e349836e94f3 0x16a42d782910b99 0x29f6303879694f7) (w 0x29aa53fc8b30ba5 0x1c92535c15702d6 0x3e43a24a818166 0x55c0b1891d0ec2))) (q (q (w 0x29543ca4a838286 0xdba52ac0f701de 0x1aec355469f8d3e 0x1a9644b86a48d57) (w 0x297244bc3b30aad 0x29763cb89c905a6 0xc32542c8ab06a5 0x16f42d74a87865e)) (q (w 0x117a2dec3750766 0x113c2de8a898706 0xac428385570b52 0x299c3cd45bd910a) (w 0x2a364dd85f09517 0x16f41bc83ad1515 0x221428385570f42 0xfc09842b18562)))) (q (q (q (w 0x2a3e0e780168b7b 0x17222e3c51d0b8d 0x14742e545c98a3a 0x241e28e89068b97) (w 0x21d22e6c51d0b99 0x14642a2487790ee 0x15b628d856c8a8b 0x16924f2c34d13c9)) (q (w 0x11442ff45a58a3a 0x7860cc81e08bff 0x16da29ec5110a79 0xda41d445b78a2a) (w 0x16e628a85b88753 0x1592134c19b04d1 0xdac21245658a26 0x65e0cb81b0884b))) (q (q (w 0x265a0cec19d0a09 0x66c13341b18166 0x14161b48a4484cf 0xa30bc6170005) (w 0x191c0cf40038c32 0x191e324819e8c33 0x67a324c64b033d 0x1a341b7419f8c9e)) (q (w 0xdbe348836e8c97 0x18d22c1c6cb0b05 0x1b3c31346358dea 0x18de35d86368c4f) (w 0x18c2314c6890c51 0x1a2431c46318d12 0x193e37686be8c73 0x191a329c6ed0ca5))))) (q (q (q (q (w 0x1bbc32546478dde 0x192636f86488c97 0xdba344c6df0d1d 0x1ac4317436f8d9a) (w 0x185e35886168c5f 0x196a346c6b10d25 0x19f433d465b8cfa 0xe33e80028cf7)) (q (w 0x676287836d0339 0x1692286c5170a19 0x14742ff450f8892 0x16960aa8a328a3b) (w 0x29922ffc4330561 0x15dc3d1467d81e2 0x1a4618c83528d1f 0x2352349c2d31455))) (q (q (w 0xd52358c5390a76 0x1a9c09846bb8d0e 0x198e30b86628d7f 0x2862365c0fb0249) (w 0x11242d746cd888e 0x17fc4d146cf8b56 0x17cc49d849a8bff 0x1b7e19084b901e2)) (q (w 0x25ea1d2c4b90749 0x241c15b46ed8706 0xd5c45585d88ddf 0x1e8e21085ac8deb) (w 0x22ae29a81ad0a61 0xada35dc2350d75 0x224249dc27b0176 0x16142ea489184c2)))) (q (q (q (w 0x1e9c5448a7492f7 0x1e841bc8447089a 0x165424c4997910a 0x17c250cc5f10cfa) (w 0x16cc25c8327125e 0x28ce0978760925f 0x15b2522c15f125d 0x29d62af8a65840e)) (q (w 0xfac2858a918aae 0x29621f5c45f1512 0x1e5c15e8a5d05a6 0x1e54365876094b3) (w 0xd4448281530626 0xe0c46846cb86ae 0x1b9c2cc88850a06 0x112c52c86cb0cfe))) (q (q (w 0x29143a283eb0842 0x2a2c20c870310e6 0x265c3d083790a02 0x16cc30687970f4e) (w 0x17fc3d486050f5a 0x1a4c39243eb8f56 0x21cc37c818f0d0e 0x12e4193892f0be2)) (q (w 0x1a4e0a185b30f2e 0x6240b986ed1109 0x13fc54586930e8a 0x183430287ad07d6) (w 0x1e9c2ff87a90f56 0x98447b43eb9346 0xde423c83ea89ff 0x1a3436443eb8f42)))))))) (q (q (q (q (q (q (q (w 0x1a360fe85ff8aca 0x14f632386c50a79 0x118a349c3b1094d 0x109c362c4a5010a) (w 0x1e744cb87a106f2 0x1e841bc847907d6 0x1b2e1df850487d7 0x118a376c3b11521)) (q (w 0x3c450c48f78842 0x18241f5492f8972 0x1aa636a86a887d7 0x259a4cbc7a10355) (w 0x1a7c2124a1982c6 0x296605b84628d3f 0x137626e84df06f1 0xd4a545c5030b3d))) (q (q (w 0x2a0c3924a9182d2 0x22422f4a8382d2 0x159254ac4671527 0x143429646c78d8e) (w 0x2a661c0852c952f 0x29ea54dca830f2d 0x2dc09c4a9d8a0e 0x2a862838556953f)) (q (w 0x2a6a551c38108cd 0x10a42d44a9b8c0e 0x2a92553c44f154b 0x2e42334aa58b82) (w 0x2aae1c085309553 0x2ab625280890275 0x1292557c16314f9 0x245c2774ab18202)))) (q (q (q (w 0x13ba55ac5f11567 0x117a55bc353124e 0xac41c088b5073a 0x14cc1ca852e8563) (w 0x2aee198830e9573 0x173255ec3191431 0xf3c44b429b8536 0x4ba55fc5071542)) (q (w 0x9f41884ac19256 0x170c13985aa9587 0x2b1e04c8090958b 0x2a52564c08b056d) (w 0xe0454a4acb8722 0x2b3e13c82b4959b 0xde2568c2bd06a5 0x2992266c4d1099a))) (q (q (w 0x29962ab855f07b6 0x1966324865903c1 0x2ab607e816f1559 0x2b4e27889170be5) (w 0x14ba56ac4bf0642 0x111446f4ad78376 0x121423d837895b3 0x2b7629f852c95b7)) (q (w 0x21e229fc53f1531 0xd4a43cc44d07aa 0xc6c1aa4a998636 0x291e1d78a4695bf) (w 0x2b7a32ac655032d 0x2962570c79710e6 0x9dc15d4ae38842 0xdcc1ba83ea95cb))))) (q (q (q (q (w 0x29c0608a3287d7 0x14a629482b89467 0xadc0db826b132d 0x265e0f380bf0572) (w 0x17c2294c5e70a51 0x10d42d749af935e 0x2ba6055812e95cf 0xc32575c3d506f1)) (q (w 0x141c29f4aed84f2 0x24be190892e8a7f 0x4fa577c3830a59 0x1d84381804d14a6) (w 0x294e0a1815102ce 0x284a578c4450dc9 0x15741ab8795132e 0x104c1eb887315c2))) (q (q (w 0xe0c1d6868707e2 0x13bc44289a30d7a 0x1e8456d84891506 0x1e9c2358a670f36) (w 0xeb41bc49978f2e 0x17944cb87ac9427 0x265e3cf86030c16 0x7aa541c0bd1329)) (q (w 0x2f43b04ae1840e 0x92c323865c95e7 0x2bd61c18a948cbb 0x2bde4ac86970751) (w 0x299c3cd8af51109 0x13342534997932e 0x29c0998af295f3 0x24c424b842108d2)))) (q (q (q (w 0x13bc35e86b30c8a 0xdc26c872514a6 0x25041fa83a3075a 0x299c3cd87a10706) (w 0x16142f64a5388d6 0x2a52579c5b30ba6 0x11345784afb86fa 0x1bcc4548af295e3)) (q (w 0x2bce27686b50d6e 0x299c3cd8a5315e9 0x2bf6053813294a7 0xde42158761147a) (w 0xdc3d08413009a 0x11a4287860095ff 0x29744e48313056e 0x159c1ab8967057a))) (q (q (w 0x1e5c57f841f10e6 0x1a1c32286071536 0x13b457986bd0f5a 0x2bd423588790732) (w 0x1e9c4cb87ab0f42 0xfe4533879b0706 0x1e7c3ce87a914a6 0x11d454084668a1f)) (q (w 0x16341ab49c988d6 0x28f452e8a818bb2 0x2a6c24b87970842 0x1a1c49888a90c0e) (w 0x1af435986b70f5a 0xe8c4e484ed15e6 0x294c1fc850f13ea 0x1e7c533879b0706)))))) (q (q (q (q (q (w 0x1ea43ce89970f56 0xde2287c8850f4e 0x27245794a538362 0x265c3d587a90f3e) (w 0xec44a083f90706 0x1e9c533879b0a1e 0x2a6e21886e494bb 0x2424580c0891511)) (q (w 0x1e8454d84cf10f2 0x299c3cd83b11282 0x2c0c52e87ac9607 0x27640f54a5d8a1e) (w 0xec42ab855f040e 0x1e6c2878a5d0a16 0x2fc51e450f94ce 0xeac1bc81bb084e))) (q (q (w 0x1e8457a8941073a 0x274048442783a2 0x29762d985f0813b 0x2bd4581c39d11a1) (w 0x2c161c18aef0f42 0x1e6a459c8b309dd 0x14344cb8a67160a 0x143c3d2868f0a1e)) (q (w 0x90c123861a8a1f 0x17b437185d28d1f 0x16cc57985870b16 0x1e9614082668dc7) (w 0x1e5a4cbc3a307e5 0xf3c4fe456b8ad6 0x268c21982b095e7 0x1762287c50f0563)))) (q (q (q (w 0x143c44248ab9156 0x2c1601b83f28a1f 0x26da52dc43314b5 0x12a246bc27911ae) (w 0x227a583c435020e 0xeb41f8489f875a 0x2c2e21984629613 0xa9a586c8a30d79)) (q (w 0x3043c982cb1156 0x28f4053889b0ec2 0xf3c50548ab8706 0x2c3e2c385f29417) (w 0x3ac52a80f7149d 0x29562558a9a949f 0x1e7c28784b10f3a 0x1eb44d18a670f36))) (q (q (w 0x2c462178ab08f5b 0x22ac3008a570f29 0x2344222844f0a9e 0x12ac3d0839911c2) (w 0x22a435e866d0c8a 0xe0c1fb87ab0d6e 0x1e4c13b8a4e9157 0x4c443f890b0f2a)) (q (w 0x21cc18983548f2b 0x16c430386010f2e 0x2bbc281854f0b32 0x10842228379073a) (w 0x1d8402680bd147a 0x136401b87250f2a 0x250457a83f5075a 0x143c255879f0f42))))) (q (q (q (q (w 0x1e6c1c187a90f5a 0x1364392459994ce 0xfdc1d687a11156 0x5b448e48ab8706) (w 0x14c4d5812d0922 0x2bd41cc88ab15fe 0x191437385990c06 0x1e9c35e86b30d0e)) (q (w 0x1e6c28784b30e8a 0x1e7c3d6879d14ce 0x17641698a7c8b33 0x1e5431f88a90b16) (w 0x2b6c26c87ab0e4a 0x1341d680370ec2 0x1c0c4a08af507ea 0x16642798a1507f2))) (q (q (w 0x1e6c1c187a70f42 0x1e7c3d6879d14ce 0x21451e45999346 0x1e6c2cc8795811a) (w 0x1eaa2ccc88514ce 0x1e7c1c186031392 0x1664533879b110a 0x2c0c29645998f5a)) (q (w 0x1eae53f84f28f4f 0x299c3cd8a550a1d 0x3ac51981ba9157 0x234621884a5147a) (w 0x13cc48ec46b15e9 0xfe446888890d66 0x2bbc299842703a2 0x1e7c1c188ab0a1a)))) (q (q (q (w 0x1e6c2cc850f0956 0xdfc56e442794ce 0x109e21388848b33 0x109a455c3d706f1) (w 0x4e2158c8850562 0x5ac53e442781f2 0x28dc3b047038e06 0x181c3cb8a6b02ae)) (q (w 0x1eb428784b30e8a 0x299c3cd879f0562 0x1e743d682b10e06 0x2ab42b5479d8f3e) (w 0x1e7455787450c0e 0x143c25582b10f5a 0xac43cf87030f3e 0xe0c47f42b18f5a))) (q (q (w 0x15ae2d989488a1f 0x382381c27d0619 0x2ec09d479d8166 0x25041d689a28f3f) (w 0xfac20a8a070f5b 0xac43d08a670f36 0x24d418142b1910a 0x22141588af487d7)) (q (w 0x21c2158ca670f36 0xdf422f479b86fa 0x23460558a288f43 0x2ad21d2c6bf0749) (w 0x4fa35fc4bf02c2 0x75c2a248ff809a 0xf4c0194949873a 0x272607884989357))))))) (q (q (q (q (q (q (w 0x1c9a519c5730f85 0x55c0b48763015e 0xc4c18787ae949f 0x1f24258896694ab) (w 0x17c2517c603145e 0xa1c3264a578956 0x7140fb80c5087e 0xd4c1aa810d0216)) (q (w 0xc6435e86870c72 0x24c45718498818b 0x10fc328464d88d6 0x42c0e281f7078e) (w 0xd4c1aa81f7821a 0x3c4326867f0c66 0xe243dd877f0f66 0x1d8c5278924887f))) (q (q (w 0x50c0b181570e8e 0xd5456f8a548c67 0x5b407c89188c9b 0x246624184668ca3) (w 0x1eda11fc23f0f85 0x293e25584b1094e 0x29562d885ad0f89 0x299e2b985751245)) (q (w 0xb4c3e34a6b8f86 0x295652a89ae94fb 0x1f2253fc1e90621 0x2b7a556c7c70c06) (w 0x1eda557c4b11252 0x157a56ec74701fa 0x9541184ae38a0e 0x1ee430287c895ff)))) (q (q (q (w 0x17ca581c4b30972 0x77c1174b138642 0x2c5e3c98b158606 0x3ac31087c3047a) (w 0x1d1c3d78319046a 0x4fc0bd87b102de 0x2c663828a6b010a 0x13c423a84bf1559)) (q (w 0x12fc2f94aad89e6 0x180c3e187c90b22 0x1ebc18c89010f72 0x5ec3d8816f0e8e) (w 0x1c145358085027e 0x1f1a2c8cb190df2 0x2ab4277859108ea 0x2c0c0818b190d7a))) (q (q (w 0x1ee40a181050f6e 0x1d1c0ba87271202 0x29ac042813f02de 0x29bc55e45918e0a) (w 0x2343db87af1606 0x24043dc81050206 0x5bc3a3817b0f62 0x1c145358085027e)) (q (w 0x188458b45918b22 0x2af435e8235047e 0x13c211fc31909de 0xc6411f843f018a) (w 0x6543db87af1606 0x3e408281030e8e 0x3ac53587bb0efe 0xd34273859100b6))))) (q (q (q (q (w 0x10fe2be87be847f 0x8fe535823f11e5 0x2ab625f84b115b9 0x15c43da89f50f7d) (w 0x126c1d18a6b0ae6 0x24c407581050f6e 0x1f0c20684f10d66 0x181c3e48aad0b22)) (q (w 0x2b7a11fc23f0f62 0xb4c52a4a6194c2 0x2340bc8727148a 0x2c0c19388f30116) (w 0x1f1c53580f90e8e 0x92430287c90c12 0x18343d885910f86 0x4143db823f0f72))) (q (q (w 0x1ec430687b8847f 0x29560b28167148b 0x1d1c0af81611489 0x8fe2c8823f01f2) (w 0x8fc2c8c0bd0281 0x15bc3e1423f94d6 0x29ae1d887b6948b 0x2ada556c5790f81)) (q (w 0xa55bc47505a6 0x15d43e14add81e6 0xb3c1918352962f 0xd4c14485f0859f) (w 0x8e430c42898646 0x271456f4239846e 0x29ac52743238636 0x1bcc5874a4f8962)))) (q (q (q (w 0x193418786810626 0x2a423b4a6b8c66 0x7a43c980450266 0x192c30886a314d6) (w 0x3dc21b87af12b2 0x1aac24d849701ea 0x1eec3bf87b30c3e 0x173c319823f0ec6)) (q (w 0xd342f584e70c1e 0x1e4a202c4050812 0x1ebc204c1e90aea 0x10143428adf0c9a) (w 0x102418744058c66 0x28bc18987af086f 0x139c307863312ce 0x193223bc34d0bd6))) (q (q (w 0x1af43d786870812 0x11dc20284f1155e 0x293c3e184058c66 0x11de1d887b70746) (w 0x17c42d9827d0f89 0x1bcc18783110626 0x1364231464d8d6a 0x4cc05380a90e4e)) (q (w 0x1e4c11c8611008a 0x11dc144864d03d2 0x1eec3bf87b30f7a 0x1af43228687075a) (w 0x3d407586b50de6 0x3dc3d784970842 0x1acc49883a3147e 0x8fc3b183b10f6e)))))) (q (q (q (q (q (w 0xcbc21b87c28153 0x1d1c3d780a90f62 0x28fc07580ef01ee 0x1edc1d1823f0ec6) (w 0x2a635989310762 0x8ba11cc4090f85 0x9243c98705009e 0xc4c1aa8235047a)) (q (w 0x1af43438239061e 0x8e630387b10f86 0x1f2411c80eb0935 0x24c453c87af0152) (w 0xe8c1d887b70d66 0x2742054c23f0ec6 0x9243c98705009e 0x3ac2028235047a))) (q (q (w 0x1f0c3d887c9147e 0x2a43e3860b0c06 0x1acc4988a790f5e 0x1edc1d1823f0ec6) (w 0x3d430b40a98762 0x136c26b83788473 0xc541668352880b 0x10261d688a0859b)) (q (w 0x10de187828f0621 0x2a5a23bc7bd0355 0x1f042bb87bf1622 0x1edc3a383f10762) (w 0xe4c1ce84b1097e 0x12ac51987b50732 0xa140fd8328892f 0xd5c1aa88fb00ba)))) (q (q (q (w 0x1a1c32286290cf6 0x12bc25986bd0d2a 0x28542068249095a 0xec431987050f6e) (w 0x1d8c3d88037009e 0x8fc30388e107e2 0x15d42b787930f82 0x1ef424b87c90f86)) (q (w 0xdcc23587bb0f66 0x1ed41cc8393070e 0x2a4276405d9466 0x13c382840d02aa) (w 0x15d453387930ec6 0x1efc4a087b483f7 0xfd43da87c303f6 0x28cc3da839908d6))) (q (q (w 0x1f020fdc39300ba 0x7ee0fd8285948a 0x1c140aa80a909dd 0xfc4491804f0ec6) (w 0xdcc23587bd11c2 0x28cc3da83990726 0x1e4c2bb87c100ba 0x1ee202ec1fb0afe)) (q (w 0x24ca02ec05d08fe 0x12c405441fb8966 0x1ef45034329942a 0x155419d830e870f) (w 0x1d1c3d387af01d6 0x2c0c301887f0262 0x1af405487c90c8a 0xe1c3dc8a150652))))) (q (q (q (q (w 0x11ac3de85710f7e 0x1edc1f8823f0ec6 0xfd401b82851436 0x122c3dc43298f86) (w 0xca452a81550e4e 0xca611f87630f7a 0x13c1c3cb170f25 0xca61fa83290e0a)) (q (w 0xca424bca330f69 0x2c2424b432986ea 0x1ef4142832906f2 0x7a4187432980ba) (w 0xca423c84148c53 0x193651987b50f7a 0x238233dc507154d 0x19143d7887f006e))) (q (q (w 0x28543c986bd12da 0x1f0c382857502aa 0xde446f83d70826 0xca402e846b0f7a) (w 0x8fc3b18a330f6a 0xe1c027841e8d47 0x1234393477f87ee 0x1b8c05487c702a2)) (q (w 0x1f1423584b109da 0x2a62b887bf0cf6 0x8bc35e83130d75 0x155431988bd0c02) (w 0x181c3d387b10a9e 0x1e4c05487c90c06 0x1f0c2b885750f7e 0xdd4227877f07da)))) (q (q (q (w 0x11ac32687b90d46 0xca443c83f900ba 0x1d8c51987b50f7a 0x21e454d405d847e) (w 0x28cc3da87bd0652 0x2a402e87b68153 0xe0c3df405d850a 0x8ca054c7c30ae2)) (q (w 0x287a194c1cb037e 0x2a402e43ed8b26 0x2a62a585ee80bb 0x7b611881ed0465) (w 0x1236253808d0945 0x1d8a2a5c1b50a5d 0xc6c2b5454f847e 0x17602e84968c9b))) (q (q (w 0xc2a351c3cd076d 0xf441d946bb84e6 0x1ee23bfc55f0ab2 0x4923c9c76302a2) (w 0x28b245ec33b01fe 0x237e03a807703aa 0x248e19f833d08ed 0x28be093807f0255)) (q (w 0x28ce550850714e9 0x8b22e8c5d10bd9 0x83c0194a45836a 0x11da527c123024a) (w 0x1d0a52ac2e705d6 0x11342524a6782c2 0xc9c4d74a6b86f2 0x14d40d685da94eb))))))))) (q (q (q (q (q (q (q (q (w 0x29aa2edc52d0a66 0x27141aa4a6b940a 0x2a5e147834a94f3 0x111c5754aa78412) (w 0xe44575c4a9094e 0x2c0e17282b68723 0xfd2472c43311c9 0x2c464a386a38d46)) (q (w 0x2b661fa8ad908cd 0x25ca58bc3831341 0xe4c1c24973817a 0xae21c2c46908c6) (w 0x7440dd4b198372 0x26e258dc52d0a66 0x1e5409d4b1d8a76 0x157c5708556963f))) (q (q (w 0x2c8605e813a95c3 0x382591c3830a65 0xe441f94b25872e 0xe041bc439187ee) (w 0x2ca61c18b1a964f 0x1572595c3b10abd 0x107a596c3a30ac2 0xfdc1f9837d07aa)) (q (w 0x2cc613282a2965f 0x145c28c8aef107d 0x27d456c8a3c9667 0x115c4704ad98706) (w 0xe0c2984457888a 0xe741ca8466966b 0x271e16289c6966f 0x11a4231838114d5)))) (q (q (q (w 0x2ce6206886494d7 0x2cee215844d08c5 0x2cf608280890281 0xad24cbc3f9132d) (w 0x2d0615c8b3f810e 0x525a1c0890b59 0xf442af4b458346 0x55438443d18ab2)) (q (w 0x1d625a3c7e90ece 0x2d263ed877701da 0x1fd25a5c4bf09dd 0x1b5a5a6c71b04aa) (w 0x25840d54b4f8d72 0x1dc40d54b518ee2 0x16ac367890696a7 0x166c3688a5c96ab))) (q (q (w 0x2bc08181408da3 0x22ce45985d696af 0x2d6615d808b0f3d 0x14ba299c5070a65) (w 0xa4c1854b5b8a0e 0x2d7e04685ac96bb 0x2d860e981cd0459 0x15625b1c33911a5)) (q (w 0x2d960f285698ad2 0x2d9e0f189dd061d 0x205a5aec28d16b9 0x1d7a200c401081a) (w 0x22e25b4c4b10966 0x2c8245cc167081a 0x10cc1c24b6b81f2 0x2c860818b2096db))))) (q (q (q (q (w 0xed62548a050769 0xc425b7c4b11265 0x179c5774b71811e 0x10ac1bc4aef95ea) (w 0x1d3c25f882c96e7 0x278c40c4b6996d2 0x1c7c2d9871a93c7 0x1e41ec803496eb)) (q (w 0x9c418443d980e6 0x93412881ab0656 0xf740194309844e 0x1dfa019c121024a) (w 0x7a42af477f83d2 0x1e8e2d887a296ef 0x2de61b8837309c5 0x1c0a4d2cb691349))) (q (q (w 0x10741bc4b5f96be 0xffc2784b7b8836 0x2dfe00980e096fb 0x76c5c0c39d0a89) (w 0x12c43b645e78bce 0x15c451e87729707 0x22d25c2c77712b6 0x2b5a45ac39d0726)) (q (w 0x6840f28b878a8a 0x23c0438b849713 0x2e3621985ae9717 0xada5c5c5071716) (w 0x15d43bb4b8f96aa 0xfca5c9c7611723 0x13c1f94b958762 0x11d43914b978832)))) (q (q (q (w 0x2d6605d8b589733 0x2d4a5cdc39b0029 0x1de25cec33f067a 0x7441184b9f9716) (w 0x51457441d183ae 0x14240da81aa95d3 0x196c34c4ba18a2e 0x2e8e1cb80148cb7)) (q (w 0x1dba5d2c46701ce 0x23f647e870102d6 0x2e9e12b825908ed 0xa7a5d4c4c5140d) (w 0x17c404982610b62 0x19cc379810b0602 0x24f2049c3210c6a 0x150a49ec31902c6))) (q (q (w 0xb7c52a45438a32 0x23f647e8b4694ab 0x29ea565c3991595 0xdac34f49939326) (w 0x29ee1b48af68d3f 0x2bea358c5110d61 0x9f45af4af7890a 0x2ade0b48ab6968f)) (q (w 0x312588c0511621 0x52c3af40c581e2 0x17342d54b5f9076 0x2dec2804bab8d9e) (w 0x27c07c8032975b 0xec41c84033867a 0xb7416b81aa975f 0x2ece14782b69763)))))) (q (q (q (q (q (w 0x1e7a5dac08f0709 0x5743a54bb781f2 0x14bc55c85449773 0x2eee306876e9573) (w 0xb56323866f05a9 0x19be42d853710dd 0x2ef605d8ac90f3d 0x4ea5dfc04f07e9)) (q (w 0x7ac2ac40b5816a 0x1c44201880c9783 0x240602589008807 0x15b25e1c32114b9) (w 0x21aa5e2c55907a2 0x6aa29bc8570a6e 0x6aa5e3c24d04a2 0x2ec5644bc9909a))) (q (q (w 0x2c62564c0bb12aa 0x5fc41b4bcb8182 0x2f3e05c82b6979b 0x281a5e8c27916a9) (w 0x145c5d84bd389b6 0x2f5628b81aa9763 0x172a135c26b0355 0x16cc43245cb8892)) (q (w 0x12e44144bd790d2 0x112414f4bd98eb6 0xeac50344498896 0x2f6e0f488d28897) (w 0x27f25eec0bf056d 0x2f7e23184690726 0x15625f0c27717b9 0xad25f1cbc5041a)))) (q (q (q (w 0x1e8c2f84be58372 0x245c52e47a38932 0x29143b04be789de 0x15c42ba88f50ee6) (w 0xd761ae877712fa 0xd723b0c2511489 0xcb41958b5305f6 0x2fa60f4876086bb)) (q (w 0x2f525f5c2650549 0x6aa5f6cb5d16c2 0x3b43a74bef8e6a 0x77c1164bf181ee) (w 0x57437e4bf3835a 0x3dc3a14bf582c2 0x5443884bf781e2 0x20bc0d54bf9829a))) (q (q (w 0x2fee41f81aa905f 0x10bc5028bdf0949 0xe541ce887097fb 0x114404385ac873b) (w 0x28145fe839d06f2 0x2ba21cec42f094a 0x79c2b44ae981da 0x2f442ef8a4c8ad3)) (q (w 0x2f4611e8354949b 0x2ffe162814f06a5 0x300613d8b43056d 0x15b25a1c0871685) (w 0x113c2e343df87be 0x8ec01e898e9807 0xe6c03380148477 0x279c43987f2980b))))) (q (q (q (q (w 0x279e0e9825a90e7 0x301e18582ab0459 0x297a604c2790b59 0x69c5044a5f811e) (w 0xfae1f5849a9413 0x4c204bc0970195 0x1592065c0f7007a 0xb4c54845658d92)) (q (w 0x12f425d86948d93 0x2a460ef8bc48977 0xc32528c47114a1 0x303607f8c0b84e2) (w 0x13b2005c00b032d 0xb0430d45d18ba2 0x2cfc58c4c0f8592 0x6e455c81db167f))) (q (q (w 0x25ec2f74c119226 0x4f24bdc6f31152 0x10243764c138096 0x305e25884f0982b) (w 0x1b1a5a7cb4f0b35 0xeb42ae46c78c92 0x306e1fc8a009833 0x1e8a213c0af084d)) (q (w 0x27023d1c6f312ea 0x8bc11881df035a 0xc0c49b81349383 0x305e2068c16826b) (w 0x1a2a308c0ad0c21 0x6422180070712 0x13bc27885f1078e 0x4340858131025e)))) (q (q (q (w 0x18dc30f86b90de2 0x12fc18086770ce2 0x2b0200cc32101da 0x37a1e3c0f70962) (w 0x2722221c0e3137e 0x10e42dc49bf8966 0x16e632986188873 0x307633f867113bd)) (q (w 0x307e35e862113bd 0x167a35fc3210d7d 0x67421cc59b0872 0x186c3278c218dba) (w 0x1b04610461b8c32 0x12c407b87a29843 0x15724a6c0f7129a 0x226a106c201041a))) (q (q (w 0x6e459f4c23814e 0x226c27f8300967f 0xd5433f88890ce2 0x10f42db44ff81ee) (w 0x109221ec5d50bb2 0x9ec57344258d42 0x1a860d98b408b6f 0x32e2588a1d0195)) (q (w 0x28763ad85b30ebd 0x17d4612c99910a5 0x30a61638746984f 0xd2a134c66304d1) (w 0x198e18683110406 0x86c615c2310561 0x86e11a8037035a 0xd5a0cdc19b04d1))))))) (q (q (q (q (q (q (w 0x30b61618269848a 0x25f43bb8b8b117d 0x30c625885f0985f 0x2e2e4c28b8b1305) (w 0x209a619c1ad11cd 0x15bc40b4c358ade 0xe8400a4c378af2 0x1c341ff87189873)) (q (w 0x15fc40944018802 0x150429848138b02 0x30ee127822e8a83 0x29f43934c3d83c6) (w 0x27a43954a7d9386 0x6cc11849c39386 0x159c60c49e984a6 0x4417780e49833))) (q (q (w 0x284e5098556987f 0x205a620c8490355 0x31162c08c438aea 0x311e38f84b10e1d) (w 0x21a25c1cb830ef9 0x209a624c759064e 0xd52625c75901de 0x19cc33f83030432)) (q (w 0x2d0210cc63d1112 0x8841914c4d836e 0x3dc10c887f043e 0x14442e942198636) (w 0xf1434642218a2a 0x19a21e2c5ed0be2 0x312210ec63f043a 0x268a334c35311d6)))) (q (q (q (w 0x48a346c8850a0e 0x114409248eb805e 0x31462958508989f 0x1bfa629c08701bd) (w 0xc3262ac16302d6 0xccc5a9427384e6 0x30a43ae4c57866e 0x1ed4163881a9853)) (q (w 0x316e0b1874c98b3 0x1e2c421880511a9 0x218c258882491ab 0xd1c107812298bb) (w 0xde42b38a1298bf 0x31860a5874a9427 0x1d22100c2010355 0x3b40984c638296))) (q (q (w 0x52c0aa86fe98cb 0x2d7e5af877c98cf 0x299e6338a670e01 0x1c4a633c51b0355) (w 0x51c3a84c6982aa 0x32e0aa80ca98d7 0x31b639d81690fe5 0x31be0ab81510e55)) (q (w 0x31c60ab81690e45 0x31ce0a8814b0e41 0x31cc391815d0e85 0x31d642281aa98e7) (w 0x31de39784751035 0x6aa63cc4750fbd 0x59c37f47138e26 0x1ca25facbf50e42))))) (q (q (q (q (w 0x95c63a4c7998f2 0x5540b3872298f7 0x1c040a886fc98fb 0x5743a64c7d98fa) (w 0x5743ac4c7f8e5e 0x95c1b34c818e76 0xcf46204c83830e 0x320e19f8c82990b)) (q (w 0x119a643c52b08d1 0x2ccc2d38c898f4e 0x169e28f8a3d0706 0xadc15c860b037a) (w 0x322e6228217017e 0x2832646c2171345 0x22125c7cb8f0a0e 0x32345c78c8f8b4e))) (q (q (w 0x311464580bf05c2 0xdc46442e1842e 0x2e3e1ba84909193 0x85c05f8c8f056d) (w 0x182c17082dd188a 0xe0c5998c8885c3 0x2ccc3d38b009913 0x2dba580c51f0706)) (q (w 0x22c450d882701ee 0xe0c2108467088a 0x21a43ed8899147a 0x30c2738575188a) (w 0x2dbe05f860b02a2 0x268a644c51f1911 0x85c442821716de 0x322e28c852c96df)))) (q (q (q (w 0xd641f8855511a5 0x1434222899d1162 0xe0c6448a3d08ce 0x139c3058c45017e) (w 0x22145b782e10186 0x85c44242e1842e 0x2dbe1c1846687e3 0x1242647c57510cd)) (q (w 0x124623184690726 0xb82648c38311c1 0x1cea170cb910c0e 0x32561708c938aea) (w 0x1e2c42180190eb1 0x325e43487db100a 0x2f02465c8cb1929 0xcf419f8bd518ce))) (q (q (w 0x32c1d8882698cf 0x85c12e8719041a 0x18c0368b948197 0x12ac258812b104e) (w 0xc7c0e482d480c7 0x22a452e85d30bae 0x13bc35a86b70de6 0x31ec13f80a300c6)) (q (w 0x219c4328bd70196 0x21a43ed878b1086 0x319c1b38575188a 0x324c0c18217189a) (w 0xd3417088cb0c16 0xe8c4a040638542 0x32e0588a2080db 0x5542ba871918f6)))))) (q (q (q (q (q (w 0x60c633836700c6 0xb846498c4d042e 0x12fc1908be680c7 0x21943ac814b0393) (w 0x15d443487db10ce 0x268c30588cb00c6 0x2e45d24063842e 0x11ac52f8bce84bb)) (q (w 0x18e1f88063192a 0x1d5213fc3b115c1 0x1e1c400883d0032 0x2e4216ac7d710b6) (w 0xb7c649406380c6 0x267c30382e100c6 0x6aa031cc9505be 0x10343ac42e18ea6))) (q (q (w 0x24ec03148cb8dfe 0x18c0b88bb6933f 0x2f5c35f87189443 0x15d443487db0eb2) (w 0xada35fc60b191e 0x1afc23580c114be 0x1afe5108063133e 0x1afc031817b1779)) (q (w 0x15a4cfc3650d7f 0x30409d813f0f2a 0x28864cf8063042e 0x28840dec1bd16b1) (w 0xb740318217133e 0xe6c00b499f8d7e 0x3112039c07300ee 0x30409d81bd0f2a)))) (q (q (q (w 0x1afc16e899f02f6 0xf7a0dec063042e 0x85c43942138426 0xe7628c839c8737) (w 0x31ea1efc3331819 0x20fc5e346bf84b2 0x267e0b6842690e7 0xca44ec0871139)) (q (w 0xa4c5d94033834e 0x17fe28985fe9443 0x8ea363c5130d8d 0x52c00c423b82a6) (w 0x2b8628385a88033 0xca5d2c1771235 0x3044ce403382e2 0x2c840de806306ca))) (q (q (w 0x1bfa031c063037a 0x6aa0dec70f0966 0x3c40fd4207840e 0xd965da82b683f7) (w 0x18a4cec6210601 0x7d417f40638c0e 0x1ddc0a287589767 0xcb41958c40976b)) (q (w 0x313619e836697cf 0x208a633c2111789 0x25aa63dc75501e2 0x16cc29b496b8366) (w 0x22ec45485d90cde 0x14de50a840d0d6e 0x205a337c1b91571 0x323e43a88550afa))))) (q (q (q (q (w 0x324e431857710b5 0x1dba64ac57118e9 0x31ae533871118d6 0x13ba64cc40d0e2d) (w 0x32764138c9b8962 0x327e3ec85770fad 0x1d425dacbb50e75 0x12c43714ca1828a)) (q (w 0x2c065808c889947 0xc84644c0ed0601 0x329e2b9880c994b 0x2f0a47bc46b11ed) (w 0xb743504bc38972 0x22fe45f87769953 0x1f5e3ed85710fad 0x18c655c5751069))) (q (q (w 0x2852031c2b10c1a 0x9641b34cad82aa 0x32c60f181aa995f 0x2f841ac8bdb184d) (w 0x78c6034cb380c6 0x2cfc1b183591762 0x301e0318cb31822 0x2f8c11280870571)) (q (w 0x309a659c50b184e 0x32cc15a8225178a 0x18c12686070a16 0x9bc64a8872844b) (w 0x8945ee8251049a 0x15c442c422580c6 0x84c2ac426f90ce 0x2cec0d5812903ca)))) (q (q (q (w 0x64e0c9849106ee 0xad616a8571192d 0x9b45c281930306 0x21c04780810116) (w 0x181c6138c8f1592 0x8941b381430c1a 0x142c0318c071952 0xad445f419384c2)) (q (w 0x9840c9818702f6 0x181c11283670286 0x2f7413d8bdd180e 0x2e7463481aa8327) (w 0x129441142258366 0x23c04584ab0962 0x216c42b8bdd0dc6 0x1cda15ac6070ae2))) (q (q (w 0x11ac23a825d0ae2 0x64c654835f056a 0xcfc0d5425d80c6 0x9841478c97056b) (w 0x974422877717ba 0x64c1af8bbd0c0e 0x9bc0318c071952 0xb5613d8bdc84bb)) (q (w 0x89415c425d84ba 0x31f419f833d0172 0x18345de825d18d6 0x8960c9835f00c6) (w 0x277412ecc9517f5 0x2f741478365009e 0x8945a081b3017e 0x20d20c9c0630326)))))))) (q (q (q (q (q (q (q (w 0x183446c42258ae2 0x2cfc03141938326 0x59c29b41938326 0xdde2b887370e2a) (w 0x1ba437686b91939 0x1cec2eb855b02ce 0x21a45eb871918ea 0x9721bbc50b06ee)) (q (w 0xddc027822f03ca 0x181c6138c8f114e 0xd8c16b82bd00c6 0x18340c982dd05be) (w 0x16b4227849084bb 0x10cc52d827b017e 0xb7c306825d06ef 0x2fc4b4425d8326))) (q (q (w 0x8bc10280728a6f 0x97612e826e8ab7 0x143416f860d06ed 0x6e41168bb103ca) (w 0x18c12e866f06c6 0x236412ec19305ba 0xddc28648738c1a 0x6e4337822d03ca)) (q (w 0xb7412e882f10e6 0x64c16b836305be 0x1d9a031c60d00c6 0x1c220c9cc6f18e2) (w 0x2fc506425d82ce 0x5d44b142dd84ee 0x19be0258a4a85bf 0x21ce2588ab31861)))) (q (q (q (w 0x292e1d88a650919 0x183a559c08f0575 0x6525d8c4e700c6 0x9dc1864bbd8096) (w 0x97612e872a978b 0x2fee04c818101bd 0x2832603cc610ecd 0x23b2630c08b010a)) (q (w 0x16b2634c10501f2 0x6040904c958852 0x7a413b8310992f 0x1a1c4548a80993b) (w 0x1bd2540c6bd0d6e 0x2a04279858f0b16 0x297c52484d88deb 0xb5415b87370a16))) (q (q (w 0x2fc37a82bd05a6 0x20fc3f78c8f184e 0x2bec5094a818ae2 0x284e52d81b10a16) (w 0x20fc540846b114e 0x18c6138c8f0ae2 0x1d0a453cbb109ce 0x2a06603816302ae)) (q (w 0x301e3f281570ed5 0x1dca654c4d30949 0x15c4659c7ef02ae 0x50c031879f196b) (w 0x1441c24cb7914e 0x50c060813f011a 0x32d444288a7196e 0x323a453c8a700c6))))) (q (q (q (q (w 0x32d644280bb12aa 0x14458ac6211629 0xc6464782350d7a 0x1f6c3ac8abd09de) (w 0x40c07c8c6914de 0x3ac3f98085011a 0x229c4428063196a 0x1ac618b86b0957b)) (q (w 0x31a64428c9d184d 0x1d644768319156d 0x1c0118b1c996b 0x23ec44d849b0bb2) (w 0xc5432289311152 0x1af435986b7062e 0xb4c07b84ef156e 0x12742cb8524956f))) (q (q (w 0x77c1d1837b060a 0xfe411783f307ea 0xd5c27982350436 0x188449886c30d72) (w 0x1bac37086e90d0e 0x25a292c0370bb2 0x22ec35e85b50c62 0xe4007840f09e6)) (q (w 0x1a74312862d0006 0x1a24325836f0d2a 0x1c292853b0a72 0xb4c07b88fb1136) (w 0x3e55b84ad095e 0x176436482cd0d61 0x18fc44488a90cfe 0x2adc25784ad001e)))) (q (q (q (w 0xddc4328cb50212 0x1fcc273873b05a6 0x210c402878b00c6 0x3e3ed88270afa) (w 0x6c426c8afb06f1 0x9ec2198a40812f 0x3c04b8a490a16 0x1ddc42a8845110a)) (q (w 0x323c2fa88a7157a 0x231a007cbb1184e 0x134c01b84ef1692 0xec425383910956) (w 0x309c6478845001e 0x229c55e877718d2 0x284c44c40979762 0x309c647809708d6))) (q (q (w 0x229c4228bb109ce 0x2f841898ad0812f 0x1af40f4868711a6 0x41c47684ef184e) (w 0x234537800f01fe 0x18c3f98097010a 0x231a007c8a7110a 0x12ac43e84ef006e)) (q (w 0x323c1d886e513ae 0x234537800f184e 0x1ddc4228bb1010a 0x25c07588a7157a) (w 0x1d645db8776801f 0x3c0a1816302ae 0x3e03188a70fe6 0x9ba04bc0bb12a9)))))) (q (q (q (q (q (w 0x5b405a400f801e 0xdbe2bb8774816b 0x9a21bbc8130561 0x23c539426985a2) (w 0xe4c1cb80e48723 0xdbe1b787728a4b 0x14e60b581690df9 0x1c2229dc6cd09c1)) (q (w 0x165e62a874b02c2 0x2ff2312c57710c1 0x2244180462d817e 0x192e342867706a6) (w 0x1ac61d88aeb1435 0xfd2361c14f0e5d 0x74c658481389f6 0x3252448c2310466))) (q (q (w 0x10a44f545c18b82 0x241a453c411082a 0x9ec5c648c788f2 0x27bc5b989ea9427) (w 0x1e9e64587a69493 0x281a4edc43113b5 0x21341bc4a73875a 0x299255bc48108fe)) (q (w 0x282e36689931416 0x19ba55ec15f0df9 0x59437f4ad1816e 0x2f45854afb82b6) (w 0x2af655e87209617 0x21c258ec20b0069 0x6b45984871964e 0xede1db83f6964f)))) (q (q (q (w 0x2af25b9c84506f1 0x270c3d84abd95f6 0x2bee2b9885c9387 0x52437f4b8d986e) (w 0x3dc24c4bb182a6 0x1ccc5fc876e98ab 0x301c4064bf998fa 0x20cc0ab87f0980f)) (q (w 0x5143b34c698eea 0x1c820a2c74b0e56 0xb2c2ed4c7d829e 0xf6c36684e28bb7) (w 0x2232645cabf0a0e 0x138264acbff0156 0x1c42658c37106e6 0x14e629c873302ca))) (q (q (w 0x1fba65ac5790fe1 0x32d43f24cb78afa 0x141c1ed853a996b 0x32dc3f2453b957e) (w 0x30dc5c68814996f 0x10841d18622971b 0x1584366899314ca 0x12ac6478abf0a0e)) (q (w 0x188e3f2831b0ac3 0x15842b9831b0fe5 0x323a2b0cb8d0c46 0x145c5d546238a76) (w 0x18342b041a98352 0x202a2b0cb8d0c46 0x1584366c8270ae6 0x14ec28d84048ac3))))) (q (q (q (q (w 0x2e3455f853f1916 0x1c5229fcc8f0ac2 0x19cc4a645618492 0x2072532c63d129b) (w 0x14fc65cc8690ae6 0x32ee2b988688a7f 0x209a63ec14918f9 0x1c3265ec80b07fe)) (q (w 0x32fe3f2876b02a6 0x145c0d2851915ad 0x1d440a4876e834b 0x118a28cca810fd2) (w 0x253c09748c39186 0x2a0604c879c929f 0x2e3464785fb157d 0x9743f4453f8a7e))) (q (q (w 0xe0458d425d8a72 0x316c3f245398a0e 0x23c647887f295af 0xac258dcca71069) (w 0x56c3a1497f92fe 0x5160a28c7d0e46 0x316e5c68c8b191d 0x1fe247cc8f90fe5)) (q (w 0xe9263ec75f0292 0xe9642e87771896 0xaea645c5810561 0x33060dc8ca7817e) (w 0x1502661c0fb1271 0x3fc3814541836a 0x1f3c2b987da998b 0x29a229fc53f198f)))) (q (q (q (w 0x234a223c447089a 0x33261a98a698626 0x316c66281151585 0x25b208acb8d03d2) (w 0x14fa665c3db079e 0x14e45054115822a 0x4546478507034a 0x2f4c52d4115971a)) (q (w 0x316c08a82790352 0x4565c686230a7e 0x4520d2c1530b79 0x332c1bb41158c12) (w 0x14ec22384e10a7e 0x45608a8cb1171a 0x6a63a1815f0e01 0x20d21bbcad71019))) (q (q (w 0x1d8a223c75902c6 0x2e32270c7b902ae 0x323c08a85fb157e 0x4ec5de8140822b) (w 0x6a65d881a88a73 0x218229dc9e31035 0x19f229fc81b0af2 0x2b322fdcbc31376)) (q (w 0x2972311c40517a6 0x29b24ddc3011376 0x13c24f1c3e707c6 0x1914359813107ca) (w 0x278c24d86ad1262 0xaf413089b493c7 0x26d60dc8b190576 0x2722505c22f0561))))))) (q (q (q (q (q (q (w 0x25d424c4a6d926a 0xeac4a04abf8c7a 0x104c56d8af495af 0x5c44794bb19282) (w 0x249e49384f2977b 0x2f0e43f888b1531 0xaf462dcb3f0561 0x2192658cbd106a6)) (q (w 0x2fc4ca4ccb8492 0x118c14885ca932b 0xa462f48603056e 0x1a2a2e5c1d30d41) (w 0x10c451e44418882 0x3336301886a8d17 0xae2667c03715b1 0x119c14883950a86))) (q (q (w 0x1d6a148c48905ca 0x1de40b18395924a 0x1cf405b814302ae 0x150e0ab81690ef2) (w 0x2062492c2e71881 0xbac4924cd18ae6 0x544059873c924b 0xde2669c0bd0ef2)) (q (w 0x35403d83d51212 0x320c093812108a6 0x212412b802d067e 0x21942098cd0824f) (w 0x39c03d839906f2 0x28c62082590022 0x49c4928849014a 0x4840088c8481cf)))) (q (q (q (w 0x49c49280e701be 0x24266578c4081cf 0x46e49280a30236 0x440348c4d1881) (w 0x2494073811b01be 0x52c38d875b024e 0x50c09d877902aa 0x39e66985430fea)) (q (w 0x43c1b3806901bd 0xfcc668410f8226 0x4ac032806f15e6 0x4c620833d06ce) (w 0x212406f80e30022 0x2422089c92510ca 0x43c08981110146 0x21e403d410f924a))) (q (q (w 0x374231411381c2 0x4ac04681130237 0xb419f8c830132 0x1d6c424810f04ae) (w 0x50c0aa814b0e36 0x39c66985430fea 0x49e2b98864821f 0x1c6c02685439032)) (q (w 0x4fc07c875b02c2 0x50c073810f0ef2 0xe543bc40e799a6 0x39c39e815102ba) (w 0x1ea073c14319a6 0x183441b410f823e 0x3014070439581ce 0x301607b88289213))))) (q (q (q (q (w 0x1d6a626c605106d 0x54c0af87790ca2 0xe543fa8c858e36 0x334e02688f2995f) (w 0x32bc0a185731032 0xdfc2b8885699ab 0x20dc424840507ea 0x15d43d4437f81ce)) (q (w 0x13e41bf804f0f53 0x33543bc81490eb6 0x20dc65783950fea 0xdfe4328cd101ce) (w 0x50c657c4830a01 0xdfe073883706fe 0x21941bf841919a1 0x1fd464280e7106e))) (q (q (w 0x12c47940e7872a 0x21942ba82b106ff 0x1de40b2871b0286 0x1fd4073873d029e) (w 0x7a40e540e7872a 0x321630387f4872b 0x286a66ac1770275 0xfda66bc3990726)) (q (w 0x83c03d4cd98d46 0x1a9c24e420f8412 0x336e04184628d4f 0xc0a66ec2650fb5) (w 0x270a0fac1fd03ea 0x1a9c43f49c394fa 0x24dc18146a781ee 0x1f4c348875099bf)))) (q (q (q (w 0x264464a4ce18fd2 0x26463f487b90e66 0x3252671c5771065 0x7a46644c95829e) (w 0x339612483549993 0x782673cc590fc9 0xef40f0c3a90cb6 0x315424e81f1004e)) (q (w 0x188435583050602 0x3dc2cf86d90dae 0x2e342838c8e877b 0x33a625c87a28cb7) (w 0x1d3261dc1e51875 0xec42544ceb8292 0x33b626d88ea8953 0x234a452c8a50261))) (q (q (w 0x4c2677c1e3065a 0x6fc1164cf19112 0x33d620684f099e7 0x14f267bc4b30935) (w 0x152424d41c7838e 0x27345a5453d8be6 0x273609987628a93 0x255267cc08714fd)) (q (w 0x3c467b4cfb817a 0xfd41c98af299ef 0x524348439387e6 0x1814007883499fb) (w 0xada67fc1b90c06 0x21141358c750526 0xdc4ee4d018366 0x28ac33f88890262)))))) (q (q (q (q (q (w 0x1ddc0a482b7057a 0x21a407583070206 0x1d6419687f319fe 0x309a183cd01066e) (w 0xc1c508850b0ab2 0x6e468082110406 0x22c680cbc5060f 0x78c155830a9a07)) (q (w 0xaac68182b68557 0x2f5c53a42ab860e 0x2ed43f98b4710ce 0xb6416b829705b6) (w 0xadc3ac8869057a 0x31d408388270972 0x6cc42282ab04d6 0x40c1838cff10d2))) (q (q (w 0x9ae68080ff0eb2 0x2b92031c60b00c5 0xab4653426b84d6 0xd4a135c26b055e) (w 0x9ac5f042ab911a 0xab618d83ea84d7 0x1d2157c37d0809 0xb5e1e78013006a)) (q (w 0xc1e3ef82c70f95 0xabc1e781b109c5 0x2e5c30284830a02 0xabe20c804f07ea) (w 0x140426482d713ed 0xabc20c83ab0916 0xabe5cb804f049e 0xb5e28083cf14a5)))) (q (q (q (w 0x1d4074820b13cd 0xb5c5bc80130132 0x140430682af07de 0x82e30284190906) (w 0x3844f380b10df5 0x26427142d781d2 0xfd403282d708a6 0x182430683cf0416)) (q (w 0x181420c84830a02 0xfbc22f420b855e 0x27dc58e801300ea 0x122c28084c9093e) (w 0x82e20c820b0756 0x13d416b807d19b5 0xfcc0328caf0c12 0x183410582af0832))) (q (q (w 0x209c07b87da8417 0xb5e63787e8855f 0x19cc37980a905fd 0xfae49b8ca48153) (w 0x2a62229c26515d2 0x107a24fcbeb1296 0xebc57c43998732 0x22360538cce89c7)) (q (w 0x252e42480a715b1 0x21924f3c56f10bd 0x2dfa529c8570ae2 0x8cc1584b1d8302) (w 0xb14055898e968f 0xcec07d830e96f3 0x2914285877e81f7 0xe540f48253009e))))) (q (q (q (q (w 0xb140a788d0861f 0x38c1cf89fc91a3 0x3fc090439f81be 0x8d411e8c2a93fb) (w 0xe961d2882696ff 0x1dcc41881510e6d 0xb5e0a782d6976b 0x64e0c987330ede)) (q (w 0x24b61aa892d1861 0xd52637c3d30069 0x1dba667c7f31892 0x100c41a4cdb9706) (w 0x311415844018802 0x33fe0f485588807 0x107420c881106f1 0x1ddc02483a4883b))) (q (q (w 0xe9640b88690eb2 0x34060e689b30355 0x14448f8085027d 0xfdc1e683f49a07) (w 0xfae1f58a34879b 0x30c21fbc17b11fd 0xc042cacc550b2a 0x18f433989750de6)) (q (w 0x23fe258887f01ee 0xe0c21980bf08d1 0x300468082ba9863 0x284410182791686) (w 0x3006604808d15da 0xac246dc8db08d1 0x1daa604c1b91886 0x302464746c38d86)))) (q (q (q (w 0x302405f89b69813 0x30262ba82b0936f 0x80c6808bd512c9 0xa4c0e682791422) (w 0x16ac2fc8a4c92cb 0x14ac1db4a1184f2 0x16844ee88d712ee 0x41c0e6829717aa)) (q (w 0x241c1ba82bb12ca 0x145c60085df0bf2 0x1df21dbc279056e 0x4c43b6874319d2) (w 0x168633f86811112 0x1fe40988ce90c79 0xd4c3b3874b0fce 0x242428045a18b42))) (q (q (w 0xedc01b85a10286 0x1fc3078907089e 0xcdc07581070206 0xc4c4b285f90a3a) (w 0x2f542ef82f9057a 0x73428b8c01052e 0xede13c82bb056e 0x2f541db89610d19)) (q (w 0x73428b8c01052e 0xede13c82bb056e 0xedc50888e515d9 0x26dc05f8279056e) (w 0x339438d427980c6 0x81e28d8206876f 0xd9a28bcca90a31 0x1c2228dc25905d6)))))))))) (q (q (q (q (q (w 0x6a43a58767028e 0x168623c8ab6828f 0x107216bc0c305ad 0x63428d441d8836) (w 0x32e16c80ca831b 0x82a16cc18919d9 0x53c5bc420b831e 0x6660cc86588a37)) (q (w 0x156a0e3c511038d 0x173c00745118342 0x144612785108ab7 0x2f52148c0b90521) (w 0x1d8a2e7c339066a 0xb2c459465993a6 0x21f445583f291af 0x22ae075830290fb))) (q (q (w 0x1cca483c0f10ea1 0x278a484cc731942 0x2534340496581de 0x23ea4dbc31b15be) (w 0x1eda47dc31b14ca 0x4924e9c7310156 0xcec66249dd98be 0x152c0eb8a449423)) (q (w 0x1df4557876683af 0x1f3a526c76d0eca 0x1dae3b5880b01ee 0x16ba532c1e519e5) (w 0x1dea55bc43304fa 0xc1c3d746598cb2 0x1fcc1638866860f 0xb2c45c47af8f86)))) (q (q (q (w 0x1dec39187770e02 0x2bb63b787730ec6 0x17325bcc57310cd 0xb1c54c4c01889e) (w 0x315618d8c949887 0x1d9c3bb82490e01 0x2cc5fd4a4d949a 0x328626c8a8098bf)) (q (w 0x6cc4b581d3159d 0x2b3e258881c92d7 0x33163bb8049102d 0x242672c0371215) (w 0xc9c3f04ced8166 0x202a4c3c9870e92 0xc6c5304acf959e 0x105449f89e094c3))) (q (q (w 0x221a49fca1b0762 0x157a4f0c3ad16ee 0x13c2103c557040e 0x9844a948939126) (w 0x164c281850b0b3e 0x341e30388689a0b 0x21a4684c57110b5 0x2f665ec886c9a17)) (q (w 0x1d443f4815f0e21 0xffc3f2415f8b2e 0x122423145978fe6 0x1b1621786c49a1b) (w 0x13bc27983fd0975 0x940f7819887fb 0x7da012c30105fe 0x94c5a941f78712))))) (q (q (q (w 0x18140c94d0f849e 0x137c26c4d118c0e 0x26444e88bd01c2 0x4428c833b0ee2) (w 0x181c0a18d110c0a 0x34461ae818c917b 0x183a689c01118bd 0x146445e8d1305de)) (q (w 0x122c5404d139a22 0xd2c07f809905b2 0x344400881a10ee2 0x34545ed897c9a2b) (w 0x22f645e81431a26 0x1dbc0c9832f18e5 0x13c52289829a27 0xbec10b89d111ea))) (q (q (w 0x23d40da836e91eb 0xdbe62b83331a1e 0xdbc118804f1309 0xccc62b8d0f11ea) (w 0xdbe689860d028a 0xdbc4be80ff0c51 0x5146398bba86df 0xb9c5a8436f86de)) (q (w 0xcb45a948f586ce 0x95468888f50656 0x260e027895a91eb 0x1da4c2cb53187a) (w 0x10645cb804f18de 0x14644c281a712b6 0x69e0a1836f11ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008533760032774),(5,10847144907794660253719),(7,136354878382177),(12,2535548817783202240660741470543901),(18,52174349017582079009859655311515041832),(25,869294244556415120),(46,14564114486),(49,1581239),(54,127007553347659),(57,53198934889711963091353740),(73,69289822828910869351608530264234631194),(75,932345739924988058),(78,7859258829188887683222),(84,126035128903319903525101618),(90,824246153520562329),(98,58654213782778251633642296189116481565),(101,12282405017),(115,16241279009),(125,1139513521471742109),(135,547232368480420023590592848008),(137,37887480728195765903539943364824760456),(138,133605495619790),(141,945857636842258569),(147,16241279055),(154,18136064199188363872485390),(162,864778000343957537),(163,864778000343892001),(175,1008911880117420065),(198,869298093518168209),(201,1008911880251703329),(203,10847144907794660253702),(204,262473513392659557448776220682),(205,34456821090472030252384262),(206,194620672491619),(207,14905419600110310195234),(210,10551893430268634284049),(211,3793246403673394248938206047510558),(212,711654512695713825),(216,1745049),(222,8043483056850581823504),(227,277330306866150144393750085666),(228,309521584070576445756839034909),(229,96218677321870),(232,128104850071694),(235,1040455770481967273),(240,262466865186225998015146319882),(246,1053944579131490446),(250,1414190210337841178),(251,25942769225122153660669548427196984680334556897306),(253,29319808829438023770046493),(256,1026919682966642856),(259,1058470170803470504),(261,8412728721339046895761),(262,129206173704365),(263,7674696810111240904840),(265,16913375373),(268,37782289463144991374442527),(269,3288653839),(270,10588683330128273858582),(272,206716307021912),(274,15033229408),(284,122407096840658888262115334),(285,2398328957001978265617),(287,12215115830),(302,1008911879848984609),(307,34458075451054643992690728),(308,11806461178465904492561),(309,102816619552880),(311,16644882552),(313,1094478076094881946),(316,133603213631566),(319,8670987648569691291822),(322,15704965174),(324,114859759342597481028821024),(328,1121529363558752409),(333,1135043461982617789),(341,19647258430245742634549270),(342,309512818472836928721450778650),(343,981886980864598043),(344,1425454),(346,8412584596255567839389),(358,11806208973589042167833),(359,11806479223652350337056),(362,16308961463),(363,1008911871862104089),(364,8301958157414907936913),(366,126456388051118),(367,102815008759953),(368,810742502202245148),(377,1116998273120780440),(379,1116994424628682904),(387,9150449853955188408377),(388,68915893003516763687829647),(391,73148683038287243408384145),(401,37781330205425513064038426),(404,1035927981598785678),(430,869298644481982494),(434,1035941176342405270),(439,56523739139062025999884318),(443,8265069192108703334433),(447,96218006151313),(450,126457931743382),(451,12215238710),(456,14161477815),(457,8412710712440176369806),(458,1058448728514699406),(460,1008925627570028688),(461,105562780344367),(462,133606300934298),(463,564567458592767445992035500180),(466,5111746641952664444013529019047968),(468,12175328513094859710474),(474,1053962723422486682),(475,792354770467905826713149866016),(478,19109802617489906538005272892369387551),(482,517249969260297448407461202620828797698114),(483,309514329630138465305336471574),(486,113813212414094),(488,129207784546474),(492,53199082463666751791022216),(495,12550840477),(501,37781108803955435071840278),(502,124807925784691),(504,1884207),(507,932351236409311377),(510,8276094665860160089353458796740640),(512,123159127916625),(513,1687726),(514,1026944424931295389),(516,1058459725644292241),(522,1026944424327389391),(523,1026937277300465809),(526,1013426478417846350),(530,224308023165011),(531,720663362091032718),(534,1094498968963555482),(539,102816485294234),(540,921139219441970303187357696050),(542,931043344219167655751412285492),(543,126456051654710),(544,2028471240184721324206693374050310),(545,55616786528941771532173456),(547,1008892085954682913),(548,7859263338288086687922),(549,8412728727938801459403),(553,37783174879836731571675161),(555,1026940026213752974),(560,1026936177453219993),(571,819754099772031030),(581,1026944424662892697),(582,14765744330),(583,29319698112917294823981078),(584,9150593983438795243670),(587,13825916982),(591,309519768837001462063827255318),(596,1058466323049865370),(605,123315045737123898500644930),(614,1026942225773822109),(615,1139536064883155144),(618,1139536065151606984),(620,125358889861273),(622,1139536064882999453),(624,8264961087019841667105),(625,71032804604058107328569498),(635,8302021236947219071126),(639,3732416480631746550397719739105311),(642,32039412254177977467748358),(644,15705358563),(645,16242229475),(646,16242262243),(647,1040455222873432206),(648,6457139636505010118798),(651,626465367804920604102992543777),(652,1008911880251736097),(653,2398324453952106733582),(654,136355885326525),(658,7416487435122425118868),(660,75264229494205337832972438),(665,1094503917571063974),(667,14698610871),(668,554655172496268449266531500182),(669,9298276038911934242894),(670,940939006552453628518105317402),(671,136355147006072),(672,1121523314097250473),(673,16242032754),(674,136355079848104),(676,309521583664748076135027572765),(677,1044962122311000233),(679,12214255646),(685,126456119107681),(688,8486150854381987700785),(689,14020088508102268911676),(690,14905473674646081077292),(692,1139539913509134509),(693,309521584070535900715876286496),(694,138554371571884),(705,14610325767817192390702),(712,10671571086),(714,517286689366230118061172669833153459150879),(715,927847082864812096),(716,1121523315976560841),(720,123709622419576),(721,1139545412208287850),(722,3579064710499651502097),(723,9150679562276874641558),(731,133605831172279),(732,10884029392041627942946),(733,1139547611231568050),(734,10551893412126692425745),(736,139104530112690),(739,1135043461982863572),(740,1117027414004367540),(741,100617193644201),(742,1135043461982617780),(743,1139535512979595432),(744,7708187196958688130282974519984208),(749,571996609764109550677863374870),(755,15638143161),(762,1884267),(765,37783396492986988307562525),(767,277331515939597768003812868140),(776,117570471175457090184601610),(777,13651153631026661179442),(778,297135835857880420980431011864),(779,1823994135250550790),(780,14315123789751604543522),(781,4125806661722910743014263376384913609589063714),(782,3449143),(783,3514655),(784,3547451),(785,1040456873349456029),(786,136355146301543),(787,3481873),(788,1058449279075868826),(790,1094500068474937498),(791,3318037),(792,3547417),(793,819708462857895969),(794,3416349),(795,3514653),(796,3547421),(797,3121439),(801,9150593972441799458873),(802,3547423),(803,14499591230488700059682),(804,14647165183078376472610),(805,1059731987518848873676346228762),(806,309521584070535900715809177632),(807,3187043),(808,10671595673),(809,3186983),(810,14462706746241732370438),(812,9150449851754554531870),(813,16309313742),(814,2271877479334687806636249575604240),(816,100615985512590),(817,76169411027718040785748122),(818,3383607),(820,96723363430780763346690080),(822,3547447),(823,788217356233130129),(824,3383611),(825,3416379),(828,13872496542762679066649),(829,1094503917571219669),(830,11585118278274758623261),(835,3547457),(836,14647165200672710262850),(837,127008291545238),(838,16309313710),(839,123616834470152191827386402),(840,11806208973589243494429),(841,1058466873409659034),(842,15052993570294320398402),(843,3187019),(845,3383631),(847,4206308054953573843016),(848,101167352111273),(849,8634058125027915120782),(850,2842945),(851,27506087995559712257204238),(852,3039579),(853,3514715),(856,71032804604059206840533146),(860,3514721),(861,1094478076094881962),(863,869293696008462448),(865,7600770210677578539041),(866,133605428519128),(867,277331515939561726010775109666),(868,11806461196059701379097),(869,32947139645564276338409478),(870,14631419994),(871,133605831123122),(872,309521584107551004197323767858),(873,3416435),(874,3449203),(879,4612172457219889520669),(881,37783396492999085485949016),(882,1058466873409683663),(883,3383667),(886,9298217483321558556876),(887,76171477324280667164786838),(889,3416445),(890,36574175444400737622622240),(893,1116998273120780461),(897,133603280773274),(905,810742502202146832),(944,1040437628540108969),(949,8043708259925788049435),(959,8670987648019868377263),(969,8264961087019103297561),(970,15503843483),(973,1094495120471482569),(974,972865490711117960),(975,100616052662426),(976,118761350357193),(977,1032515441575152628765896966170),(978,34458075464566542386429992),(979,1117019716349272262),(980,133052584837233),(981,36574286156395326617550880),(982,1040445877025087662),(983,1116998272918880313),(1003,15436562490),(1033,1013429227063132302),(1047,1008905284121591904),(1064,1135006073687965820),(1080,73450766964291902237212876),(1081,37783211944481459865616416),(1082,15436726385),(1083,126453434687504),(1084,125359158403281),(1085,16643981415),(1086,8744783628215493673102),(1087,10551947470165694996494),(1088,133605159985353),(1089,1418687215110324256),(1090,1884334),(1091,1425511),(1092,3383583),(1093,2629919),(1094,1040456872139874319),(1095,14497235097),(1096,68915671633582329186009230),(1097,240188175866964210011030683674),(1098,9150621011629736509529),(1099,8707921672962785788108),(1100,1117015863091658841),(1101,10551947470165694996502),(1102,12617998487),(1103,1058459725644046478),(1104,932357836364963985),(1105,1950094376537817120),(1106,19647110820264355939172366),(1107,8966144564246968131734),(1108,3449209),(1109,1414215499172503594),(1110,8264979067335235330075),(1111,138553565610048),(1112,9150593986187708997784),(1113,36574286124867380446691360),(1114,1094503917571219657),(1115,126458870505568),(1116,36574175471427282584936465),(1117,36574286124865180886564896),(1118,3793256307193745425466903392165918),(1119,15436333086),(1120,8486484160886587252763),(1121,133605831147730),(1122,1035907085978312785),(1123,9298276040562477572281),(1124,1589849285690908694),(1125,702640713217220636),(1126,711647912471961630),(1127,10604044318),(1128,2398324455051618361358),(1129,12617998506),(1130,33853022344527157685223464),(1131,299616551934913580619228512281),(1132,15436873824),(1133,1094501717138399382),(1134,133605428519114),(1135,62871485144761566481203340),(1136,8412692695292820635790),(1137,14094483635),(1138,16309305499),(1139,1058448728514674830),(1140,1094478076094898346),(1141,66498483964537087903039633),(1142,981870488190722141),(1143,87971601817742),(1144,864776897878794299),(1145,10738720910),(1146,477901378903304858635389247518),(1147,10067058771),(1148,15436611648),(1149,601676641603635984366515249166),(1150,1008911880251637793),(1151,2535585955985303143781221217329166),(1152,1013406134097330321),(1153,11437526296992653131814),(1154,11806479192865622130736),(1155,8264843959346414444571),(1156,8264852999535111446559),(1157,10551974489564368805902),(1158,2629947),(1159,309514328670813196232205615135),(1160,7490080713748104462364),(1161,1044962122311065775),(1162,19647258394216945615552526),(1163,3121505),(1164,123708346933398),(1165,87971601784974),(1166,15503843417),(1167,932341340871843994),(1168,123705729695897),(1169,7121294492848293650486),(1170,8929093428119875035250),(1171,1445708812606111776),(1172,1445708812874547232),(1173,1292586425543950368),(1174,309520072249192106574746091552),(1175,940939013525403965817992208413),(1176,3383643),(1177,29319845736440270149648410),(1178,2842939),(1179,2580767),(1180,87421711761561),(1181,133603012305055),(1182,29319845686888028321480733),(1183,73450914538247790649794758),(1184,127007553347786),(1185,106113543651481),(1186,8264857495984155508782),(1187,932356186829086879),(1188,136355079987377),(1189,8929264576998329434135),(1190,1032515439619671655611281924127),(1191,16926990787607296603275286),(1192,2547999),(1193,1040432131183337622),(1194,932341340804694166),(1195,932341891634380959),(1196,14315123807345938333762),(1197,13825720350),(1198,113262583488576),(1199,13825998912),(1200,103366643802285),(1201,102815075917977),(1202,29319845736435318991872029),(1203,29319845722916825407553568),(1204,14698610838),(1205,8966176068551893704873),(1206,1062978718233223343),(1207,2580791),(1208,1094504467595583658),(1209,14698152095),(1210,3416411),(1211,1094503917571162290),(1212,127007553347726),(1213,1042471548207216034318083653688),(1214,15704768542),(1215,1044962120432017454),(1216,1040432130981970062),(1217,788216805940387870),(1219,1135009371148263485),(1220,8486340029205837258813),(1221,8929061886975671803965),(1222,113262583988288),(1223,19647110820264355939139598),(1224,37222805922695227471906260298668179487),(1225,9298276039463033012434),(1226,14497259703),(1227,113808983597131),(1228,1917031),(1229,8486340030308973068315),(1230,1950091627960090650),(1231,87421711753358),(1232,8265118739953760731278),(1233,1917102),(1234,1135030266030686301),(1235,129206173802669),(1236,138554371612844),(1237,111611974123661),(1238,11806208971939372072977),(1239,37783211921949166198521888),(1240,113812742193233),(1241,102816753819802),(1242,4685689757393953241241532473016346),(1243,4928935048016985983930494062166047),(1244,247607957051759260403119505414),(1245,309521584070553912365539541018),(1246,9298275992726473170974),(1247,12765583798204147130397),(1248,435807789572207562141324427286),(1249,1116998272919207993),(1250,1445688469694529562),(1251,160950341171357176943631089689),(1252,12765561280206010277917),(1253,1058466322848465038),(1254,86444911428887246354432014),(1255,96216797241383),(1256,1058448728581857422),(1257,8043600154838469697559),(1258,13651108582383788974135),(1259,9335079442422691348680),(1260,14698496187),(1261,14765744315),(1262,5111711971772808855189187672096916),(1263,11585073225236054728730),(1264,8670987641972487315559),(1265,29319845736435318991872026),(1266,95667175825457),(1267,133056611369073),(1268,824254950418817166),(1269,8412728722990328021142),(1270,118761148981398),(1271,123708951306390),(1272,133605361270938),(1273,1013429223841546390),(1274,127007486197902),(1275,1026944424931451080),(1276,1058469622188753101),(1277,7084252354570109820987),(1278,6936818032816577216652),(1279,1026942225169916054),(1280,936862535503962271),(1281,14094508182),(1282,120410617782426),(1283,125359426838732),(1284,1116998273120706712),(1285,96768432914478),(1286,1035928531555958934),(1287,1855551773201891388),(1288,139104529899677),(1289,16309305527),(1290,12987016787981636993041),(1291,133605361385622),(1292,29319845722916825407553565),(1293,1058466322915647686),(1294,9298248970029465772060),(1295,133056142303399),(1296,103916131229846),(1297,27808651491856696322809878),(1298,1418651476888338446),(1299,136904298872982),(1300,16926990841650492131688462),(1301,11806479192865420607517),(1302,109412682498185),(1303,990895282853224588),(1304,29319698112917294823981070),(1305,9298253517067185127626),(1306,10551803340134145040406),(1307,87421711687822),(1308,8412665670396320243912),(1309,515043509127709532471063355532),(1310,127007687565462),(1311,12765709902292852490266),(1312,9335146991469098057834),(1313,1013413832088191132),(1314,1040428282691272873),(1315,1139539913509396685),(1316,1026944423991804054),(1317,1135036313882026191),(1318,41875103907943642026640147687741325342),(1319,66498447071048940483936400),(1320,12987052816778052313120),(1321,16242229362),(1322,869296444452053046),(1323,1711489362825216060),(1324,118761349963929),(1325,16309223607),(1326,14020088512500852293692),(1327,1769651),(1328,37782916774043986778521632),(1329,133605831123154),(1330,71032878224385271357874344),(1331,711654512695975969),(1332,12550750269),(1333,8523422703179470684310),(1334,11621863147636018077725),(1335,14094090329),(1336,2515308503280075497729613917339700),(1337,8670996659068152176843),(1338,37783211921949165929889821),(1339,136905641050262),(1340,19647258443765338347929626),(1341,262473514573395310948597170186),(1342,1116992773347090489),(1343,1058448728716075162),(1344,972865490979594376),(1345,14497259679),(1346,1697892797673570336),(1347,869297544366366874),(1348,127008090243279),(1349,1666456664415027250),(1350,1418702609883824188),(1351,109962371203209),(1352,1135036313881641003),(1353,14497136791),(1354,1769670),(1355,9298023808193931870364),(1356,11806479192865622130720),(1357,129207382008015),(1358,623996742166823858302160109778),(1359,720663361889706126),(1360,1094504467595583690),(1361,127008090169494),(1362,139104530219221),(1363,9298023808193931911324),(1364,118760544854169),(1365,127558852616358),(1366,128655074910262),(1367,309514329630138468605683433504),(1368,120960977617053),(1369,116010759012502),(1370,37783211944482009621430304),(1371,16309305531),(1372,1117019716348870822),(1373,1139516821147566234),(1374,702645114417717281),(1375,1292583676697788442),(1376,29319845686869884500394006),(1377,133603213525146),(1378,1139544311555645621),(1379,7748434238013682426006),(1380,932346290217803935),(1381,1712329),(1382,15503917257),(1383,9298140911124588765262),(1384,96217938993297),(1385,37782916796576829731733536),(1386,37782916796570231252451357),(1387,1040451924406165709),(1388,1040456872140914830),(1389,136904500256972),(1390,123615100291544634567647238),(1391,11806479192865622065184),(1392,1099011915513651410),(1393,1094503917571096746),(1394,102816619479190),(1395,133605831172274),(1396,10551803352778528759833),(1397,8412701700842472407194),(1398,614087780985137544553192095774),(1399,1121523315976560825),(1400,1058466323519676623),(1401,1026942225639629000),(1402,15503917263),(1403,16711803081),(1404,8412701696994047139994),(1405,15704342607),(1406,1288112508703596558),(1407,869290946491195534),(1408,136354945843407),(1409,1121496924475826326),(1410,114363102478351),(1411,133605361270971),(1412,1058460275534569670),(1413,16309223583),(1414,1589806406348177440),(1415,14020088508101262188604),(1416,8634058125027579388063),(1417,14020088505352482938909),(1418,130872714015405558066536474),(1419,8523404687681248166030),(1420,1040432681274695830),(1421,15034073184),(1422,65289410557456870878118033),(1423,1040445324114780310),(1424,12550668447),(1425,127008761307302),(1426,65289410746611903719719060),(1427,11437733490063571353655),(1428,1040455772629549230),(1429,1058470171944542378),(1430,129204025663563),(1431,8265136754352538648718),(1432,11437499272096421175334),(1433,15369625702),(1434,127558852665510),(1435,15638012054),(1436,1089933788496666641),(1437,14832803990),(1438,120410684514446),(1439,127005942538415),(1440,12349530278),(1441,16376553623),(1442,109963310661769),(1443,93469629595694),(1444,837756402579406875),(1445,12987070831177165439005),(1446,8929021365024385925136),(1447,1589834447854518322),(1448,56826413414915290053197854),(1449,810742502202261534),(1450,9298276039463032791218),(1451,102815008759950),(1452,100616455323807),(1453,1094503917638443174),(1454,102816753819818),(1455,9298167906338033598497),(1456,101716571013289),(1457,139100771688618),(1458,1139539913509036205),(1459,842269349196808334),(1460,1135026963334570077),(1461,10738720925),(1462,133606099501206),(1463,127008090218646),(1464,116011027480730),(1465,116561924391024),(1466,9298248963432396005392),(1467,1058470170803527855),(1468,16643981391),(1469,1026944424327389329),(1470,12987016787981905813536),(1471,747675611052908593),(1472,136355079987368),(1473,9298140884736309698590),(1474,115459325345822),(1475,74961924229792541808378024),(1476,614089292400864661346956189867),(1477,133604488495134),(1478,1917134),(1479,9150593986187239162008),(1480,10603585566),(1481,11678236702),(1482,1058466322915647630),(1483,1013423729169260689),(1484,5829855740962542395422),(1485,114910240571529),(1486,7121294485151041167390),(1487,1058472916629209118),(1488,8634098642579275219111),(1489,109412682432649),(1490,106113543643278),(1491,7121262966551994310710),(1492,1026944424931451097),(1493,9298276039463032750258),(1494,68917073743777711762178193),(1495,8670996655768945770638),(1496,9187519005579498045585),(1497,11585046203638290464813),(1498,8486511167094544711713),(1499,100616052662429),(1500,7084252339176946802713),(1502,106113543676046),(1503,936862535235526801),(1504,8707921672960638042284),(1505,309512515282083774287235506190),(1506,103366643867802),(1507,1026926829993599151),(1508,1116991675178483832),(1509,1040432681274695839),(1510,8929093414924862767200),(1511,101167352135833),(1512,11806425149670160719904),(1513,1026944424931434653),(1514,124806650757288),(1515,1135040155125457008),(1516,9298249004116675018845),(1517,129205234262191),(1518,12349530290),(1519,1026942225169875094),(1520,12550865079),(1521,1135036313881682090),(1522,1040432681274720431),(1523,8929093430319905046642),(1524,8671010152272834715817),(1525,11437499272096421175318),(1526,8375664084311025746090),(1527,810742502202212376),(1528,981870484633411611),(1529,96768767647783),(1530,702645114417979425),(1531,711654509138894875),(1532,1008893188151312417),(1533,6789108968389319205000),(1534,1094500068474699926),(1535,11806208974138932191257),(1536,1135043461982658740),(1537,1135043461982863577),(1538,8929205979070312210459),(1539,8265069192108837552161),(1540,1425521),(1541,103366643851418),(1542,103366643851421),(1543,123617129618052973334986786),(1544,1117019716348993711),(1545,788217906391629969),(1546,76170997623370207697690769),(1547,106390084321065885076029457),(1548,1139539912234213546),(1549,932356185285451857),(1550,11843327642267988451354),(1551,13023919262985399754778),(1552,8276139231400080858977336694308914),(1553,10552217703737335218207),(1554,15705358442),(1555,1917158),(1556,9150404801458388541468),(1557,96768164479022),(1558,11806208971389213605905),(1559,16308748318),(1560,133606166618295),(1561,1058448728514478119),(1562,14630608986),(1563,1687659),(1564,128104380104841),(1565,1058442131310518414),(1567,75263602025642968384438417),(1568,1089970077414260850),(1569,96718677800160054364004384),(1570,1687599),(1571,9298140877039728304144),(1572,1134992875521056829),(1573,981870488190181403),(1574,139104462192736),(1575,74054565611136138632970388),(1576,128658095792295),(1577,6789208051429613404296),(1578,37781330205429360616488985),(1579,6973711525362110013470),(1580,9150512902143969075257),(1581,127005942538286),(1582,9298212975316300472413),(1583,828748653367795848),(1584,126456119541915),(1585,6862891410292029530143),(1586,10551803340134145040398),(1587,9298226495469085237418),(1588,8634085138376321482785),(1589,1008893188419747873),(1590,864774698855833633),(1591,111611974221965),(1592,711652310518341665),(1593,711654513232846881),(1594,98967590600816),(1595,9150512885652569923662),(1596,9150422813660022513722),(1597,8486484144393913065499),(1598,9298023790048297885727),(1599,7600761203479598972961),(1600,702645112270495777),(1601,869295894763380881),(1602,139104462192704),(1603,1040456322586566806),(1604,11584825526706189361181),(1605,1425487),(1606,1916975),(1607,1884366),(1608,8523422702080093708430),(1609,138554170458236),(1610,2398346975798534291481),(1611,56825306493165181198278796),(1612,8633724806971932811345),(1613,12987070831177367224352),(1614,1058448729051619482),(1615,128658297012282),(1616,8412634119907006685320),(1617,37783396492999085485940824),(1618,11585118260681968443421),(1619,12282380454),(1620,1139531116342124698),(1621,15033172015),(1622,12987016787981636984849),(1623,1013430876397371545),(1624,96722588789153246367678496),(1625,8486367051903113371681),(1626,128656686448704),(1627,126457663193152),(1628,16913121404),(1629,16912449615),(1630,981897974974726225),(1631,7600923336367873310753),(1632,127005875388591),(1633,102815008792729),(1634,927828392173494287),(1635,13825949754),(1636,96722736381154319414001696),(1637,1089933786348920849),(1638,139104462241906),(1639,96723363592960381469196320),(1640,133054732320881),(1641,113810192195729),(1642,869282149592932502),(1643,1058466323519627465),(1644,1053962173465280654),(1645,9298167939323516395550),(1646,837732760126152755),(1647,1292566082363932698),(1648,792349332072929274772731658272),(1649,128657893679200),(1650,10552181678238582693913),(1651,9150512907648506642489),(1652,1032515441575152628214060523546),(1653,7600761162795520892959),(1654,945853788618694804),(1655,106115422871725),(1656,1860004240370647054),(1657,8486322025807343861928),(1658,12987016787981905428497),(1659,12765583798203610259485),(1660,1058448728514576535),(1661,113811198828698),(1662,11806208973589243486237),(1663,1062978719843836079),(1664,8412557572458243481754),(1665,113811198836895),(1666,111834013960417611940257874),(1667,12953026672),(1668,138553901154417),(1669,16913318012),(1670,136903291773078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2535147,get4 s2535147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2535147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f61b781a31179 0x14640d3820b12b5 0x50c1b788f50ee2 0x315c60641a7917a) (w 0x315c5a888bd034e 0x27f21b7c1a7117a 0x14242d748bd8132 0x23d613d84331862)) (q (w 0x1d9c3a181451455 0x26163b3872305a6 0x120c05c8b6f12b5 0x297437c8687130a) (w 0x1d0c0318767064e 0x1de24c2c77b0efa 0x18244c28a5d985e 0x12ac3b884d5080a))) (q (q (w 0x24d649a89de930b 0xac25a8c2650bf5 0x1d940d48575034e 0x1d9c32c8b5114ea) (w 0x1824306877b137a 0x27dc3b684ab0eee 0x10143a184d50efa 0x1de44c287630ee2)) (q (w 0x15820d3c8bf185e 0x15c441f41a98ae2 0x1f6c2b787d889ab 0x3bc5fb87488ac3) (w 0x4ba41fcbf10fa2 0xc643f24985957e 0x54c3824abf8e9a 0x15c43aa4bbb8f62)))) (q (q (q (w 0x1d625fbc75917e3 0x326a606c7770292 0x18c3a54c3d88d6 0x315e16582d30e8e) (w 0x1fca361c6c30fc9 0x2de440d4d0f8ade 0x13c40fb84ee9a23 0x19fc359835506a6)) (q (w 0xc6431e88890c6a 0x315e62b872083ef 0x254a689c5750eb1 0x239268ac27b010a) (w 0x11f42314d178a0e 0x10a45314d198852 0x346e0438a3c94c7 0x1c8439981630e55))) (q (q (w 0x347e0ad87509a3b 0xde2690c4ab19e9 0x1f2a578caf119ae 0xa9c619c0371866) (w 0x1914336890b1136 0x13cc2c585d89a47 0x348c35e86eb1a4b 0x1cac3fb87b11386)) (q (w 0x11d43f985750562 0x2ac27382d70fee 0x30ca691c72b0f62 0x19b448582a717d6) (w 0x165a619c0ab0c8a 0x13cc27784ab1536 0x348c3f38c330d7a 0x270c3d887f708ea))))) (q (q (q (q (w 0x165e39584e705ae 0x1bac2ec858b0fe5 0xe34220458b88ea 0x31c15380090082) (w 0x18c4336890b0192 0x13bc1e1858b0c8a 0x1e0c3f187eb09e6 0x2ac27382d708ea)) (q (w 0x242c11182a68013 0x2435e86450cda 0x1cac05585970562 0x264e187b10fee) (w 0x157a063ca8d0605 0x23c234838507de 0x5042bb87f10622 0xb5e2c9850b0fde))) (q (q (w 0x26341c6cb711479 0x15cc3f942d785ae 0xb5c4aa895e8787 0x25540f48cb485af) (w 0xac42ba87f28883 0x2ff216bc2d70882 0x110608287ed017a 0x27da2c5c27d14fd)) (q (w 0x24fc4fc848b164a 0x1fb40a18519028a 0x345c5fe45978dca 0x1fb42838ae7010e) (w 0x10bc2548cb68f07 0xc8455a47eb8f06 0x133c25587e90ff2 0x335c372859713f2)))) (q (q (q (w 0xe142d8846b15e2 0x2143e585ad142e 0x1d2c083808b00fe 0x11043f687eb0202) (w 0x9ca220c783085e 0xcac35d42738656 0x1aee0ee8c388b2f 0x1fcc38c81530eed)) (q (w 0x1fae5dd87628f07 0x14b629685e10f4d 0x22d633d88b506f1 0xf638c803d0eed) (w 0x24fe3bc848f106d 0x226a4c6c2d30de9 0x12a2445ca991116 0x1d4a546c089010a))) (q (q (w 0x1dc63f687710292 0x1d544bcc04f12f1 0x15cc2b882b10e9a 0x179452d4ab58aea) (w 0x25841584b2585aa 0x19a4189898716e3 0x6e43aa4bbb86a6 0xae42ba85710562)) (q (w 0xae63ac8bdd010e 0x1d5a619c5730e99 0x19c417f4c398ade 0x12342b989109a47) (w 0x124c3ac8d278956 0x17cc2c384f09a53 0x1bcc18d8d291a57 0x2b7c34286b90d02)))))) (q (q (q (q (q (w 0x1d7c305874b0ade 0x180c30487510eb2 0x26dc4ef875a9a53 0x19c4694874f107e) (w 0x18243a88adf0cfe 0xc6c17d82b90e8e 0x182c3a586030ebe 0x162450749b7825a)) (q (w 0x13c2507c9df0ce2 0x1d6c4a686b50b1e 0x1d3c4d2883f141e 0x1d1c3ac86090ea2) (w 0x1d7c18d82fb0572 0x4b4305874b0c06 0x2cc2448a16907f 0xae43a38c950e42))) (q (q (w 0x1d2c301875f0636 0x17a2507c83f0c16 0x13942268451073a 0x283c07584a5140a) (w 0x20fc3018609086a 0x1d3402789c0873b 0x1d7c18d87590ae6 0x994305874b0c06)) (q (w 0x17a615c87470eb6 0x2ac390848912d1 0x1d1c1ce85e9014e 0x8f415882350572) (w 0x1d2c3ac82490dfe 0xe764db883f0c16 0xc0c2c8c0eb0b21 0xb141a9867f0ce2)))) (q (q (q (w 0x77c47981750e42 0xac437f804b045e 0x1d6411a823d0492 0x1d7c18d82b90e8e) (w 0x1d0c305874b0c06 0x1644191423d873a 0x180c3af822f03be 0x2ad215cc60b0e96)) (q (w 0x12c47982b900e2 0x349c3a742b98eb2 0x1bfc2b78c1719ea 0x1d442ba82b10572) (w 0x1a1435c87590c12 0x1d2c301875f15be 0xe743a1823d0c16 0x1fc24480e2847b))) (q (q (w 0x5a468e80af0276 0x1d4411e81430a32 0x8f6305874b0c12 0x50c0b489631a39) (w 0x2f429c8c088573 0x182430581030eb2 0x3942928b44873b 0x296452f80830cc6)) (q (w 0x182c301848908ce 0x40c1ce80af05be 0x302216fc23d0e92 0x15bc18987570c52) (w 0x92435e868706aa 0x182c3a587590dfe 0x12ac4ed8b68873b 0x232c1ce84f10a4b))))) (q (q (q (q (w 0x182428c87510c06 0x14943a8439d8c16 0x1d5a292c6090c06 0x2f442b182b114fe) (w 0x1d7c3ac830d0626 0x14e6305874b0c06 0x18a40278c3b152d 0x15bc158874d0eae)) (q (w 0x1bcc29c85750ae6 0x13c435e86b50d0e 0x180c3ac87510a4a 0xe7430586090a32) (w 0x149611e874905be 0x30e453f8a970c51 0x182c0278b670a73 0xac41ce86030eb2))) (q (q (w 0x1d641ff874d0aea 0x1d2429286090ea2 0x1d5211ec2df047a 0x15cc2b8874d147a) (w 0xb7e042808d0eb2 0x306c3a6423d847a 0x1a1435c8b7d09e2 0x18243a886031776)) (q (w 0xaf4305874b0eb2 0x18243a882b9047a 0x2c821cec60b0e96 0x734448804b032a) (w 0x18243a982e105de 0x30e2177c23d0c16 0x16465ae852583d2 0x8f43ac839d05de)))) (q (q (q (w 0x8f42c88758873b 0x1bcc2b187568b23 0x25843408313134e 0x180c3af87591776) (w 0x146411e82bd0e96 0xe763058609073a 0xe741a5852511a5 0x1d6430586030b22)) (q (w 0x34aa1a5c7591812 0x1a0434286f30d72 0x1d64304875106a6 0x261c11e82bd0ebe) (w 0x180c1a5860b0e96 0x23cc0268c328697 0xe760a1851902be 0x182c3ac86090696))) (q (q (w 0x12ac2468b688697 0x180c30487510696 0x19fc01b8cf08697 0x1d6429c8bbb16ce) (w 0xaf4305874b0c06 0x30243a1823d05be 0x15bc48842df8eb2 0x19fc4988a3f0ae6)) (q (w 0x1d7c3ac86090ea2 0x14961a583a30c06 0x19a45dd82ef0561 0x182c3a586030a4a) (w 0xbbe16f823d057a 0xb7c17781031365 0xae428c42df847a 0x182c3a586090ea2))))))) (q (q (q (q (q (q (w 0x198c2f28a5e8573 0xb7c07589b30c06 0xae6305823d0572 0x15bc48884b11a55) (w 0x1a1437986b90ae6 0x18243a883530d02 0x8f415e875f0eb2 0x182c3a589870696)) (q (w 0x18241ce82b90c06 0x1d6211ec60b0eb2 0x15ec15842b98ae6 0x12942fb899285bf) (w 0x239421a842d0b52 0x15cc2d1874c85df 0x10cc2d487590ade 0xd2c53185cc8697))) (q (q (w 0x10cc2d485af04ea 0xf8c278434b847a 0x14bc0ed8ab8873b 0xe840ee854487c7) (w 0x12ac24689a48743 0x1d5c2838bf0885b 0x236a1a5c34b0ade 0xd2c3ac44358866)) (q (w 0x1d5457a874c8697 0x11ac3ac85710ae6 0x1a0c189897a8a4b 0x7a466488d30d02) (w 0x198c4d980e28a5f 0x198a29cc08d0106 0x26e29c80910136 0x255415cc2b90e99)))) (q (q (q (w 0x254c5fb45398176 0x14e605d85390116 0x15163af89870ad5 0x14e42b1cd130e89) (w 0x50c1bf815e8a73 0x1d621bfcd130e8a 0x1d743a8837f0dea 0x8f429c8c290a4a)) (q (w 0x14bc4c3437f8e96 0x14447981430ad6 0x15cc2b7874d0eae 0x18143af8a1d0eb2) (w 0x30a4689874506fe 0x1d741a5875b0a72 0xdfe3a58525047a 0x1bd43a886050a89))) (q (q (w 0x8f43ae834b0eb6 0x14bc3ab45398a4a 0x18143af8a1d0ade 0x1d741a586f50ea2) (w 0x1d6429c8525047a 0x2c645fb452f8e96 0xaf462b8c290162 0x1d2c11e875d0a5e)) (q (w 0x13c287452f8ac6 0x344c3a285730e9a 0x14640a3875917ee 0x10b21bfc37f0a5e) (w 0x1d343ab89a50762 0x1d642b9856f0dc6 0x8f43ae860d0ea2 0x1d6c303875f0a4a))))) (q (q (q (q (w 0x156211ec37f0696 0x163c569434b98ce 0x1774570437f8b12 0x1c5c12487f0885b) (w 0x14961e683788a1f 0x28da297c0ab1135 0x2ccc29245398096 0xcf415a45258706)) (q (w 0x16b429388e2856b 0x5cc5db45278b52 0x158e0b88b6a8a8b 0x164623a860b10c1) (w 0x219a2f4c56f10c1 0xd2c5ed45f78ade 0x2f9c469434b83d2 0xd2c28581e917d2))) (q (q (w 0x4c401b894a8cc7 0x20644448669825e 0x1fd41aa85730cfe 0x1d263d488648e8b) (w 0x1445ab899f1315 0x1fd43a485731032 0x33423a7c8650c0e 0x1d4e43287491a06)) (q (w 0x2bd23d4c1030c51 0x294c50f88191342 0x5bc12f8b650ae6 0x1d4c432898b02e6) (w 0x72c119822f069a 0xc4c3a487a90e92 0xb4c23a86f48f53 0x5cc41b860310d6)))) (q (q (q (w 0x1ea241fc0e71316 0x20fc0f48629026e 0x1cf443283130e92 0x4de64287530e9e) (w 0xa2c00282fd0335 0x4bc06482a5003e 0x2ac165890b0cf2 0x1fd2002c475100e)) (q (w 0x143e28063131a 0x1914318866d1152 0x11d427986bd0d6e 0x2acc53786f4800b) (w 0x1fd459f80b1057a 0x21ac07380630372 0x21942b888570c06 0xb1c37a401f8e92))) (q (q (w 0x1f1448e86070fea 0x39c002873d003e 0x180c43585731032 0x16432857110ae) (w 0xfe420689790e35 0x215c2b98819000a 0x163a488650ae2 0x7e09b8779189a)) (q (w 0x2192064c16f16d5 0x29fa09bc85f0ade 0x1d2409b8087010a 0x329449b8c648337) (w 0x20dc25f84f085fb 0xf9401f871b031e 0x2ba44a5873d1032 0x187c35c8a3518ca)))))) (q (q (q (q (q (w 0x6e418187c50cee 0x1d24117823103be 0x294c07683210286 0x1de43ad87dd10da) (w 0xd343a288648c63 0x1d1611a80ed0642 0x2e5441b84490829 0x12ac5ec84bf0dca)) (q (w 0xfac31e82610126 0x217c40c894b146a 0xd6c432856f0ae6 0x1d143fa8bc706c2) (w 0x1d24424863114a6 0x1de4076886d0286 0x2f62049c7dd0eb6 0x1cf21adc4ab1536))) (q (q (w 0x6440cc805f001a 0x7cc00d85870b12 0x33d408685f3106e 0x211c2b7885f06b6) (w 0x21b40a18749042e 0x13c38d88650eb6 0x190431386f30c6a 0x19cc18188890d66)) (q (w 0x319419080ed0c7a 0x18c3e282630e92 0x21b43ad803705fa 0x363bc85430286) (w 0x15cc125805b00a9 0x7bc3a482171032 0x13c665871a80b7 0x714324865f00b6)))) (q (q (q (w 0xd541a981ef0502 0x19fc181800d0fea 0xbf431e88890ce6 0x3b4049803718ca) (w 0x1d24423878d0ef2 0x1f743ad83210286 0x2f343fa400d90da 0x1acc02dc35509e2)) (q (w 0x161c35689310d0e 0x2f6407886df0936 0xfcc1d18b951052 0x1d2402883210286) (w 0x1d6c2b7885f046a 0x2ebc414405f90da 0x24e42480eb01e2 0x7cc00d802b03c1))) (q (q (w 0x25d408683030936 0x16a00dc6350ce6 0xae0a186810d6a 0x6c4148105175d) (w 0x50c10b88490056 0x14442f809307c2 0x2cf4372405b8e92 0x1c6c02d84ab17b2)) (q (w 0x217c02f83f900e2 0x1d6c19082350ade 0x16e3a4805110da 0x17e2b7809310bd) (w 0x1fd438d82490646 0x1440a1817f02fa 0x2c3c01540718e92 0xdfc33886730de2))))) (q (q (q (q (w 0x12fc02f81430606 0x8bc0ef8071106e 0x1d24028886500b6 0x21b43ee875b0642) (w 0xae2a1800d801a 0xdc02881310ef1 0x122c4e1405b8e92 0x12ac65886090a02)) (q (w 0x17cc42b84190812 0x16242b8885f0e36 0x1d24424856f0492 0x17e43287f506a6) (w 0x90400380391371 0x1c6c098812f059a 0x6140c487790e7a 0x201c3c6802b02e6))) (q (q (w 0x150a015c2fb108e 0xd4c0e2802b00be 0x19c430f867f0de2 0xc8c18d83030cee) (w 0xae2f5860d0fea 0x12ac2588a9b1051 0x19a4019877880bf 0x17c27886bd0c8a)) (q (w 0xc8425f889280bf 0x15c442b805f0eb6 0x3104206856f10be 0x94412a8b4d10ca) (w 0xac41b8749049a 0x34aa02fc34d0a86 0x19dc33886b90de2 0x249451640718606)))) (q (q (q (w 0x8bc1fa820503b2 0x13c03b807906ce 0xfe4206871b030e 0x2ef43bc41878e92) (w 0x1af4322805b0cd2 0xc843ad818709e2 0xac41b80710626 0x217a02dc54300be)) (q (w 0x20a4080856f0d26 0x12ac25f84b10eb6 0xac41b805b00bf 0x16e52988650a86) (w 0xc6c432805f06fd 0x150c02d87f50646 0x29e2015c02b106e 0x1fd4015886d003e))) (q (q (w 0x181c11a886513ce 0x2d3202dc02b10da 0x310202fc7491672 0x7a453f8a45051e) (w 0xa344a940718e92 0x1cf423a8ccc830f 0x20645df871a8323 0xfe43a483ff081a)) (q (w 0x198c1988bda83c3 0x287c2af41f38e92 0x262c1aa424b928e 0x1a1c35984f100be) (w 0x33dc25986ad1262 0x92c1d183b11052 0x39c3a480510466 0x150c08482fb046a)))))))) (q (q (q (q (q (q (q (w 0x1a9451f405f826e 0x29f437a410995be 0x2604301886510d6 0x4244368a530322) (w 0x4263a4805101ce 0x1fd412a8033178d 0xe8c1d888290212 0x212402882330496)) (q (w 0x194409b82350e92 0x16c0ef805f0eb6 0x2552019c54301ce 0x21942b988190206) (w 0x150a02dc7490336 0x3ac3a480bd12aa 0xce02d87dd0066 0x1d2402fc0f919f5))) (q (q (w 0x1ae44548d248213 0x21ac33b86750596 0x7c30187c50606 0x21b40dc88650322) (w 0x1d6c049802b14a6 0x39c0f487dd0212 0x8c44ab81df0e7a 0x4dc019874900a2)) (q (w 0x92453c40938a86 0x5dc432801f0fea 0x1440ef813f001a 0x1f7432880e712ae) (w 0x2bc337871b00b6 0x4dc04987490066 0x2552006c54301d6 0x24c3a48543015e)))) (q (q (q (w 0x2bd42a1400d801a 0x33bc5b1860e803f 0x1d245ed81e900e2 0x20a2019c13709ce) (w 0x3b407b875b09c6 0x121c24480330fba 0x4c4485873d09b2 0x343bc80e71092)) (q (w 0x7e00f87c5026e 0x21245d78c050cd1 0x27443ee854301ce 0x1de43a4801f006e) (w 0x21b200fc137001a 0xac1818005800a 0x20645d7882901ee 0x27440ef87dd024e))) (q (q (w 0x1d244248037045e 0x4dc006877901ce 0x12019c63d0ce6 0x252c0ef81350056) (w 0x1de40738749045e 0x247450a4005801a 0x3dc002804f0e36 0x343bc80e70e92)) (q (w 0x348438d400590ca 0x2ebc1d8804f094e 0xae07387491092 0xc4c02783b70fe9) (w 0x1f745ed89d103e6 0x21940158829000a 0x19fc09b80e70e92 0x7c01988890d66))))) (q (q (q (q (w 0x2acc51e40058a86 0x1c6c124898f014e 0x21942b98819009e 0x1fd411882bd006e) (w 0x1403181b9167e 0x343bc80e70e92 0x150c529879514a6 0x28c4446893e800b)) (q (w 0x1de427380e71092 0x215c2b98819001a 0x78200fc8650ae2 0x15cc40c801f0706) (w 0x2474432857110ae 0x15c442b85731032 0xec4106401f90ca 0x18a43ee80f71052))) (q (q (w 0x343bc87490412 0xae00f80eb000a 0x8a429885e11291 0x215c56c8b6f0706) (w 0x143a488490ae2 0x2452019c865014e 0x9441ca87f5006e 0xc44189828f1882)) (q (w 0x39c3a481e90c52 0x1411a800d0ef2 0xcc015801f01d6 0x134c2b6855c8067) (w 0x2ebc253822709a2 0x3dc3ad88290762 0xac01987dd01da 0x343bc87491092)))) (q (q (q (w 0x150c00f80eb000a 0x10445844005826e 0xe0c57a8a07001b 0x20dc42485731032) (w 0x21944f38865000a 0x7e1048bec800b 0xc2a002c00514a5 0x6e41168be5003e)) (q (w 0x23c51e895c803f 0x1e5c66087f3010e 0x3c43a5402b80c6 0x15d401588f88067) (w 0x1c62b9873a80b7 0x15bc39d40938e5e 0x15c439d40e78e72 0xeb44a081098e6e))) (q (q (w 0x281c397841501ce 0x49e03884790e6a 0x1cba09ac26117c9 0x15c42b9873715ea) (w 0x6460468462826f 0x49e39d8127026d 0xab209bc5330009 0x12bc4ac419b8962)) (q (w 0xbc46f41e1895a 0x34720f9c413079a 0x1ccc638834d16d6 0x2b9c00242298286) (w 0x13c1d889f48497 0x1c9439c87370e5e 0x15d42b785710ae6 0x160439242638e76)))))) (q (q (q (q (q (w 0x25cc5fc42ad8e5e 0xab2131c14304c6 0x2f409f804b009a 0xab6399814318e6) (w 0x1cca17ec94d0009 0x16044064323824e 0x55441c435b8562 0x13ba1b0c77b0e3a)) (q (w 0x49a0deca15037a 0x131c25243b78156 0xfae2d78004879b 0x121ffc2171651) (w 0x2eac00244158b76 0x138e2d580048893 0x2162298c62510b1 0x1dea299c87b0f2a))) (q (q (w 0x150e01b80510266 0x8d401b8a691229 0x8b418487f702a6 0x1443bd884d0a66) (w 0xc260e5804f0e3a 0xc24053838d04dd 0x278431243098a66 0x2ac39f80e509b2)) (q (w 0x1cfa072c081109a 0x150c0a1814d01be 0x394154866b0c3e 0xc4413080870102) (w 0x1c74028877b16c2 0x21640e781ad009e 0x14cc56181b50a16 0xc240d987c70396)))) (q (q (q (w 0x82451e8cf281cb 0x9dc043808f1792 0x14cc4698311086e 0x113c14d40e581ca) (w 0x39468843098bf2 0x2b0c002438d83d2 0x14ce5b68004889f 0x22722a1c38d0a7d)) (q (w 0x117c23485ad0612 0xa6a184c27d0866 0x16ac36787030bf2 0x2ada2d5c27d11ca) (w 0x150c1c683830a12 0x15dc42c43098612 0x39411588611646 0xe34184850d0a86))) (q (q (w 0xc2653784ee8457 0x31ba2a1cd0f0fe1 0x82c03b822f040a 0x51c0278b970832) (w 0xac43f281430ee2 0x14640a285750ae6 0x33ac3f242058fe6 0x8f40a482048b5f)) (q (w 0x14f22f0cc2f0b77 0xac229ec9750de6 0x8a4395462594fe 0x1df448287648c4f) (w 0x53c37e46318ece 0x54c39146418e02 0xc02320c64102ca 0x2b8232fc0f70636))))) (q (q (q (q (w 0x92331ca9d0b8a 0x960e28265057e 0xc12334c9710009 0x12ac459469392de) (w 0x2e643bd46a58b62 0x10be21780048dfb 0x1213ac2750009 0x171400245bf8b7e)) (q (w 0x170e2e180048b8b 0x122d4c5a90009 0x141c00245ad8b5a 0x171e2c985c68a0f) (w 0x122e4c5930b91 0x164c286427d84fa 0x168e2d180048a1b 0x12214c4290009))) (q (q (w 0x9ec00244338866 0x1c064f8800484f7 0x12285c5930a15 0x2a74002471b9482) (w 0x1cd655280048e4b 0x1239ec93b0009 0x2a8400246cf8d9e 0x1d2652d80048e8b)) (q (w 0x123a7cb070009 0x1e6c00247539102 0x19ee33d80048eb7 0x123b8ca330009) (w 0x2d5400247038e06 0x1e362c98b748ef3 0x123cbc59317ad 0x285c002479b91d2)))) (q (q (q (w 0x1f165fe80048f53 0x123eecac50009 0x1e8c00247f59686 0x201e57180048f47) (w 0x1240ccb8b0009 0x169c002468d8d1a 0x20a657080048b4f 0x1241bca130009)) (q (w 0x170400245b78b6e 0xb5616a80048b83 0x1241fc8a70009 0x2394002462d8c5a) (w 0x45608a8004908f 0x12424c8c30009 0x21c4002485791ba 0x217e585800490b3))) (q (q (w 0xa4229dc5930a75 0x164c18742918b26 0x21964bb8004861f 0x12435cb5b0009) (w 0x164c601427984f2 0x21b667480048b27 0x12438cc310009 0x1b14002487b9422)) (q (w 0x220647a80048d8b 0x12446cab70009 0x23ec002489192d6 0x9ce13980049127) (w 0x122cbc5970009 0x149c00248a79a2e 0x10d621a80048a4f 0x1245ac8b50009))))))) (q (q (q (q (q (q (w 0x162c00244418882 0x230e53180048b17 0x12465cd190009 0x2c9400248db9a2a) (w 0xbbe177800491bb 0x12216c42d0009 0x178400245ab8b56 0x196e32d80048bc3)) (q (w 0x1f6a002c6630009 0x13541bc466391e2 0x323c10383ad16e6 0x3e40af4207984e) (w 0x50c09f813b009a 0x238e0288ad889ab 0x2f545f4850b0b15 0x7a4081843719de))) (q (q (w 0x7a40818abb0696 0xd7e1af870291cb 0x2e32474c8e5184d 0xd7c28688e91602) (w 0x247c5c6435f91ca 0x40c30588e506be 0x2cec2fe84e486bf 0x276c08c8a0509ee)) (q (w 0x100449388348233 0x27cc116823506aa 0x11a423183ed08d6 0x15cc16b81190efe) (w 0x2c840a1895506be 0x234c18981410096 0x2f40818311011e 0x12cc07d823c85af)))) (q (q (q (w 0x251411a8967159e 0x14ac27e846b045a 0x202c285846908c6 0xb5c3f281190efe) (w 0x25540a0835f042e 0x234c1898b210286 0x2f40818311011e 0x40c4aa8b8c81f7)) (q (w 0x3ee07d8119817a 0x3ee07d81e90231 0x290c23180d30329 0x78c0488299022e) (w 0x113c13e87030866 0x12c590835f01f6 0x24608180bd0282 0x34e082843114d5))) (q (q (w 0x3ee3f688e312bd 0x3ea08bca6d0cf9 0x50c5b540fb817a 0x26fc41080248233) (w 0x217c2108431186e 0x1c9214cc48908c6 0x14fc2bc80250866 0xa644268c591096)) (q (w 0x18844988353058e 0x6c435e86b30d0e 0x8d458a86bc8533 0x4a216bc96709de) (w 0x30d4412409f813e 0x1396559846286bf 0x2e3a114c1690451 0x12c11844f786e2))))) (q (q (q (q (w 0x153a295c1b504a6 0x1d8a29fc7b902aa 0x183411f87b90296 0x5242a745fd8e8e) (w 0x17f63a385fd0f62 0x2a7a3a3c0af09c1 0x3a23f6c0f90286 0x17f404c814300ba)) (q (w 0x248c089812a9017 0x1ef417382eb174e 0x36406885fd0286 0x1ec45b584e081a3) (w 0x120c26c802f01a2 0x202c2fe81430f7a 0x23404585ac81a3 0x74c149847681b3))) (q (q (w 0x208604c80e088ef 0x17f40688143015e 0x29408e8bac909b 0x1ef42fe879d023b) (w 0x1ec442684e10286 0x202c2fe802d14aa 0x214091479d81a2 0x1d1c2fe814309ae)) (q (w 0x135e40580cd0f3a 0xbac49180850241 0x1d1e06685fd0286 0x325c37d847700f5) (w 0x1384042860916f6 0x17f40a187bd015e 0x1d1c3d884d7019a 0x344410880b0f3a)))) (q (q (q (w 0x482066c5fd0286 0x3462fe81430132 0x34449186330f61 0xd9a068c7b90bfa) (w 0x21404689230236 0x34407c84e10f62 0x19400885fd0286 0x1402030c0cd00c2)) (q (w 0x19c030840500ba 0x4c2fe81430f7a 0xa4c1784061819a 0x13ec04280e280cf) (w 0x32ba068c14300ee 0x44403380d100de 0x50c30480610022 0x18340668013080a))) (q (q (w 0x2eb2033c7bd0bfa 0x4c20280a501ae 0x1ac2458500814b 0x1ae0098405005e) (w 0x1ac09580670245 0x50c3de8405014a 0x19e06680130bfa 0x248c3d8842709c1)) (q (w 0x33400885fd0286 0x17f2052c06700c2 0xe1a030c0610fda 0x1ec4067836704aa) (w 0x50c033806109c2 0x642067c0cd014a 0x17f409080cf00ba 0xe7a068c143014a)))))) (q (q (q (q (q (w 0x344017802d14aa 0x1ec42fe81430f7a 0x33c033806109c2 0x3545d38366819f) (w 0x3462fe81430146 0xb40348a5506cd 0x1ec406880cf0256 0x19c052806109c2)) (q (w 0x1862fe8143019a 0x184382860d0a7d 0x19c11f87ea80cf 0x474070406180c2) (w 0x1d8a033c02f0916 0x183411f87b1029e 0x8fc3c980610e4e 0x1f0a030c0610e4e))) (q (q (w 0x2bd2052c7bf0ae2 0x125c05280cd80ba 0x3462c485ee819f 0x35634086f30bdd) (w 0x1a4206bc5070695 0xcc3f34111983a 0x13c4483881e8067 0x1a1433886b913be)) (q (w 0x3c460f411b8cfe 0x33843f3874b09e2 0x20aa08dc11b06a6 0xcc61482c701e2) (w 0x13c435e862113be 0xce150811b0c86 0x46e1638a850ba9 0x1b6c1d4854d0871)))) (q (q (q (w 0x254315862f0d2e 0xa1c21182c7058a 0x126c34883c1003a 0x19fc086810b1392) (w 0x19c431b86ab0daa 0xc6418086770cea 0xa8a00ec26501e2 0x2c72005c2a50016)) (q (w 0x5a468f4095890e 0x42c5dc87e88217 0x31cc3b7410b8c4e 0xa1e2418a58823b) (w 0x1f12178c3cd0a2d 0xe1e1258847010e 0xe7e3e085770f7d 0x1ea21e6c7bd070d))) (q (q (w 0x10bc252808500ba 0x29c05e89cc884f 0x1af432284a10f8a 0x1ef45d487b909de) (w 0x109c255846b00c2 0x4143b14439806e 0x10e438080eb0262 0x191443c8393006e)) (q (w 0x2ea43dc84ef0d7a 0x12ac23580610f7a 0x1422213c497084e 0xf342178a89151a) (w 0x10fa213c4270f52 0x109c3da83cd0a0e 0xf3621387b5155a 0x4920e8c1d10355))))) (q (q (q (q (w 0x1d62213c30d0102 0x26fa0fdc7db03f6 0x1d643e18663126a 0xdc454744398fb6) (w 0x144403983d9006a 0xb1c1a940358462 0x14ac07c803480e7 0x1fe201ac2550096)) (q (w 0xac21ecc98713f6 0x15cc408443f99fe 0x11de42285711666 0xc6c245c60310d1) (w 0x135e67188308943 0x138620c818f0a01 0x1f2a28bc1570fe5 0x208a1ecc3d9130e))) (q (q (w 0x1d9a295c8270ae2 0x11f447040098012 0x1e8222dc47708b6 0xa6c2d6453f8112) (w 0xde623b83788537 0x27aa26cc47709b1 0x11dc4ff454d88ee 0x133e23b84ce8bfb)) (q (w 0x281a230c47708c1 0x11dc51c462b88ee 0x18ce23b87248c5f 0x2b6a0d5c4770355) (w 0x11dc43c464388ee 0x133623b84cc8d2f 0x2b6226ec47709b9 0x11dc57546db88ee)))) (q (q (q (w 0x1c1623b89d68df7 0x115a392c47714d5 0x11dc5bd445788ee 0x1d1e23b8af28e4f) (w 0x1f123c9c47717bd 0x11dc648479d88ee 0x1ef623b8af88f43 0x29223dfc477107d)) (q (w 0x11dc31647c588ee 0x1ac623b86b08c5b 0x29ca225c4770895 0x11dc42c47eb88ee) (w 0x202e23b89f68fdb 0x1012408c47717a5 0x11dc5d8440588ee 0x44e23b81129043))) (q (q (w 0x82a1c9c4770725 0x11dc100420b88ee 0x105e23b84168403 0x21f2411c4771a01) (w 0x11dc5d7483f88ee 0x213623b88b4908b 0x2bc215ac4770569 0x11dc311485988ee)) (q (w 0x1623b80048c47 0x34a43cc47711c5 0x11dc03540d388ee 0x19e23b806680d7) (w 0xe1a43ec4771941 0x11dc5d4438788ee 0x74623b81d0916b 0x11de419856f1069))))))))) (q (q (q (q (q (q (q (q (w 0x342470c56f1065 0x17ac3b386310636 0x3463b286f70d06 0x2bd41b784830c81) (w 0x18343b380d11992 0x16cc2f5849319b6 0x15c43b9897d12b6 0x1a0c3bb85750562)) (q (w 0x34454d876c81a3 0x3464be895b0956 0x21e21b7ca8d0d15 0x190c57a4493817a) (w 0x133408081248c63 0xdac1b689d48def 0x238e235885e90f3 0x17f62fe80a71581))) (q (q (w 0x2bd2472c46b0f51 0x141c59444818902 0x1c1466b875a91d3 0x1e62382c42f0762) (w 0x20023adc8050aea 0x6aa47ac8050ae2 0x7a43ee856903ae 0x219206bc50701ae)) (q (w 0x75e4aa8089010e 0x141c2198d1b07d5 0x200c36b88f510f2 0x20142b987fb0ade) (w 0x15cc3ca87fa8ad3 0x35c2cf826114fe 0xdac1b686d711ea 0x1f34402856f1006)))) (q (q (q (w 0x200a2b4c75b0ad2 0x54429747dd8ade 0x1ff43ff87cd0ed2 0x1fac67c80bd0e5a) (w 0x27d436d845b1396 0x2bd42b4861f0eb6 0x14be47a87950706 0x1ffc006c00d0c55)) (q (w 0x13c3b4870b195a 0x1d6c402852f00a2 0x11ac1c185690d72 0x1fea297c8f515ea) (w 0x1f74402852f0ae6 0x141c1c3452f900a 0x1ecc05f87a88ad3 0x236c502470b8a5e))) (q (q (w 0x1ecc217870b0c56 0xb7c401470b8a5e 0x14dc217862b13f2 0x23d429787b30e16) (w 0x1d6e2b988048e17 0x17f625583f90bf9 0x222423586b309dd 0x2e5401b81310e92)) (q (w 0x4143b481570bfa 0x1b9425484ab01d6 0x14bc3d980630fc6 0x1fec217870b0ffe) (w 0x1d6c3fd88810eb6 0x9e22fec52f0f66 0x201429787b30ae6 0x120c5b788008e17))))) (q (q (q (q (w 0x1ffc39685710172 0xda43538157029e 0x1ecc03187e306d6 0x20142fe87fd0a5e) (w 0xda63fd870b0f9a 0x14413d88711419 0xdc1b487690182 0xda63fd852f0f66)) (q (w 0x20042fec0bf0db5 0x1ecc3fd83690ae2 0x20142b988050a5e 0x1a9e2ba880486d3) (w 0x1b6a385c3191911 0x1292396c0a7006e 0x1334317c3af0c5e 0x1a5c4a047698f7a))) (q (q (w 0xaf458c469795ea 0x11ac29a80bf0bb2 0x1f360dc8af5166a 0x2024294c0bf0a51) (w 0x2c8c57a8b350f9a 0x1b9c370875b0ff6 0xdac1b682610b3e 0x1a9c3cc81b906d2)) (q (w 0x330429787b311ea 0x1a9c3cc852f0f66 0x204c57a436991ea 0x1e9c54a436b8706) (w 0xde21b6c6090a0e 0xdb428383d10702 0x8bc0d08b868a5f 0xecc1f7856d17c6)))) (q (q (q (w 0xf44403866904f6 0x14bc367837306da 0xece30286090a0e 0x181430484330c65) (w 0x6ac0e8854a8a5f 0x9ec13a8b8903d6 0x225c1f7827d0c12 0x14bc1b983750d9e)) (q (w 0xecc1b685070e8a 0x18141ba877083a3 0x14bc1d981d10aa6 0x10c07a813083a3) (w 0x3d61998c0a8087 0x7ae51d820904b5 0x71a12dc26b0fb5 0x71e2ec85d70b6a))) (q (q (w 0x20ea1b6c7270a01 0x22ba1b9c7f90c1a 0xece0a8883b029e 0x14be4738395037d) (w 0xe545b384370355 0x180c3d7454b83d2 0x15b630387ae8aa7 0x159c2a8873506f1)) (q (w 0x11a41be85328aa3 0x106452746a78866 0x115428e83750a02 0x1c0222ac5cd1802) (w 0x10ac04e451d8762 0x203451e8830813b 0x173641a85730ae2 0x4ba367c1a114c9)))))) (q (q (q (q (q (w 0x5343b3475b99be 0x536320872b0e12 0x1d6a320c8cd1499 0x245c2f6475b81ee) (w 0x33d23b8c4b11936 0x29c23ccc16b161a 0x1e9e1b484af095a 0x18aa1d9c3b30ef9)) (q (w 0x1b1621786c513f2 0x26b20adc15b0d21 0x291c426416582ca 0x2a8a3d9c5070f52) (w 0x118a3eec379109a 0x6d40d547e38866 0x2e223f5cb891782 0x12cc18447fb86e2))) (q (q (w 0x1eac3748cbd0d72 0x8f42e68d110ba6 0x37c0a185f90252 0x1fec0d581dd03b6) (w 0x16c43f5886b0a6a 0xfac41482750102 0x211c219888d106e 0x180c3f184f708d6)) (q (w 0x1d141d683d3079e 0x7441b883d10ace 0x141c39a87b30fba 0x10cc46186328253) (w 0x10cc21643d38a0e 0x4a609483d30fc6 0xa9c216c0a70db5 0x87c1ab867f0cca)))) (q (q (q (w 0x2c32111c0370446 0xfe420b84f30736 0x136423e8b09106a 0x2dbc1c1846b0906) (w 0xd3405380ab0e76 0x8744c744b38f86 0x268c11184b30266 0xd343d787c3042e)) (q (w 0x170c414421d87e2 0x643aa4005800a 0x216c41e87870ee6 0x4ba111c3691062) (w 0x2aaa152c2a512a2 0x312c64a44b3966e 0xc4c198833b0fe6 0x14d635189f48663))) (q (q (w 0x22243598c9b0915 0x2bd42448b008b87 0x2a040ec80e28ba7 0x76604c8483030a) (w 0x18ce19b81e711a5 0xc3e1ca830f00a9 0x228a351c3af13b1 0x1f0c35e89e5058a)) (q (w 0x8a45f084ed12da 0x20841fc83d70e76 0x250423584890bca 0x182c3f98af5075a) (w 0x21a430488350962 0x8a635188270c06 0x3124098863b0be5 0x13b64348777181a))))) (q (q (q (q (w 0x43414483cb0d8d 0x31243c584ed0513 0x71431e86f30c6a 0x333c3ac88691456) (w 0x1ddc09888890cfe 0x333c27681f9069a 0xd3409888890cfe 0x185c2b241f98eee)) (q (w 0x1c1df802303fe 0x4bc24d810d0be6 0x222449886350de6 0xda425c867f0d02) (w 0x12e4365849a83ff 0x18e43788288877f 0x12e41df86ad1262 0x126c1e085048513))) (q (q (w 0x1bc431c8931021a 0x12e414485f30df2 0x8dc02480450082 0x71411a89d10562) (w 0xdc0ff8a2b199e 0x21a462484b903f2 0x1ddc2a3834d0f16 0x20d2020c8270eb2)) (q (w 0x1ddc0a580458c0a 0x254c15842378eb2 0x2e343458c268513 0x1fcc3318c94877f) (w 0xf042298d068783 0xf063ed87590eee 0x64229c60d1069 0x210c3c5860710d2)))) (q (q (q (w 0x1f6c13287590eee 0xda408281070202 0x33f468687ae89db 0x1fcc38586710cfe) (w 0x3ac1e0873b09da 0x4143bb808d010a 0x1f6c13281010eb2 0x3112276c7c3020e)) (q (w 0x69440b45658d16 0x30ec10687190762 0x22246328037045e 0x6ac67e81e50cfe) (w 0xaec15e8297039a 0x318403187f3056e 0x3ac2db85090b5a 0x1ddc046808b010a))) (q (q (w 0x30343ac81070fb6 0x40408280630fe6 0xdc0fb8130834b 0x12ac302883f106a) (w 0xec437284cb0aae 0x142c6138c8f1496 0x18c3f98c0d034a 0x23407588430f16)) (q (w 0x41c3ed81050eee 0x6961b481010eb2 0x20fc18280371449 0x132c2af855703be) (w 0x292c1d886e5046e 0x2340758c27191e 0x99408287770202 0x6943e181070fb6))))))) (q (q (q (q (q (q (w 0xf545ca41a58a16 0x14cc28488590dca 0x22c042824b0f52 0x8de01b820d811a) (w 0x1ddc0a584530bc1 0x1a9c40544538eb2 0x23464786e5010a 0x13ba2dbc1a5184e)) (q (w 0x20d444486b311ca 0x179411b8c648bcb 0x323c37284ab0b6e 0x2140d28453184e) (w 0x1f6c0828777011a 0x6960808759020e 0x69404288a7077d 0x2144a984ec846f))) (q (q (w 0xac21dfc1a50116 0x69404283bf0aca 0x12243d441a5846e 0xefe0d2862c846f) (w 0x20d416581511165 0x11ac24288b510ce 0x1fb464744538956 0x11441bc84530ea6)) (q (w 0x1ddc39d85ad0b62 0x1e7405e80b3010e 0x10bc0d284a5140a 0x30042d644518f86) (w 0xefe1df845089db 0x23c04387250709 0x6e42f183e2870b 0x11821f1cb191226)))) (q (q (q (w 0x1e5c433445186fa 0x2ac0a7849e8acb 0x2d241e045b7858a 0x2bd43218b008783) (w 0x12a41df850d184e 0x179621881a5140a 0x205a30bc0b30f25 0xed2316c5e50b02)) (q (w 0x179431682b114fe 0x6941c28431034a 0x311414443b58bca 0x1ac033462d991e) (w 0xbac1738c7480cf 0x254c581800e8c6b 0x12142b284528c73 0x32a4266838108be))) (q (q (w 0x2fc39d87c30782 0x129450287250c2e 0xefc0d28431191e 0x6963bb83b50bca) (w 0x6942f280d3191d 0x4e21dac1a5017a 0xca09cc175009a 0x323c14c81290c06)) (q (w 0x23b4278893d171a 0x5e43ac88350802 0x4ec49c88f10286 0x2554048866f0fb6) (w 0x33543f983b5042e 0x100c019c7c3015e 0x2bc5b788848533 0x13bc49c88ec877f))))) (q (q (q (q (w 0x5ac4d686850d72 0x120c24488350f5e 0x4e438c83bf08d6 0xed401982b10532) (w 0xce0578cd50fe6 0x36c50c8be10cc5 0x23b43ac87f308d6 0xa4400740db876a)) (q (w 0x20d406d874916de 0x33543f9895513ca 0x2d43cf8175015e 0x267206dc0331242) (w 0x1af433180f104c2 0x13c4135825b0c72 0x23b406d840100ae 0x5d40a088350eb2))) (q (q (w 0x1e7c49080b50286 0xed44138cd50066 0x1ae43254033815e 0x23b40b18a6f09de) (w 0x198c3f987590fb6 0xa1c41a405780c6 0x23408180f900ae 0x2bc1da803301d6)) (q (w 0x23b4022886880af 0x1d641da88270972 0xa1a022c03301f2 0x1c6205ac033011a) (w 0x111c0b087f307ee 0x221206dc8350eb2 0x185209ccba500a2 0x102c203801d16a2)))) (q (q (q (w 0x217c27884390846 0x210c3c5846b018a 0x1d641da87db104e 0x761b487f30f86) (w 0x316442805105ad 0x7438c866f1109 0x4e43f98663018a 0x40c3ed80eb0186)) (q (w 0x36c1f08835008a 0x1e5405780f9016a 0x2e3200ec0570066 0x341a062cc8f114e) (w 0x72443340db8642 0x11ac244886902c2 0x19bc23186070e32 0x2bc0628c450562))) (q (q (w 0x1d6408187db011a 0x2d441a803301f2 0xe7467b40af803a 0x277c33b86ab0d72) (w 0x198c22380c50273 0x7440b80af0fe6 0x1f0c02280b5106a 0x3e43ed875900ae)) (q (w 0x209c01980eb0206 0x2f4094401d876a 0x2e341c18b108067 0x1a02022c033076a) (w 0x3c4348886910da 0x96c13d86050cc6 0x1d641da882704d6 0x271434840578fe6)))))) (q (q (q (q (q (w 0x77c3ed866301e2 0xb4c02b83290a5e 0x18243ac87f310ce 0xed4413817302fe) (w 0x309c028801d0e76 0x1146478d030286 0x1fcc33189c680af 0x1c6c43440af8fb6)) (q (w 0x6c182832104c2 0x1af435a84210c42 0x1c6444c84ef03f6 0x3c4057817b0c16) (w 0xca429781df0fb6 0x17d410b873b0f86 0x323c02888550afa 0x1d6441a8143184e))) (q (q (w 0x177c04685ac815f 0x1cf413d8097001e 0x209c47680ae812f 0x20d404b805f106a) (w 0x1146478d0300ae 0x268a022c01d076a 0x11602288850066 0x309a02bc16f1825)) (q (w 0x17e1f986db075a 0x17c02887ad1109 0x25e05e87c50822 0xbe44d58a21013d) (w 0xfe430189411412 0x13bc27988690956 0x59434286b91936 0xaec15e8195036e)))) (q (q (q (w 0x23c1c8846b0f3e 0x221451e8b6f0f2a 0x13402887190562 0x7439d83b5104e) (w 0x25c26a88350fe6 0x190a04fc063017a 0x3c23181950812 0x23407c8885184e)) (q (w 0x27c09f81410db6 0x2f400e8097106a 0x664182409f80c6 0x91412083a7092a) (w 0xb341ab83e91a0a 0x1a1c310869b0dce 0x100427986bd0d66 0x18c3f98843106a))) (q (q (w 0x1c64158825b102e 0x1d642fd8868815f 0x289c0b988670c0a 0x11ac1bd8913015e) (w 0x179c01b804b0286 0x1e7c2318469057a 0x23c12d8b190cc2 0x18b415882610116)) (q (w 0x27c6228c8f186e 0x7439d83b5104e 0x44204fc0bd008a 0x1d6433182c501e2) (w 0x50c0bf81730fe6 0x2d4443440af8fb6 0x23451388670c0a 0x2bc5b5813b0eb2))))) (q (q (q (q (w 0x7439d83b5104e 0x2443ed80bd008a 0x3114158809f0f86 0x4e406d8662816b) (w 0x23b464080eb018b 0x209c5b5813b0eb2 0x2f4022801d076a 0x1f0c04887db102e)) (q (w 0x20d462282b1013e 0x3c406240db816a 0x1f6c413875911da 0x12c44948a98818b) (w 0x2c12085b88223 0x1a1c3368357185a 0x22ec27985b50d7a 0x21a430188671132))) (q (q (w 0x1c6420082c50222 0x3142b185390fe6 0x2d441a80db0286 0xac404887db04ca) (w 0x1e2c40b8c450afa 0x1cec1da88271086 0x27c3e18045003a 0x5bc4aa89e4816b)) (q (w 0x56c1ab875901f2 0xb140a180b5017a 0x7439d809f0f86 0x2ca42108a8a818b) (w 0x277a06dc885147a 0x255407580f90cc6 0x19fc33886e701b6 0x2d405e87f3018a)))) (q (q (q (w 0x1f0c022826505f6 0x30f423140c5813e 0x19f421086770d72 0x23b43038869022e) (w 0x20d406285630eb2 0x209c17d8265015e 0x11400e873b076a 0x50c04f87c3017a)) (q (w 0x107c11488b0808b 0xc442aa89411596 0x2ca4215808f012e 0x268c0268af5147a) (w 0x40c0488141110a 0x2d404f80bd003a 0x340c58f8884812f 0x2d404b87db008a))) (q (q (w 0x120c2314045817a 0x1cec04bc0b30866 0x1e40358076813f 0x2e32035c4190416) (w 0x16b203ccc8f03a2 0x3fc1ef870308aa 0x2f0c51487db04c2 0x1143bb83b5104e)) (q (w 0x182430687af0fe6 0x2be30288690542 0x1f6c0ef831b0eb5 0xdac613852f0652) (w 0x87415880af006e 0x10cc39d83b7029e 0x18143f98869012e 0x1ddc413860d0c12)))))))) (q (q (q (q (q (q (w 0xed403c82a1008a 0x31d414b85ac812f 0xaec0e68a090866 0x9ec03180a7056e) (w 0xb5446385ac815f 0x182413d84330e92 0x25c3e180b58c0a 0x1f6c1578c54812f)) (q (w 0x36e3028868818b 0x61430480b505e5 0x9ec5ee80970316 0xa9c4cc8196816b) (w 0x4cc01d82390cae 0x19fc0e088890cca 0xcdc64a8bff18ea 0x1c0c07a858b0626))) (q (q (w 0xed4413878b01fe 0xb1411d82b10286 0x1c640c587f30e76 0x2d43e183b70312) (w 0x1143bb8097030a 0x31406d410386d2 0x1fcc05a87c30206 0x25c0c2818b0e76)) (q (w 0x25e0228777076a 0x1f1405ac41100bd 0x21fc01b85bd102e 0x1143bb83b5104e) (w 0x1ac0f987c48207 0x40c38c8c8f0312 0x192c30f887f006e 0x1fcc41380bf136a)))) (q (q (q (w 0x1143bb82af00c6 0x86415887db076a 0x1f6c02287770636 0xed441380630fe6) (w 0xadc19b88228207 0x9dc07f8bc515ca 0x2292081c103017e 0x1ddc15889e5007a)) (q (w 0x40e08180da807b 0x106427080dd041d 0x3fc1a382b70c5a 0x2640918a2f0116) (w 0x50c05880670c0a 0x1ddc0a7873b0196 0x18c08187830fe6 0x13d458e40cb808a))) (q (q (w 0x2643c180cb080a 0x40c0a7873b0162 0x18c3f980450eee 0x40e27c810e8197) (w 0x26444e806713f9 0x2cc0ec4067830a 0x3d4033833718ea 0x6c41b6406781fe)) (q (w 0xc6c13289bb0956 0xed403387db055e 0x32c3e180450eee 0x614304886710d2) (w 0x18343f980970c0a 0xe5c48c40678906 0x3d654081d9002a 0x19c241810f8166))))) (q (q (q (q (w 0x2bd46134067830a 0x4e652f8a7f171a 0x20442b58313084d 0x874622414188d6) (w 0x1ddc0a781390562 0x31407f8141008a 0x1814433814f10d2 0x183430487f30f5e)) (q (w 0x1f0c1da80450eee 0x19c39d80970196 0x31407f8138812f 0xed430284fd10d2) (w 0x1cec162823b0562 0x19c1db818b0fe6 0x62438c80cb0f86 0x19e0228777012e))) (q (q (w 0xabc04bc2650549 0x1e5c53a40cb8fb6 0x1fcc3d78867181a 0x21a425c860d0c12) (w 0x19c3ac88270c0a 0x4e602282a1076a 0x14341d28aef1601 0x1045f082b105ba)) (q (w 0xed43bb8c4b04d6 0x11403187f3181a 0x50610c87da8083 0x50415883e3184d) (w 0x30343bb88270a1a 0x50603187f310d2 0x151c1d68b0503f1 0x312c3e284110282)))) (q (q (q (w 0x18c3f98c0d0eee 0x209c43484b9008a 0x10405f8759076a 0x50603381390f86) (w 0x2a644da82bd06c9 0x7e466281ff0562 0x30343bb8c4b0f16 0x18c3f98c49008a)) (q (w 0xed441388690972 0x205c2bc80bf0eb2 0x19c02087db0282 0x10630281390f86) (w 0x325415580af0f85 0x1ddc62580c305a6 0x11402085e1076a 0x1814624860910ce))) (q (q (w 0x27c30687f300ce 0x15ec42e40678082 0x2f3a04fc2b10252 0x3a057c27b05ca) (w 0x19c41a8639013e 0x27e05780b104f6 0x3c33d89531345 0x2fc3a488dd0922)) (q (w 0x19c41a827b0866 0x21c276409f813e 0xd0c5fd80e90112 0x60c04c818d0022) (w 0xe2c3d340af8346 0x17642778c9b0506 0x222445486b30bae 0x4bc24782a50c7e)))))) (q (q (q (q (w 0xa2c18087da8163 0x16b43d3826104fa 0x176427985b10716 0x19cc45486b30bae) (w 0x210c31e863f1112 0x20d425888670866 0x3a61da882700ce 0x1a740218039081d)) (q (w 0x12b40f086890c22 0x17c40b414186d2 0x13cc1fc814114a2 0x29c41388430f16) (w 0x21520a0c0370772 0xa8c290865b0a4a 0x16c42d685a904c2 0x19b445485d70bb2))) (q (q (w 0xdc0a086bd0d6e 0x136450180e90262 0x10cc053846308fa 0x219c05880ab0e76) (w 0xed44138067106a 0x1f0c02287771086 0xee41d440e9813e 0xc26c85f50d32)) (q (w 0x8c2318a3d0e76 0x126c05380ab015a 0x24c440b812f0262 0x1af435989e30c8a) (w 0x1ddc413878b09de 0xed40338835008a 0x15b4434402386d2 0x209c01184b101d2)))) (w 0x1f0c0338835076a 0x11c09f0866 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008533760032774),(2,9150643533480057020530),(4,5030619471559233061865463296565312),(5,767611684168065468537604784168),(6,1058469622054510790),(7,136354878382177),(12,2535548817783202240660741470543901),(13,4649849668905177246855952763819621033412083729),(14,10671562864),(15,69823841746828046554751146),(17,9150098532496014835738),(18,427413762655321143917864083924467887513646),(21,127005874454574),(25,129208119713906),(26,571986635277723182021374836881),(30,430850891554353845641798746138),(32,15100436592),(33,10551947481160811274251),(34,1302640),(43,788217356501598353),(45,105565398114368),(46,14564114486),(47,936862535705084046),(48,12214255649),(49,1581239),(51,1843312),(53,68009715026031669142495374),(54,127007553347659),(56,10201194520),(57,11806461178467179749408),(60,123709689544818),(72,12550791327),(73,13825671192),(74,7416298266895443984529),(75,284744042757759830836367278102),(77,41875063343124737692696056433512489110),(78,959364587500806294),(79,12281856112),(82,15436529718),(84,126035128903319903525101618),(87,614076596945508035991717421170),(88,1349350269887736214376938461898709597021224982),(90,1013423729370382478),(98,539798076791228337436114542617),(99,37783211921946417352228890),(100,10671595665),(101,4422025842051427950707680817176598),(102,127007486033974),(103,1490998),(104,1039917390181825225978125156382),(105,127008291152022),(106,1445724207648178236),(107,1058472918575865970),(108,16375832690),(109,15100510320),(114,9150517408498885935224),(115,15704719384),(122,68010047067424995914465424),(125,1040437078784204864),(129,557139817803616813334603636872),(132,15436283928),(133,1008911880117485601),(135,8302007698660277821584),(136,309514329630138468605683499040),(137,4482848325663525781442146834940040),(138,121510666289266),(139,37782326473739374294351901),(140,10671595553),(141,36574286156377732552253472),(142,8264852999535111446558),(147,15100739608),(148,129208119640178),(154,1040432681274695731),(155,1058472919313989746),(156,123702776561719),(162,864778000343957537),(163,864778000343892001),(166,864778000075456545),(175,1008911880117420065),(195,8523229028602338467990),(198,869298093518168209),(200,14496784534),(201,1008911880251703329),(204,262473513392659557448776220682),(205,309514329630111447007919161370),(206,194620672491619),(207,14905419600110310195234),(210,14698135664),(211,1013431425616298014),(212,1035907086716248113),(213,12081004712),(216,1745049),(222,871575679870109442291643645984),(227,511804786755282129721090455014657052999714),(228,309521584070576445756839034909),(229,96218677321870),(235,71032915230462858631528562),(236,1013402835428253846),(240,117269494288334069109948482),(245,34563984847754646280370220166768894092),(246,1053944579131490446),(249,62569475050789542951002254),(250,1414190210337841178),(251,390660774542806199975480254115423709274138),(256,98967926169768),(258,864778000343236641),(259,8486520203983835267240),(262,1035948321221492850),(265,16913375373),(268,37782289463144991374442527),(269,3288653839),(270,614080828111832955135581224991),(272,206716307021912),(273,623991301299312499258460430386),(274,15033229408),(277,1116995523670302840),(283,1121516714007380082),(284,122407096840658888262115334),(286,1277980),(287,12215115830),(293,124259512238194),(302,1008911879848984609),(305,1008926723255050264),(307,34458075451054643992690728),(308,11806461178465904492561),(309,102816619552880),(311,16644882552),(313,869297544567668850),(314,12148170866),(316,102816619053134),(317,12282388594),(318,12550824050),(319,8670987648569691291822),(322,15704965174),(323,123709152288921),(324,1040432131183132718),(333,76171477175660780352585842),(338,16926990841650492131721238),(341,19647258430245742634549270),(342,8264843990136363687960),(343,981886980864598043),(344,1425454),(346,106115557032093),(348,13825703964),(359,11806479223652350337056),(364,8301958157414907936913),(367,1425515),(368,810742502202245148),(375,136354610241650),(376,76472638710391065552306209),(379,1116994424628682904),(382,1032479775902164654429017956383),(387,9150449853955188408377),(388,12987453666283154538528),(391,581897712522198554209873543283),(401,10201333784),(404,1035927981598785678),(408,626463553309282910957849534489),(421,1135036313881764015),(429,123159128162400),(430,869298644481982494),(431,15705260122),(432,9150593953747551846433),(436,67),(437,127008694198414),(438,8302025743848803926161),(439,129208120205519),(441,138546787385408),(443,8265069192108703334433),(444,14228750536),(447,37783101264017565484982304),(450,120410349133978),(451,15168397426),(454,1117021912754937976),(457,995414828620832910),(458,1058448728514699406),(460,1008925627570028688),(461,105562780344367),(463,128658296979510),(464,16644907145),(473,1134993975837728793),(474,1794160),(475,1013393482733314071),(478,19109802617489906538005272892369387551),(481,12885549120),(482,517249969260297448407461202620828797698114),(483,309514329630138465305336471574),(486,120408737988662),(488,129207784546474),(489,1135043461311684722),(492,1135012671697158205),(501,124258908258418),(502,124807925784691),(504,1884207),(507,932351236409311377),(510,8276094665860160089353458796740640),(511,1040455772629549103),(512,123159127916625),(513,1687726),(514,123709890822301),(516,1058459725644292241),(522,1139547609016713330),(523,116562259992721),(526,1013426478417846350),(530,224308023165011),(532,14295916658),(534,127007485706263),(535,14698569842),(537,1728626),(538,127005875159154),(539,102816485294234),(542,931043344219167655751412285492),(543,1062978719843835950),(544,1058466321841143872),(545,55616786528941771532173456),(547,1008892085954682913),(548,9298276030114096889970),(549,1013430327245922507),(551,102815746965618),(552,945869734893133977),(555,119311173279886),(557,977394928861765774),(560,115462412746905),(571,15705309280),(576,136904701649103),(581,16711123056),(582,14765744330),(583,29319698112917294823981078),(585,127007485976735),(587,13825916982),(591,309519768837001462063827255318),(592,1121457884228984891),(596,1058466323049865370),(601,127007083249814),(605,123315045737123898500644930),(614,121510733349021),(615,139103053766856),(619,128658297323616),(620,14564294809),(622,139103053611165),(625,134155586650226),(626,118759538081942),(635,1117015867454496920),(639,3732416480631746550397719739105311),(642,32039412254177977467748358),(643,129208120270962),(644,15705358563),(645,15436898419),(646,15705333875),(647,8633940996796946661425),(648,6457139636505010118798),(651,864752707616120863),(652,1008911880251736097),(653,2398324453952106733582),(654,1058466322848104562),(658,8523350638987691802726),(659,1099006417686904946),(660,9187528014429362528439),(661,15436824666),(662,127008761389254),(663,8671005645374336917646),(664,136355147202680),(665,126457662849138),(666,8634116677870653325454),(667,14698610871),(669,9298276019114752237646),(670,126035128862779262621941786),(671,118761148981399),(672,1121523314097250473),(673,15705047104),(674,123707340349597),(676,309521583664748076135027572765),(677,1058448728514576526),(678,1013425378772484246),(679,12214255646),(680,9335119983614759362674),(681,1139516271055732793),(685,126456119107681),(688,15704997946),(689,12953313437),(690,1135043453391888496),(692,129208120205426),(705,14610325767817192390702),(709,1058448728514576498),(712,8633945479504779223065),(713,1135043461982658675),(714,517286689366230118061172669833153459150879),(715,869297544567799922),(716,1121523315976560841),(720,123709622419576),(721,1139545409791606890),(722,3579064710499651502097),(723,9150625505885327376498),(725,136354609979506),(726,134154512908402),(727,7600923335263932129311),(731,37783174906860529969782809),(732,10884029392041627942946),(733,864778000342982687),(735,136905640812658),(736,139102516559986),(737,86749614540354841328943136),(738,134704470073458),(739,1135043461982617715),(740,1117027411990839411),(741,100617193644201),(742,123159396401248),(743,1139535512979595432),(744,7708187196958688130282974519984208),(745,127008761307289),(749,571996609764109550677863374870),(754,14698537072),(755,15638143161),(756,136355146301553),(762,1884267),(763,16643981419),(766,127007486042254),(767,277331515939597768003812868140),(776,117570471175457090184601610),(777,13651153631026661179442),(780,14315123789751604543522),(781,4125806661722910743014263376384913609589063714),(782,3449143),(783,3514655),(784,3547451),(785,127008694313117),(786,1058448728715903022),(787,1008911879848075288),(788,1058449279075868826),(789,15101272268),(791,71032509456153477933236378),(792,136904701501644),(793,129205167038621),(794,869296444452053104),(795,3514653),(800,5111707020012651614580096152895518),(801,16711885004),(802,3547423),(803,14499591230488700059682),(804,14647165183078376472610),(805,1059731987518848873676346228762),(806,309521584070535900715809177632),(807,3187043),(808,10671595673),(809,3186983),(810,14462706746241732370438),(812,9150449851754554531870),(813,15235399794),(814,2271877479334687806636249575604240),(815,94905288935630121780789279),(818,3383607),(820,1062978720179241074),(822,3547447),(823,788217356233130129),(824,3383611),(825,3416379),(828,13872496542762679066649),(830,11585118278274758623261),(835,3547457),(836,14647165200672710262850),(837,127008291545238),(838,15235137650),(839,123616834470152191827386402),(841,1400651923061030938),(842,15052993570294320398402),(843,127008425763018),(847,4206308054953573843016),(848,101167352111273),(850,74054860457265503704383520),(852,3039579),(853,3514715),(856,8670956116774760267930),(860,3514721),(861,15637545097),(863,869293696008462448),(865,7600923336368410181665),(866,1058469622255935602),(868,11806461196059701379097),(869,32947139645564276338409478),(870,14631419994),(871,8671005642625155195053),(872,309521584107551004197323767858),(873,3416435),(874,3449203),(877,127007485771918),(879,4612172457219889520669),(881,37783396492999085485949016),(883,3383667),(886,9298217483321558556876),(887,76171477324280667164786838),(889,3416445),(890,36574175444400737622622240),(891,8080574727575089422484),(893,986403230916870298),(894,9150296712870456139806),(896,120410080493682),(898,1139539913039536242),(901,11584848044704326213661),(905,810742502202146832),(914,1040451924539949206),(915,123709286916241),(918,127007484731407),(922,139103389261938),(931,121510599155912),(935,120410080764018),(941,27505276271257128777539606),(944,1040437628540108969),(948,8670956116225004118170),(949,8043708259925788049435),(952,37783211994024354503131168),(956,9298276030114432434290),(959,8670987648019868377263),(961,864777999538323489),(966,9297807598024261525520),(970,15503843483),(971,1134973634403524720),(972,34155733486830477442940945),(973,846779546565165170),(974,120406859235442),(976,1040450825162973326),(977,1032495794575179479632694444058),(978,34458075464566542386429992),(983,1116998272918880313),(990,986399382491603098),(991,1013424829016227954),(994,123708951330966),(998,13872991988755241230457),(1003,15436562490),(1009,14496743538),(1014,8523382169133691535474),(1018,16375799922),(1029,123709890977992),(1036,113260301795358),(1040,1121523314701451409),(1047,1008905284121591904),(1055,1067469673812541582),(1058,1058466322848104590),(1060,124259311173746),(1062,1058472920589369458),(1064,1135006073687965820),(1067,120960977551474),(1068,1058466323519627468),(1077,1058473471284396146),(1080,127007486042226),(1081,37783211944481459865616416),(1082,15436726385),(1083,126453434687504),(1085,139100771557490),(1086,918822295451148424),(1087,10551947470165694996494),(1089,1418687215110324256),(1090,1884334),(1091,1425511),(1092,3383583),(1093,309512515282083774287235506198),(1094,15168135282),(1095,14497235097),(1096,8670811988390866919538),(1097,309519467786282299260091490318),(1098,9150621011629736509529),(1100,1117015863091658841),(1101,10551947470165694996502),(1102,12617998487),(1103,1058459725644046478),(1104,932357836364963985),(1106,19647110820264355939172366),(1107,129208119681138),(1108,3449209),(1109,1414215499172503594),(1110,8264979067335235330075),(1113,36574286124867380446691360),(1114,123709890978009),(1115,126458870505568),(1116,36574175471427282584936465),(1117,36574286124865180886564896),(1118,6936818032816577257612),(1119,15436333086),(1120,8486484160886587252763),(1122,1035907085978312785),(1124,1589849285690908694),(1125,117108257243250),(1127,10604044318),(1128,2398324455051618361358),(1129,12617998506),(1130,33853022344527157685223464),(1131,299616551934913580619228512281),(1132,15436873824),(1134,16711606386),(1135,62871485144761566481203340),(1136,128657893761120),(1137,10671243353),(1140,8671010159969080557682),(1141,66498483964537087903039633),(1143,87971601817742),(1144,864776897878794299),(1145,10738720910),(1147,10067058771),(1148,15436611648),(1150,1008911880251637793),(1151,2535585955985303143781221217329166),(1152,1013406134097330321),(1153,11437526296992653131814),(1156,8264852999535111446559),(1157,10551974489564368805902),(1158,2629947),(1159,309514328670813196232205615135),(1165,87971601784974),(1166,15503843417),(1173,1292586425543950368),(1174,309520072249192106574746091552),(1175,940939013525403965817992208413),(1176,3383643),(1177,29319845736440270149648410),(1182,29319845686888028321480733),(1184,127007553347786),(1185,106113543651481),(1186,8264857495984155508782),(1191,16926990787607296603275286),(1194,932341340804694166),(1197,13825720350),(1198,113262583488576),(1199,13825998912),(1202,29319845736435318991872029),(1204,14698610838),(1209,14698152095),(1210,3416411),(1214,15704768542),(1215,1044962120432017454),(1216,1040432130981970062),(1217,788216805940387870),(1218,27808651527870649867649046),(1219,1135009371148263485),(1220,8486340029205837258813),(1223,19647110820264355939139598),(1224,37222805922695227471906260298668179487),(1226,14497259703),(1227,113808983597131),(1228,1917031),(1229,8486340030308973068315),(1233,1917102),(1234,1135030266030686301),(1236,138554371612844),(1239,37783211921949166198521888),(1240,113812742193233),(1241,102816753819802),(1242,4685689757393953241241532473016346),(1245,309521584070553912365539541018),(1246,9298275992726473170974),(1249,1116998272919207993),(1255,96216797241383),(1256,1058448728581857422),(1257,8043600154838469697559),(1262,5111711971772808855189187672096916),(1263,11585073225236054728730),(1265,29319845736435318991872026),(1268,824254950418817166),(1270,118761148981398),(1271,123708951306390),(1274,127007486197902),(1280,936862535503962271),(1281,14094508182),(1285,96768432914478),(1293,1058466322915647686),(1297,27808651491856696322809878),(1299,136904298872982),(1300,16926990841650492131688462),(1303,990895282853224588),(1304,29319698112917294823981070),(1307,87421711687822),(1310,127007687565462),(1311,12765709902292852490266),(1314,1040428282691272873),(1315,1139539913509396685),(1317,1135036313882026191),(1320,12987052816778052313120),(1323,1711489362825216060),(1326,10604134430),(1327,1769651),(1328,37782916774043986778521632),(1331,711654512695975969),(1335,14094090329),(1339,136905641050262),(1341,262473514573395310948597170186),(1342,1116992773347090489),(1343,1058448728716075162),(1344,972865490979594376),(1345,14497259679),(1347,869297544366366874),(1350,129207314800791),(1352,1135036313881641003),(1353,14497136791),(1354,1769670),(1356,11806479192865622130720),(1357,129207382008015),(1363,9298023808193931911324),(1364,118760544854169),(1367,309514329630138468605683433504),(1368,120960977617053),(1369,116010759012502),(1373,1139516821147566234),(1374,702645114417717281),(1375,7600923335263932358715),(1376,29319845686869884500394006),(1379,7748434238013682426006),(1380,932346290217803935),(1382,15503917257),(1383,9298140911124588765262),(1384,96217938993297),(1386,37782916796570231252451357),(1387,1040451924406165709),(1390,123615100291544634567647238),(1391,11806479192865622065184),(1398,614087780985137544553192095774),(1402,15503917263),(1403,16711803081),(1405,15704342607),(1406,1288112508703596558),(1407,869290946491195534),(1408,136354945843407),(1412,1058460275534569670),(1417,14020088505352482938909),(1419,8523404687681248166030),(1420,1040432681274695830),(1421,15034073184),(1422,65289410557456870878118033),(1424,12550668447),(1425,127008761307302),(1427,11437733490063571353655),(1428,1040455772629549230),(1429,1058470171944542378),(1430,129204025663563),(1431,8265136754352538648718),(1432,11437499272096421175334),(1434,127558852665510),(1439,127005942538415),(1440,12349530278),(1443,93469629595694),(1445,12987070831177165439005),(1447,1589834447854518322),(1448,37783396492986988307603485),(1449,810742502202261534),(1452,100616455323807),(1455,9298167906338033598497),(1456,101716571013289),(1460,1135026963334570077),(1461,10738720925),(1464,103366643785774),(1467,1058470170803527855),(1468,16643981391),(1471,747675611052908593),(1472,136355079987368),(1473,9298140884736309698590),(1474,115459325345822),(1478,1917134),(1480,10603585566),(1481,11678236702),(1482,1058466322915647630),(1483,1013423729169260689),(1485,114910240571529),(1486,7121294485151041167390),(1487,1058472916629209118),(1488,8634098642579275219111),(1489,109412682432649),(1490,106113543643278),(1497,11585046203638290464813),(1498,8486511167094544711713),(1505,309512515282083774287235506190),(1509,1040432681274695839),(1514,124806650757288),(1517,129205234262191),(1522,1040432681274720431),(1524,8671010152272834715817),(1525,11437499272096421175318),(1527,810742502202212376),(1529,96768767647783),(1530,702645114417979425),(1531,15436316700),(1532,1008893188151312417),(1536,1135043461982658740),(1539,8265069192108837552161),(1540,1425521),(1542,711654510548230177),(1543,123617129618052973334986786),(1544,1117019716348993711),(1546,76170997623370207697690769),(1547,106390084321065885076029457),(1548,1139539912234213546),(1550,11843327642267988451354),(1552,8276139231400080858977336694308914),(1553,10552217703737335218207),(1554,15705358442),(1555,1917158),(1557,96768164479022),(1563,1687659),(1564,128653330358300),(1565,1058442131310518414),(1567,75263602025642968384438417),(1569,96718677800160054364004384),(1570,1687599),(1571,9298140877039728304144),(1573,981870488190181403),(1575,74054565611136138632970388),(1576,128658095792295),(1577,6789208051429613404296),(1579,702645112874147868),(1581,127005942538286),(1582,9298212975316300472413),(1583,828748653367795848),(1585,6862891410292029530143),(1588,8634085138376321482785),(1589,1008893188419747873),(1590,864774698855833633),(1593,711654513232846881),(1595,9150512885652569923662),(1596,9150422813660022513722),(1597,8486484144393913065499),(1598,9298023790048297885727),(1599,7600761203479598972961),(1601,869295894763380881),(1603,1040456322586566806),(1605,1425487),(1606,1916975),(1607,1884366),(1609,138554170458236),(1611,56825306493165181198278796),(1612,8633724806971932811345),(1613,12987070831177367224352),(1614,1058448729051619482),(1615,128658297012282),(1617,37783396492999085485940824),(1619,12282380454),(1621,15033172015),(1622,12987016787981636984849),(1624,96722588789153246367678496),(1625,8486367051903113371681),(1626,128656686448704),(1627,126457663193152),(1628,16913121404),(1629,16912449615),(1631,7600923336367873310753),(1633,102815008792729),(1635,13825949754),(1636,96722736381154319414001696),(1641,113810192195729),(1643,1058466323519627465),(1644,1053962173465280654),(1645,9298167939323516395550),(1646,837732760126152755),(1650,10552181678238582693913),(1651,9150512907648506642489),(1654,945853788618694804),(1655,106115422871725),(1656,1860004240370647054),(1658,12987016787981905428497),(1659,12765583798203610259485),(1665,113811198836895),(1668,138553901154417),(1669,16913318012),(1672,16644685944),(1681,1860019635412680746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2535147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c51e88a11109 0xed45018a2f022a 0x13640aa8719005e 0x1cec21980b308c6) (w 0x1ddc0a5875902a2 0x50c0338835008a 0x18d405740e98046 0x1d64074833f056a)) (q (w 0x52c3f9873b0e32 0x8c0ab815102aa 0x19c41a80450eee 0x11ac44788988047) (w 0x8e21980670046 0x1a7c4ba83bb0935 0x4bc4c28ac10c7a 0x54423784730962))) (q (q (w 0x2cc20a873b10d2 0x11ac23180a7010e 0x1143bb88271086 0xed42198067106a) (w 0x170c09740af8046 0x223a074c1510156 0x2bc074873b0912 0x27c3e184330046)) (q (w 0x1143bb83b5104e 0xa011c067106a 0xda4344400386d2 0x2be1b48694813f) (w 0x2b72074c3690471 0xda42ff414186d2 0x58e1b484ba82b7 0x184200cc3690031)))) (q (q (q (w 0xda41e2416586d2 0x5be1b483fc82d7 0x7820bac36903ed 0x9e4474417f86d2) (w 0x160444289a3188a 0x339439d41858562 0x1ddc23d84890f42 0x1af4322809115ea)) (q (w 0x9ac3e1848b1936 0x3ac0114189830a 0x6240c5cc270b16 0x15e442e4189830a) (w 0x62440b8c8f01ae 0x2a1c6254185830a 0x2141da80230313 0x65e022877704fa))) (q (q (w 0x6220e0c1070f39 0x70413e802301d6 0x1143bb4189832e 0x1dda0c4c189032f) (w 0x111c63681571986 0x2e320e0c8350fe6 0x28f20e8cc8f0252 0x21ec62541e18866)) (q (w 0x2443bb860f0046 0x7440f083f10562 0x209c3f1846b030a 0x19c0e08835076a) (w 0x62c44241858312 0x9e43468b288317 0x1fd20e0c18b07c2 0xcc430741d18bba))))) (q (q (q (q (w 0x1f0c39d8067113a 0x2440e880b30eee 0x9e40c58af50382 0x6141da818907c2) (w 0x323c06b8b8c830b 0x205c645818501af 0x18c02d4185830a 0x626096890880b7)) (q (w 0x2fc21a411d823a 0x7060a589648317 0x97a0c4c1891321 0x12920e8c0630b96) (w 0xdb438f41f7885e 0x1fe463e8153080a 0xecc3a084830c1a 0xdd41b8877d0286))) (q (q (w 0x4ac032839283f3 0xb9c05180e301be 0x96412b8851067a 0x6420fdc7f90286) (w 0xd9c09080dd81ba 0x1ec0088099056a 0xdd40a1841703f6 0x2d7c0ab87f9005e)) (q (w 0x55438f81510e82 0x32e43be81f91076 0x55e0d8837880f7 0x6462318083163a) (w 0x183403d84d916be 0x7e40c88c7c83f3 0xecc3a084d90efa 0x5541b9407b80f6)))) (q (q (q (w 0x1df403d871f02a6 0x54e2ba886880f7 0x6460e281ef0f49 0x32a0e2cc1d06a9) (w 0x32a0fcc2c50156 0x840cc40cb885a 0x1ebc25087da83f7 0xde20ffc34d0542)) (q (w 0x2bdc20484630856 0x187c09780a70912 0x1f6c0ff89df0cee 0x1ebc0fc873b055e) (w 0x21544cc834d0542 0x309c2e98b8c83ff 0x82e0fc873b0a1a 0x10840cd8a270b99))) (q (q (w 0xf9c001849d1842 0x1c132857d0086 0x66e09780a70262 0x66c40b86db03fd) (w 0x1e2c0f782410e32 0x19d436a86ab104e 0x4bc053803700e6 0xafc1a682a10f5e)) (q (w 0xac4338867f06a6 0x19dc30f8131043e 0xabc3ed81c513be 0x7fe01c81648337) (w 0xafc0cd86190cba 0x4bc1a9821f0586 0x19c430f867f0262 0x210c4ef81c50cee)))))) (q (q (q (q (q (w 0x66e15787db0f16 0x21a41a682a10aa5 0x1f6c2a3819b0636 0x206c165872e841f) (w 0x8a62838778843f 0x13ac27485850ba1 0x1bcc37085d70baa 0x19ac33386650d72)) (q (w 0x8a42d982399662 0xcf41b382bd051a 0x4740d681bf0e52 0x1ccc479823113a2) (w 0x1cec0d1806300c2 0x189c0a186070e82 0x13c5fc423b8e7e 0x8ee397823b00a2))) (q (q (w 0x12ac06880f90249 0x19e411e86e31152 0x15a068c4750b66 0x1d7c3be871f006a) (w 0x1dec0268a3680af 0x8f4068871d1036 0x68c0df822900ae 0xaf4303857300c6)) (q (w 0xd64146829505ce 0x1c3202bc5750562 0x1c32068c04b00a2 0x15cc38c41bf9a06) (w 0x8a60b38143037e 0x50c12bc04b11dd 0xd409e425b8452 0x15f412d874b0eaa)))) (q (q (q (w 0x5a40ae80c30286 0x31fa01ac2290096 0x95c06181431a06 0xd60a18229006a) (w 0x4f612a89830461 0x182c4be80570eed 0x14440d58b9d06ce 0x256c02780c3036a)) (q (w 0x233c5da405784aa 0x18c030813d00ae 0xd40c98bf9023a 0x57406184e70286) (w 0x11201ac15102ce 0x30e15880578aea 0xd60a880351726 0x55438c85730e19))) (q (q (w 0x1dda09ec56312b6 0x171a0a8c71902aa 0x1414f8085189e 0xb9c2218089010e) (w 0x2fe40a1833d0146 0x1c7c3c68238800b 0x19a4109812082bb 0x6b404c815d114e)) (q (w 0xd9c383822d057a 0xcfc1268cef03ca 0x15bc38b806300c2 0xd842b887150c0e) (w 0x15d415881550c16 0x158c0a18bf902a2 0xbac389415d89ce 0x14389416785ce))))) (q (q (q (q (w 0x11241d08c52800b 0x311a0b4c86b0a0e 0x166c2f885031496 0x19d433886d50de2) (w 0x5a43c6826505fe 0x77c38383130132 0x6d45228be906ce 0x59c00281a304a2)) (q (w 0x181c1b0871f02ba 0x55438b87150c16 0x2fe403180610286 0x15bc2b8813d09ce) (w 0x158c0a885750562 0x2e0c48e86e2800b 0x181c3bd877d06de 0x25f452e87730c16))) (q (q (w 0x4f40a88571000a 0x6fc15840058ac6 0x50c38c85750ae6 0x2e9209ec00514ce) (w 0x15cc158874d00a2 0x4f40b087590aea 0x160028a6717ea 0x140af811911f9)) (q (w 0x2b44158413d89ce 0x55628b877682a3 0x576258892b10fd 0x14342ed83831719) (w 0x29c3458b8c82cf 0x13dc42c416782ce 0x2f4069416995ea 0x14ec2b9856481a7)))) (q (q (q (w 0x84e66e87c2837f 0xc6c07b89e30fc9 0x8e605582a48453 0x1b342588cbb159d) (w 0x96e165823884af 0xc120c3c1871631 0x96a12fc903139e 0x2434039425b84ca)) (q (w 0x5940bf426b93be 0x1ae40218a5102cb 0x12c43c8884f0c3e 0x240c5f983048087) (w 0x2cc20bfc66b0cee 0x1f2a141c1df0d26 0x23f2145c7e701ee 0x1d92127c24f049a))) (q (q (w 0x404254429198c6 0x16fc2d642958862 0xbdc641427584ea 0x23a439b429980c6) (w 0xac416f857f0e72 0x15c40da8736854f 0xa9c027873b0462 0x18c12c80710e5e)) (q (w 0xb3612a8c08836b 0x2fbc19e873b06ce 0x182c14c8143036a 0xd42738c7317f2) (w 0x1c4153872e836b 0x3362153c03500c6 0xa3411d84e318a2 0x8c40e682f5052e))))))) (q (q (q (q (q (q (w 0xf841538255009e 0x2fe401a826300c6 0x24c0da860b09ce 0x12c44dd41b5806a) (w 0x1ca43a080f704ca 0xa36189832f0686 0x24c01a8b350211 0xa645f781cd03b6)) (q (w 0x139c5fc8c730c16 0x2fbc12c8367006a 0xa345fc82990286 0x1c8c305873f036a) (w 0x139c131873118e6 0x4260318061006a 0x1c42b7823b0e71 0x2fe42ba82b104aa))) (q (q (w 0xd427381090c16 0x2fd2038c0350e76 0x1c45b584e7055a 0xd2201ac143006a) (w 0x12c1ad40718c0e 0x1c4405e813f07ee 0x50c08c875102b2 0x8f2084c0350646)) (q (w 0x183408441b596a2 0x2c042aa822e8213 0x13c0f9863113ea 0x15cc2b8880d1062) (w 0x47423b8255106a 0xd40a1860d17f2 0x32ac15841098212 0x20c201ac0350212)))) (q (q (q (w 0x16042bf880d166a 0xd630680348213 0xd400882eb18bd 0x325c06e8112823b) (w 0x2640d5802d145e 0xd41b382e70166 0x47415a811d0286 0x164c1c9811481bb)) (q (w 0x48426f808b053e 0x122426c86f7145e 0x4c032806900de 0x28c0598c5f01c6) (w 0x15d435f406585ce 0x50c01a806500d3 0x19606e82550562 0xac4032833d00d1))) (q (q (w 0x20ba032c0dd04aa 0x1a61708b530296 0x20cc037c04f1875 0x15cc2b782b1101a) (w 0x52c045c8350aea 0xd4032818d00d2 0x10cc2d640dd8c1a 0x374032823c823b)) (q (w 0x15d403782b081bb 0x3743bb895b12fa 0x19401a818d00d2 0x26f4368406f8c1a) (w 0x15643ba40dd8ef6 0x1ddc06e856f0a06 0x12fc52e82650c16 0x80c1088b5f0522))))) (q (q (q (q (w 0x18c0308341065a 0x18343b7806f0626 0x1c20c6c0650e86 0x634037806506ba) (w 0x20c45f48c0880e3 0x20d42b788330ae2 0x181c1a4823d0296 0x194037807100d2)) (q (w 0x52c11e40698c1a 0x1a4045807100ca 0x52c3ac40698c1a 0xac2037c8350eee) (w 0x256c3b68503182a 0x9940da80dd0aea 0x12fc2b787750ef6 0x1dbc3b28a5d0642))) (q (q (w 0x8f4037806300c2 0x18343038b5f0c16 0x4a445b407180ca 0x1bc01a84770166) (w 0x183411e80710296 0x2a6c406408b80ca 0x207c2b988330956 0x9940da856f1376)) (q (w 0x20e407683210116 0x2d7c038814b0fa6 0x18411e860b0c0e 0x1834032806f00c6) (w 0xd9c166806e80e3 0x1a417380710656 0x183401a814300ca 0x1b6c22d8af480cb)))) (q (q (q (w 0x68c059844280d3 0x50c05182e700df 0x18340328c6b006a 0x22e059803480e3) (w 0x15459a800511b1 0x9440e781dd0462 0xd40a1844301be 0x16045860d00ca)) (q (w 0x23401884d908c5 0xd64092812b0356 0x50c045800505d6 0x18340328c6b006a) (w 0x7541b340dd80e2 0x11820a5c2eb01be 0x6ac018887d1746 0x4ac045808d0296))) (q (q (w 0x31ac01a8143024a 0xc6038860d00ca 0x73c084c13d0211 0x1aec06e82b1056a) (w 0x18340328c6b0062 0x3741ac80de81bb 0xd40a180310116 0x121c1cb84668063)) (q (w 0x1408482b081bb 0x37400a82eb039e 0x183403280350d76 0x14c59740058116) (w 0x6ac3678c26802b 0xbac0318697002a 0xc407084870e8e 0x1c4045800501be)))))) (q (q (q (q (q (w 0x50c01a860d00ca 0x8540f28b8c802b 0x422038c0710356 0x1c406ec2b10376) (w 0x18c1ed82eb002a 0xc407084d907ba 0x22c00280df06b2 0xd430680650286)) (q (w 0x37c17682eb1702 0x22c0a1800501c2 0x1406f8363006a 0x26401a81430116) (w 0x18340328c6b006a 0x18c30680dc800b 0x562f3803505d6 0x8f42b9816101a1))) (q (q (w 0x144328801d1636 0x14306891b002a 0x100a00ac0350286 0x5400ec66f009a) (w 0x250c48d808d08c6 0x50c01a8005016e 0x1fc00e8442802b 0xc64a180b71236)) (q (w 0x194403f83490295 0x250c05b81a11642 0x1430380150062 0x1ba00ac143006a) (w 0x54173807f003a 0x250c0a1891b016e 0x184a002c035000a 0x4ea00ac4990d52)))) (q (q (q (w 0x5643a5401d811a 0xac2018cabd0e12 0x32cc418403583da 0x8cc0e9820080cb) (w 0xbc403d406f8462 0x64c05984310202 0x21f2038c0050a32 0x1344266807b8026)) (q (w 0x49414789dc80ff 0x2642188ced00fe 0x23f428c81930286 0x1c408085eb000a) (w 0x223a038c0050a32 0x10c400281450906 0x1fc2648ab080ff 0x25ca038c0710862))) (q (q (w 0xdda038c0710286 0x19bc158804d0b02 0x1408580b702be 0x42c05b8143027e) (w 0x75400b404d800a 0x13200bc07500ee 0xc4093404d8232 0x741434031800a)) (q (w 0x4640a18031016e 0x2404201401d809a 0x1340a18cd3017a 0x15cc2d7401d803a) (w 0x141028c0d12b6 0x18ac4ca4031803a 0x2772026c41b0e4e 0x16b405080850b8a))))) (q (q (q (q (w 0x18142148463010e 0x50c08a87270c56 0xc420d8071000a 0x10740d886c28063) (w 0x18401881390ae6 0xc600e8005009a 0x2cc54081d91735 0x1e0a026c4830286)) (q (w 0x740188cbf0ae6 0x55441a4031800a 0xc40028c070ae6 0x5542e64031803a) (w 0x552030c0050ae6 0x1457a80650ae2 0x136457a8065044a 0x140c988fd0826))) (q (q (w 0x51a038c031003a 0x1420c814d009a 0xc60388031003a 0x1014026c53f13dd) (w 0x51c24180718a02 0x140a1814d11fa 0x69c20285ba80ff 0x140a18501009a)) (q (w 0x55a045c01d0062 0x13c15840a18812 0xac40508c68817b 0xc403f857f0aee) (w 0x1400e808b00ca 0x2841b8807a8143 0x140a1808b0a32 0x1ee00e803100fe)))) (q (q (q (w 0x120c002888700c9 0x183a032c01d00f6 0x93c51781ab068a 0x1d403b83930022) (w 0xbc0a18065009e 0x1fc243847d06f2 0x1ec24185190062 0xd1a032c01d000a)) (q (w 0x13c0f581a30342 0x136c01781f3145e 0x18ac038407586e2 0x64c0a2860500ea) (w 0x140a1807f00ca 0x1966478031003a 0x118c1bc808d11d5 0x1c605980990362))) (q (q (w 0x10cc174850b040d 0x30fc2318b1d01c6 0x122405980990362 0x18240c9851911fa) (w 0x74002814300ca 0x15e42ae8c6880cb 0x48414981ab0406 0x118c0718011011a)) (q (w 0x26405981431502 0x1de00e8005180e 0x1dc24480050c1d 0xbc1ed83cf0d2e) (w 0x6c420284dd06f2 0x184603407780ca 0x48c241808d0f2a 0xde403b802f00e2)))))))) (q (q (q (q (q (q (q (w 0x740028143012a 0x26403281b10166 0x23f424180f480c3 0x74002814300c2) (w 0x5240d340618166 0x120c566823d0a02 0x50c0308519040a 0x194018801d000a)) (q (w 0x188c2dd81a680c3 0x140a18501159a 0x1960328031003a 0x1de361857300cd) (w 0x1814032862b00ea 0x1840c98145029a 0x140a1801d0062 0x28c1998120803b))) (q (q (w 0x1861be83788063 0x50c01683371179 0x23f428c8193003a 0x74c089402d800a) (w 0x48c0d5801118be 0x3fc05980990062 0x14640c9801d0286 0xc6016800511fa)) (q (w 0xde40d582710139 0x2cc04c8b1d0022 0xbc26c887d01fe 0x146447e802d0062) (w 0x7400281430326 0x26c00984048023 0x23c041850101c2 0x6c42318727011a)))) (q (q (q (w 0x7400281430166 0x4e00884830c0a 0x120c009810f028d 0x4e00880050286) (w 0x14043e2862310e9 0x10ac041872705b2 0x162016c06708c6 0xe5c46f8103044e)) (q (w 0x1404202811f009a 0xb4044845f0622 0x7407f8a5f061a 0x5140a680110286) (w 0x1da016c0050026 0x140a6802d0832 0x2e12016c0110026 0xb64041807d029e))) (q (q (w 0x7407f802d0c56 0x5340088145024e 0x162018c0050026 0x150c3f78a7f147a) (w 0x20403e85710062 0xbc16c80170106 0xb423f862b09f6 0x5140a680ff00ce)) (q (w 0x7400281430026 0x50c00e8b210022 0x119c22b8468800b 0x5dc6818b8c8023) (w 0x15cc40a40139346 0x143442e85d3002f 0x2cc51e401d984a 0x10bc1c3865b005b))))) (q (q (q (q (w 0x218c64c815c8063 0x1a43038037009e 0x1442e89a3171a 0x209461280130eea) (w 0x1f64612801d0062 0x2cc51e80168063 0x309400e885d085e 0x3bc5438756802f)) (q (w 0x169c210893301d6 0x2bd42358005147a 0x13bc35e864515fa 0x181c235803718ba) (w 0x20945c68af500d2 0x746128031002e 0x4c3ba80050c16 0x4c2c887388027))) (q (q (w 0x764858774802f 0xc60fb86a50fe9 0x214c0b387950d16 0x21742b98571102a) (w 0x21841658017000a 0x1f0400987390c16 0x181c62e405980c6 0x14400e406580b2)) (q (w 0x1ce403187c1006e 0xe0c61340138026 0x1af4322801307ea 0x141fc806509de) (w 0xe0c66c401d902a 0x1af43228013184e 0x164002801d09e6 0x268c00b8afb102a)))) (q (q (q (w 0x5e67782b08027 0xac200ec1e30561 0x15041584059872a 0x2600487e880cb) (w 0x18fc05888a90441 0xac2033c89b01ee 0x332415840758a96 0x18c12686ce80ef)) (q (w 0x1f65bb82b080f7 0x9203fc8ad103d 0x3ac5184025869e 0x196437a87768103) (w 0x4ca041c7670ef6 0x30e43ac408b8c8a 0x1be0378b18812b 0x266434856f10c5))) (q (q (w 0x1ba04dc5b90015 0x4a2037c1b9030e 0x2e4272409d814e 0xc6c4ef40a188d6) (w 0x28e3fb87c710de 0x29ba058c0a71369 0x4d205cc0a71566 0x19cc445865f057a)) (q (w 0x26a06ec89b0c7a 0x19ac1ab8b310386 0xc5c18a80430d0a 0x994163826b054a) (w 0x12c43c8884f0f92 0x10e07b858113c6 0x1ee404dc31b04d5 0x10e07b80431076)))))) (q (q (q (q (q (w 0x3dc18d80b101b9 0x37e396889a81bb 0x206c3da8c431039 0x31da070c7e50f9e) (w 0x2ac39f40a18142 0x11ac41c848f09b2 0x86406e82b081c7 0x187c06f887e81bb)) (q (w 0x28e07b80a30cee 0x229206fc0bf00dd 0xaf45378a51038e 0x2acc45486b3062e) (w 0x18fc44489b51632 0x37c01b887f017e 0x1e2c0dc80f70a3e 0x3be645857310ce))) (q (q (w 0x1bd407ac2bd167d 0x6e440d80a10207 0x3bc20180a1902e 0x3be66386cd1636) (w 0x2294238824511a9 0x1c201fc03f0b4a 0x1722038c181159a 0xbc300812b053a)) (q (w 0x1c426c847d0ace 0x12bc01f87190302 0xc544f184ab095a 0x1cec18988f1062e) (w 0x1ebc0fc826b0416 0x15cc5bc80f70f86 0xbe28f8b790086 0x22943cc803902c9)))) (q (q (q (w 0x1374038870d0492 0x20742358471159a 0x1bd4152872f157e 0x99412d826b0136) (w 0x1e1440d87b519ce 0x3dc0178817101e 0x1b3458d80ef198e 0x3742b980da805f)) (q (w 0x10e302881c807f 0xbc663803f01ba 0x1f0c04d80da807f 0xbc01f8cc701ee) (w 0x10a038cb790ae6 0x1c440d87b50136 0xbc01f8cc701ee 0x2474081402f8d9a))) (q (q (w 0x1f4c2ba803f8562 0x2602021c7df0fb6 0x3044027850d0aaa 0x22a43e64071972e) (w 0x92407a83570d06 0x15d415880710e0e 0xbc3ef87db0086 0x3be01b8a308087)) (q (w 0x1ba06fc04f01bd 0x19fc01b88891846 0x40e07b8357114a 0x9245bf804f0e39) (w 0x6e45a082bd0206 0x42643385750562 0x77c18a80b10eb5 0x904122822d0c92))))) (q (q (q (q (w 0x2d0415e8103046a 0x304428685470b06 0xf8428f82170372 0x2c6421878b01ee) (w 0xb4c39d805300d1 0x4b438c80b1007a 0x105c036403d81ee 0x25d42108445093a)) (q (w 0x18f457a838308d2 0x3dc01b887f017e 0x1bd201ec03d0bfa 0x2c6388806d923a) (w 0x37c07a81030492 0x42401e85750562 0x1bd201ec043005e 0x2d0415e898f0172))) (q (q (w 0x7940e840b9806e 0x92405c89810462 0x37c0dc88270e1e 0x207c2ba835f0562) (w 0xbc01e882b104e 0x2e606e80da807b 0x1c7c12480f50205 0x15d415880710c0a)) (q (w 0xf402180b901ba 0xaf42ea40b9805e 0x17bc130858517ca 0x1b9c37988a90b36) (w 0x2b7c33f86810d06 0x20b4124831b0b66 0x1c430285030e1e 0x209c2ba82b11822)))) (q (q (q (w 0x10c01e80b91056 0x914324403d805e 0x151c38c88a50b06 0xc5c18a804f006e) (w 0x9ac15880cb0416 0xabc10e88670f5e 0x1f0c3ed878b1086 0xf401783e10a3e)) (q (w 0xc1c37a87d28087 0x226a038c91d0fbe 0x1b64322887f03fe 0x2e613286190c36) (w 0xb0c152872d1149 0x71418b83150172 0x99407b851f0492 0xe0c4d880e28173))) (q (q (w 0x1c74027889f15ea 0x28c43085eb0172 0x15bc425878f0f8e 0x1c407b85750562) (w 0x2e6017803d0086 0x226a065c2c70199 0x19fc01b8889085a 0x2c41248357114a)) (q (w 0x2c603880f70196 0x25a065c06914f9 0x2bd436d805d014e 0x2e4058804f0196) (w 0x15d4158807101ee 0x10e01e802f0086 0x207c3db82c700d9 0xbc021882b104e))))))) (q (q (q (q (q (q (w 0xedc1524043807a 0x1f7c30280a280e3 0x2bd41c1800c812f 0xbc0218561001b) (w 0xb1c00682848147 0x9940384097812e 0x25c57a805d0906 0xf401780a301ee)) (q (w 0x341af403d8086 0x140178043007a 0x1a423580ee805f 0xfe4584403d95ea) (w 0xe0c021c03d09b2 0x1cac2b787f115ea 0x1fa402d87b104b6 0x1c64ae87cb0516))) (q (q (w 0x1c42b7800d0fe1 0x1fdc3f9800512ba 0x196c608402f805e 0xabc01140718562) (w 0x1bc1584097805e 0x1c62ba807080df 0x4da051c573012d 0x21244a7845d035a)) (q (w 0x2e3432d809d0252 0x1ed467386f508d6 0x28c3b5881b101a 0xbc04b8071025a) (w 0x2c02038c02f00f2 0x25e01780798a0e 0xbc438409d80e2 0x13c29a40a380e2)))) (q (q (q (w 0x2e62068a308163 0x782065c09d0ac1 0x2bd42358067014e 0x1ebc3e1883510ce) (w 0x32c0518071005e 0x36e163828480cf 0x11ac06d86f511c1 0x1c403385e915ea)) (q (w 0x8a033c09d0146 0x37e06580f7005e 0xac42b780b10a1d 0x36c01b8575114a) (w 0x17a407b838306d6 0x274065806701be 0xd7a033c0a300e2 0xbc038806700f2))) (q (q (w 0x19e04b895f005f 0x1fcc033856f0fe1 0x13c2017c005005e 0x1ef2033c3fb097a) (w 0xe043b440718c5e 0x2760018162812f 0x28e2b983b5005d 0x12cc269810100e1)) (q (w 0x1c2c0d680a70e9a 0x19943388b3117d6 0x1084558407184ca 0x2c33386d30b3e) (w 0x134c3278653033a 0x91c18a8abf0c32 0x19fc1ab80730486 0x1ed4673826500e2))))) (q (q (q (q (w 0x206c62282b10142 0x28c40b880f0f0a 0x331c01785470a3e 0x304415840718c1e) (w 0x1c60388b1a8147 0x291c42687350fd9 0x1c4307802f0a0e 0xdc1fc808080e3)) (q (w 0x250423584870d62 0x5a457a83830bfa 0x1a5c24640818762 0x32e2ba821c8163) (w 0x1c6017836f00e1 0x257a06dc0b312d1 0x2043f440df80e2 0x206038802f01be))) (q (q (w 0x1ac41fc80eb0079 0x2bd41c18941090e 0x204004803d8762 0x37c03887e9025a) (w 0xbc0388441005e 0xebc2d0853680e3 0x37e29b802e8103 0xac433f804919e1)) (q (w 0x116418d89b51962 0x129c251886f01d6 0x219c06f88b50c0a 0x1c440d87df0102) (w 0xb4c1554049805e 0x119c0768127014e 0xe0411e83d91552 0x202c26484c7116a)))) (q (q (q (w 0x124663848d005e 0x14da024c02f00e2 0x1c402483af0c56 0x127c65d4049805e) (w 0xedc24189688103 0x33c1638081014e 0x17ba040c02f00e2 0xc6c379811b0b0a)) (q (w 0x38429d881d0d02 0x181404088170f6a 0x1246888071198e 0x1242b4802e8093) (w 0xf0c024c071001a 0x1c400680490fca 0x1e2404e4049800a 0x1245c640719082))) (q (q (w 0x2bc236816e8103 0x2182033c06714a2 0x1434580409d8bee 0x386040804901bf) (w 0x62a071c0490139 0x1e5401840ef81c2 0x2bd4217846b147a 0x2041e682c70063)) (q (w 0xbc07080e301de 0x38e002804908ee 0x3d607180491969 0x11a405989c30061) (w 0x3bc07a8383085e 0xbc07087f70fd2 0x1fb2018c00501c6 0x38e26184c5116a)))))) (q (q (q (q (q (w 0x2bd4071844b10ad 0xc401780e101c7 0x8d40bf402f8102 0xc643f88a50c3e) (w 0x240c18281af03f5 0x1f5a040c6650ce2 0xb1c01840e1805e 0x3be132803181ee)) (q (w 0x8d410d8283045d 0xdc040867f06ae 0x151c421885501de 0xc5c18a8885042e) (w 0x14ac07b82c704d6 0x19c412f408184ca 0x12bc05740ef8cca 0xd5c2c7868f09e2))) (q (q (w 0xdc077867f0d66 0x1e1c23684710062 0x2042b886f5107a 0x994163826b062a) (w 0x3dc442855b014a 0x38413788d90a56 0x9243cc4031805e 0x10c422884ce8103)) (q (w 0x15c437a8895091a 0x156c05282c70bca 0xec42858a4704de 0xbc01888d9191e) (w 0x197a018c02f184e 0x19c449886f30b2a 0x2be18d867f0d02 0x7bc16782d10331)))) (q (q (q (w 0x2bc4d787bb0042 0x23fc496809b018e 0xc6c2d980f70962 0xbc00740c78432) (w 0x3bc063852a81df 0x323a063c02f04de 0x1f5c68580c71496 0x151c018802f0a16)) (q (w 0x324c063c02f11b2 0x14c2018c02f0062 0x1c2077c02f018e 0x3cc1c780ad0152) (w 0x193424f89af0d02 0xb1c621809b0236 0x16cc2ad839f04ca 0x327c018831b01de))) (q (q (w 0x31c26b802f018e 0x18146854031805e 0x13fa038c031005e 0x3541a9409b8636) (w 0x1ac36f823c8153 0x63c5cb804f0746 0x1cdc04d85890352 0x10452585710a56)) (q (w 0xaf416382d3014a 0x323c13785eb0a16 0x1302020cc27110a 0x7d435780f701da) (w 0x16141c7815b013e 0xf2433888a90baa 0x10ec33f86830a26 0x193454c89af0152))))) (q (q (q (q (w 0x1f5c18d85f50082 0x139c038826f0b66 0x1b2a018c02f0062 0x28fc2f680ad0042) (w 0x1bc40978131060a 0x1b9c32286210d56 0x10625886d90dae 0x9e01382c90331)) (q (w 0x13c4277838902d5 0xc140138a3e80d7 0x19b431089311662 0xc7c18e86bd0d66) (w 0x9e25882651376 0xc4038c02f11f1 0x26e36e843c8063 0xa04121824704cd))) (q (q (w 0x19cc33f865f15be 0x222c44d863d1112 0x2a640c88ade813f 0x19cc33f865f0606) (w 0x3dc18d863d1112 0x16c452b86c48153 0x98412585ad0a12 0x10bc33986f30602)) (q (w 0x3560598ac6818f 0x1acc24c88f71935 0x12c431e888912ea 0x18142ad88d881db) (w 0x23c42b8898881df 0x170460c806081e7 0xdc13081df0022 0x19c409883010606)))) (q (q (q (w 0xaac33f80a71112 0x163404d406186a6 0x20f43c388550d1e 0x26c2b880228137) (w 0x2224454867f06ae 0x180204dc2c70c7e 0xca41be855109ba 0x4c405380370022)) (q (w 0x3cc2d1809b025e 0x323c0308313062a 0x3dc61385f5110a 0xc413780a5058e) (w 0x3bc29580e1005e 0xbc685802f04de 0x323c3828c268023 0x342c0188011005e))) (q (q (w 0x27b41bc4011805e 0x17ac307406189b2 0x109424e409b8022 0x12d401085050006) (w 0x19c43d18303096e 0x1c54c867f0d02 0xadc43f86ab057a 0x27c05380a90c96)) (q (w 0x9ec2b8883d0f0e 0x17d418d82a10046 0xe07b8c8f07c2 0x134465805f06f1) (w 0x29c1db84830f7e 0xb1c5e1888b006e 0x9bc04d8003014a 0xc40178c8f0a56))))))))) (q (q (q (q (q (q (q (q (w 0x192a001c01101c2 0x3ac097861f010a 0x1e05380890952 0x9ec26186ef0b59) (w 0xec4003848d085e 0x147407580c6800f 0x1c0528c430d02 0x323c613826f0136)) (q (w 0x442f5831b0006 0xe018802f01c2 0x12c41e389971445 0xe0018070800f) (w 0x4624d8b2d0be5 0x14ca001c0050005 0x27a40d54021817e 0x178c59f402f9876))) (q (q (w 0x13617186a08063 0xdc4e9887f0e51 0x2ac57a86db0912 0x11ec2924071814e) (w 0x1e8204dc51f15ea 0x12ac22684ef1192 0x2bd4235879503ee 0x27e2178a3d014e)) (q (w 0x1bea054c56f0bc9 0xec466b8a1b0f2a 0x31e57a838301be 0x38c283809f08ed) (w 0x32b204fc0c7070e 0x196c17740c78d72 0x2bfc3368b2681c3 0x22ec2eb84010dd6)))) (q (q (q (w 0xe1406a40e389ce 0x8f406ac4310202 0x207439781c901df 0x2ac68880e10c0e) (w 0x3d6031809f092e 0x1b04033819d169d 0x40e2b983b480cf 0x35410f40f581ea)) (q (w 0x38a084ca2901ab 0x8f4084803701aa 0x181c0df881d0392 0x125c1328c450562) (w 0x27c68880e100c6 0x2ecc2f740d581ea 0x303c33986f3063e 0x38e0998a290c7a))) (q (q (w 0x11c1f28141091d 0x210c434806701c6 0x3d406a85730f16 0x6fc61b851f1a22) (w 0x18c24b82650c0e 0x3ba023c09f01c2 0x1e1440e8c770032 0x125c1328607101e)) (q (w 0x384023810300c6 0x6604f8cc7013e 0x64023c60d1635 0x10c39d4019813e) (w 0x2bd4157886704b6 0x10e580850d0706 0x167c38780c70dad 0x28f40278421077a))))) (q (q (q (q (w 0x2bd423583e10db6 0xe62033c5750562 0x2bd44fa8941009e 0x20b42d9882a809f) (w 0x187c369889b0b36 0x6b4154866b0cce 0x15543b08b81166a 0x29c05984f7009e)) (q (w 0x15d4158860700ce 0x143413285470086 0x2bd4580805d0a06 0x10e273801900c6) (w 0x1f6c3038ca30fc1 0x10c3ef87d1123a 0x21c1f540438032 0x15bc011404f8112))) (q (q (w 0x141c1af801301ee 0x19e02180191602 0x10c03380790ac1 0x19e03184968087) (w 0x278c40b86e31039 0x3dc688860704ae 0x1e600c80430d9a 0x31dc00a8421111d)) (q (w 0x95c4f1881b103a 0x99403c846b0c0e 0x10c366806701ee 0x19e0218cc70032) (w 0x19c30383d31719 0x344d140438086 0xac42ba8043106a 0x1e603180cc80cf)))) (q (q (q (w 0x1cca044c00d0fa5 0xef412d8421005a 0x3440f807f1072 0xf841328b010a06) (w 0x37c2a38067042e 0x22400c804300f2 0x11da00cc04301be 0x10c58085070c1a)) (q (w 0x10c02340198032 0x22a00cc60b0032 0x13cc07b86bd13a6 0x1400c402d9462) (w 0x4e00988328033 0x323a021c019184d 0x4b44cd88c1052a 0x14aa023c0430032))) (q (q (w 0x3dc0238571076a 0x132c24640478032 0xdc5ca883f1352 0xc1433b861f0262) (w 0x9942ab855f03be 0x2e2033c3b10a16 0x2a3401b887714de 0x10bc380820d0bca)) (q (w 0x1ec0338c8f0762 0x18c00c80a5191e 0x1b8c47b801480cf 0x15c4132885b0962) (w 0x9bc46c80a70c0e 0x5603180a50c16 0x66432380010ca9 0x277c18282a903e2)))))) (q (q (q (q (q (w 0xb2416086730c3a 0x4bc152863d0c7e 0x15c441e8787002a 0x29413282170a8e) (w 0x6305826f00c6 0x108429180270611 0x12c4020859d0b36 0x9942a388690f2e)) (q (w 0x181c05388430f16 0x14ac64783e1042e 0x294305826f10aa 0x181c548401580c6) (w 0x4bc31e8673060a 0x236403d8001002a 0x294132850b0a56 0x11c46c806700c6))) (q (q (w 0x28fa000c0190086 0x1c5449880390a0a 0xee420481310d66 0x216c26c80ed1936) (w 0x29bc2b887870e6e 0x2ac219802308c6 0xf842a380a7015a 0x305c43b4015991e)) (q (w 0x8c2b8885b000e 0x5409788890d66 0x18c0528c8f0c0e 0x2364033852b0002) (w 0x22140218019008e 0x643eb80050032 0x136454980608003 0x200ac37906fa)))) (q (q (q (w 0x2a3409d40018c1a 0x305c3ed4019820a 0x9e3e887070fc2 0x2b5c1d583d510ad) (w 0x340c16f80128073 0x15c405887728083 0x25f4021c7770762 0x6402040478002)) (q (w 0x2bd43b94019808e 0x336c371857108d6 0x29743bd87770efa 0x43b7860b0c0e) (w 0xc8429e40198032 0x340c06140418d6a 0x42a740198032 0x64647404780c6))) (q (q (w 0x19e000895a80c3 0x186030801901a6 0x8f440e8b511035 0x331c02285630ae6) (w 0x184303895b0d9a 0x18630580010032 0x2e32035c46d00d5 0x6440c40798032)) (q (w 0x323a044c00100c2 0x18404480190066 0x4031854f00f2 0x10e00080428033) (w 0x6d437181830df9 0x1df45c1860b0ef6 0x1ddc021876d0c0e 0x6400087650ede))))) (q (q (q (q (w 0x1bb41eb8a008087 0x1861d8827f0aae 0x184285860b02d1 0x10c03cc1770c0e) (w 0x12fc37140898032 0x31e43ed87e10fbe 0x11ac57a88948117 0x14ac497885a813f)) (q (w 0x1acc49886bd0c42 0x2bd2059c6b50de6 0x27c0de80b3162e 0xac40288571047a) (w 0x2e611e808b0aea 0x219c4348b51104d 0x22e11e808b0172 0x1f5c05ccaf70135))) (q (q (w 0x1d5405984f08187 0x30c05c8b69118a 0x15d42b882b100a2 0xa42398a7a8167) (w 0x33dc5a58b130796 0x1aac35c86f1021a 0x108c33b86710c6e 0xc8408b80f10cfa)) (q (w 0x1c643ac8869104e 0x1f6c42182130e76 0x181c5b4808b0166 0x151c1f080630112) (w 0x10c0b8817b02ee 0x251405c40298032 0x2d4441c88d90aea 0x1e440f86071076)))) (q (q (q (w 0xa43e988350ea2 0xf8400c804302e2 0xa4000897c8053 0x4c2b780448087) (w 0x19c014c0430052 0x31dc2b988988087 0x724165874080cf 0x8f40338d111176)) (q (w 0x181c663860b037e 0x5ec200817102ee 0x2c6c01480190086 0x315c45c40298052) (w 0x1bfc39087550eba 0xb2c2c285488087 0x216c44a873715aa 0x15c446285710086))) (q (q (w 0xcc13787d7008a 0x29740bb817b02e2 0x181c01480190002 0x229c0eb40438c16) (w 0x236458d85750562 0x4021876f106a 0x10427740438052 0x226404a809901e2)) (q (w 0x5c43038b6906be 0x29742b080a902ee 0x64000856f171a 0x182c02180130052) (w 0x220a000c04308ee 0x6cc158401387f2 0xa60f282b08033 0x14a020c1e90561))))))) (q (q (q (q (q (q (w 0x8b41584043842e 0x1e60dc82b080a7 0xac2025c04b0561 0x94c158405180a2) (w 0x22e0e582b08113 0xac204ac4090561 0x291415840a98652 0x30e5b082b08167)) (q (w 0xac2063c77f0561 0x2b2415840d592aa 0x38e4c082b081c3 0xac2076cba10561) (w 0x327415840ef9796 0x40e31482b081eb 0xac2082cbdb0561 0x224415841099a06))) (q (q (w 0x4362c582b08217 0xac2087c34b0561 0x7c1584113871a 0x45611582b0803f) (w 0xac2072c0e50561 0x24415840fb81f6 0x45e24982b08123 0xac208cc21711d1)) (q (w 0xc3c158411b8a5e 0x35e06b82b0823f 0xac2090c1870561 0x344158407b80f6) (w 0xc601882b081a3 0xac2017c02f0561 0x284158404d809a 0x11c00280008143)))) (q (q (q (w 0xc45f40018c1a 0x447c40478002 0x4962b880448247 0x5b407580f304d5) (w 0x225405b891b01aa 0x14409288550dea 0x43eb83f111b2 0x48c00282c7008e)) (q (w 0x3ce0b68108816f 0x2de64780b704dd 0x11416388e30de9 0x11c09180b711b2) (w 0x5205bc26f000a 0x3f442241279196 0x77c45540fd80a2 0x4c054c8450152))) (q (q (w 0x181405b4013972a 0x323c0b981088257 0x12e400d412d87e2 0x216c38a875518f6) (w 0x14ac084817d024a 0x19fc34086710152 0x144096898700e6 0x1f5c47c8c8f07c2)) (q (w 0x151c150800107e2 0x1402380b70256 0x2a6301801b84de 0x14ac07583b10f79) (w 0x119c32f89df06fa 0x19fc05384890ce2 0x16dc54c849f0e6e 0x6c111885b0636))))) (q (q (q (q (w 0x447c82650152 0x2caa05bc8bf191e 0xc6c487819b03be 0x151c05b857110d2) (w 0x1f5c132850b0152 0x323c00088f911b2 0xdfc0e240b7917e 0x14ac46084b10213)) (q (w 0x447c831b0ae2 0x2dc525820f1a12 0x236447c8c8f117e 0x1f5c28580a90002) (w 0x29842c38aae816f 0x216c18d84b106fe 0x14ac02281258ae2 0x23e464780610257))) (q (q (w 0x43eb80b711b2 0x1824002850b0152 0x8dc39b40618036 0x1d5205bc0a70156) (w 0x12ac097829502ea 0xec428e885701d6 0x15c405b883d0f0e 0x2974647801b034a)) (q (w 0x17c09340b780c2 0x1c27880a707f2 0x31401b86b50e76 0x494258889305fa) (w 0x342c18d80b70a56 0x48c46c8c8f14ba 0x182403080a90fae 0x12fc11e405f8036)))) (q (q (q (w 0x4ac02880fd0026 0x23e46478d0b0636 0x2a400088d90fae 0x18241f8805f0542) (w 0x8e2009c0050036 0x20c3b7401b858a 0xa8457a846b022e 0x17e00080130092)) (q (w 0x4c030c04912b5 0x19c58d40838002 0x2c18b85b880cf 0x1a1c33682690d92) (w 0x1af43c587190e76 0x13cc37a85150b6a 0x270c0338d111176 0xa8406484010ca2))) (q (q (w 0x2e58d82650a3e 0x8f418c80f104d5 0x257c366800b1a22 0x17c663808301a6) (w 0x182005c0130002 0x17e009800d0002 0x32e2030c17316d5 0x8f43668d1116a2)) (q (w 0x34c3028cc700c2 0x2c009800d00be 0xbfc48683508017 0x2d1c61581df046a) (w 0x2e002800a80bf 0x2e42030c5750fb5 0x40098049008a 0x2e7a005c00b0aea)))))) (q (q (q (q (q (w 0x2c00080490066 0x2bd458d400b8026 0x1ccc00580130912 0x43f4807f0036) (w 0x2a00dc7d304ca 0x36c04940338c06 0x34c4ad895f0b6e 0xcc0008cb9198e)) (q (w 0x4c00586430c62 0x1241d780b08093 0x122406d40498026 0x257c4ad85b70126) (w 0x40698cb9198e 0x12401980130016 0x4c318800a8093 0x66c07b810880cf))) (q (q (w 0x257c4ad82570452 0x43668b1b1972 0x1fe0198cc70a8e 0x190c5668a8306f1) (w 0x124009800b00fe 0x3a2033c00500ce 0x1c456081330076 0xc94079819f0eca)) (q (w 0x1914394835507b2 0xafc16282c30d0e 0x103404082490d7a 0x1f4438384b1004e) (w 0x1f2c3ed87d30fc2 0xa8400087810faa 0x1dba013c00b0026 0xb201dc0010c82)))) (q (q (q (w 0x11ac244803707f2 0x2bd405c89410036 0xec00580130542 0x19c04a8027075a) (w 0x2e200dc0330092 0x2c00d802780a2 0x3cc0af401b8026 0x25400d88fd04ba)) (q (w 0xa8a00dc0670002 0xd4c0d6867f0cca 0x12c04982c500be 0x210c012402d82a2) (w 0x2abc35e837f0c42 0xb420084f10222 0x2c6c65c82570636 0x1fc13280fb0d9a))) (q (q (w 0x4c2a38001198e 0x12400d80050066 0x209c10c87768037 0x1842ba87f310d2) (w 0x1402b80330002 0x2c30480490036 0x141c02781288017 0xa005c0130016)) (q (w 0x2c61340138c12 0x2c00085428037 0x2e3406f801a804b 0x2344073402d8016) (w 0x26c01b805112fa 0x14345c685990ba6 0x942b08265005a 0x4a016c00b0036))))) (q (q (q (q (w 0x323401640138002 0x2c2b0402d8016 0xb1c03688328067 0x945c6809d0ade) (w 0x65a01dc01b0016 0x1401d80010006 0x1262448af48077 0x2c04c86030075)) (q (w 0x2ac445835e8097 0x1ce401c8775058a 0x2e340248631004e 0x29842c3893c8073) (w 0x13e18d84bf06fe 0xcc016856f0071 0x12c00d80250076 0x12401d402d8016))) (q (q (w 0xce0058b8d0036 0xcc39d83b50189 0x96016804b004a 0xb401280270eed) (w 0x6c01d800b171a 0x96002800b191a 0x25f45c6805106d5 0x9400080030036)) (q (w 0x323401286090016 0x14401a400b8016 0x9600788d88037 0x352013c00b0149) (w 0x156c3b7402d81f2 0xc00587630ef6 0x9411f40338002 0x8fa012c00b0066)))) (q (q (q (w 0xfc3b740338016 0x1d8c3bb877b0ece 0x9400080030016 0xe600580cc806b) (w 0x14401c80c100dd 0x6aa012c025006a 0x282c15b802904da 0x1c11a82bd014e)) (q (w 0x2bc01b8adf1532 0x14ac18d84b111fe 0x22fc3eb88f91a16 0x142c525804d0002) (w 0x236401380250c06 0xb6c0178194800f 0x4fc01680e105ca 0x1c02880270182))) (q (q (w 0x237461380250002 0xe4003c027004a 0x80416d8c5a804f 0x1e402680e31856) (w 0x2c8c2948b348053 0x1c013807915ea 0x4c003c005004a 0x1a009c00b0a9e)) (q (w 0x1532012c0470c12 0x1c028808d016a 0x9400980c101aa 0x940068006804b) (w 0x4001897c804f 0x940038481004e 0x4c03c80270036 0x4e1f88007804a)))))))) (q (q (q (q (q (q (w 0x40018b91000d 0x9602b80068037 0x2084021401b8036 0x1c31880b9075a) (w 0x1c64680130036 0x4e2198274800f 0x256a003c025000d 0xe00380010006)) (q (w 0x4307401b8c06 0x2c24b40258036 0xac65b4027800e 0xb601380070002) (w 0xc4080809712fd 0x1b3402782b9000e 0x323c663895b01ba 0x37436683b5000e))) (q (q (w 0x331c4ad8b1b191e 0x94013802d1972 0x1c622801b000e 0x1ec200dc007171a) (w 0x2c00087f300b6 0x1142b980a0804b 0x6c0138007001e 0x8fc00d400f804a)) (q (w 0xaf4040400b8016 0xa4077825701a2 0x1c64780d30ae6 0x2c30180250036) (w 0x2c6c00d8045001e 0x2e0038c45000e 0x331a007c007191d 0xf64658867f1a46)))) (q (q (q (w 0xbe406181df0c0a 0xa24090817904c2 0x462d80bb16b2 0x15140158079000e) (w 0x2c0018033001e 0x2c3048003008a 0x60028007188a 0xe00083b10e9d)) (q (w 0xa003c1850001 0x41d8807d0a16 0x2e6138c8f0007 0x2007c32b0001) (w 0x79c000401b866a 0x9e0208000804b 0x2014c27d0001 0xcbc000402b820e))) (q (q (w 0xbe07f8000805b 0x2018c30b0001 0xcec0004033861a 0xe61888000806b) (w 0x200ec01d0001 0xce4000403b84ee 0x1062278000807f 0x2022c8d30001)) (q (w 0x31c00040479576 0x1364d980008097 0x2027c79b0001 0x2dc4000405186ba) (w 0x17e07a800080b7 0x2030c1030001 0x10fc00040678c4a 0x1be082800080db))))) (q (q (q (q (w 0x202cc0590001 0x5c000407180ee 0x1de13c8000802f 0x203ec5cf0001) (w 0x42c000407f911a 0x20e13980008103 0x2049c5970001 0x43c0004095821a)) (q (w 0x2660898000812f 0x204dc5ab0001 0x10dc000401f803e 0x28608a8000813b) (w 0x2053c0e50001 0x46c00040918122 0x1d603a80008153 0x2055c6330001))) (q (q (w 0x35c00040af823e 0x22e04581aa8003 0x2c6298855b09ad 0x23440c486f50e75) (w 0x1740048aed1386 0x23f4232846108d6 0x9841f7808f010e 0xdc05e8313006a)) (q (w 0x184033855f008e 0x9c1e8809900ea 0x323c0058c270a16 0x142c04b8c26806b) (w 0x309a01ac035008f 0xd40208099804e 0x1fe284807e806b 0x2a609880370151)))) (q (q (q (w 0xb1c038867f1112 0x181c45f80a511f2 0x142c05380eb012e 0x2d601a8099184e) (w 0x22243598cf510ed 0x8c5b480510262 0x22c01b802f00de 0x2c049860700f6)) (q (w 0xa42e0402381d6 0x1bd42b8809f002a 0x29447c82c7000e 0x2d401180a71832) (w 0x8c30780350132 0x309c05a8099006a 0x1e46c8c8f000a 0x36200ac0470c06))) (q (q (w 0x9c020808d14ee 0x540138041010a 0x1e00a807f000e 0x9c025855b014d) (w 0x1c005850b11b2 0x12c03e860e802b 0x1dc040804f07c2 0x18c0058027002a)) (q (w 0x2e00380b1000e 0x142c6138603012d 0xfc02d400b8016 0xf8401040158356) (w 0x1e003800b00ee 0x1a005c2c700e1 0x181404b40078122 0x181400340218a16)))))) (q (q (w 0x1c0108c268047 0x23e2010cc27012a 0x2a2005c0a50016 0x2fda01ac02101d6) (w 0x2c008802d0972 0xc4c013852b1a16 0x22244ba86f30cfe 0x8407580350c7a)) (w 0x8c01380a70006 0x309c45f8027008a 0x1c3048005191e 0x38122)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13825359918),(1,15436529710),(2,33),(4,5030619481231008661753662960197696),(6,129208120254671),(7,12953559221),(8,7708172374925484602595248007774234),(9,16711590002),(10,139100301885486),(11,12953428014),(12,100616656707630),(13,16980091061),(14,11611234350),(15,8523418179786486661166),(18,15772000427),(19,15771983918),(20,1466482),(21,1794203),(23,1286299),(24,12617924778),(25,12617924762),(28,11946770586),(29,1499315),(30,581901642010817707564226314271),(32,11409768562),(33,86871083442223),(34,1540266),(36,136904701501593),(37,1058470171877425198),(38,12416622746),(41,96768433111086),(43,1302575),(44,129203958825006),(46,14564114486),(47,129204898447406),(48,129205233991726),(50,1121523314097201198),(51,129204562903086),(52,127007485796494),(53,4237620726065084971185638217811325865203277856),(54,129758144512046),(57,11806461178467179749408),(58,129202952192046),(59,12281856078),(60,127005875298350),(62,139103456174248),(65,106115020046450),(68,97318121644078),(72,1302574),(75,138554237534254),(77,16644849778),(78,12148097178),(80,136349039394862),(81,1117019716348993582),(85,15772000413),(87,71032435610610043953504302),(89,1040428282355720238),(92,136904701501582),(97,101716235460654),(101,74961038587844394049863711),(103,1490998),(111,1117021365952176243),(116,14942272545964605792262),(118,8634098642579073851438),(140,8671010159969080066095),(142,16376021106),(169,16912449583),(180,74962071826276326244475032),(207,14905419600110310195234),(213,12081004712),(224,3579082731498452017181),(270,614080828111832955135581224991),(286,1277980),(317,12282388594),(333,76171477175660780352585842),(447,37783101264017565484982304),(461,105562780344367),(474,1794160),(502,124807925784691),(504,1884207),(511,1040455772629549103),(537,1728626),(587,13825916982),(620,14564294809),(645,15436898419),(646,15705333875),(653,2398324453952106733582),(659,1099006417686904946),(662,127008761389254),(792,136904701501644),(812,9150449851754554531870),(870,14631419994),(889,3416445),(914,1040451924539949206),(952,37783211994024354503131168),(970,15503843483),(971,1134973634403524720),(1081,37783211944481459865616416),(1092,3383583),(1113,36574286124867380446691360),(1131,299616551934913580619228512281),(1176,3383643),(1197,13825720350),(1199,13825998912),(1234,1135030266030686301),(1239,37783211921949166198521888),(1246,9298275992726473170974),(1310,127007687565462),(1354,1769670),(1363,9298023808193931911324),(1402,15503917263),(1408,136354945843407),(1412,1058460275534569670),(1421,15034073184),(1434,127558852665510),(1443,93469629595694),(1478,1917134),(1480,10603585566),(1514,124806650757288),(1536,1135043461982658740),(1555,1917158),(1570,1687599),(1603,1040456322586566806),(1606,1916975),(1607,1884366),(1613,12987070831177367224352),(1619,12282380454),(1628,16913121404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2535147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x6ac00c80c30565 0x9c018801b010a 0x17c0188211012e 0x1dc285806d0076) (w 0x323c013800307c2 0x14345808003984e 0x149a005c067000f 0x2bd459a84331802)) (q (w 0x19c303808301da 0x17e408e40198136 0xc01980190c1e 0x10cc23c829a8033) (w 0xcc00c860515ea 0x2e3400e80030016 0x1a005c03900ce 0x660138b8d004e))) (q (q (w 0x15200dc00b0052 0x540598089147a 0x27404780750006 0x56005801b010e) (w 0x86043808f1479 0x6ac1048c8700a5 0x21c04e808f00c2 0x2c00d8015012e)) (q (w 0x22405940158006 0x1d40108055002a 0x2e00d800b0006 0x1040058b8d000e) (w 0x12e44d740078036 0x1db43be89bd0e86 0x1a005c7670cb2 0x1e5400340158056)))) (q (q (q (w 0x8e000801b8006 0x1e5400140198032 0x22402a80588053 0x1f4022402d8166) (w 0x6c01680150096 0x2f52018c0030032 0x257a007c017001e 0x222433f80cf00e6)) (q (w 0x2d1c01b80a10262 0x2140468468802f 0x2c075801707da 0x12c001802d001e) (w 0x1c00c802f0036 0x11401880150626 0x37c5c640078032 0x8c00280070006))) (q (q (w 0x9c01d801e800f 0xc00380a30a1a 0x2c13d8ca68017 0x1e001800700f2) (w 0x1434001852d1529 0x2e0018383004e 0x2e00580271719 0xe4043808f0e49)) (q (w 0x19a007c00b0006 0x14b200ac0030042 0x14340018af50706 0x2bc0d54015802a) (w 0x540078b8d0156 0x14c1f68468801f 0x1840478087154e 0x180c305809700ce))))) (q (q (q (q (w 0x2e34007800b000e 0x3e005809d002a 0x1bcc00840158052 0xd5433f86811262) (w 0x704193881706fe 0x256c3668cb91636 0x8f44d280eb12be 0x2e34301860b0c12)) (q (w 0x3c00a802b005e 0x2e002800b000e 0xc003838300c9 0x740d5800b0002) (w 0x4014800b0082 0x2c00380130016 0xe1f880018122 0x1bcc258806b1935))) (q (q (w 0x1e44486b30c7a 0x2005c3ff0001 0x2e44000400f991a 0x4e62280008023) (w 0x136458484130085 0x181c000800900d2 0xe0c007800d0c06 0x32c009800315ea)) (q (w 0x180c00980110002 0x3e0a980008013 0xe6a005c50d0015 0x1cec584851b0826) (w 0x41c180490c62 0x15d43f9821d0fe6 0x87200ac00b0002 0x42ba87f30172)))) (q (q (q (w 0xc0098015006e 0x5e01e8168802b 0xb040cf80ad01d1 0x7f409981310592) (w 0x1dc443980071166 0x11ac00b88270962 0x151c0068af5106a 0x1e5c433878b1086)) (q (w 0x4305857510ce 0x1cea003c00b001e 0x2bd4034846b11ae 0x18343cb88350962) (w 0x15d443383b5104e 0xdc00780010c16 0x240098015000e 0x125c003c0110006))) (q (q (w 0xc003805d15ea 0x6dc01281aa800f 0xadc15d8039009a 0x4c05f803b0f2a) (w 0x41f88007191a 0x15c0004005800a 0x4646464005800a 0x4c1f080770002)) (w 0x3000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h67 h69 h73 h95 h107 h120 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2535147 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4091,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),Z2020,(R Z3228 u125 125)⟩,⟨(R u73 (R u65 Z440 65) 73),(R u18 Z1290 18),(R u107 Z2255 107),Z3615⟩,⟨(R u73 Z651 73),(R (R Z1470 u31 31) u61 61),(R Z2483 u111 111),Z3897⟩,⟨Z814,(R u107 Z1780 107),(R u63 (R u55 Z2826 55) 63),Z3985⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4125,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1145 55),Z2064,Z3339⟩,⟨(R u73 Z492 73),Z1341,Z2311,Z3706⟩,⟨Z718,Z1510,(R u55 Z2601 55),Z3918⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2946,Z4027⟩⟩,⟨⟨⟨Z314,Z4143,Z314,Z314⟩,Z1196,(R u34 Z2135 34),Z3464⟩,⟨(R u107 Z557 107),Z1398,Z2351,Z3774⟩,⟨(R (R Z776 u95 95) u111 111),Z1541,Z2682,Z3939⟩,⟨Z970,(R u34 Z1912 34),Z2997,Z4045⟩⟩,⟨⟨⟨Z380,Z4160,Z380,Z380⟩,Z1235,(R (R u107 Z2218 107) u111 111),Z3553⟩,⟨Z613,Z1427,Z2376,Z3858⟩,⟨Z792,Z1649,Z2753,Z3963⟩,⟨Z1046,Z1958,(R u128 Z3114 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),Z2028,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u73 (R u65 Z447 65) 73),(R u18 Z1303 18),(R u107 Z2259 107),Z3620⟩,⟨Z671,(R Z1494 u95 95),(R (R Z2537 u81 81) u97 97),Z3903⟩,⟨Z818,(R u34 Z1810 34),(R u55 Z2863 55),Z4007⟩⟩,⟨⟨⟨Z249,Z4130,Z249,Z249⟩,Z1161,(R u107 Z2093 107),Z3399⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3737⟩,⟨Z722,Z1525,Z2624,Z3924⟩,⟨(R u82 Z914 82),Z1875,(R (R Z2959 u123 123) u125 125),Z4031⟩⟩,⟨⟨⟨Z320,Z4148,Z320,Z320⟩,Z1202,(R u98 Z2151 98),Z3489⟩,⟨Z590,Z1403,Z2359,Z3816⟩,⟨Z780,Z1551,(R u55 Z2703 55),Z3945⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z3015,Z4049⟩⟩,⟨⟨⟨Z391,(R Z4164 u120 120),Z391,Z391⟩,(R Z1260 u9 9),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3575⟩,⟨Z617,Z1436,Z2448,Z3863⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),Z2788,Z3967⟩,⟨Z1064,(R Z1980 u47 47),(R Z3121 u123 123),Z4070⟩⟩⟩,⟨⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R u82 Z1120 82),Z2039,Z3317⟩,⟨(R u73 Z455 73),(R u82 Z1323 82),Z2275,Z3637⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z822,(R u98 Z1826 98),Z2875,Z4015⟩⟩,⟨⟨⟨Z293,Z4135,Z293,Z293⟩,(R (R Z1180 u95 95) u119 119),(R u107 (R u73 Z2103 73) 107),Z3439⟩,⟨(R u73 Z541 73),Z1381,Z2332,Z3756⟩,⟨(R (R Z748 u31 31) u47 47),Z1530,(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z940,Z1892,Z2965,Z4035⟩⟩,⟨⟨⟨Z346,Z4152,Z346,Z346⟩,Z1213,(R u98 Z2160 98),Z3496⟩,⟨Z601,Z1412,Z2364,Z3833⟩,⟨Z784,(R (R Z1628 u31 31) u64 64),Z2733,Z3952⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3085,Z4055⟩⟩,⟨⟨Z399,(R u73 Z1267 73),Z2240,Z3589⟩,⟨Z628,Z1442,(R (R Z2459 u47 47) u64 64),Z3873⟩,⟨Z806,(R u98 Z1735 98),(R u63 (R u55 Z2811 55) 63),Z3974⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4111,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1133 55),Z2046,Z3327⟩,⟨(R u73 Z486 73),(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨Z713,Z1503,(R u98 (R u82 Z2583 82) 98),(R Z3914 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),Z4020⟩⟩,⟨⟨⟨Z302,Z4139,Z302,Z302⟩,Z1187,(R u34 Z2125 34),Z3458⟩,⟨(R u107 Z548 107),(R (R Z1392 u95 95) u123 123),Z2339,Z3762⟩,⟨(R Z772 u111 111),Z1535,Z2655,Z3935⟩,⟨Z961,Z1905,Z2991,Z4041⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4156,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1225,(R u107 Z2200 107),Z3521⟩,⟨Z607,Z1423,Z2369,Z3841⟩,⟨Z788,(R u128 Z1645 128),(R (R Z2748 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64),Z4060⟩⟩,⟨⟨Z404,Z1274,(R u107 Z2250 107),Z3596⟩,⟨(R u73 Z645 73),Z1446,(R u128 Z2475 128),Z3879⟩,⟨Z810,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2820 55) 63),Z3978⟩,⟨(R u18 Z1089 18),Z2011,(R u128 Z3216 128),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4093,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1107 82),Z2021,(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u73 (R u65 Z441 65) 73),(R u18 Z1297 18),(R u107 Z2256 107),Z3616⟩,⟨(R u73 Z656 73),(R (R Z1471 u31 31) u61 61),Z2488,Z3900⟩,⟨Z815,(R u107 Z1789 107),(R u55 Z2829 55),Z3987⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1148 55),Z2070,Z3341⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨Z719,Z1513,(R u55 Z2607 55),Z3919⟩,⟨(R u82 Z907 82),Z1852,Z2947,Z4028⟩⟩,⟨⟨⟨Z315,(R Z4145 u120 120),Z315,Z315⟩,Z1197,(R u34 Z2137 34),Z3465⟩,⟨Z565,Z1399,Z2356,Z3784⟩,⟨Z777,Z1542,(R Z2696 u120 120),Z3940⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2998,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z382,Z4161,Z382,Z382⟩,Z1236,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3560⟩,⟨Z614,Z1429,Z2380,Z3859⟩,⟨Z793,(R u128 Z1650 128),Z2755,Z3964⟩,⟨Z1051,(R u55 Z1961 55),(R u128 Z3115 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),Z2029,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u73 (R u65 Z449 65) 73),(R u18 Z1306 18),Z2262,Z3632⟩,⟨Z694,(R (R Z1495 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3904⟩,⟨Z819,(R u34 Z1811 34),(R u55 Z2865 55),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z262,Z4131,Z262,Z262⟩,Z1167,(R u107 (R u73 Z2094 73) 107),Z3412⟩,⟨Z518,Z1369,Z2329,Z3739⟩,⟨Z723,Z1527,Z2636,Z3925⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,(R (R Z2960 u123 123) u125 125),Z4032⟩⟩,⟨⟨⟨Z334,Z4149,Z334,Z334⟩,Z1205,(R u98 Z2152 98),Z3491⟩,⟨Z591,Z1404,Z2361,Z3821⟩,⟨Z781,Z1552,(R u55 Z2704 55),Z3946⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),Z3016,Z4050⟩⟩,⟨⟨⟨Z392,Z4165,Z392,Z392⟩,Z1262,Z2223,Z3578⟩,⟨Z618,Z1437,Z2453,Z3864⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),Z2789,Z3969⟩,⟨(R (R Z1070 u69 69) u81 81),Z1985,Z3177,Z4071⟩⟩⟩,⟨⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R u82 Z1121 82),Z2041,Z3318⟩,⟨Z459,(R u82 Z1325 82),Z2276,Z3639⟩,⟨Z705,Z1500,(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z825,(R u98 Z1827 98),Z2912,Z4017⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4136,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),(R u107 (R u73 Z2106 73) 107),Z3451⟩,⟨(R u107 (R u73 Z542 73) 107),(R Z1388 u95 95),Z2333,Z3758⟩,⟨(R (R Z749 u31 31) u47 47),Z1532,(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),Z2966,Z4036⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4153,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1214,(R u98 Z2161 98),Z3498⟩,⟨Z604,Z1413,Z2365,Z3835⟩,⟨Z785,(R (R Z1629 u31 31) u64 64),Z2736,Z3954⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64),Z4056⟩⟩,⟨⟨Z400,Z1268,Z2241,Z3591⟩,⟨Z632,Z1443,(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z807,(R u98 Z1736 98),(R u63 (R u55 Z2814 55) 63),Z3975⟩,⟨(R u18 Z1082 18),(R (R Z2008 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4112,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1135,Z2052,Z3328⟩,⟨(R u73 Z488 73),(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z714,Z1504,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z4022⟩⟩,⟨⟨⟨Z305,Z4140,Z305,Z305⟩,Z1190,(R u34 Z2128 34),Z3460⟩,⟨(R u73 Z550 73),(R (R Z1393 u95 95) u123 123),Z2341,Z3763⟩,⟨(R (R Z773 u95 95) u111 111),Z1536,Z2656,(R Z3936 u120 120)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1906 34),Z2992,Z4042⟩⟩,⟨⟨⟨Z353,Z4157,Z353,Z353⟩,(R Z1230 u120 120),(R u107 Z2205 107),Z3525⟩,⟨Z610,Z1424,Z2370,Z3848⟩,⟨Z789,Z1646,(R Z2749 u119 119),Z3958⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R Z3097 u64 64),(R Z4061 u120 120)⟩⟩,⟨⟨Z405,(R u73 Z1277 73),(R u107 Z2252 107),Z3604⟩,⟨Z647,Z1447,(R u128 Z2478 128),Z3881⟩,⟨Z811,Z1746,(R u63 (R u55 Z2821 55) 63),Z3979⟩,⟨(R u18 Z1093 18),Z2013,(R u128 Z3217 128),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4095 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1108 82),Z2025,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u73 (R u65 Z443 65) 73),(R u18 Z1299 18),(R u107 Z2257 107),Z3618⟩,⟨(R u73 Z657 73),(R (R Z1473 u31 31) u61 61),Z2511,Z3901⟩,⟨Z816,(R (R Z1795 u67 67) u97 97),(R u55 Z2860 55),Z3993⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,(R (R Z2088 u9 9) u43 43),Z3352⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z720,Z1515,(R Z2618 u59 59),Z3922⟩,⟨(R u82 Z909 82),Z1866,Z2948,Z4029⟩⟩,⟨⟨⟨Z317,(R Z4146 u120 120),Z317,Z317⟩,Z1199,(R u98 Z2145 98),Z3467⟩,⟨Z581,Z1400,Z2357,Z3794⟩,⟨Z778,Z1545,(R Z2699 u120 120),Z3943⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z3001,Z4047⟩⟩,⟨⟨⟨Z385,(R Z4162 u120 120),Z385,Z385⟩,Z1248,(R (R u107 Z2220 107) u123 123),Z3572⟩,⟨Z615,Z1430,Z2381,Z3860⟩,⟨Z794,(R u128 Z1651 128),Z2776,Z3965⟩,⟨Z1053,(R u55 Z1968 55),(R u128 Z3116 128),Z4067⟩⟩⟩,⟨⟨⟨⟨Z158,Z4105,Z158,Z158⟩,(R u82 Z1115 82),Z2031,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R u73 (R u65 Z450 65) 73),(R u82 Z1316 82),Z2265,Z3633⟩,⟨Z695,(R (R Z1496 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3906⟩,⟨Z820,(R u34 Z1812 34),(R u55 Z2866 55),Z4011⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2096,Z3417⟩,⟨Z529,Z1370,Z2330,Z3741⟩,⟨Z724,Z1528,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z917,Z1881,(R (R Z2961 u123 123) u125 125),Z4033⟩⟩,⟨⟨⟨Z335,Z4150,Z335,Z335⟩,Z1210,(R u98 Z2154 98),Z3493⟩,⟨Z594,Z1406,Z2362,Z3823⟩,⟨Z782,Z1606,(R u55 Z2712 55),Z3949⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z3017,Z4051⟩⟩,⟨⟨⟨Z395,Z4166,Z395,Z395⟩,(R u73 Z1264 73),Z2235,Z3579⟩,⟨Z621,Z1439,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z804,(R u34 (R u1 Z1669 1) 34),(R Z2805 u120 120),Z3971⟩,⟨(R (R Z1074 u69 69) u81 81),Z1988,(R (R Z3198 u61 61) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4109,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1126,Z2042,Z3320⟩,⟨(R (R Z483 u2 2) u9 9),(R u82 Z1328 82),Z2294,Z3641⟩,⟨Z707,Z1501,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z829,(R u98 Z1828 98),Z2922,Z4018⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4137 u120 120),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1182,(R u73 Z2109 73),Z3452⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),Z2335,Z3759⟩,⟨(R (R Z750 u31 31) u47 47),Z1533,Z2647,Z3933⟩,⟨Z950,(R (R Z1901 u69 69) u97 97),Z2969,Z4038⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z4154 u120 120),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1216,(R u98 Z2163 98),Z3500⟩,⟨Z605,Z1415,Z2367,Z3837⟩,⟨Z786,(R (R Z1630 u31 31) u64 64),Z2745,Z3955⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64),Z4057⟩⟩,⟨⟨Z401,(R u73 Z1271 73),Z2242,Z3593⟩,⟨Z633,Z1444,(R u128 Z2473 128),Z3875⟩,⟨Z808,(R u98 Z1739 98),(R u63 (R u55 Z2815 55) 63),Z3976⟩,⟨(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R u128 Z3214 128),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z4113,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u55 Z1136 55),Z2055,Z3333⟩,⟨(R u73 Z489 73),(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3691⟩,⟨Z715,Z1507,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z4024⟩⟩,⟨⟨⟨Z308,Z4141,Z308,Z308⟩,Z1191,(R u34 Z2131 34),Z3462⟩,⟨(R u107 (R u73 Z551 73) 107),Z1394,Z2343,Z3764⟩,⟨(R (R Z774 u95 95) u111 111),Z1538,Z2670,Z3937⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1910 34),Z2994,Z4043⟩⟩,⟨⟨⟨Z377,(R Z4158 u120 120),Z377,Z377⟩,(R Z1231 u120 120),(R u107 Z2211 107),Z3546⟩,⟨Z611,Z1425,Z2374,Z3849⟩,⟨Z790,(R u128 Z1647 128),(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R u128 Z3109 128),Z4062⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u73 Z1280 73),(R u107 Z2253 107),Z3613⟩,⟨Z648,Z1453,(R u128 Z2480 128),Z3895⟩,⟨Z812,(R u107 Z1777 107),(R u63 (R u55 Z2823 55) 63),Z3980⟩,⟨(R u18 Z1094 18),Z2016,(R u128 Z3219 128),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4097,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2026,(R u128 (R u127 Z3294 127) 128)⟩,⟨(R u73 (R u65 Z446 65) 73),(R u18 Z1302 18),(R u107 Z2258 107),Z3619⟩,⟨(R u73 Z663 73),Z1479,Z2525,Z3902⟩,⟨Z817,Z1799,(R u55 Z2862 55),Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4129 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1158,(R u107 Z2091 107),Z3395⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨Z721,Z1516,Z2623,Z3923⟩,⟨(R u82 Z910 82),Z1867,Z2958,(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z318,Z4147,Z318,Z318⟩,Z1200,(R u98 Z2148 98),Z3488⟩,⟨Z588,Z1401,Z2358,Z3813⟩,⟨Z779,Z1548,Z2700,Z3944⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),Z3012,Z4048⟩⟩,⟨⟨⟨Z386,(R Z4163 u120 120),Z386,Z386⟩,(R Z1259 u9 9),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3574⟩,⟨Z616,Z1432,Z2435,Z3861⟩,⟨Z795,(R Z1653 u95 95),Z2787,Z3966⟩,⟨Z1058,(R u55 Z1974 55),Z3117,Z4069⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4106,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1119 82),Z2034,(R u128 (R Z3316 u120 120) 128)⟩,⟨(R u73 (R u65 Z452 65) 73),(R u82 Z1319 82),Z2267,Z3635⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨Z821,(R u34 Z1813 34),(R u55 Z2869 55),Z4013⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2102 107),Z3418⟩,⟨(R u73 Z539 73),Z1375,Z2331,Z3745⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z926,Z1886,(R (R Z2964 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨Z336,Z4151,Z336,Z336⟩,Z1211,(R u98 Z2157 98),Z3495⟩,⟨Z599,Z1407,Z2363,Z3830⟩,⟨Z783,Z1617,Z2732,Z3951⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z3071,Z4053⟩⟩,⟨⟨⟨Z398,Z4167,Z398,Z398⟩,Z1265,Z2236,Z3582⟩,⟨Z622,Z1440,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z805,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2808 55) 63),Z3972⟩,⟨(R u18 Z1077 18),Z1997,(R (R Z3199 u61 61) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4110 u120 120),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1129,Z2044,Z3325⟩,⟨(R (R Z484 u2 2) u9 9),(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨Z709,Z1502,(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2932,Z4019⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,Z1184,(R u34 Z2119 34),Z3456⟩,⟨(R u107 Z545 107),(R (R Z1390 u95 95) u123 123),Z2337,Z3760⟩,⟨Z752,Z1534,Z2652,Z3934⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),Z2990,Z4040⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4155,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1222,(R u107 Z2198 107),Z3505⟩,⟨Z606,Z1421,Z2368,Z3840⟩,⟨Z787,(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64),Z4059⟩⟩,⟨⟨Z403,(R u73 Z1273 73),(R Z2247 u43 43),Z3595⟩,⟨Z634,Z1445,Z2474,Z3876⟩,⟨Z809,(R u98 Z1742 98),(R u63 (R u55 Z2817 55) 63),(R Z3977 u120 120)⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),(R u128 Z3215 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4124,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1139 55),(R Z2063 u120 120),Z3337⟩,⟨(R u73 Z491 73),Z1337,Z2307,Z3697⟩,⟨Z717,Z1509,Z2594,Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z4025⟩⟩,⟨⟨⟨Z309,Z4142,Z309,Z309⟩,Z1192,(R u34 Z2132 34),Z3463⟩,⟨(R u107 (R u73 Z554 73) 107),Z1395,Z2345,Z3765⟩,⟨(R (R Z775 u95 95) u111 111),Z1540,Z2681,Z3938⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1911 34),Z2995,Z4044⟩⟩,⟨⟨⟨Z378,Z4159,Z378,Z378⟩,(R Z1234 u120 120),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3547⟩,⟨Z612,Z1426,Z2375,Z3854⟩,⟨Z791,(R u128 Z1648 128),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨Z1023,(R u98 Z1950 98),(R u128 Z3110 128),Z4063⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1288,(R u107 Z2254 107),Z3614⟩,⟨(R u73 Z650 73),(R (R Z1469 u31 31) u61 61),(R u128 Z2481 128),Z3896⟩,⟨Z813,Z1778,(R u63 (R u55 Z2824 55) 63),Z3983⟩,⟨(R u18 Z1095 18),Z2019,Z3222,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
