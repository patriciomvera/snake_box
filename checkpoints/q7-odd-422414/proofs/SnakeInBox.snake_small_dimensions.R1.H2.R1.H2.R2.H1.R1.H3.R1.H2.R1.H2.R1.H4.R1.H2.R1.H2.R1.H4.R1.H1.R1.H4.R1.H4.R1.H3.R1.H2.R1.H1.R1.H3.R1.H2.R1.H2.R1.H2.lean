import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1515577) (lf 52233044189259) (lf 3260741)) (node (lf 7969714099905612644488) (lf 581699) (lf 827491) (lf 95667980976156)) (node (lf 1482925) (lf 15906513101) (lf 110016824881924623227781164) (lf 126456320278586)) (node (lf 4058562945784431820814) (lf 133055538430163) (lf 66528305946681) (lf 128658296356966))) (node (node (lf 1663147) (lf 136901614182553) (lf 68725987057749) (lf 3244397)) (node (lf 14698373275) (lf 127008023060679) (lf 128108608413863) (lf 12214255651)) (node (lf 7046766631) (lf 114912858267791) (lf 110620845065368920025317422) (lf 117661569302606)) (node (lf 7583703085) (lf 14832803989) (lf 8255332459) (lf 7583703085))) (node (node (lf 13892722831) (lf 103366643826858) (lf 6510338139) (lf 102264245534736)) (node (lf 87971266216078) (lf 15638077641) (lf 108807751488355205353373736) (lf 117659421818926)) (node (lf 10994520702001000833058) (lf 62128917192777) (lf 16174948529) (lf 128657222615126)) (node (lf 102816619602099) (lf 118761685926038) (lf 563017030879117372) (lf 102816619602099))) (node (node (lf 116560313417877) (lf 516155) (lf 123709890896033) (lf 95667712540696)) (node (lf 15100813469) (lf 129207314800843) (lf 130307900334283) (lf 123157516910646)) (node (lf 7315267629) (lf 123709085524113) (lf 2007157) (lf 128657893703776)) (node (lf 12685058197) (lf 123709622509781) (lf 3178789) (lf 12685058197)))) (node (node (node (lf 110511187435657) (lf 8120639543) (lf 4501428942383386017818) (lf 3195211)) (node (lf 1269787) (lf 11953940565911115726914) (lf 1876195) (lf 113260167282716)) (node (lf 1368103) (lf 15906480269) (lf 1067481769849749676) (lf 136351925076026)) (node (lf 96768768688294) (lf 6241820755) (lf 66528238829624) (lf 15436054630))) (node (node (lf 13758505101) (lf 1531963) (lf 123709890978005) (lf 3285391)) (node (lf 121508719730843) (lf 126458200129735) (lf 127558852591782) (lf 14630469667)) (node (lf 12416524455) (lf 114363102445710) (lf 62129722695761) (lf 15369617486)) (node (lf 97318524526737) (lf 48934106587159) (lf 8255266875) (lf 97318524526737))) (node (node (lf 13892968591) (lf 1548349) (lf 6376087631) (lf 119856431841296)) (node (lf 10738647182) (lf 1663051) (lf 136904835915977) (lf 15369355310)) (node (lf 11745468587) (lf 132505178595533) (lf 549502933931933778) (lf 14362312790)) (node (lf 102266796671155) (lf 53332287348821) (lf 1007679) (lf 102266796671155))) (node (node (lf 12282175639) (lf 4228341807) (lf 15101272225) (lf 113259898847256)) (node (lf 88521223381137) (lf 1053962173398221003) (lf 129758144512202) (lf 128655075131446)) (node (lf 12684992683) (lf 8855446076609772716176) (lf 68727597867093) (lf 15033401440)) (node (lf 279253966913945622) (lf 136904298930391) (lf 3326245) (lf 279253966913945622)))) (node (node (node (lf 1269901) (lf 8120639513) (lf 120960977617050) (lf 3318163)) (node (lf 12550643867) (lf 1745101) (lf 1892455) (lf 15369207836)) (node (lf 100617059377319) (lf 61028331806791) (lf 7584211023) (lf 14630469699)) (node (lf 1450033) (lf 7852433429) (lf 136905641107641) (lf 15704490090))) (node (node (lf 112710479126669) (lf 4501284810151336230954) (lf 121510733389981) (lf 3252619)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 62129454243913) (lf 16107044899)) (node (lf 11879653513) (lf 62127843434573) (lf 508967238280806448) (lf 133054732320846)) (node (lf 132503030849681) (lf 423386749323591702) (lf 68727732019261) (lf 132503030849681))) (node (node (lf 6493974569610265067656) (lf 68723570860061) (lf 53332555800609) (lf 126453501706256)) (node (lf 2214830097) (lf 12175328513094859710530) (lf 9150666052578913616040) (lf 133052584837166)) (node (lf 12550791339) (lf 114912858284177) (lf 134706483716307) (lf 126458467762266)) (node (lf 7852204085) (lf 53332287348761) (lf 67077592039486) (lf 7852204085))) (node (node (lf 117659959230615) (lf 4094107697) (lf 63229100089443) (lf 10201374744)) (node (lf 1008894837687255184) (lf 6241787981) (lf 1062978719843958954) (lf 12214829110)) (node (lf 12684992653) (lf 102157552558725185994768402) (lf 136905641320661) (lf 16107044965)) (node (lf 101717107957911) (lf 136903762043033) (lf 3162411) (lf 101717107957911)))) (node (node (node (lf 1400975) (lf 101717107875993) (lf 68725987057755) (lf 3342691)) (node (lf 120409073885339) (lf 1630279) (lf 495453140528185382) (lf 133051376877596)) (node (lf 100067236446375) (lf 4058707078566841466894) (lf 7449960495) (lf 16107044931)) (node (lf 3288719377) (lf 14295916693) (lf 8389615731) (lf 136355683172466))) (node (node (lf 1187983) (lf 103916399648923) (lf 1008927827197329564) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 66528037642313) (lf 100067235512366)) (node (lf 15637749897) (lf 53331750412305) (lf 132507057660081) (lf 123159664394326)) (node (lf 1466419) (lf 119311441748119) (lf 68726792364093) (lf 1466419))) (node (node (lf 5570224147) (lf 103916399665309) (lf 436900847076114464) (lf 136349106503696)) (node (lf 6509830169) (lf 13893214411) (lf 4501501009324950700106) (lf 12214362166)) (node (lf 1053944579064430763) (lf 132506252353741) (lf 134156727894194) (lf 136354072559706)) (node (lf 16443154611) (lf 53332287332377) (lf 16644964576) (lf 16443154611))) (node (node (lf 119307817394327) (lf 34088887451680) (lf 133606435250403) (lf 131951596797976)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 68726792478765) (lf 119859250413626)) (node (lf 61026184060971) (lf 133605361361107) (lf 1117027413064843444) (lf 16643981413)) (node (lf 101167352135846) (lf 8265118743802991411352) (lf 3350935) (lf 101167352135846))))) (node (node (node (node (lf 1543626759) (lf 3825655861) (lf 4501428942933745877066) (lf 3293509)) (node (lf 7969822190145161576596) (lf 614467) (lf 860261) (lf 100066027552796)) (node (lf 1876141) (lf 14027432077) (lf 132507057873101) (lf 128655343566906)) (node (lf 97318524510375) (lf 133055538446547) (lf 66527500640313) (lf 131956831289446))) (node (node (lf 909820593553129612) (lf 833265998702641304) (lf 68725987057741) (lf 3309933)) (node (lf 3394471143134332141588) (lf 127008023109831) (lf 127008828350631) (lf 12482723875)) (node (lf 3825606697) (lf 114363102478534) (lf 1974385) (lf 119860592590926)) (node (lf 3288670225) (lf 16443416725) (lf 8255332443) (lf 3288670225))) (node (node (lf 113811198713999) (lf 103366643826842) (lf 6510338135) (lf 9664225296)) (node (lf 87971266216078) (lf 15638143177) (lf 136905372803303) (lf 119858445107246)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 1085497268139327664) (lf 131955757547606)) (node (lf 133602945179827) (lf 118761685827734) (lf 563013732344234044) (lf 133602945179827))) (node (node (lf 1237015) (lf 516151) (lf 15101304993) (lf 100065759117336)) (node (lf 10805780625) (lf 14698537163) (lf 130307900334251) (lf 12214640694)) (node (lf 7315365933) (lf 132505178546321) (lf 68727597867123) (lf 131956428636256)) (node (lf 16443220149) (lf 136903762043093) (lf 3195173) (lf 16443220149)))) (node (node (node (lf 109962438246537) (lf 66524279136281) (lf 121510733439179) (lf 3244363)) (node (lf 50031738724379) (lf 1679561) (lf 1908965) (lf 117658213859356)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 1080994217999302828) (lf 12483264570)) (node (lf 96768768688270) (lf 6241853525) (lf 66527433523256) (lf 131957099724906))) (node (node (lf 11611119757) (lf 33539064487979) (lf 123709890977997) (lf 3277173)) (node (lf 103914654638221) (lf 1646665) (lf 127008761233574) (lf 15033172003)) (node (lf 11342766217) (lf 113813011087502) (lf 62129722695729) (lf 126457662455886)) (node (lf 132503030849709) (lf 48934106488855) (lf 8255135803) (lf 132503030849709))) (node (node (lf 13892968591) (lf 4094124061) (lf 6376054863) (lf 123154966773776)) (node (lf 10335993998) (lf 50033081294923) (lf 136904835915945) (lf 126455514972206)) (node (lf 129204361732267) (lf 114912858316945) (lf 549502933931933746) (lf 123159932829786)) (node (lf 133053122248883) (lf 66526426882133) (lf 909407) (lf 133053122248883))) (node (node (lf 14429659287) (lf 4228309039) (lf 15101206689) (lf 117657945423896)) (node (lf 123705863938201) (lf 1679437) (lf 129758144512170) (lf 131953610063926)) (node (lf 15906218155) (lf 1728595) (lf 68727597867061) (lf 15436914790)) (node (lf 279253966913847318) (lf 123709622509721) (lf 3162407) (lf 279253966913847318)))) (node (node (node (lf 1400973) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3162467)) (node (lf 14698127515) (lf 1876173) (lf 61029942616163) (lf 126454307012636)) (node (lf 127005338443943) (lf 4058707078566841499718) (lf 7584210991) (lf 15033172035)) (node (lf 3288719405) (lf 14564368595) (lf 16712016089) (lf 133057014022256))) (node (node (lf 918828892453732493) (lf 4501284810151336230938) (lf 123709890928797) (lf 3187075)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 62129454243881) (lf 16241279011)) (node (lf 15637815465) (lf 53331750412361) (lf 508967238012370992) (lf 136353267253326)) (node (lf 132503030833297) (lf 423386749323493398) (lf 68727731888189) (lf 132503030833297))) (node (node (lf 7674566190327676371080) (lf 8389107765) (lf 53332555735073) (lf 128652524994576)) (node (lf 53328528777233) (lf 12175328519691929477186) (lf 1925227) (lf 136351119769646)) (node (lf 129205167055019) (lf 132506252353743) (lf 134706483716275) (lf 128657491050586)) (node (lf 7852236853) (lf 66526426882121) (lf 2040049) (lf 7852236853))) (node (node (lf 1253401) (lf 4094107681) (lf 106993846205060452603936802) (lf 15369175064)) (node (lf 319523) (lf 7315529805) (lf 129207784521898) (lf 12482797626)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 136905641320629) (lf 16108003440)) (node (lf 101717107859607) (lf 123709622493337) (lf 3244331) (lf 101717107859607)))) (node (node (node (lf 1663119) (lf 136901614297257) (lf 53332555816989) (lf 3211625)) (node (lf 1532059) (lf 56630687948871) (lf 495452590436827174) (lf 136349911810076)) (node (lf 126455515512999) (lf 4058707078016750108686) (lf 7449927759) (lf 16241279043)) (node (lf 7583703087) (lf 14832836821) (lf 8389615723) (lf 16241361010))) (node (node (lf 11745239183) (lf 103916399583387) (lf 1008927827197264028) (lf 9663963152)) (node (lf 10805797015) (lf 15638012103) (lf 66528037642281) (lf 102266258800686)) (node (lf 1400875) (lf 62127843434513) (lf 16175145169) (lf 14362124374)) (node (lf 63225878454323) (lf 119311441649815) (lf 563017031416119388) (lf 63225878454323))) (node (node (lf 5570453523) (lf 103916399599773) (lf 436900846807679008) (lf 9664692240)) (node (lf 6509830161) (lf 129207314784459) (lf 4501501009324950700074) (lf 113261912113206)) (node (lf 1417261) (lf 123709085556881) (lf 134156727763122) (lf 14630748250)) (node (lf 12685090997) (lf 66526963769417) (lf 3162371) (lf 12685090997))) (node (node (lf 101715094462601) (lf 34088887386144) (lf 128658297356515) (lf 133051108442136)) (node (lf 1417385) (lf 14832738507) (lf 68727060930637) (lf 123157785346106)) (node (lf 61026184060967) (lf 133605361377491) (lf 2039929) (lf 16644874360)) (node (lf 101167352135830) (lf 9150593986187843141784) (lf 3178821) (lf 101167352135830))))) (node (node (node (node (lf 2617434119) (lf 3825655849) (lf 4501428942933745877018) (lf 3342661)) (node (lf 7969822186296669536392) (lf 680003) (lf 893029) (lf 102265050841116)) (node (lf 1876149) (lf 15906611405) (lf 132507057873069) (lf 131953878499386)) (node (lf 97318524477583) (lf 1744981) (lf 66528238960728) (lf 133056342933606))) (node (node (lf 10537279629) (lf 1116994424628740264) (lf 68725987057693) (lf 3342701)) (node (lf 3394471143134332141580) (lf 117661570236615) (lf 127558852821190) (lf 13825064995)) (node (lf 7046897705) (lf 936862535504150670) (lf 62129856946225) (lf 123159127523406)) (node (lf 7583703081) (lf 9003002018649834406036) (lf 8255332411) (lf 7583703081))) (node (node (lf 1433743) (lf 103366643761306) (lf 6510338127) (lf 113259361976336)) (node (lf 10738679958) (lf 14564270217) (lf 132506789404873) (lf 123156980039726)) (node (lf 10994736881380184383522) (lf 62128917192721) (lf 1990771) (lf 133055269191766)) (node (lf 133603213615283) (lf 118211594469526) (lf 1007727) (lf 133603213615283))) (node (node (lf 47832447000599) (lf 516143) (lf 15101272273) (lf 102264782405656)) (node (lf 15100813465) (lf 15772278987) (lf 130307900137643) (lf 15369420854)) (node (lf 7315234829) (lf 8265082710607389065360) (lf 66528306159669) (lf 133055940280416)) (node (lf 1499191) (lf 119311441764505) (lf 3227941) (lf 1499191)))) (node (node (node (lf 109962438312073) (lf 8120639541) (lf 121510733439131) (lf 3162451)) (node (lf 50031738707987) (lf 1745097) (lf 1941733) (lf 119857237147676)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 7584211051) (lf 13825065027)) (node (lf 96768768655502) (lf 7852466261) (lf 16712114409) (lf 133056611369066))) (node (node (lf 13758603405) (lf 67624059232307) (lf 123709890977949) (lf 3309941)) (node (lf 121506840682637) (lf 5436416071) (lf 1908841) (lf 15435874339)) (node (lf 15637749927) (lf 1712209) (lf 508967238281003088) (lf 128656685744206)) (node (lf 97318524493969) (lf 423386749323591750) (lf 68727732084797) (lf 97318524493969))) (node (node (lf 1187857) (lf 8389107771) (lf 1843297) (lf 9664503824)) (node (lf 1318945) (lf 58829979623499) (lf 8855486620552901755048) (lf 128654538260526)) (node (lf 12550774955) (lf 123709085573321) (lf 549502933931802674) (lf 14630559834)) (node (lf 133053390684339) (lf 53332287348809) (lf 909375) (lf 133053390684339))) (node (node (lf 118209782161559) (lf 4228358201) (lf 1013430876934635680) (lf 119856968712216)) (node (lf 123705863938193) (lf 5436448843) (lf 1062978719843958954) (lf 133053121708086)) (node (lf 12685025453) (lf 63227757764691) (lf 112434528969722038816768052) (lf 15704342629)) (node (lf 279253416822489110) (lf 136903762043081) (lf 3211559) (lf 279253416822489110)))) (node (node (node (lf 1663117) (lf 101717107974297) (lf 120410617757850) (lf 3228003)) (node (lf 12550643867) (lf 1876181) (lf 495453140528414790) (lf 128653330300956)) (node (lf 127005875314855) (lf 3468348217263261270030) (lf 7449960551) (lf 15435874371)) (node (lf 3288719401) (lf 14832804051) (lf 16712016057) (lf 136355548954736))) (node (node (lf 1171471) (lf 4501284810151336165402) (lf 123709890863261) (lf 3219847)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 66527500755017) (lf 16643981347)) (node (lf 12416524425) (lf 62127843434569) (lf 16175177937) (lf 13825441870)) (node (lf 132503030800529) (lf 423386199232135190) (lf 68727329366109) (lf 132503030800529))) (node (node (lf 7674638247921714299016) (lf 8389107757) (lf 436900847076180048) (lf 131951059927056)) (node (lf 6509830173) (lf 120410416455883) (lf 61030211084387) (lf 11677958190)) (node (lf 15772016811) (lf 123709085573265) (lf 133605898215603) (lf 131956025983066)) (node (lf 12416622771) (lf 66526426882073) (lf 2040033) (lf 12416622771))) (node (node (lf 101715094462613) (lf 3825606689) (lf 106994141352965631956762658) (lf 126454038577176)) (node (lf 352291) (lf 7315628109) (lf 1941613) (lf 113262180548666)) (node (lf 15906218125) (lf 120410953392339) (lf 134706483601589) (lf 16241279077)) (node (lf 100617327796375) (lf 123709622395033) (lf 3326251) (lf 100617327796375)))) (node (node (node (lf 1400987) (lf 136901614297241) (lf 68725718605909) (lf 3309929)) (node (lf 1794203) (lf 118211393167559) (lf 128108608643271) (lf 10469998620)) (node (lf 126456052383911) (lf 114912858300615) (lf 7449927727) (lf 16643981379)) (node (lf 62125695688721) (lf 16443449557) (lf 8389615707) (lf 16644014200))) (node (node (lf 13892722831) (lf 102816351084699) (lf 995415378645057692) (lf 95667175669776)) (node (lf 10805797007) (lf 13490512009) (lf 108807456308923179341512744) (lf 11677491246)) (node (lf 58827831877675) (lf 62128917192781) (lf 16175145137) (lf 15369683030)) (node (lf 63225878470707) (lf 118211661586583) (lf 563017031416119356) (lf 63225878470707))) (node (node (lf 117108525703317) (lf 103916332548268) (lf 15101305049) (lf 85772107743256)) (node (lf 10805813401) (lf 14698520779) (lf 4501501009324950503466) (lf 117659958689846)) (node (lf 3288703019) (lf 132505178579089) (lf 1099011914909499570) (lf 15369764960)) (node (lf 12416622741) (lf 66526963769369) (lf 3326211) (lf 12416622741))) (node (node (lf 119307280507017) (lf 34088618950688) (lf 133056343867619) (lf 136349643374616)) (node (lf 1482921) (lf 15906480331) (lf 68727060930605) (lf 12483076154)) (node (lf 4058562945784431853606) (lf 119861130461395) (lf 66528306077785) (lf 1015909)) (node (lf 101167352037526) (lf 9150593986187708924056) (lf 3195205) (lf 101167352037526))))) (node (node (node (node (lf 4765048839) (lf 3825655833) (lf 4501428942933745811482) (lf 3162443)) (node (lf 7969822190145161576584) (lf 811075) (lf 958565) (lf 10469531676)) (node (lf 125356406571176) (lf 14832738445) (lf 130307900154029) (lf 133053390143546)) (node (lf 792729753094504590) (lf 5973385299) (lf 66528238960696) (lf 136354877866086))) (node (node (lf 11611021453) (lf 1116994424494424216) (lf 68725718491165) (lf 3211631)) (node (lf 121506840682651) (lf 126457663258823) (lf 127558852821158) (lf 14362001443)) (node (lf 11879653543) (lf 114363102478478) (lf 62129856716849) (lf 13825253454)) (node (lf 7583703057) (lf 1761367) (lf 8255266907) (lf 7583703057))) (node (node (lf 1695887) (lf 102816283967642) (lf 6376087639) (lf 117657408552976)) (node (lf 10738679950) (lf 15638012041) (lf 132506789404841) (lf 11677769774)) (node (lf 102816082665643) (lf 123709085573325) (lf 63228563054643) (lf 136353804124246)) (node (lf 133603213631667) (lf 1777753) (lf 1007711) (lf 133603213631667))) (node (node (lf 47832446984211) (lf 4228341815) (lf 123709622460577) (lf 10201096216)) (node (lf 15100813457) (lf 15772377291) (lf 129207851638955) (lf 126456051843126)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 68727329415253) (lf 136354475212896)) (node (lf 279253966913945638) (lf 123709622509769) (lf 3309861) (lf 279253966913945638)))) (node (node (node (lf 1171597) (lf 8120639529) (lf 120960977617098) (lf 3342681)) (node (lf 1286299) (lf 1876169) (lf 2007269) (lf 123155772080156)) (node (lf 88859811084653856798556166) (lf 61028331806795) (lf 7584211047) (lf 14362001475)) (node (lf 96218677297294) (lf 7852499029) (lf 16712114361) (lf 136355146301546))) (node (node (lf 95118293082253) (lf 67624059232299) (lf 121510733455517) (lf 3342709)) (node (lf 121508719763613) (lf 5973286983) (lf 66528037642343) (lf 15704342563)) (node (lf 12416589993) (lf 53331750412365) (lf 508967238281003056) (lf 131955220676686)) (node (lf 132503030849705) (lf 3468384250458863616022) (lf 68727732019293) (lf 132503030849705))) (node (node (lf 114910844690577) (lf 68723570860085) (lf 53332555800657) (lf 15369109520)) (node (lf 2214830105) (lf 58829979639883) (lf 9150634525732254580904) (lf 131953073193006)) (node (lf 129205167038635) (lf 132505178595529) (lf 549502383035138098) (lf 15369715802)) (node (lf 3825639475) (lf 66526963769431) (lf 778303) (lf 3825639475))) (node (node (lf 14429905047) (lf 4228259873) (lf 1859683) (lf 123155503644696)) (node (lf 123705863905425) (lf 6241755211) (lf 129758144315562) (lf 136351656640566)) (node (lf 15906250925) (lf 63228026216531) (lf 112434676557187076642734132) (lf 15705350250)) (node (lf 101717107957927) (lf 119311441666201) (lf 3326247) (lf 101717107957927)))) (node (node (node (lf 1269903) (lf 136901614297269) (lf 1810525) (lf 3309923)) (node (lf 14698127515) (lf 125358554317000) (lf 495453140528414758) (lf 131951865233436)) (node (lf 127005875364007) (lf 4058707078566841499662) (lf 7449960527) (lf 15704342595)) (node (lf 62125695688745) (lf 16443416787) (lf 1121530463204868280) (lf 16107143280))) (node (node (lf 43433863553039) (lf 103916399648939) (lf 1008927827197329612) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 66527500754985) (lf 1015843)) (node (lf 15637881001) (lf 62128917192783) (lf 16175177905) (lf 119861129461846)) (node (lf 1080961228892078224) (lf 119311441748167) (lf 68727329366077) (lf 1080961228892078224))) (node (node (lf 7674638256168252850316) (lf 8389107741) (lf 436900847076180000) (lf 133050571571216)) (node (lf 2214797329) (lf 129206509478091) (lf 61030211084363) (lf 102266795671606)) (node (lf 15772115115) (lf 132505178595473) (lf 134156727894226) (lf 133055537627226)) (node (lf 12685058227) (lf 66526963769429) (lf 1974497) (lf 12685058227))) (node (node (lf 101715631349911) (lf 34088887451696) (lf 106994141370980030466244642) (lf 128653061865496)) (node (lf 811043) (lf 7315496973) (lf 68727060930667) (lf 117660227125306)) (node (lf 1433647) (lf 133605092925651) (lf 1103514964915290292) (lf 16242221170)) (node (lf 828762948696850582) (lf 9150593986187843240136) (lf 3211577) (lf 828762948696850582)))) (node (node (node (lf 1663131) (lf 136901614280857) (lf 68725718605853) (lf 3342697)) (node (lf 14698373275) (lf 127007486189767) (lf 128108608643239) (lf 11677319203)) (node (lf 1384489) (lf 114912858300559) (lf 7449731119) (lf 1015875)) (node (lf 3288702993) (lf 16443482325) (lf 8389615675) (lf 3288702993))) (node (node (lf 11745239183) (lf 846779546229620890) (lf 1008927826794610844) (lf 100065222246416)) (node (lf 10805764239) (lf 14564335817) (lf 108807751456828358694338600) (lf 113261375242286)) (node (lf 58827831894059) (lf 53331750395921) (lf 132506789224625) (lf 126458199326806)) (node (lf 63225878437907) (lf 118761685926086) (lf 563017031415988284) (lf 63225878437907))) (node (node (lf 116560313385109) (lf 103915929829532) (lf 15101305041) (lf 10200834072)) (node (lf 10805813393) (lf 15772262603) (lf 4501501008774590709802) (lf 119858981978166)) (node (lf 4094009387) (lf 132506252353737) (lf 133605831098546) (lf 126458870415456)) (node (lf 16443187381) (lf 103971162662587912732344344) (lf 3350935) (lf 16443187381))) (node (node (lf 119309428072601) (lf 32989107322912) (lf 133056612303075) (lf 10201563160)) (node (lf 1876137) (lf 14832771277) (lf 110016382146554406048989228) (lf 15369453626)) (node (lf 4058562945784431853582) (lf 133055269994707) (lf 66528306077753) (lf 1876092)) (node (lf 100617260679318) (lf 1794139) (lf 3227973) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f23cfc37b077d 0xc4a3d0c1a70336 0x1e8e19b8511088a 0x1e9628785110e55) (w 0xc9a3d3c2bf052d 0x14ca3d4c32b056e 0x144c36547ab8f42 0x147436747ad8f06)) (q (w 0x9f23d6c7ad0a1e 0x42c24d47af8332 0x1ece1ee86748f63 0x19e23dac24b04f5) (w 0x1ede3ca876307ba 0x1ee6021834b064d 0x1ece3c387b30ebd 0x90a3ddc1a704f9))) (q (q (w 0x11e425247bd8112 0xfbe1f782968f7f 0x1ae23e0c4af0b09 0x9f23e1c26504c6) (w 0x16ac2e847c58422 0x1f2628785d08f8f 0x1f2e131820903cd 0x103a3e6c109092d)) (q (w 0x4b426847cf85c2 0x1f4e17c87a68fa3 0xd4414b47d58652 0xb6414b47d78696) (w 0x1f6e14c83ac8fb3 0x1f7619587a90551 0x9f23efc153031d 0x92c34b47e18336)))) (q (q (q (w 0x1f961e785888fc7 0x1f9e2d385a90df1 0x1fa613082630dad 0x1fae28685150f05) (w 0x1fb622084430e6d 0x1fb439c84470e95 0x1f563ea832a8fdb 0x454254813703f1)) (q (w 0x1eae25787aa8fdf 0x1fc613282610d75 0x14ca3f9c3cf08b5 0xa8c3a847f58b06) (w 0x39c06447f78e6e 0x1fee03780ca8ff3 0x1ff615d84a1099d 0x15e23ffc24d04ed))) (q (q (w 0x66c0be480183be 0x15ac12785bc9007 0x65c25d852e849f 0xadc15f83c2832f) (w 0x201e257858a900b 0x20260c5801b09dd 0x202e0a581ab0a0a 0x7223dec2490f79)) (q (w 0xb8434a480d83aa 0x129a407c68d0d12 0x1ac0644811822e 0x205603580c49027) (w 0x1ac36e48178d82 0x31a40cc0c500d2 0x11435c481b8096 0x207e02286d4903b))))) (q (q (q (q (w 0x1c2a410c26104f5 0x1be2411c6f90b3a 0x1812412c095012e 0x209e2f482890bbe) (w 0xc8a414c34d052d 0x10ac414482b8546 0xfbe1f283ee9053 0x20b6361804b0e45)) (q (w 0x20be224844b0e6d 0x1c92418c0470e45 0x112c39c4833808e 0xb8c0114835888a) (w 0x110c36248378e4a 0xd1c14b48398d82 0x1b7422386de9077 0x1d74220874e907b))) (q (q (w 0x1da4220875a907f 0x210e0de81ec9083 0x211636e82090e8d 0x1bba423c11703fd) (w 0x212637086dd079e 0x212e37082090ecd 0x26c426c047018d 0x2146025818a909f)) (q (w 0x41a429c5990b7d 0x17ec14448558e7a 0x21663bf810690af 0x177e07c85df0bd1) (w 0x63a2f4c049031d 0x91412081ef002e 0xb8c209485b828e 0x217e02280c690bb)))) (q (q (q (w 0x1224430c48f0ab1 0x10541de832a90c7 0x90c00e824090cb 0x21a600c824690cf) (w 0x32a435c09b018e 0x110c37b486d813e 0x544362486f8df6 0x11c02286be90e3)) (q (w 0x21d602280ca90e7 0x54c27748778136 0x21ee13186e090f3 0x13aa43ec04b0195) (w 0x110c22c487f88f2 0x220e15183289103 0x1b3a442c36f0809 0xc8a443c6cb0986))) (q (q (w 0x1d4a444c3290036 0x1f9e3f387030b56 0x63a445c2e3081d 0x223e010888d822e) (w 0x12419483270552 0x1e141b787509123 0x934125869c9127 0x225e2cc85d0912b)) (q (w 0x1b5244cc151031d 0x1cfa44dc68104ae 0x155a44ec7210a36 0x62a44fc489091e) (w 0x228e02488a182a2 0x229628a850f0f15 0xcac15f82f906d1 0x146436748a78652)))))) (q (q (q (q (q (w 0x143436648a98f16 0x11fa454c8a90a26 0x1b4a455c01f09de 0x1d82456c6c1079e) (w 0x22c636288af8a32 0x1a3c3b4841f0e95 0x5a40b984ee9167 0x1234180850a916b)) (q (w 0xa341488368916f 0x22ee2b185889173 0x9e245ec06503d5 0x4fc11a48bf84ae) (w 0x173c3d748c184a2 0x8ca462c0cd1187 0x12bc29648c7837a 0x312465c4f71193))) (q (q (w 0x233e03588cd81ba 0x234607d81010449 0x20b402088c30c91 0x230e22284410e46) (w 0x1d42469c0af04bd 0x152246ac6df0216 0x13dc2dd48d786d6 0x236e0de854a91b3)) (q (w 0x90a465c5cb1195 0x31a46ec1d503b6 0x11243a548df813e 0x18cc2ed48e18e4a) (w 0x238e104878e8bb7 0x16fa472c25110a5 0x13dc2e048e78ac6 0x23ae2b1854c91d3)))) (q (q (q (w 0x10fa476c20703d5 0x64413d48ef872a 0x81c104867c91e3 0x1e6c23884de91e7) (w 0x1ae247ac7910f12 0x111439848f78412 0x111436d48f98eca 0x111439948fb8dc2)) (q (w 0x11143b448fd8ece 0x27c20848ff8e6a 0x110422287229203 0x82c2c448e191c2) (w 0x24161a782969207 0x13a2483c4170b75 0x122423e490985c2 0x6f412386fa88fb))) (q (q (w 0x7c279490b8372 0x6c279490d803a 0x110c390490f8032 0x82413e49118e4a) (w 0x245612582789227 0x6f40f349178b9e 0x12bc1a2853283cf 0x246e0de854e9233)) (q (w 0x105248ec4f50a61 0x20d4488491f813a 0x248608581809223 0x3e430686330bc1) (w 0x249603181ea9247 0x249e0b4816d0315 0x63a494c1270315 0x235c208492b803a))))) (q (q (q (q (w 0x24be02388fa925b 0x24c637a84450df5 0xc3441984411061 0x110437d483191c2) (w 0x11043a849338df2 0x11043a949358ebe 0x111439549378ec2 0x82447e49398ebe)) (q (w 0x1836319860c9277 0x18cc303493d8bf6 0x24fe2b187348c0f 0x1052414c4291051) (w 0x173c3dd494185c2 0x1b3c0cc86549287 0x251e0bb819b128b 0x104a4a2c7a11289))) (q (q (w 0x1e842984949813a 0x25361bd84149297 0x3124a7c4f70a61 0x4a40fd495188d2) (w 0xa8c19549538236 0x255e215841292ab 0xa5a4acc017064d 0x10ac207495b8856)) (q (w 0x257e257858692bb 0x25860c5801d018d 0xf044b1c39b052d 0xc9a4b2c2ff100a) (w 0xa7419149678096 0x25ae23580c892d3 0x6da4b6c09d0195 0xf9c14b496f8202)))) (q (q (q (w 0x158c2a4497187c2 0x25d607d822692e7 0xa5a4bbc2fb0821 0x10a44ad4979872a) (w 0x25f62b1858692f7 0x31a4bfc10b092d 0x7c208498188c6 0x26161bd8983881e)) (q (w 0x31a4c3c01f081d 0x7c193498988d6 0x12bc297498b9302 0x263e0aa818e931b) (w 0x13624c8c2e70829 0x13dc296499388de 0x20ee1a6883a932b 0x265e1aa80410649))) (q (q (w 0xc8a4ccc04b0655 0x4a408d499b86a6 0x267e4a981fe933b 0x268639484490e9d) (w 0xa2400085db0bf5 0x25fe257897e8bb7 0x1d624d1c1e30af1 0x25fa4d2c7330892)) (q (w 0xd7c14b497f8b96 0x269e01c80c686bf 0x26a636f84490db5 0x26ae33484490cd9) (w 0x7fa4d6c46f0ab1 0x111c39049af838e 0x6024d8c82f0e46 0x112c39449b3833a))))))) (q (q (q (q (q (q (w 0x71c12349b58e7a 0x209e41380f8936f 0x19124dcc33b0a61 0x1b024ddc6470896) (w 0x1cba4dec6bf0896 0x1be24dfc7430896 0x9f24e0c6f7088e 0x173c0f649c38b9e)) (q (w 0x111c36149c58216 0x111c33649c78d82 0x111c3aa49c98cd6 0x39c06349cb8e86) (w 0x78c12f49cd8072 0x11ee244847a939f 0x274639684450ec1 0x274e35f84450d89))) (q (q (w 0x10e621c82910875 0x3224eac01f0655 0xdec1e049d7808e 0x276e1cf855693b3) (w 0x20824eec3790822 0x172413c49df8496 0x278e170832293c3 0x1b2c14d86bf1076)) (q (w 0x279614c86c908f2 0x25124f3c42d0821 0x209a4f4c1910316 0x83c1c882f702ca) (w 0x2942df85c1041a 0x115a051c2790146 0x59620780a5882e 0x157a17bc9770829)))) (q (q (q (w 0x128c23e4391838e 0x27ae22085d092ef 0x176a4f6c5ab1109 0xadc25445db8596) (w 0xc1428449ef8582 0x27c604f82428a13 0x91a4f9c7c30ba1 0x27d604f841509ce)) (q (w 0x27de2888337062d 0x166c28684f709b1 0x27ee15e800c93f3 0x27f61fa83f3052d) (w 0x16221afc35906bd 0x137a4ffc45704e6 0x78c1204a01859e 0xce422d4a0383b2))) (q (q (w 0x12bc1ee858a940b 0x282615183c4940f 0x282e2ce8419080d 0x2562494c929031d) (w 0x147c2e84959803e 0x283e00e84f2941b 0x162a09ac1350015 0x1eb42e84a118422)) (q (w 0x285607180c89427 0x38c063801f0fb9 0x71c2ac4a178082 0x12c41a0852c9433) (w 0x286e04980c68963 0x1674368837b0d85 0xcdc2964a1d8b32 0x10642ce85ba943f))))) (q (q (q (q (w 0xe407180c09443 0x289603183b29447 0x115a513c2490489 0x23c3404a298836) (w 0x28b62ce86d49457 0x129a517c157136d 0x116a518c115098e 0xf7422b4a338666)) (q (w 0x28de20c8456946b 0x1a0251cc3390c79 0x16f420f82490172 0xa6c1d94a3b8b76) (w 0x28fe20c85ba947b 0x1742520c42508ad 0x29163658a438a36 0x1b52523c4190da9))) (q (q (w 0x29265168561147e 0x1742302c6050511 0x3ec2664a4b8b3e 0x7c42cb85d30a16) (w 0x15c41f1855b0782 0x1f043674a4d8522 0x294603783c0949f 0x8445034a53873a)) (q (w 0x14d41f286cf0cc2 0x11c03783270782 0x12bc24a4a078d96 0x295e36787ad14ab) (w 0x25c41df82990bae 0x198252cc6cb0d92 0x281c3624a5b80da 0x294c2ab846f14b2)))) (q (q (q (w 0xa443648a4d0da6 0x165c2e984cc940f 0x29360e4880d01fa 0xda403b807b00a1) (w 0x256400b82230baa 0x5d426682450b2e 0x142c07d816f02e6 0x138c52681c50ba6)) (q (w 0xf8c2ab855b0782 0x28fa529c2910ae2 0x1b542ce856109ea 0x2976237849494b3) (w 0x142c257816b09e6 0x175c36787ad14bf 0xefc14c8a590d8a 0x1b2c14886c9073a))) (q (q (w 0x295e52b86ca94b3 0x26c530c0470195 0x299606c827894c7 0x298c35d8267049a) (w 0xcaa531c20b0daa 0x298c1dd8a67808e 0x298e35c83e50cc2 0x11c193853514ad)) (q (w 0x1162534c3bf0532 0x298c5344a6b865a 0x1b4c52c855708de 0x1b0c50386c914a6) (w 0x29a62eb8a5694c7 0x1b144b883bf0532 0x29642ab846f14c6 0x1b245038a530da6)))))) (q (q (q (q (q (w 0x1742503c6c30522 0x1041b44a538b3a 0x1b14148844d0ba6 0xaa4191832b0baa) (w 0x298e20c845494b3 0x1eb44644a6d8daa 0xcb453648c98d9e 0xaa419188ad14db)) (q (w 0x82c2c54a6f94b2 0x1b144cd88c894e3 0xcb452c86d314de 0x281c4e382a90646) (w 0x232636186cb09ea 0x1b542ce844913e5 0xf14037899b8a36 0x266c3654a078d96))) (q (q (w 0x29be3f885d094b3 0x16ac22486cb0a36 0x296652c81c70d76 0x156a539c5d50d89) (w 0x29ba52cc57114b2 0x16744cd8a75838e 0x146c524855b0daa 0x29a24cdc4f50892)) (q (w 0x1b3a524c55708de 0x175c14886c914be 0x295252fc6bf0a36 0xa6c52f4a778a36) (w 0x29644cd86c50da6 0x1afc1538a070d82 0x232636586c31192 0x1c24cdc46f14ad)))) (q (q (q (w 0x247c4644a0781ca 0xefc17282a69193 0x7c2ce8a3a94b3 0x13d43618a3b802a) (w 0x1b541cf83a30ac2 0x232417384e10aae 0x293e52786ca9193 0x31a52fc29b0625)) (q (w 0x6c0634a79819a 0x944045823294f7 0x29fe196852c94fb 0x165a540c0d908ad) (w 0xcb422a4a83843a 0x2a1e2ea86d2950b 0x1252544ca550da5 0x158451f4a8b8532))) (q (q (w 0x29d44f94a3f8b3a 0x2a362eb8a758f5a 0x1aea547ca4b0d75 0x28c40e44a918482) (w 0x5ac0ab850b020e 0x28ec2794a9388f2 0x1b2414884f51526 0xe7c1d185750ac2)) (q (w 0x11e42ab86d50abe 0xb9415243a39192 0x1b0a2bac4f3094a 0x261c4ee43a38746) (w 0x11e42ab839f0746 0xa9c1df43a39192 0x261e2b085ba9193 0x18f24eec7ad13e5))))) (q (q (q (q (w 0xaa41914a3b8082 0x2a5602383269527 0x110453ac59d14e9 0x2a5c4c3855a952f) (w 0x10642ce850309ea 0x1b241d182970daa 0x2a5e19b8530930f 0x2a2254cc3c708a9)) (q (w 0x64279846f0baa 0xa643d686cb0d9e 0x1b52544c323064e 0x1afc2248a7594ea) (w 0xc044c386c51512 0x1b2414b82fd0a06 0x46c0fc4a9b8746 0x15e407e89f3153b))) (q (q (w 0x2a6c2ad85d51002 0xbf454486bf0892 0x167428187ad0602 0x1b241d182970daa) (w 0x46a4c3c9870d8a 0x1b0a544c1f901fa 0xc1417e8987081e 0x261e36483a3052e)) (q (w 0x129c08a81570391 0x76408385790996 0x11e42ab855f09e6 0xa5c17e8507130e) (w 0x8c21d1c6c90746 0x1aec09d8261049a 0x6e42aa81c709e6 0x93454845078746)))) (q (q (q (w 0x138c2e089878492 0x27742838a3f0ab2 0x13d436a859d0832 0x2a12283c6c50882) (w 0xeb24eec4190882 0x2a4c35f8a3f8536 0x1b042e988ad13ba 0x140c36a829706ee)) (q (w 0xe8c1b586c90a0e 0x141e36284410d96 0x100a548c1c70fe1 0x10642014a9b8882) (w 0x141c16486d50b3a 0x1b141d1836b0882 0x2a7e22183ac8a0f 0xc142098551141d))) (q (q (w 0x1b241bc829705fa 0x283e1d185070d86 0x1b043d6844313e5 0x140c362837b1543) (w 0x141c3618379052e 0x283c54186c90746 0x12b41e88661078e 0xa6c1b58a9f0a5a)) (q (w 0xc0454986bf066e 0x1b3c3d686c505fa 0x1b241bc82970a06 0x141c361837b0d82) (w 0x283e27a86cb0746 0x167c541c09f0d75 0xbf42098a0f153f 0xde414b86d5060a)))))))) (q (q (q (q (q (q (q (w 0x1b241d185070d86 0x287c54986be941f 0x1eb450786d3095e 0xbf428183010d9e) (w 0x1b0c1bd8379052e 0x13d436486c50a0e 0x1754283c6cb0746 0x287e53886b8941f)) (q (w 0xc9c01e87a10a5d 0xfac508866094e3 0x3bc3304aa3878e 0x162c3d08211154b) (w 0xa9c1e14aa78a5e 0x27cc555c06f1553 0x1afc2248aa30f5a 0xdec50e86c314e2))) (q (q (w 0x1b2c36784af0f5a 0x184c31985fa93e7 0xcec29645fb8512 0x11b433080ef0c7a) (w 0x26f451f83c707aa 0x27cc3608a930d7e 0xbf418283010daa 0x141c1d1836b09ea)) (q (w 0x1b4c36784af0f5a 0x2a4a4f9c6cb141e 0xa5c1bb8a1d85ca 0x29c636489f30746) (w 0x107c551c2c90805 0x3ac237868109e6 0xeb41ea866114ee 0x5ac53886bf0536)))) (q (q (q (w 0x11b436a850b0b3a 0xddc4e386c10d9e 0xe4c1ca83790d86 0x1b4c4f986c9052e) (w 0xdac3658507141e 0x1eb42578a7f0746 0x283c36984f50d9e 0x141e28385d70d96)) (q (w 0x115a4f9c12f03f9 0x7bc4064a0f915a 0xcdc22a4a718b2e 0x5ac16484f294ef) (w 0x29fe148850b0806 0x2ab62658115094d 0x2abe2b981c30ab1 0x1b0c558c01d0825))) (q (q (w 0xbf418284f31442 0x15841cb82970daa 0x11e41d184f50d92 0x55c5384a218a0e) (w 0x12b425284a7076e 0x1afc28883370a5a 0xbf4180882b09e6 0x13d4364829706fa)) (q (w 0x141c23c8a210ab2 0x167420c8a7f0746 0xdac36483ff0882 0x1b3c28384790746) (w 0x29c655884f29443 0xde414b82fd060a 0x2884361847914ff 0x1b241d186d50a0e))))) (q (q (q (q (w 0x17fc1444a2194e6 0x5ac26885748bff 0xa94252457581f6 0x12943e884aa9563) (w 0xffc1be83a28fa3 0x6400e80ca9567 0xef414b82fd09e6 0x11e41d186c906ee)) (q (w 0x11e43e88ab3156b 0x2ace51085070d92 0x2acc14885750a15 0x1b2423c87d1156a) (w 0x1b0a2baca210a0e 0xe8c364857514fe 0xc9a2bac50708f2 0xb942798a218032))) (q (q (w 0x12aa559c47914ff 0x41c0e182a50232 0x2ad623c8ab1098e 0x2acc36288ad13b9) (w 0x174c55a86d50bae 0xddc1cb86c30ab2 0x1414281829706f2 0x11e41d186c90aea)) (q (w 0x106454d43a38a0e 0x22420245078b3a 0xcdc54c88c88aeb 0xcdc2208a6293bb) (w 0x64536832694c7 0x29b616b84ef0882 0x2a6622087ad14a5 0x294a54dc41908b1)))) (q (q (q (w 0x1f0c36a8ab58882 0x29b41e383c100de 0x1afa536c7ad0746 0x23241e386cf14c6) (w 0x1b2414b8a6d0daa 0x29b61338a8294c7 0x256435f89d313b9 0xb6c207841705fe)) (q (w 0x113453186c305ee 0x29cc36786c9052e 0x16462c881fa93bb 0x298e19b844308a9) (w 0x1742541c59d1541 0xbdc5368a9f953e 0xa5c2218a830d86 0x1ae436087ad0d92))) (q (q (w 0x2a0e16b8a9294db 0x29ca550c2971076 0x2572536c9dd14da 0x29b436a495d85b6) (w 0x18f406d888094db 0xb5c549832d0696 0x4b42664ab78d82 0x1a454881fa9573)) (q (w 0x298c1e88661043a 0x1eb455b86bf0ba2 0x106436084430d9e 0x27c3f84a638b3a) (w 0x1b2414b82f7156f 0x1b0422187ad153e 0x1b0c364829705ee 0x2774364829714c6)))))) (q (q (q (q (q (w 0x277636a8a7314da 0x174413381570d75 0x1b2414b82d709de 0x1b41fe42678746) (w 0x1ae454583bf078a 0x12bc220859d04ce 0x13a423786c50da6 0xe8c364829705ae)) (q (w 0x298e00e82f684cf 0xb5c27782670d86 0x99e36482970746 0x103a301c6030511) (w 0x105c20c86c305b6 0x274c46483c714ee 0x1b2c36282670d7e 0x1eb436786c9052e))) (q (q (w 0x11bc545426793ba 0xb5c1a384e90646 0x1b2c36784af0f5a 0x157c0ec857894db) (w 0x295c3694a9f8aae 0x1b2454f846f1577 0xf140378a1e957b 0x1b4c2578abd0532)) (q (w 0xfac33086cb0d9e 0x99c53688c9078e 0x1b4c36482970746 0x2a14549426793ba) (w 0x106453b86bf05ae 0x287e3608447115a 0x2a8435f829b0929 0x1eb414b8a1f0d8a)))) (q (q (q (w 0x1b2c36786d3095e 0x1b244ee8a9f08de 0x29da50fc2670d82 0x1b1435f89bd115a) (w 0x105c17f842b1526 0x287c36182db081e 0x1b3c364829704ce 0x33c13c426793ba)) (q (w 0x1b5250fc21113bb 0x2a242bc426784ce 0x29b60e3855b1002 0x125424d81210981) (w 0x13062e982668243 0x13ba51dc0db1475 0x2af61a48a219442 0x1b2414b83a305ae))) (q (q (w 0x28ac40b4abf84ce 0x205e1d380cd01aa 0x1fc24f5c51b13d5 0x1afc4f587c314da) (w 0x1b2c2ce86c5157e 0x99c2eb86c90982 0x298c27742678daa 0x1b2414b82db0746)) (q (w 0xa22133c2670d86 0x1bc52644c1927a 0xf0452c84ef02ae 0x116249ec6c907c6) (w 0x2a443e14a2b81b6 0x271c2e98a74949b 0x156c1d1893d07fe 0x105249ec2670ae2))))) (q (q (q (q (w 0x7420a4a638142 0x29b61f18a5909de 0x13bc20a823d151d 0x1afc14d87a294eb) (w 0x29d4547c2c905c2 0x15c42ad8a4d0daa 0x1eb453686c10886 0x17542e986c50d9e)) (q (w 0x1b2c1d1893d0d86 0x22c203493d84ce 0x29642744a6d8b56 0x2afe1ea85849523) (w 0x2322560c4fb0a59 0x274c4de8ac387c2 0x2b1e0678916958b 0x29a43628a4d13d5))) (q (q (w 0x1b0436586d30536 0x167454649eb8b3a 0x24443980c694d3 0x13bc09d8230951b) (w 0x2bc0ab82449593 0x2b22546c091151a 0x2a3435d824d05ca 0x1afc0dc83a30876)) (q (w 0x35451b443b949a 0x36451b4a8d8d02 0x2a3402e8acb8cc2 0x1b14456843b074a) (w 0xa442ce89eb14d2 0x156c1ff893d04ce 0xe9636a855708de 0x13ac21dc02109d1)))) (q (q (q (w 0x2b3604d80c4951b 0x1fc43e180e500d2 0x2b3c55f8660959f 0x1b3c3d684af0ba2) (w 0x1b2c49e86d30bae 0x2afe36a859d0ac2 0x1982568c5531519 0x23dc10881fb00d2)) (q (w 0x22b456885890402 0xe942b08abf0d8a 0x1b0449e86d30746 0x18f406d8a36874b) (w 0x29a436283fb142e 0x1b541e389eb0d7e 0xe742ab855b08de 0xe9649e8267074a))) (q (q (w 0x1f0a1fdc5531521 0x266c2af49eb80de 0xefc14c8a4907f6 0x99c1d185d707c2) (w 0x11521fdc93d0da6 0xcb4035866107ba 0x29642778019064e 0x1b4c1d188c90782)) (q (w 0x24f61fd86c5127a 0x24f41e383ef1595 0x106413382910d92 0xe961d283fb0d8a) (w 0xfee47b821114b5 0x29d21d2c3a50da9 0x24f6361851b05ce 0x171411e8ac90d75))))))) (q (q (q (q (q (q (w 0x13bc53a84151136 0x1afc3e782e1085e 0x6e436a8a4d127a 0x1b2c13383a30ab6) (w 0x1aea11ec3a50d86 0x17442af859f13ea 0x146c36a83a3127a 0xe943618ab70d96)) (q (w 0xe7c20887cf0d7e 0xe943618267047a 0x1f3c21486c4847b 0xe9636089c70886) (w 0x7400c8989064d 0xe941f08a5909de 0xb8448f43a5958a 0xe9436284410d86))) (q (q (w 0x99c1d1823d158a 0x99e21487ce847b 0xefa1d2ca8f0829 0x11e421d491f8546) (w 0xe8c11e843b90fe 0x24f600b80c8847b 0x84413c4989818a 0x27d614c83189337)) (q (w 0x284250bc20704f9 0x2b3c3308a1187aa 0x175c36986cf095e 0x29663658a498baa) (w 0x16744e385d71425 0x1b0452c86d50d86 0x15de247857694b3 0x20023fec48b0ff9)))) (q (q (q (w 0x123c2bc4801891e 0x133624584cc8af3 0x142a268c48b09a1 0x122c267450b891a) (w 0x268e1cf89a2899f 0x12f20a1c0f50285 0x167c12744bd8906 0xb4e14182d2849f)) (q (w 0x512168c28305a1 0x120c25f414581ea 0x15be243856e897f 0x432243c4870ad9) (w 0x1214280410d81e6 0x13fe24284fe8a03 0xdc21b9c28506e5 0x3d40a04371850a))) (q (q (w 0x43e079810e8283 0x11ca23ac0f708e9 0x3dc23b447381ee 0x11de022898e81ef) (w 0x1ffa2b6c4411415 0x167c46047ff84c2 0x262e023898a9183 0xeca3d5c50f0f55)) (q (w 0xa0c2ed498f8886 0x282e2ce84028bb7 0x28da52dc44508b5 0x143c2964a378882) (w 0x29d6220840494d3 0x3e2000c5dd0001 0x178c07c45dd8bc2 0x178e2f280f88bc3))))) (q (q (q (q (w 0xa2207cc5e701f1 0x180414445e58bfa 0x148631385208513 0x17aa2f3c6330c25) (w 0x18cc2f845eb8c66 0x17f631a86088be3 0x17922f0c6350bc1 0x18c430a45e58c6a)) (q (w 0x178e31885e28c03 0xa222ffc6310bfd 0x184430142898c52 0x17be2fc85ee8c07) (w 0x22fac5f90be9 0xa1c23a40018bf2 0x11ce143847288eb 0x11d207bc28701ed))) (q (q (w 0x120423944758902 0x3de24080f688e7 0x1ff223fc48908fd 0x123c4d145f9825a) (w 0x65e28981968c13 0x27da134c2691181 0x744554611888a 0x185622389ec8c27)) (q (w 0xa5c1bb837914b1 0x1b02313c6c9047a 0x27ac4cf46299492 0x1b2c52687c30c52) (w 0xf4c1e586028c53 0x1afc16b8a208797 0x1b2c3d6851b06b2 0xd1c16b8a9486b3)))) (q (q (q (w 0x1eaa1e9c4490d7e 0x1742318c32d06b6 0xf4c314859d06b2 0xf4e14c832286b3) (w 0x189c1d183590da9 0x175455d43598d86 0xb6c274846f0bae 0xb6c36084e913ca)) (q (w 0x8f41d1835906f6 0x10ea1acc6270522 0x19821acc3590746 0xb3c52f462781ca) (w 0x14b427b86d48c53 0xd643668515095e 0x18a628a86288c67 0x1b3c2ea86330da5))) (q (q (w 0xd4c31486be8c67 0x7c44064629865a 0x16f413885868c6b 0x12bc27b87ab8a5e) (w 0x1b3c36985610ffb 0x175c2ea85570daa 0x169c365851508f6 0x22ae1ac86cd0d86)) (q (w 0xd6436686290c65 0x1b2414b83770d82 0x1e82314c32d0d96 0x2a9c29783d5154a) (w 0x13dc257862908da 0x175436a86cf0da6 0xe4c36089c70bae 0x1b0c455839506ee)))))) (q (q (q (q (q (w 0xd6436686cb0a2a 0x1ff2314c6c9052e 0x1b5436986cf0b36 0x155c2b085710bae) (w 0x1b2414b862906f2 0x1b34365851508f6 0x14542e8462986b2 0x1ff62d385d08c67)) (q (w 0x209a455c2cf0805 0x219a460c4b5096e 0x1ef420249a38c12 0x20824fbc5bf13db) (w 0x4240fe4a49849a 0x126410088f707f6 0x181415882ad0b16 0x6840d285df06fa))) (q (q (w 0x15ac2b4852d0a5e 0x1a7c35e86c70f56 0x1b4c54f84f7095e 0x175c2ea86d50d9e) (w 0x11ec36486c30b4e 0xd6436686cb0a2a 0x296631482eb0522 0x2adc52fc2dd0825)) (q (w 0x6840d280f8951f 0x2a9c2b5852f0796 0x1a7c35e86c70f56 0x2a4616a8a928797) (w 0x2a3c54889bd0ba1 0x1b4c2cd837b0c62 0x175436a8a9f0d9e 0xa4452c842b0bae)))) (q (q (q (w 0x145423d86c90c52 0x18a61ac86cd0d96 0x157a318c39513b5 0x27e24edc559072e) (w 0x145c3fe4a59859e 0x2aee45485d0954f 0x1afa55fc5170ba1 0x27e43674ac5923e)) (q (w 0x260c3614ac98d9a 0x1afc4de844906ee 0xde41bb89c69597 0x10cc44d85c0959f) (w 0x13dc2cd8ad1882e 0x27e436a4ad38daa 0x1eaa56ac6cf0d9a 0x155c5588561095a))) (q (q (w 0x1b4c4548ad508de 0x1b3436a84f70b36 0x27ac2e84ad78d9e 0x1b0c1678ad70782) (w 0x166c2ea88a91306 0x1b3c35f8ad30daa 0x18a436482970bae 0x27e256cc3590d9a)) (q (w 0x2b6e36686cf08de 0xb3c56d82a50fa1 0x1b241bc83770d86 0x175c35f86d50baa) (w 0x2b761ac86cd0c52 0x1b0c1f082cf15ad 0x2b4c56e898315b2 0x18a41ac86cd0d7e))))) (q (q (q (q (w 0x1b3c2ea86c9052e 0x2b4436a4ad78bae 0xcb41aa894a95a3 0x128c05f81fe95b3) (w 0x2b642368323064e 0x157c2378ad50592 0x13dc4548a4d0f86 0x2b7636786cd0daa)) (q (w 0x1b5456fc59b0ba1 0x2b8e12a85de95c3 0x13dc5688add15c1 0x1b3436a859b0d9e) (w 0x2a52568c5d71152 0x155c2378ad50592 0x175c5688465073a 0x2b5604d80c695a3))) (q (q (w 0x2b6c164832708d6 0x29343f889db008e 0x9e2572c6d50bae 0xf2c4c385bd0afe) (w 0x2b6c26d82cd0276 0x1b3c27b846f0aaa 0x33445486cd0b36 0x1e8444d827a859b)) (q (w 0x198407780eb0797 0x1f4414c83ad07aa 0x2b6423680cd059a 0xe4c36186c115ca) (w 0xdac1bc839506ee 0xa5c3148ad715a2 0x175436988a90d92 0xd6436686d509ee)))) (q (q (q (w 0x2b2a166c5d70d9e 0x271a4c3c6cd15a6 0x2b2e1cd8429123e 0x247a568c88b138d) (w 0x261c5658ad107c2 0x175c36782cd159e 0x1b2414b862906b2 0x261e55f86cc859b)) (q (w 0x268c2ad836b1415 0xd6c4a549a3882e 0x1e844dc494b865a 0x252c23680e70c7a) (w 0x29342e682cf1346 0x1b3c27b87f10baa 0xd6436682cd0bae 0xd1c17d8a949297))) (q (q (w 0x220e02388829347 0xd1c4d18add06fa 0xd642eb894b0d7e 0xffc16682910c52) (w 0x19843d087c49297 0x252c2eb8aba9347 0x252e1ac86cd0b4e 0x2cc05b81e100bd)) (q (w 0x27ac49e89508167 0x219a0f0c46906fa 0x7842ad857903c6 0xa442ea87f1149a) (w 0x7864a583ff059a 0x219a49ec46f14b1 0xb4059494b838e 0x1b3445487fc92a3))))))))) (q (q (q (q (q (q (q (q (w 0x175c0f083590ffb 0x26e6108858883c3 0x1b524d6c1b91359 0x10ac54741e183c2) (w 0x22a457086cc951f 0xb340f086c3151e 0x1aea0f0c3590bae 0x9e4340824d0132)) (q (w 0x24c3404359917e 0xd661088359019e 0x220a547c59b1575 0x271c22486bf068e) (w 0xdec4de4acb8d86 0x10ac17c8347081e 0x26f416a8a94959f 0xdec16e840e85ab))) (q (q (w 0x10ac56782d505bb 0x18a416681e11596 0xb36238854883c3 0x20a16ac89b0b7d) (w 0x105c16a462980d2 0x1b0c2d184330daa 0x1b5436885630852 0x1b4c0f086c9052e)) (q (w 0x2b2e47286ba85ab 0x2b12567c46f0a91 0x2b1636189c70892 0xb52568c2cf1415) (w 0x22c20242d58baa 0x2b5e288852c95a7 0x168c4fb81b90a99 0x2b6612b85be93ef)))) (q (q (q (w 0x2b6e2b185a3083e 0x2444e64add8da6 0x2b7434085d10fe2 0x168c35f83670a22) (w 0x78436886d50d9e 0x2b96048884c95c3 0x17405a4ae78fe2 0x9ec10882490cc2)) (q (w 0x24435d40b584fa 0x2d613d80b5049a 0x1ffc100862911ed 0x198402e8ae50d76) (w 0x18f436a80b501ae 0x1a04573846d06aa 0x2b841aa87a115ba 0xb54364829708da))) (q (q (w 0x78436886d50d9e 0x844313405d8da6 0x226c07387a104fe 0x17405ac0cd01c2) (w 0x268a02ec6cf0da6 0x5ac28540eb81d6 0x13a4314c4f30c4f 0x268e10888ba91ef)) (q (w 0x174256ec5a30ba1 0x2b9635f8ae18a22 0xf1c36989a30da9 0xa5c02e83f30cc2) (w 0x1760f086d10d92 0x1b2a573c211100d 0x175c02e4ae9947e 0x13fc301862280bb))))) (q (q (q (q (w 0x28fe1b78a3e8c47 0x2adc53dca7b0825 0x2bae1708412956f 0x1b3c16a80b5156d) (w 0x2ade2b187c0816b 0x17436180b50da5 0x2bb61b583ac816b 0x1b3a05ac5d70169)) (q (w 0x2bc62cc8aef95c2 0x1b542cc8ae50d9d 0x1f4423886ca95cb 0xc74366847f1592) (w 0x2bce0e681f89593 0x1b2416482e11591 0x1b5457289490da2 0x11b40f086d1016a))) (q (q (w 0x2b2602e86c305aa 0x1b42572c3751305 0x2aea578c1e115e2 0x1afc4ac841305c2) (w 0x1664564846b15e2 0x78436882d50daa 0x2b2605a805d0d86 0x2b22578c00b0109)) (q (w 0xd6436a4ac98bae 0xe4c1f986610822 0x17436180b51592 0x1b4c16a86c9052e) (w 0x1b541fd897c80bb 0x2b1436584af0782 0x2d62eb86cf138e 0x27521acc0e51025)))) (q (q (q (w 0x11c06380c9077a 0x38456d868087e7 0x1afc05a86d507e6 0x2d636189c70892) (w 0x31a1f9c2111285 0x25f602383fb813a 0x11ac4eac2e3064d 0x26f44bec04712fa)) (q (w 0x2d636880b515ca 0xe4c4e3888b1379 0x78402e80b507c2 0x1b4c16a86c9052e) (w 0x145c167831280bb 0xb5620f88e4816b 0x13ee27e84fb104d 0xf02445c2e111ed))) (q (q (w 0x175402e48e586d6 0x23de2d18ae080bb 0x3ae07680cd01d5 0x100a4e3c1b90485) (w 0x1b240834ac58b46 0x100c18784549593 0x49425e430f8ba2 0x2b6e1b7830e897b)) (q (w 0x100a57ac06b0781 0x177c3124af786d6 0x2be62ce8aee8c4b 0xefa57dc8170cc1) (w 0x58c27f4afd8702 0x13fa0b1c5bb10a6 0x131425244ff8c42 0x27fc4294aff8542)))))) (q (q (q (q (q (w 0x11624ffc6d50ac6 0x11bc2a54b01819a 0x17fc31081629607 0x1af4363832f02c7) (w 0x205c2b184590a2e 0xf5c1ee86610daa 0x23dc36988ad07b6 0x36457d462195ba)) (q (w 0x1b0447bc457102f 0x1886523862115b6 0x1b5256dc2a10949 0x11e457f4af995f2) (w 0xe8c582ca4515f7 0x2c1e55f86cd0da2 0x13a2584c06b0785 0x146c365847905be))) (q (q (w 0x8f41bb82970ba2 0x2afc36686d10d92 0x2afc3668b05160e 0x18844568af90da2) (w 0x2be623c8a9e85bf 0x1b241d1828d148a 0xc3c1b586210da2 0x1b2a16fc98705be)) (q (w 0x1b445468a4308f2 0xb7e31082df130e 0xb7a187c47909d1 0xc00042df948e) (w 0x1641b940018632 0xccc26083ad0766 0xde411e40038622 0x162202cc6c9052e)))) (q (q (q (w 0x179430d8585097a 0x12f6456845a86e7 0xdc2260c01b0825 0x16e2a5854900b6) (w 0x13a21b8c56306e5 0x104a310c50305b6 0xb4c1894b05812e 0x1b341738b0485a7)) (q (w 0x109434085d10a2e 0xb7c36a84170d86 0xdc41b683ac960b 0x146c1888333065e) (w 0x1af436386d508aa 0x2b8436085d10da6 0x146c1b9436d960a 0x187a1b8c32f0666))) (q (q (w 0x2bb457c43738bbe 0xc461888371070a 0xcbc18885690005 0x1b4c35e86c70d92) (w 0x145c36686d50d82 0x1b2c1b686d115c2 0x162001c2df0a36 0xc22a431185b6)) (q (w 0x10fa001c5d1160a 0xefa1b6c94d012e 0x9342df43718542 0xc58288f68c3f) (w 0x28456586808007 0x158c1738415012e 0xa5c5678afe91ef 0xdac1ba816305d6))))) (q (q (q (q (w 0x1b1c36484d311ee 0x1b0c1eb83db0d7a 0x1b444c385630a46 0xa341b64163948a) (w 0xdec11e82e70516 0x58c4c2898706db 0x1b0c4568b05089a 0x1b54369800305be)) (q (w 0x58e2b188d88007 0x2bba16fc0971299 0x166436a40038006 0x23de173841291b3) (w 0x23643684acb8142 0x55c2794acf8006 0x1aec173847915ff 0x142a582c6d50b3e))) (q (q (w 0x13cc1d1816b0516 0x2b3a583c479061e 0x29c2582c003160a 0xaec2534b0b85ce) (w 0xcdc22d4b0d8956 0x1b342cd86d4961f 0x1b52582c003160a 0xc48086bb0b3e)) (q (w 0x289651280c49623 0x33406f8a3914b5 0x2c14365829b144a 0x10fc04c86c1115a) (w 0x1b3411e828b051a 0x11345888acf0b36 0xc36a859f0d76 0x2c14365829b15da)))) (q (q (q (w 0x1b0a512c8ad0d82 0xc5128a2d945a 0x28e60eb81ca944b 0x2c461238b05848a) (w 0x168435d8acb0d99 0x261400186d10b4a 0xdb43664b13944a 0x2b3c22686d50b36)) (q (w 0x289651280031626 0x28b2567c1c50ab1 0x912001c003144a 0x28b60ab8a25812a) (w 0x2c4e0d2820f0ffd 0x2bda58ac52b0b0d 0x16042df4b178592 0xc2eb86c49633))) (q (q (w 0x1a0444d8a1e9637 0x1a0406883ca943f 0x287c55243cb8c7a 0x1efc3654aa58796) (w 0x83c0d28276963b 0x16fc2b5856909f6 0x3ac5524b1f8b82 0x158c1b789f6954b)) (q (w 0x2c8658d8aee93ef 0x1b24583840b15f1 0x167c56586ba9647 0x1674361859b0d9a) (w 0x2732592cb210daa 0xf2e21683cb013e 0x1aec2ce86c3164a 0x1b1436a8b210b3e))))))) (q (q (q (q (q (q (w 0xe58d86cf0006 0x2bf2198c3311581 0x11b2560c28d0542 0x294c3614aa5954a) (w 0x2c861bf89829637 0xc5a592c1c703f1 0x109422c4b27859e 0x2cae2e980029653)) (q (w 0x10bc14b4aef95de 0x24c4d34b2d8862 0x35406d86810c7a 0xc143134b2f819a) (w 0x50a313c4e909e6 0x23da598c5e30be6 0xcdc22c4b33813a 0x105c59586cf166b))) (q (q (w 0x1b1459786c51666 0xb4c30388569657 0x261c59586c285a7 0x2cbe01a80c69657) (w 0x73259bc119094d 0x2ce60ff81fd03aa 0x27d259dc5d30d9d 0x27d606583c3006a)) (q (w 0x236636888d91655 0x13a23e9c3930fa5 0xf8c14b4b2b8a06 0x132456d4b3d87da) (w 0x129415c8ab095b7 0xe6c17f87a6967f 0x159e2b385488f4f 0x5062ee85f10281)))) (q (q (q (w 0x17c646c85d50005 0x17c436885a315dd 0x23660f185768be3 0x2d06146829100b9) (w 0x221e28d8511110d 0x1742033c0670bb5 0xedc11e45db910e 0x1efc23c82b9167e)) (q (w 0x16462c88558967f 0xdec11e82bb077d 0x13241888b069687 0x2d161b689848623) (w 0xcdc56bc4f715ad 0x2d262fd8474968f 0x2d2e20982c913f1 0x90a5a6c2ff052d))) (q (q (w 0x176c0014b4f838e 0x2cfc52245db8b3a 0x176c4c385f1061a 0x166c55f45db8b3a) (w 0xfb411e89878d9a 0x176c361800306f6 0xc3c5744a458be2 0xe8c02c836b05b6)) (q (w 0x1b32574c6c3047a 0x221c5748b5195be 0x176c1e380030586 0x221e52286c10be2) (w 0x1aec576809f0749 0xf1c3628a430b3e 0x1b2c14d85db0d86 0xc342f88887167e))))) (q (q (q (q (w 0x156a1d2ca450d82 0x2cea2edc573038a 0x1b544c38003074a 0x221e2888b3a874b) (w 0x261e36a800314a6 0x291614c829b1639 0x3da198c33105a5 0xf241984ae98bf6)) (q (w 0x1b2c14d8a77079a 0x1b1c29183370622 0x12b444386d50d7a 0x1b343618b430d82) (w 0xc442d7852c8623 0x12b42e986cf066e 0xc4636a859b110e 0x31a198c02f00a1))) (q (q (w 0x33406a86810132 0xc6401a84590a5b 0x1b044438a45066e 0x1b342cf86bb168a) (w 0xc4436186d50b36 0xe94362898715de 0xc59d80030be2 0x12c458386ca94ef)) (q (w 0x1b1c3d182d30592 0xcdc29186cd0d7a 0x108c21085af110e 0x105c4c286c1148a) (w 0x166c36686c314ee 0x261c57783110daa 0x17c400186c5074a 0x155a169c0031676)))) (q (q (q (w 0x71c54e431186fa 0x12c623c8ada874b 0x17722d7c0cd04f9 0xb4a2f8c0f70bce) (w 0x31a001c0030baa 0x221e02082d381be 0xeb24c3c2a30949 0xae45494a4586de)) (q (w 0xe4c3e74a778646 0x215c30382d0953b 0xd042b385fe8c0f 0x17f4300852108e6) (w 0x100c17682d10c16 0xb462d186bd0d8e 0x20ac176c01b0651 0x1b1453588828acf))) (q (q (w 0xc35f88171426 0x1b542cc85d30d8a 0xb4422c45fd8da2 0xc35f83271476) (w 0x1b54269889706de 0xdbc36a85991546 0x16642e98abb0922 0x28ec06342d18daa)) (q (w 0x101422c8089019a 0x31a2ffc0030d7e 0x3543408601811e 0x17fa305c0cd1476) (w 0x1b542cc82d1065a 0x1eb444b42d186de 0x1b0c2fe86c105a2 0x1b4436a85d30d8a)))))) (q (q (q (q (q (w 0x1afc1708a9485a3 0x28ec29645fd8006 0x182c53585fc8a5b 0x1b542cc82d11576) (w 0x1b1400186bf0ba6 0x78c12142d18da2 0x17fe31986ca8bfb 0x182e146829d15f9)) (q (w 0x1afa42bc39b1539 0x205c53580031106 0x2a8e16b8b2a953b 0x2a7423e8a6b14fd) (w 0x1b1400186bf102e 0xb844ac8412902f 0x22b44ff86d094d7 0xb4436986c5102e))) (q (q (w 0x2a76171882a902f 0x1f42429c56310a5 0x261c441853b0582 0x27fa56dc6c90546) (w 0xc35f8adb115a 0x11fc16886d30d8a 0x17fa168c6d1102e 0xb4436886cd0b42)) (q (w 0x6942ef42d1902e 0x46c0fe45ff8342 0x27fe1648326902f 0x284a56dc29d0479) (w 0x1b1422a832d1566 0x284e00186bf05a2 0x167435d852d0d85 0x1afc22b8a130b3e)))) (q (q (q (w 0x14b636a86c50006 0x18b6301862d090d 0x14b4509ca8f0d99 0xbec4b1452d8daa) (w 0x2ace1708b06951f 0xdb61bd836d0f9d 0x1efc3e882c114fd 0x2bb615186c908f2)) (q (w 0x16743668ab30d85 0x2c1a559c6d50b36 0x1afc5598abb05ca 0x23942024ab38006) (w 0x74c1c6862c91cb 0x2bbe0508a2e8c5b 0xf457ec2e5064d 0x170431685ba960f))) (q (q (w 0x2b6e56d83be8c5b 0x1afc360836d1635 0xdb636a82d10006 0xc8c1708ab50d85) (w 0x185c07b84950532 0xcf431686030a52 0x134c35e86c7065a 0x2c1a58dc3c9079a)) (q (w 0xd2c02c435186a2 0xb8401e8351064e 0x18f454c86c300b3 0x151458d845901b6) (w 0x1afc3d686cb0d9e 0xd14515434b8006 0x167436180590c7a 0x1eb4367836d0696))))) (q (q (q (q (w 0xb4429686d51566 0x284c00186bf0d8a 0x2bb43fe40598daa 0x22b4151879f0d86) (w 0xc35f83c70af6 0x1eb41e7836c8697 0xb4429680590696 0x1eb436a8b510d8a)) (q (w 0x1b14168852d0696 0x115c362405980b2 0xd4616b83228697 0xa5a1a4c3491209) (w 0xddc36483a3157a 0xd3c4b4436d95b6 0x14b61458a828747 0x1b4a3fec2c91415))) (q (q (w 0x8f2482c0590ba6 0x8f6364829706ee 0xfde145829107ed 0xcac4b4c01f018d) (w 0x2a0e27a85429417 0x31a1a5c3c70695 0x33451d8a9992b2 0x1afc1a586c51477)) (q (w 0x1b141e38a850006 0x220c1bb83488697 0x2af63648ab3923e 0x8f256dc29d1111) (w 0x2b6a1b6c36d05ae 0x18ca1a7c36d069e 0x1b2c1a786cd0b36 0x1b5400186bf157a)))) (q (q (q (w 0x1afc51d8456869f 0xdb62bd88ad0006 0xdb251dc06903f5 0xd3c2bd88ad150a) (w 0x16416886c50696 0xbec4bc4059920a 0xd2e0dc854e85a3 0x1a0420b809710b9)) (q (w 0x1b5420c86c3084a 0xc35f86c500b2 0xd3e1c9838080b3 0xdb625282c30fa1) (w 0xa5a482c1270231 0xdbc1d849798602 0x1f6e1b787da950b 0xa8c55ec3ef1611))) (q (q (w 0x9344fb86ba95db 0x1a7c35e86c7163e 0x1a7e30586c10b3a 0x225c41582d71151) (w 0x1afc5a0883b12e2 0x1642eb86c90006 0xc8c16b847e8d8f 0x15143ed828b0fa2)) (q (w 0x27f44dc86608fb7 0x293c36386c10fb6 0x1afc5a0883b078e 0x158c2eb86c90006) (w 0x1b1e02c85d50da6 0x10d402e82ab0d3d 0x1514363846d082e 0xc35f8b411076)))))))) (q (q (q (q (q (q (q (w 0x1b4c2eb86cf0d92 0x1a7e36180590baa 0x1b245a0883b1111 0x1b1e02c80030d7e) (w 0x295c237837d153d 0x2b6c3638299053e 0x20ec34f86d103c2 0x1b2400186bf1682)) (q (w 0x1642ea86d30bae 0x175c36780eb0daa 0x3ae02c85d50da6 0x29ac02c85d71425) (w 0x2d0441d80eb085a 0x1b2400186bf00b2 0x107c2df40eb8daa 0x226c2cc86810d86))) (q (q (w 0x1754369856301d6 0x11f234fc6d500b2 0xc8c313805d053e 0x2aec53582e10856) (w 0x15142cc85d70d3e 0x1afc02c8b411076 0x1a7e36a86c90006 0x222c23789e514ad)) (q (w 0x287c33046c79646 0x1b440f080eb07ea 0x1642ea86d30d3e 0x20ec21e8aa48fb7) (w 0x1b2400186bf1682 0x1a7c36881e10516 0x175436985d70d9e 0x3ae3ed80eb00b2)))) (q (q (q (w 0x29aa4dcc29d0f3d 0x1b245a0883b0d8e 0x175436985d70516 0x1f6c07589b90d82) (w 0x1a7c368805903c2 0x175c55d80030d7e 0xf2c53540eb80b2 0x167436686bb0d86)) (q (w 0x1b3c075859b0b3e 0x1645a0883b0bae 0x1b5436480030d7e 0x1661ea86d28007) (w 0x16fa075c36f1589 0x1a406443cb884a 0x1b1e23784968d3f 0x13ea3edc0410191))) (q (q (w 0x1b024dcc56b0ad2 0x11e43e849e587a2 0x15e4080850a93ef 0x287e02780f09427) (w 0x2743418a290dbd 0x49c0834a29811e 0x63c0c5892703ae 0x1fa40a88245048e)) (q (w 0x10943784a4f8f86 0xce431f80df0d06 0xb8c06386db08b6 0x28a420b84130036) (w 0x92412286d69453 0x28a6514845694af 0x66c35c881d0315 0x20745274a6b8322))))) (q (q (q (q (w 0x1bc2552c6e504ca 0x28a651486df146e 0x219617188650195 0x110c36f86dd013a) (w 0x113449788fb0882 0x13bc29b818a9577 0x2c260528412958b 0x2074023851f0db5)) (q (w 0x2c760aa84ee9637 0x912514cabb1451 0x28c3774b2382a2 0xcdc37585d30de2) (w 0xcb415889590db6 0x16ac20d8a2908b2 0x1b5c3f486df0496 0x23c04d809d0d06))) (q (q (w 0x1b8c35086d90112 0xe430040a39576 0x35431f86830d43 0x1ba2371c0cd01b6) (w 0x2cae27a84f709de 0x295e13d8a4914ad 0x2cee19d8b2b0a61 0x1b7a59fc13b02fd)) (q (w 0x2d0e20b84190826 0x1b6a5a2c2110ddd 0x2c6c023801b1676 0x5c4e6863f0032) (w 0x175c37886eb0336 0x1b8c5a184589637 0x2d0e03586629677 0x6c4978b3b0de1)))) (q (q (q (w 0x11c36d8339002e 0xe431f8b1b0dc2 0x2c6e0a98246925f 0x1702497c92f1039) (w 0xf745a14b2b9656 0x212622686ef1092 0x13ca051c6e30145 0x107c59546e388f2)) (q (w 0x175c37888950dd6 0x1b7c2d580a30dc2 0x7c04e86d70d06 0x28e04d808f003a) (w 0x13ea595c2110ffd 0x253a5a1c4b90976 0x69c13d494f8a1a 0xf44221845a96a3))) (q (q (w 0x8440d3827e96a7 0x55c1234b5584ae 0x1a0c5aa866296af 0x1bc437786eb0c7e) (w 0x175c07380e101ca 0x28c06380cd0baa 0x29ac52b4b55925e 0x21242e986eb0de2)) (q (w 0x1b9452780211452 0x28c06380cd0196 0xc9c5aa86e1125e 0x2d4431f4a4f925e) (w 0x29ae2cf86d694af 0x31c5aa8b010dc1 0x1b7a5acc92f0146 0x28c20b841910ba)))))) (q (q (q (q (q (w 0x33422c8b550dc2 0x1b8449780a3018e 0x293e527832d16aa 0x2aee5aa8abb0dc1) (w 0x293e55d8a4f0de1 0x28a2474c59b11d1 0x31c06680cb1092 0x28c5aa86e1125e)) (q (w 0x1a0c06f8a569093 0x2a9455d8b59084a 0x24bc05180c7019a 0x21242e986eb066e) (w 0x2d543708a4f0db6 0xce459d48498de2 0x37c122863f0042 0x95c12686830dae))) (q (q (w 0x1b6c42482490de2 0x2d543708abb149e 0x212649780a3018e 0x41a497c5190ba1) (w 0x9ea514c25b04b2 0x94c13c4a4f8336 0x6542ee4a57841a 0x10cc14b4aa58326)) (q (w 0x65407c4abb886a 0xb5c3dc4b3b8326 0x2d560eb82468f73 0x1b940834b59848a) (w 0x2d762eb86ea96b7 0x29d20c2c1851209 0x146c36d49058836 0xe741c9855694eb)))) (q (q (q (w 0x2d860d8818a96bf 0x29225b1c1530489 0x14e40c54b658332 0x2d7e23c8b5e96cf) (w 0xdf25b4c1ab0315 0x4740c74b6b8726 0xe6c4ad4b6d9252 0x2dc60d8818c96df)) (q (w 0x31a5b9c113094d 0x2dde0488b7581c2 0x27ea5bcc04b0651 0x4c602980570262) (w 0x18a618784790c51 0x15ce0e285730ab1 0x91a4fdc1130311 0x22c1344b3f967e))) (q (q (w 0x2df6167840696f7 0x63a5bfc5cf04f1 0x11bc26f4b818212 0x2e160d3894e9707) (w 0x14ca5c3c30114fd 0x4fc26f4b89834e 0x2e361a581fe9717 0x2e3e066819113bd)) (q (w 0x9e25c8c09d11c1 0x97a5c9c5cf040e 0x2e5e0b68b9583ae 0x7a25ccc24b1725) (w 0x18c5cdc5cf040e 0x19bc03788fb173b 0x1145c880cb00d6 0x187c47f4b9f9222))))) (q (q (q (q (w 0x156c2088561082e 0x6e40de876506f6 0x1bc47d85c7173e 0x1145c880cb11c2) (w 0x9245c9461f9222 0x1bec4388b9f848a 0x33447d866f0c3e 0x32c063806f00d6)) (q (w 0x1140bb89111722 0xc0c2a083688c3f 0x228c41b89670f52 0x5dc071887105c6) (w 0x2e4a181c09f061a 0x1bec181866f019a 0x91a181c0450c3e 0x2e860c7883783ea))) (q (q (w 0x32c181884910e2 0x1bec0228177013e 0x1b845c9866e8607 0x2e8e066806f00d6) (w 0x2e8c5d2c09b0195 0x1bec02283030fda 0x2e8e5d286fa8607 0x2e8c05d88710489)) (q (w 0x92437d804502ee 0x2b5437d43038606 0xc0e022830310e3 0x105420983951699) (w 0x259c5d1c2b7169b 0x1d74171809d1332 0x150445c461f8c3e 0x155c0ec81c8974b)))) (q (q (q (w 0x745b64ba78abe 0x745c7818a9753 0x11406580c90606 0x11c424d43038d1e) (w 0x32c04783029757 0x1f4c1e14303808a 0x33450b47d38652 0x63c0c8801d018e)) (q (w 0x1ac33785cf031a 0x187c3f6806f0dc2 0x23b25d6c0450606 0x1ac33780630b9e) (w 0x187c3f6806f0dc2 0xc0e5d681090606 0x744cc82a316d9 0x238230fc0c7003e))) (q (q (w 0x2ebe0228bad87f6 0xf141e082b9054d 0x155c0ec855e9763 0x7242af4bb386f6) (w 0x2c425d9c37b1766 0x2e6c3344bb582a2 0x74065806300d6 0x110c2228721031e)) (q (w 0x23e40de80450606 0x1bd404f8bb4976f 0x23841818445176e 0x840c74bb783ca) (w 0x23845db894d0036 0xc0c22184450e42 0x2ee60d38a48976f 0x7aa5ddc84311f1))))))) (q (q (q (q (q (q (w 0xee417b8b3d1276 0x111439087290b9e 0x42447083030886 0x1140658063176e) (w 0x128c23d493b9722 0x24ec5dd8bb30f3e 0x4240f288e10b9e 0x1140658063176e)) (q (w 0x1bd422187211722 0x1a2249dc303088a 0x2ede06680df1732 0xc140b780ad0065) (w 0x13bc0c584130046 0x2edc49d82e702aa 0x19a45d788e10dea 0x2e4402280cb00d6))) (q (q (w 0xc0c22284430e42 0xcc0a88b9e8067 0x114065806b0cd2 0x110c22287211722) (w 0xce5d780cd0606 0x2e4449dc0450ff5 0x1114390803311f6 0x7f2019c3030886)) (q (w 0x1cf45a64baf822e 0x173c4798278969b 0x32c1de8414976f 0x2d3417189990096) (w 0xb8c4cc8967056e 0x2d3601983030886 0x92412682430ded 0x2d3604e8b4c9777)))) (q (q (q (w 0x1a3404d8b8f0df1 0xc0c2208b4d011e 0x324065801d0316 0x2db25c7c0330096) (w 0xca419382a30042 0x2efe2e981b6977b 0x1ac33685cf142d 0x1cdc5c7806f0dbe)) (q (w 0xc0c2218441169a 0x1d5a5e0c191019a 0x3f40e4855f1086 0xa8c1de811d08f6) (w 0x4240aa80211332 0x228c0c6818b0df2 0x18c02585cf1782 0x1cdc5c7806f0dbe))) (q (q (w 0xc0c2208b4d0886 0x2e3c037861f0066 0xcc0258b4d0e6e 0xce18184430882) (w 0x46208ec0471415 0xc0e25284ab025a 0x1ac30fc8310191 0x282e3f682070cda)) (q (w 0x23c37c8b990d19 0x31c035809b0cda 0x19b2461c8c30192 0x1ac4618b4d81b2) (w 0x1d2c3f68a0b0c3e 0x1fb4037861e9187 0x187c46186de8c3f 0x1a3c0678b988c3f))))) (q (q (q (q (w 0x1bc33786e1011e 0x324063887100d6 0x187c22087ed1062 0x20c606889de8c3f) (w 0x250a438c3990105 0x35c4e148c381ae 0xd5c32549c38332 0x277e0cd81990ec6)) (q (w 0x282e063830d1065 0x282e505809d0c3d 0x253447c890b1735 0x23ec337801b0032) (w 0x314031806f00d6 0x282c4888bad1722 0xc14285490b8c3e 0x6f412386f49417))) (q (q (w 0x2e440624b8f8372 0x23e45c78b9a9733 0x19a400d8019129a 0x18c037806b1092) (w 0x187c3908b911732 0x242e48584450886 0x242a5c7c2a30955 0x2454437490b808e)) (q (w 0xc9a5ccc5cf013e 0x187a5d1c32b1746 0xa5a30fc90b07f6 0xa8c181490b8542) (w 0x42c2e58baa975b 0x2f0427987529783 0x2f0601984410d86 0x3f409481cd03f5)))) (q (q (q (w 0x1b7c0e6cb390236 0x1fdc151847d1782 0x741d3832b0532 0x27404d8441003e) (w 0x1514019861f0176 0x1d4c13488409783 0xcc22086c30112 0xf041f1875884d3)) (q (w 0xa5c5348377095e 0x13d429a83010eaa 0x9a4402832d09de 0xe9c4ac832b0fee) (w 0x1a3400f801d107e 0x27404d86f9011e 0x1d5c220861f0176 0x9a604e84411782))) (q (q (w 0x1fde019819b0d89 0x20fe30f80cd1041 0x1a3c42082510fee 0x27404d86fb011e) (w 0x13ba534c2690ec6 0x7c00e8bc18a6a 0x2dec4204bc392b2 0x1bec5348bc30ec2)) (q (w 0x9a4362874b0d1e 0xcc04e808f0136 0x29a6104891684d3 0x14ba5bdc2690195) (w 0x69c50b4bc3895a 0x2f1630f80cd0b9e 0x173c5e3c19b142d 0x2e4a5e5c0cd1793)))))) (q (q (q (q (w 0x2f2c31e80df1136 0x187c0668033178a 0x90c0dc89c49137 0x293c124824d0cca) (w 0xcc44d86610b9e 0x1ac031861f019a 0xda244dc2690196 0x2f1c33f4b9385fe)) (q (w 0x33401985cf0daa 0x9a4065806b0c3e 0x9a43fd88491136 0x192c22086489137) (w 0x19bc220866c978b 0x1b1422086c2979b 0x122c4c3876a979f 0xb8c4aa4bd18912))) (q (q (w 0x1b2c5e586e697a7 0x1fec5e9806b0cea 0x187c44d80cb0066 0x3345cf4bcb84d2) (w 0x2e7c5c58932973f 0x2f3416485c70b96 0x2f4419482f915da 0x24dc23780210c3e)) (q (w 0x9a43fd830305ca 0x24d44aa80330546 0x1b7a44dc89b1796 0x2f3a49ac6e10882) (w 0x24d444d89378066 0x226e13487fb1796 0xa8c4aa87d31411 0x1d8c22087548fa7)))) (q (q (q (w 0x2bb608584989413 0x285a5e5c2a30951 0x173c1ab8bc50332 0x24de49b861f019a) (w 0x92412682451265 0x24dc1938021176e 0x1ac5e685d31082 0x33449a8a0916f6)) (q (w 0x226c13487fb0c3e 0x226e05680229083 0x9a613488651081 0x210616182bb0785) (w 0x1ed2432c1911491 0x1ed630f80cd0b9e 0x84432580e30cdd 0x2e4406549338332))) (q (q (w 0x2e0c5d9493584d2 0xb2403785c70b96 0xcc4e9813f0452 0x2ec20a82e713a2) (w 0x9a447089350c3e 0x19a4222866e926f 0x6f40358b9d13a3 0x24d403788fb11f2)) (w 0x49bc93704d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67959012582317134502898406325194252306),(1,95663820357678),(25,15033819231),(44,9150368735829206351897),(45,836884343074577904961510359124),(46,1013422079767593006),(51,136128068501605072126751667837006543773702),(81,12215083062),(82,995348850271780896),(89,66498742218954119836795020),(90,3948026620171965292614),(117,4243174525901812195402),(123,194621209395299),(124,14905419600110310195234),(134,10846928735012546469894),(135,10847144907794660253702),(142,13893157024),(144,7301964596778011540718563023716422),(152,62871485144761566481203340),(154,109963579097225),(160,247605539200129040543652315170),(161,1342130966160048171),(162,1342130966965354539),(177,37783433413509931254767708),(178,66196437166192362678583328),(194,100067437764751),(203,544997684566941737),(230,8929260061856581927062),(240,1094498417932353582),(243,4243030392569445408806),(286,73450914479689449346547758),(295,563016481123033141),(307,8670983144970466771151),(308,1008924527923675231),(324,14794739153262386675778),(358,4501528034771005661266),(360,1026942225236975816),(361,86321998733454),(362,4612208499212188868637),(366,1094495670428688589),(367,1094495120404332701),(374,114363102486726),(379,120410617782426),(385,1040455772025569454),(391,1094504467595583690),(392,9003105606939157643476),(408,53199119357155448965939336),(420,1085492868750647503),(421,806211411226935378),(423,133055538471123),(424,1058460275534569670),(428,123709487784078),(431,1085492869623087313),(438,74962256293719262833090758),(440,1040450275608510665),(441,13318999609771288756258),(456,1094498968359362743),(465,1085485721589465289),(466,73450729886136926427529384),(485,4612235521360111566877),(489,114363102478407),(503,1026940026482163865),(505,4464621024824554364945),(507,1117015867454570701),(509,14698152078),(540,123160135155868),(541,133606502392039),(569,194620672491619),(570,194621209362531),(571,15772016806),(573,15705358563),(574,16242229475),(575,16242262243),(579,13724918087124272185396),(600,9187573052624927908041),(606,614082943436801837508006887456),(607,13282196222757367775272),(608,120960977158287),(614,1080992019110232232),(615,1117020816129196200),(616,1117024664621220008),(637,20771479616325677961960456857401491490),(639,14610325769466728251436),(640,13429788193594314162220),(643,563003285842837578),(644,1067481769849888940),(645,131957301805228),(656,118478862892864009660907566),(662,8671005660219488985293),(691,1040449725382910150),(694,563003285842771994),(695,13724936103172250435636),(697,1121529913046163637),(698,5719040153687721467986),(699,134706416484532),(700,136355885252788),(712,75264598406563314047271062),(727,88514847244336),(749,1121529911972421813),(750,14315123789751604543522),(751,15089887040847405711394),(752,14499591230488700059682),(753,14647165183078376472610),(754,14499591248083033849922),(755,3187043),(756,113811198918822),(757,3186983),(759,3350823),(760,282282369181081190045405478946),(762,3350827),(764,136355079839911),(765,13097638698481107927106),(766,1103484725191131290),(767,15089945614031377539106),(768,10738704526),(769,14942313105852063088706),(770,15052993570294320398402),(771,262473514573395310948597170242),(772,136355885326525),(773,8929206035155875651785),(774,3187027),(776,508960089509019662),(777,1090000867498418331),(778,4243165518152532975642),(783,15033696351),(784,1085496717980950733),(785,2271899778577775247328590166507564),(786,13466573562360965169186),(787,1080993118353596618),(788,8966198612941531087050),(790,170161456621576387110593497139729249402946),(792,133605831188693),(793,549497985324269630),(794,102266997989527),(847,100616052613262),(848,10738704529),(867,1022377595532795942),(881,1094503917571096746),(975,1094495120471548102),(976,95667176218673),(977,508960089509019718),(978,126457662546031),(979,125359158403281),(980,113813011112078),(981,309521886523477860438885892200),(982,131956831797359),(983,279253966376927249),(984,4058747620858488348719),(985,9150621011629736509529),(986,1008858547293126685),(987,9150666047626010296409),(988,1058459725644292241),(989,508940846511685649),(990,102816283074587),(991,1094503917638443206),(992,544999334170386520),(993,12215238719),(994,544969642993778713),(995,495447642164674619),(996,549501283859152958),(997,66524144877606),(998,752161617890566242),(999,1058466873409683663),(1000,74962256293719262832951494),(1001,8523422700980246069390),(1002,8412692695292820635790),(1003,1026937277300465809),(1004,1026937277166215368),(1005,113810192122001),(1006,1035945575932575886),(1007,1058448728514674830),(1008,508940846511808544),(1009,1080949679992578107),(1010,544999333096513592),(1011,128657491705979),(1012,12483739711),(1013,131956831281259),(1014,123159933796447),(1015,1040440377856114857),(1016,12483674175),(1017,4464548966684452061216),(1018,36574175502948083540893744),(1019,1008868445381189681),(1020,123705125642382),(1021,118209782169742),(1022,7489941095562720534610),(1023,68723436617776),(1024,136355885252793),(1025,4169459590705384341542),(1026,118211527385238),(1027,544997684231733304),(1028,1062978716488294570),(1029,132506923163821),(1030,102266998014131),(1031,7490080713748104462364),(1032,1044962122311065775),(1033,118208238657678),(1034,118208238665881),(1035,8486331036854822174870),(1036,720660613042978870),(1037,113811198836890),(1038,100065155137582),(1039,9597583406),(1040,32989308649504),(1041,119859250683962),(1042,86322065391674),(1043,2028448957264014187371642338213922),(1044,8412728729038447321295),(1045,1040449725382910154),(1046,981863339888590894),(1047,119861129502799),(1048,32438814482449),(1049,123154899664974),(1050,123159664386127),(1051,6899906535768877908119),(1052,1008923975952883758),(1053,1026944424327389391),(1054,981902378725531702),(1055,1008858547360325680),(1056,128107534688406),(1057,4243030392569378160662),(1058,1117010367546572857),(1059,1040432131183337622),(1060,1490998),(1061,1117015865104793657),(1062,13892845722),(1063,13893066912),(1064,113811266068650),(1065,563016481593065532),(1066,963869287847886934),(1067,1058466323519676623),(1068,98967590600828),(1069,6936818046562217615533),(1070,120960977592474),(1071,11745362074),(1072,133606032556210),(1073,16309330098),(1074,97315168149536),(1075,12617998514),(1076,102816283836559),(1077,12550815904),(1078,120409073827982),(1079,1008923976758190138),(1080,65289853522526062886723734),(1081,9597206574),(1082,11745312918),(1083,12550791318),(1084,1062978718233223343),(1085,123157516910655),(1086,113811198787734),(1087,1094504467595583658),(1088,436899747228942368),(1089,127008023118031),(1090,36876480672772091640733722),(1091,113809990828177),(1092,13960339654),(1093,8855495625552529318092),(1094,1040432130981970062),(1095,1040443126635159694),(1096,7896143326083057901743),(1097,8929260079443331440723),(1098,10469482555),(1099,563013182722654270),(1100,102816082608270),(1101,66800604784014498437742734),(1102,1035945575864721494),(1103,16309330130),(1104,102816149790862),(1105,113812004274351),(1106,131957099716711),(1107,72543814295617704243101838),(1108,131957100232815),(1109,36876185524866912287866959),(1110,9150548926544216793134),(1111,1053965465556877359),(1112,1053965469784858720),(1113,1008926173768187997),(1114,129206173802669),(1115,131957301846188),(1116,1080987070167130256),(1117,563016481593032760),(1118,3210012722792375828505),(1119,562984042040131613),(1120,20106703344301110340738612848971055138),(1121,508958988453486609),(1122,725131770567450641),(1123,36876480528639309231087642),(1124,8486475169637500305608),(1125,37783396483988588099002448),(1126,86321998798998),(1127,118208037339289),(1128,136351858475181),(1129,995399433578709153),(1130,8486484158686758821927),(1131,950326599370039394),(1132,134706416484541),(1133,4501528034770401321015),(1134,102816753819802),(1135,120409073909902),(1136,123159933730911),(1137,1117021357562339383),(1138,534855082268661278025188073498),(1139,4612235524110098858044),(1140,563012083009683516),(1141,4612235524110098776114),(1142,279253416017076246),(1143,1008927826727501980),(1144,97310940299296),(1145,136349642858551),(1146,599233709660632296195675996202),(1147,129207382007962),(1148,1089994268951330911),(1149,1008919578443243574),(1150,1117015866715603039),(1151,123159127752799),(1152,120960977617083),(1153,544999332492271641),(1154,4501442453182267760666),(1155,995364245313847404),(1156,1062978719844098255),(1157,8523422700980582056135),(1158,15772434587),(1159,15772434575),(1160,123159665295455),(1161,544969643463671840),(1162,279255616248348701),(1163,427874403951575069),(1164,36574175502955781263065105),(1165,4501523521823851372599),(1166,1067415241476407344),(1167,1040450275608510671),(1168,33249260347934903160397838),(1169,12507342870528068485154),(1170,680077632351952934),(1171,103915594293390),(1172,96218677321870),(1173,96218408771726),(1174,66499000446330310002368610),(1175,549497984720027695),(1176,1008919578711679034),(1177,67705786294999303554736175),(1178,1008924524098469983),(1179,8265109734400014934075),(1180,1035951073422786655),(1181,118209782341786),(1182,8375384821547146109007),(1183,927808051544481870),(1184,1058466323049865370),(1185,508958988453543953),(1186,131953073455153),(1187,131951059410991),(1188,14765744330),(1189,133603280773303),(1190,1094495120404332698),(1191,563012083009585200),(1192,66498742421617752537251992),(1193,8486326530506415726742),(1194,1040449725315760270),(1195,1013430326440575130),(1196,13960339611),(1197,8412728729038447345864),(1198,1058469622188753101),(1199,544999334170386488),(1200,96768768606350),(1201,1026942225639637192),(1202,8412710711340798976150),(1203,114363102478511),(1204,13624410254),(1205,123709085106318),(1206,14698070158),(1207,1080963428250878096),(1208,1026944424662982860),(1209,4612235524110098907218),(1210,1116994424494465176),(1211,133056142303399),(1212,1067478470241165512),(1213,1026944424931451080),(1214,15101288655),(1215,36574175471427834958241839),(1216,123709890445454),(1217,14765744338),(1218,133605428519127),(1219,1044962122311327951),(1220,1310870),(1221,123709890887887),(1222,4464621033075992485936),(1223,436897548205604886),(1224,129207314825370),(1225,8375371309099063795786),(1226,4612194985665601798224),(1227,1013423729169449105),(1228,113813011087535),(1229,544969643799085081),(1230,126456253759655),(1231,1035928531555958934),(1232,125908712800351),(1233,563016481593032729),(1234,1117012568180719711),(1235,10738679953),(1236,981897980679020598),(1237,981897978665754648),(1238,134156726853683),(1239,1094477526070509718),(1240,119861130412127),(1241,34156212967058508257304590),(1242,125908444364895),(1243,1094477526070542490),(1244,20771641895413477735266988153133924386),(1245,963883579619401744),(1246,963883581632667694),(1247,1080981572138434655),(1248,981902378993967162),(1249,427872754080096273),(1250,3800457151388693422102),(1251,103366643630131),(1252,981902376712265752),(1253,1080983771698561119),(1254,15100756113),(1255,134702859387036),(1256,1008919576429977624),(1257,1008919577906372654),(1258,120410483581070),(1259,13892845718),(1260,1094495120471548054),(1261,133605831123122),(1262,279256166004138009),(1263,8265082711149895884847),(1264,67623992098848),(1265,1058466322915647686),(1266,7895990143215137570841),(1267,1013430326775750810),(1268,1080957378722119729),(1269,118209178165311),(1270,463043376393134016744292761661),(1271,127007620407462),(1272,120409141239986),(1273,824256049930616982),(1274,534855082416361340200658010191),(1275,614091710584585833374241325254),(1276,563012083009732682),(1277,1040428282691272873),(1278,1026944424662892697),(1279,114363101986891),(1280,36876296263881448235851818),(1281,134702725243050),(1282,3579091737048439324689),(1283,1013427576117665943),(1285,131957301944492),(1286,549490836887814191),(1287,614082943436801837508812193824),(1288,66527433515033),(1289,9150688574425945243852),(1290,84122707042446),(1291,279253416688222233),(1292,1099011914909311159),(1293,120407261945998),(1294,8671005660219488985288),(1295,8265082694661584421016),(1296,1062978718636040394),(1297,84672664223889),(1298,103366643761309),(1299,102815746965565),(1300,1026924631440031901),(1301,436900847076114449),(1302,129205234262173),(1303,1094503914618151066),(1304,1085494518957400233),(1305,3579091737048439660576),(1306,4464548966684787212313),(1307,563003285842886688),(1308,133053592027315),(1309,101167352135833),(1310,3800452665933491200022),(1311,34760417766588171598618703),(1312,4612122919274195189789),(1313,549495785696911422),(1314,4243174525351855054918),(1315,783679667718283310),(1316,68723436552224),(1317,563010432869580859),(1318,133602676686911),(1319,508940846780244000),(1320,118761685926071),(1321,563010432869818430),(1322,4464621033075656900678),(1323,563016478035976224),(1324,4612194984015730270287),(1325,436897547735916576),(1326,1022377595532795974),(1327,120960977576090),(1328,13892796566),(1329,120410617757883),(1330,436883252742389785),(1331,13893189830),(1332,4464539940241595957277),(1333,837769594638655542),(1334,3468402267055859392541),(1335,837765196390711390),(1336,1058470172011749578),(1337,136900875386926),(1338,927841586246377526),(1339,8486479672687237652682),(1340,10335928353),(1341,120960977207450),(1342,37783433278372801751171101),(1343,129207784571087),(1344,436900847076179993),(1345,1085495067505197165),(1346,4243174525351855054870),(1347,123706736050222),(1348,8486331036855292018862),(1349,896276805966422114),(1350,15839617250),(1351,1026942225639629000),(1352,69521315265630145689002184),(1353,8486466158589753508040),(1354,13960339658),(1355,4169459615997507526704),(1356,114363102134414),(1357,4612122919274396909600),(1358,1040451924875935951),(1359,9150679560628882538706),(1360,581901340111485295569820836040),(1361,1085496717980852429),(1362,14315123789751940145186),(1363,481936843282702398),(1364,8486475169637231820950),(1365,8486475169637231820983),(1366,1121523315976364201),(1367,1121529913046130869),(1368,8560329705974331457736),(1369,73451135912689123112706255),(1370,563010433071145022),(1371,4612231017211802476632),(1372,8855486620552901755047),(1373,1026944424931295389),(1374,1026938926232289433),(1375,549497984720166974),(1376,8929264583050610270409),(1377,69521536631065378811396296),(1378,8892389100502855794830),(1379,427874403951550489),(1380,810743601982406702),(1381,129207382007995),(1382,12550668438),(1383,1099011914909311157),(1384,37782879889577884168896591),(1385,36875705900513246224801821),(1386,12550668430),(1387,4612194984016132833359),(1388,563017031415988253),(1389,118211460325577),(1390,517974436596113470),(1391,563010433742258238),(1392,549501283255050302),(1393,123617277192007761833295906),(1394,120960977658069),(1395,544997684231733273),(1396,282282369181081207639739269186),(1397,1058466873409659034),(1398,4058752127206894788655),(1399,1094503916765667511),(1400,534850550051423518200377278608),(1401,8929061902373466046630),(1402,118761685926041),(1403,7785075489943191248970),(1404,74962366992199753001500882),(1405,8966203116541158547657),(1406,129206576603278),(1407,129207784521915),(1408,725132872629583952),(1409,1022384193407967282),(1410,8929066404873313271962),(1411,129206576603281),(1412,66196141802114401211973664),(1413,129207784669403),(1414,127008761258150),(1415,4169401061505166336032),(1416,1089973926376063130),(1417,563016481458577449),(1418,4464634545524208762929),(1419,7785440296906305273947),(1420,37783433413497285260050489),(1421,1058448728716075162),(1422,129758144315567),(1423,170161456641856318416019719584051129450530),(1424,1089992070801309908),(1425,103366643802266),(1426,1094477526137757862),(1427,33249408066022474269712398),(1428,4612122919273658318877),(1429,563016477834608665),(1430,1026942225773822109),(1431,10738679823),(1432,262473513392659557448776220706),(1433,15772385499),(1434,4169401061505434771488),(1435,8560329705972183711912),(1436,1089973376687325334),(1437,14905419600110645796898),(1438,1121521666105204940),(1439,463043377573797678560181608462),(1440,123709353738286),(1441,20771641885508748347590385332159676450),(1442,1116992766971658265),(1443,4612194984016132972623),(1444,282281160255261593010564563010),(1445,66499000446331959068418146),(1446,981868288160776225),(1447,1094478076094898330),(1448,508940846780121105),(1449,436896997979717657),(1450,851283146058317978),(1451,129205167079578),(1452,102816485294234),(1453,819754099772031030),(1454,123707272855606),(1455,1094503917571219669),(1456,1085463728873414798),(1457,1058449279075868826),(1458,562982392168710161),(1459,8892398111550401233038),(1460,1085463729074946190),(1461,119861331804371),(1462,1035927981598785678),(1463,8412728729038447386824),(1464,1085463728604979342),(1465,1044962122311000233),(1466,123705595478158),(1467,123707608768654),(1468,114363102445743),(1470,36876185524866912287842330),(1471,52230829309984),(1472,96218677100583),(1474,563012083009585169),(1475,1067482319471370445),(1476,508967238012370961),(1477,36876296263881447094837295),(1478,55314481242008778347135058),(1479,1040455773166624934),(1481,8855446083207178027152),(1482,103915862720668),(1483,103915862761628),(1484,554663334184378837822614011933),(1485,427872204525608982),(1487,56523554685133183942844441),(1488,56524034363538295227605134),(1489,8412701699742960402574),(1490,1008923428546551952),(1491,1094498968359354550),(1492,1035927981598662798),(1493,4243246591742992498726),(1494,8523413693780991590574),(1495,1040432681274695830),(1496,1035946125889749142),(1497,8966135553749580988598),(1498,1089973926376104090),(1499,9150269659934127218720),(1500,563012079787966481),(1501,7896008188952144691261),(1502,7933036814229268979854),(1503,1121493625538412688),(1504,1085496716839960746),(1505,1049400842967154736),(1507,4169243414074979778585),(1508,4169392032862683004953),(1509,1044962121573064870),(1512,125908511481958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8449b8b9f1261 0x187c05d88e1082a 0x1ac4e8806f11f6 0x24e249bc269126a) (w 0x55c23f89c50606 0x6e40e581d7048a 0x2ec031803313a6 0xef403788fb0c3e)) (q (w 0x238449b837b126a 0x214c47f493984d2 0x23f620b824911fa 0x3f40ed84cd0b2d) (w 0x23f42e9830304be 0x2bc46c843f0516 0x840a6847f0826 0x24e4123824302ae))) (q (q (w 0x1bc30f80bb0066 0xdd449a83bd0772 0x238449b837b11f2 0x5d401148d984d2) (w 0x6f45cd48fd82d6 0xdec47c88d91262 0x23ec03188e1126e 0x24d403589d100de)) (q (w 0x13dc26e426984d2 0x23860b9850a91b3 0x23e632584450c89 0x92452482451261) (w 0x2f406685cf04f6 0x23e40cc80190c3e 0x23fc01989d30072 0x66c0bf48f984d2)))) (q (q (q (w 0x23fe1e383c291f7 0x23e2402c80515b5 0x20e2134c269008e 0x2d92019c2690066) (w 0x1d24019861f019a 0x20e6221826910de 0x8a47cc94f0e81 0x10fc183817f0276)) (q (w 0x1c420980dd072a 0x172c2e782e314c6 0x32c01989110c3e 0x24c613487ed013e) (w 0xe541bf8a2f11f1 0x24c41718a630826 0x244441c809f0e92 0x67422182690fda))) (q (q (w 0x244402383450066 0x66c3da483984d2 0x71c59f47b58066 0x298c209839506fe) (w 0x27c5e486dd05c6 0x1a2c0cd87b50dee 0x191c07180df0cd6 0x3342e585cf1072)) (q (w 0x9a43f689110c3e 0x2e8a3dac4430066 0x27c39e883985c6 0xdfc1ca841291f3) (w 0x23e4488493194c6 0x1fb43da80350886 0x9343a447b584d2 0x66c3da886f107e))))) (q (q (q (q (w 0x1ed601982690886 0x137241fc24d0ed2 0x189c53848f98592 0x1ed43fb8820926b) (w 0x1fde41f861f019a 0x20ca41fc39506fd 0x1ed41348835906a 0x24e64748768926f)) (q (w 0x24444e2c09f1071 0x21bc49b87b50eba 0x1ed613487ed0fee 0x9a43a184430ec5) (w 0x20e43f647b58f6a 0x110c3ae82691222 0x1fde1348443106a 0x3345cc89331491))) (q (q (w 0x27c43780330c3e 0x9a43f680930d1e 0x110c3b487670fee 0x19aa3f6c7b50ba6) (w 0x1d1c06680e31336 0x95c34547f78ba6 0x1fde3a480df0fee 0x1a2c06e87c50cd5)) (q (w 0x1d1c3a480cd04ae 0x1fdc32381990ba6 0x1ed43f685cf0c3e 0x66413d803304d2) (w 0x173c3f687f70c8e 0x1ed4019861f019a 0x66413d403384d2 0x1d5c2b1875a84d3)))) (q (q (q (w 0x39c46286488c3f 0xaa23dac033088e 0x17543ac47ed8576 0x3944e487b50422) (w 0xca3dac033088e 0x20c44e047f78bae 0x272c0ce80c70136 0x26c402387b50fee)) (q (w 0xd540988996906b 0x7c00888350c92 0x111c0198073018e 0x20d63da89b1008e) (w 0xc9a437c2b90551 0x25a44d8803306aa 0x2ee2462c9b1008e 0x29a44e0491181a2))) (q (q (w 0x1a404d80d1107a 0x175406480c70eb2 0x19244d88033008e 0x111c41a866d118a) (w 0x180434648358f6a 0x26c402387b5106a 0x24444e047b5888e 0x1d6c047809b0d1a)) (q (w 0xd4c1aa89cb0c92 0x20b406389b10066 0x25643da882f088e 0x20bc223882d018e) (w 0x1d6a3dac9b10f6a 0x20b622385cf117e 0x1d62417c5cf117d 0xcc2ea882d0422)))))) (q (q (q (q (q (w 0x38434680cd088e 0x1ed407289c9088e 0x173c3e247b58066 0x13ac17e84f2905b) (w 0x144419d8b8885fb 0x20f619d8532906b 0x1e5c3aa8a370ec5 0x195406d8762918b)) (q (w 0x24ce16d89569223 0x2ad249bc50509d5 0x238412249578a26 0x165a470c2fd09d6) (w 0x41a4cbc2bf0582 0x1bfc08349c18eee 0x272e04f82469393 0x62a4e8c56305a9))) (q (q (w 0x26c12249d3802e 0x29a64e982449413 0xe02538c36f0a99 0x23a259fc40d072a) (w 0x274a5bdc257083e 0x276c4004b838356 0x109442948018ab2 0x2e4619c84589713)) (q (w 0x173c2e68339164d 0x2e6658682a4964f 0x91a5cdc0450f85 0x2e7e0f78b9d8136) (w 0x129a5e2c4790955 0x76c1204bc988f2 0x4bc0948188979b 0x2f4e1ca837c979f)))) (q (q (q (w 0x51e0a389270489 0x17344fa85cf0979 0x1b1419c80cd0b9e 0x18f402386bf01ca) (w 0x31403f80c501c6 0x32c43a8265043a 0x99440e80ca80ff 0x31a03fc26300fe)) (q (w 0x1fc0348077103a 0x2f3203bc26304ca 0x28c03b407f83aa 0x4a40c340a384c6) (w 0xd1439744bd825e 0x106c34e481d8672 0x26c37d4bcd8832 0x2f5e07280c897ab))) (q (q (w 0x1c1438089190c81 0x90413085cd0e12 0x7bc08b8bd717aa 0x249c0c881ab0352) (w 0x1dc130818b031e 0x24660518069043a 0x246225ac4b515d1 0x26c3f84919808a)) (q (w 0x272248cc91900ee 0x1dc13089190136 0x740518219042a 0x1724482407780ee) (w 0x175c0db40a38d0a 0x1754113810113a6 0x1dc0518bd501ce 0x324047801d0112))))) (q (q (q (q (w 0x2ec41b58129002e 0x1be403787f1022e 0x3c2051c09d04c2 0x25644e9804f08d6) (w 0x7403b87f10146 0x1bc00b80c9011e 0x1a6c1ee865c8147 0x1d641ee866c920b)) (q (w 0x28c0c787f09233 0x133a051c017003a 0x173c50244cf9082 0x1fc4051893a9083) (w 0x281613089c88147 0x2ba637d841b0d09 0x2f562ef861908e9 0x8fa051c0a30fd1))) (q (q (w 0x12f411181d503b6 0x2b5e19d8ad6897b 0x12f25ecc1510145 0x2f6404d80450ff6) (w 0x91225ec0770146 0x9945644bd9817a 0x1f0c5cf80a29593 0x17540784b9f897a)) (q (w 0x1dc10d8ac904b6 0x291c4294bdb8f86 0x1b5436186d10d8a 0x214a523c2490da6) (w 0x9945234bdd8832 0x291c070825e948f 0xe45ed822701f6 0x32c06281d5135e)))) (q (q (q (w 0x1dc0ff80a30472 0x291e25e87c300de 0x175411380fb04bd 0x1dc0ff81d501c2) (w 0x2bc26042278f86 0x314523822701e2 0x7fc11c80cb0072 0x1f0c051807700de)) (q (w 0x28c5cf8bd9097a 0x12f43e1806f159a 0x26c3fd42278146 0x1f0c05182270473) (w 0x27c1224227897a 0x1bc00c80ca948f 0x12f43e18227173f 0x1b82051c0a30136))) (q (q (w 0x1d6a113c6c504d6 0x12f65e6868d084a 0x115a49fc93f0e61 0x158c32b4bcd897a) (w 0xf1c2c44bd98cb6 0x31c00c824497b7 0x9ac3604bdf8136 0xdc18c4be18dba)) (q (w 0x2f962e7845697c7 0x2b525f3c29b0dcd 0x24442f4ad59736 0x2fa61a28a9a9737) (w 0x3125f3cbe7131d 0x98c5ad4beb80e2 0x2fbe131868297db 0x1b7a5f8c15309e5))))))) (q (q (q (q (q (q (w 0x98c31f4bf384c6 0xa2c146843c97eb 0x22ce25e88b297ef 0x24e63b089390ec5) (w 0x125a5fcc8e90ea9 0xec0c54bfb895e 0xa5a5ffc15117fb 0x274a1adc35b06c2)) (q (w 0xd86120824702da 0x14ca600c14b126d 0x66c4c64c038a26 0x112456e4c058a3a) (w 0x2b4e2d58ad2980f 0x302622680331501 0xbc44134c0b87a2 0x303e1b7854e981b))) (q (q (w 0x10421b1c363052d 0xae43df4c118132 0x4540e44c138586 0x132e26584a6982b) (w 0x2cda60bc5130ba1 0x20040fd4c1989a2 0x30760fe81c89837 0x307e28184c5052d)) (q (w 0xc9a610c1770605 0x10c1934c2385c2 0xf543324c2586aa 0xb042684c278e12) (w 0xf3c1ea866e9853 0x19f41e887669857 0xf743354c2b9856 0x14fc0c54c2d8e72)))) (q (q (q (w 0xd9a617c2c1099a 0x1d1a618c28d0522 0x2b4a616cc2b185a 0xb3c3c84ad38836) (w 0xefc15d88c89867 0x1d841e88676986b 0x19ec1e88764986f 0x30ee00c81889873)) (q (w 0x32261ec0691311 0x1245de4c3f808a 0x20260aa8808977b 0xca261dcc3b0319) (w 0x62a617c7ed185e 0x31064ac801d0a82 0x263a450c0451141 0xa6c5d54c438536))) (q (q (w 0x311e13186dc988b 0x312620b84111165 0x13ba625c1531405 0xf9c5b743018602) (w 0xa2c14883f896df 0x1ed61d387b487f3 0x1422626c3b916d5 0x122c55c4509891a)) (q (w 0x262e22f898a9573 0x2da2627c4471509 0x12243094c518296 0x29f62ce8a7c8c27) (w 0x307a51fc449147d 0x144441e4c1f891a 0x2a7e44f8a9e907b 0x181a0b1c5a102c5))))) (q (q (q (q (w 0x98c5e346078506 0x23ee13288fa978f 0x2a42629c0d51481 0x121427d4a918516) (w 0x3156223840289f7 0x2d0a62bc5a709bd 0x12144dc4b438906 0x3166132817e9373)) (q (w 0x292a50bc263142d 0x120c4604c5b84c2 0x230628b8c068907 0x2eaa4cac50d1329) (w 0x112c1d64c078a2a 0x317e13287e098bb 0x2912630c44108ad 0xfb43054a45888e))) (q (q (w 0x2cd62228b348c17 0x2802587c445161d 0x11145704a018a2e 0x2a9e2248aa695c3) (w 0x3aa631c0d91335 0x24a461740eb888e 0xa6c19c8be2888f 0x15e42ac4be38886)) (q (w 0x175c382457993b6 0x31961708c24985f 0x1042633c50f14a9 0xa943df4c69882e) (w 0x31b61708ba298d7 0x432637c5cf1481 0xce432d4007800e 0xce43444c718e6a)))) (q (q (q (w 0x85c0fd4c738c72 0x946128885298eb 0xeca63bc1550315 0xa6c3c44c798b9e) (w 0x75c0fd4c7b8e6a 0x31fe2e483ca98fb 0x274a640c0210fb9 0x2c342684c83803a)) (q (w 0x173c51e4c85894e 0x32260108326990f 0x322e3c484af0f39 0x2582646c0450c01) (w 0x155423e4961808a 0x324603480c4991f 0x324e04984c11435 0x12fa64ac0170189))) (q (q (w 0x44029437386e6 0x326603781cc992f 0x1c9263ccc790e71 0x142a64dc64b0676) (w 0x1e6264ec4eb05fa 0x1e3a64fc785095e 0x41a650c781095e 0x2e642554ca38ef6)) (q (w 0x329617287dc9733 0x1d943a58c4f0e71 0x32a614c898e994f 0x32ae3a285630e91) (w 0x7ea656c0630195 0xb1c0064caf8146 0x6342fc8328801b 0x32c603681fa8bf3)))))) (q (q (q (q (q (w 0x1622659c1c71001 0x10d44b84cb58ac2 0x32e61ea8c86996f 0x1dfa65dc4f70a5d) (w 0x32f63bd87770ac6 0x12240834cbf820e 0x330e0e081069983 0x1e4a662c4710a9d)) (q (w 0x502663c7970ac6 0x4ec47c415f82be 0x33260a98a6891f3 0xc9645b84a30649) (w 0x104a665c37b0aad 0x95c4744ccd8132 0x33461738a62999f 0x91c122825b1985))) (q (q (w 0x9640e0823e99a7 0xf1415c896299ab 0x92412049638782 0x335604a8cd499af) (w 0x13aa0cec19d1079 0x321241ecc9d02de 0x45c0fc41338266 0x31a61b58c6899b3)) (q (w 0x330a644c0191911 0x336e0fd81fd022a 0x115a66ec1151731 0x158c2de4cdf879e) (w 0x82c45e4ce189ee 0x338e0378bae917b 0x3302672c5990a95 0x33025e7c07f179e)))) (q (q (q (w 0x2862673c2170436 0x844a645fd8bfa 0x175433e4ce9803a 0x33b62eb867899d7) (w 0x2b62677c98b0065 0x117c0194cf18ac6 0x171c678867c99e7 0x19741bd867b0baa)) (q (w 0xcc4d5867f085a 0x33bc334844b0cd6 0x6c20a4cf5882e 0x26ac67a809d1302) (w 0x17e267ac03319de 0x1dbc0834cf78096 0x8d6130823499f3 0x33ee28e85190f01))) (q (q (w 0x1c0267ec7f10005 0x16944634cff947e 0x1941e88c4e918f 0x16942d087029a03) (w 0x34160de81e89a07 0xcc37d8a350cc9 0x79e13081e6946b 0x41a683c75d020d)) (q (w 0xcc2e84d098ed6 0xbdc4b184109a17 0xb0c3cf496386f6 0xafc3cf42c38576) (w 0xb8c61a4d0d856e 0x2a3c318879f093a 0xbdc4a682c3052e 0x8ca547c37b0822))))) (q (q (q (q (w 0x323c123423384c2 0x298c050815709e6 0x1d842cd8768986b 0x343e1738760991f) (w 0x34462ce859b0e96 0x1f2c24b85611359 0x4ec0be49ad8b0e 0x32cc2c78a189a27)) (q (w 0x345e08588bc9a2b 0x20f268cc3570a85 0x8c229bc4eb0a6e 0x142a0a1c2610286) (w 0x14742e843098612 0x147c28c872c907b 0x34760e3855a9a37 0x2d8268fc0e50065))) (q (q (w 0x146c18c4b61807e 0x4044ba4d218536 0x348e2d5840692eb 0x2a264008a890af1) (w 0xcdc3908a911115 0x1d0a692c743065a 0x2f8428e85d31006 0x200e36e810b02ee)) (q (w 0x18642ef856b0b0d 0x161a5f0c54501ee 0x1a9c39d8be11956 0x269a5f0c7490e8e) (w 0x167c37b8d278136 0x1d2454684f50b76 0x120a694c74108de 0xf5c211845114ae)))) (q (q (q (w 0x3a445f868a88a3 0x30b42288d29019a 0x1d1c353870f0afa 0x11463a485d70e72) (w 0x18642ef856b0b11 0x2f84228889701ee 0x1d1c353873b108a 0x99428e87490fee)) (q (w 0x34a601c80c888a3 0x71c5444d2b80d2 0x16642cf87450dee 0x3346954a898e92) (w 0x34b654485d09a57 0x179c2c2856301ed 0x1142697c5dd0906 0x64c0cc86471a5a))) (q (q (w 0x5dc28e8265032a 0x11463fb849108de 0xc9c2fc84e51a31 0x17e61ab80430316) (w 0x2b3a68cc7f70ba1 0x167c3a286f71896 0x17e444e8d190b32 0x47c0d181070c8e)) (q (w 0x6443a484910e7a 0x15ac2f841a39802 0x332437b45f18ac6 0x2b3e3a48249049a) (w 0x16fc21186230b79 0x17e4323819f0be2 0x1cec38785c5113a 0x64456787490d4e)))))))) (q (q (q (q (q (q (q (w 0x1ce41ed83d70e82 0x188e3a387430bae 0x16fc2e081610be1 0x34b617384f29897) (w 0x167c39b86f702a6 0x1742698c7490b3a 0x1fdc24881a30c46 0x1d0422886c11a62)) (q (w 0x1bda0d1c74308de 0x68c311c2611142 0x1d0c22886c10322 0x12dc107858a8347) (w 0x10843014d338e8e 0x67c2f885849a6b 0x227424985f90c8e 0x1d1c24886a70e76))) (q (q (w 0x1b0469981910e92 0x12d2249c74108a2 0x17ea25ac58b112e 0x158c39080f70666) (w 0x58432385bd0bf2 0x9d4697845b033e 0x108c21084b5041a 0x1c3c69984931896)) (q (w 0x1fdc3a386a70e76 0x2b3c3a485d70e72 0x64422886c11a62 0x68c311846f0e82) (w 0x1d0c0c884510d82 0x9d617087368347 0x17e432380db04f5 0x1d0456785d70e72)))) (q (q (q (w 0x114444e85d088a3 0x68c3fb84911a62 0x11463a0846f0e86 0x191c37b80db1491) (w 0x114429b81b102a6 0x175c39c874108de 0x11460d187430e92 0x346413b85ad0b0d)) (q (w 0x1d243a384b7041e 0x1b0428e81a30e86 0x94c571449388a2 0x211430c8277096b) (w 0x1cec2cc8a8901ee 0x1d24248846f0d4e 0x68e24984510346 0x36c3358d2b0c8d))) (q (q (w 0x9dc13d8c63108a 0x124e2eb87390e8e 0x1b0428e81a30ba1 0x68e3a187f708a2) (w 0x54c228c5371141 0x98413286f70d82 0x68e3a0846f0346 0x1bdc0a9853714d1)) (q (w 0x180225bc249049a 0x354323868b007e 0x2f5a2fcc0cd01b6 0x176440c8069002e) (w 0x84433580cd0a46 0x9dc10488450bf7 0x188e0d1874704f6 0x1bdc544ca2d0d15))))) (q (q (q (q (w 0x9243a4824d04ae 0x2582311c7410c46 0x84433585d901de 0x1b040d3864717c2) (w 0x6440d081a50336 0x68c3a38523095e 0x143c68546238c46 0x14dc0b98a6892c3)) (q (w 0x2b8e0a984eb193a 0x32aa5f0c4f51519 0x1b02625c5611432 0x148c5718d1984ca) (w 0x68c31182610dee 0x11b20d1c46f0e82 0x23a2311c417078e 0xac44034d2b85e2))) (q (q (w 0x15a407c8d2b0c06 0x1a9c39d870f0ad6 0x12bc37b824d0b0e 0x39c01f88de9a57) (w 0x34ac2e888a31362 0x12bc4ca859b0a2a 0x2a4439048df8e92 0x180c4fe8b6b066a)) (q (w 0x155c20b82f108da 0x1eac2b085690b82 0xcb439e873b0e1e 0x19ac07c80ef132a) (w 0x237c1388211041a 0x69c0d081a50c8e 0x1a9c39d852f0322 0x1d1c25785150922)))) (q (q (q (w 0x17643a484f70b36 0x301436040ef8a46 0x11c43a2846f01de 0x68c3a484f70e8e) (w 0x62c47c832681df 0x3345ef48df8086 0x1bdc13b827d0492 0x93424948f98ffe)) (q (w 0x2444d344938e92 0x2b7c3a44a918d16 0x145407787430fee 0x27c1be40ef8346) (w 0x78c2bc4d2b8486 0x71c1c889db1a56 0x98437b8c471432 0x11c43a280ef1a5f))) (q (q (w 0x1d22077c46f0346 0x68e3a1850f1496 0x1d1213ac56d04e9 0x1d242ea8033112e) (w 0x3bc2e987430a1e 0xcc3e487428adb 0x1f2607785d50ba6 0x3ec64e80211869)) (q (w 0x56c64e4d31874a 0x80c102813b0bbe 0x1cdc69886dd1006 0x3dc30c87c90b3a) (w 0x1a9c39d856d0a8a 0x1d2447c82010922 0x68c37b8ae30d82 0x3bc2e985d50066)))))) (q (q (q (q (q (w 0x25820d1c46f0e82 0x175457186f70b3e 0x1d0c0d1819b0d82 0x1d0407787490ba6) (w 0x73c0a141a388de 0x292422988e8839f 0x342a229c94f049a 0x166c287856d8baa)) (q (w 0x3bc2e987430e92 0x108430241a38346 0xcb446f47c98846 0x54453448038e42) (w 0x4440b6885491bf 0x15c40fc88a11a56 0x28640e383911a2a 0x1d0423887450ae6))) (q (q (w 0x99437b86c115c6 0x174c0d18261188e 0x2062077c46f01de 0x19ac0ad8c9d003a) (w 0x84410680cd0bbe 0x1ffc5248b130412 0x11bc353873b0dee 0x3bc23986190e82)) (q (w 0x17543a385d70e86 0x56c0ab8c9c8347 0x1cec107820d0bbe 0x18643a0846f0d4e) (w 0x1d1c2eb80ef08e6 0x5140be415b8baa 0x177c08f8c850212 0x56c13b825304aa)))) (q (q (q (w 0x8a457186c10a26 0x11bc353873b0346 0x18642fa87410e7e 0x175c3a180ef08e6) (w 0x55c50141458baa 0x56e50c81c70af2 0x34d20d1c3db1465 0x2f842de45718846)) (q (w 0x1d0c2898c5a92c3 0x2062519c0330ba6 0x1d1c1048819811e 0x19ac360868b1466) (w 0x33406c85f901aa 0x51439c88f91492 0x4ec0808c9c9467 0x15640dc82310392))) (q (q (w 0x28ce51986f697c3 0x36c06a8a910c8d 0x95c5444a91819a 0x342e13d8a898492) (w 0x1ce45198d2b9522 0x1b020a2c741028a 0x28ce3a18ae30336 0x1b042fc81cf04f1)) (q (w 0x1d0c0cd81a10bfe 0x1cec2ea85d30e72 0x9342cf85f50d4e 0x93c58a8742839f) (w 0x6842ff85f1041a 0x1a9c39d87431626 0x18640a281cf0e8e 0x30ea2fac0ef08e6))))) (q (q (q (q (w 0x9e44228d33822e 0x175c39c85f91a6b 0x64439f86c10bea 0x18640a281cf049a) (w 0x25822fac0ef08e6 0x17d40ca81930be2 0x167c12681cf0e8e 0x1d0423786a70e76)) (q (w 0x51407784730c32 0x9e408b8844839f 0x1b040a98acf0312 0x1d1c5488a57154a) (w 0x28cc2eb85d30e72 0x1a9c39d81cf0dee 0x179c3a0873f08de 0x5140c880ef08e6))) (q (q (w 0x3bc699873e828b 0x17c640c868a839f 0x158c5a445f58cd6 0x14bc15982f1071e) (w 0x13dc4a788e90b7a 0x2f5240cc59b0a1a 0x16f44b0c5630ad6 0x166c27b81a1034a)) (q (w 0x20944e3854c9467 0xbc4302841d0712 0x186423a81630ac6 0x14bc25c84bb0bbe) (w 0x166c28684f7129e 0x17542298738938f 0x1cec387881888a7 0x114c3a3824d01de)))) (q (q (q (w 0xad422d4819828a 0x17fc3e48341132a 0x23a42de827903a2 0x175401987390bf2) (w 0x166c353873b0e1e 0xad60cd86c109ee 0x206415a8a330e8d 0x3bc353873b0e86)) (q (w 0x206637b824d028a 0x82406680d50be1 0x9e22f8c7ff1492 0x1b042fc81cf108a) (w 0x15ac23a85e7154a 0x3bc353873b0ac6 0x21120e7c1910e8e 0x17e413c820119b2))) (q (q (w 0x2d261598584959f 0x166c2de84d50ba1 0x17c40e787f7028a 0x1ce43a38c630cd6) (w 0x93440c85d30bae 0xad413d44d58dee 0x174c39c87431522 0x312c2de45f18baa)) (q (w 0x166c2378277108a 0x13dc26a85f10e8e 0x1cec3a18a33028a 0x17c43a380ef0d4e) (w 0x116a40cc14509aa 0x16fc2b883db1692 0x211469986c11676 0x295c13c8191039e))))))) (q (q (q (q (q (q (w 0x1fdc39c8a9104f6 0x17c43a388190bae 0x1cfc353873b0e1e 0x13540a2859b01de) (w 0xd040928372839f 0x1cec47c894f0a5e 0xdce27b850d0d4e 0x143459a880308b1)) (q (w 0x106466687369007 0x13741648803082e 0x1b043238a690276 0xdcc0c8819b034e) (w 0x1d0c548850d09ee 0x17542e980330e72 0x4ca1b9c59b0af6 0x4ce6998811022e))) (q (q (w 0x1cec38789c70e85 0xdcc3a382290d4e 0x94c12a82570d16 0x51426a81cf0492) (w 0x14f4699480381de 0x3bc39f846f1022 0x271e49786c09033 0x1fdc47c88451032)) (q (w 0x1a2c1b9859b1006 0x924129825504ae 0x3bc0a284d5039e 0xadc1aa82a49007) (w 0x12b420b84a508da 0x16242c38163078e 0x258430c80ed08ea 0x69c0d285ff0c8e)))) (q (q (q (w 0x1a9c39d87430bb2 0xdcc3a3873f08de 0x94c12a82570d16 0x3bc0a284d50492) (w 0x3b60e7880304e2 0x271a1b9c4c716e5 0x64407687f711be 0x13540e782491006)) (q (w 0x43a076c1450b36 0x1f2c0f485eb000a 0x35406c85f4821f 0x3b43a44145819a) (w 0x73e6898c9c81db 0x330c022809b028d 0x204408b859503f2 0x311c1328aad0d82))) (q (q (w 0x3bc39f846f0e7a 0x135607682610dee 0x311c13281330d81 0x3b4077873f08de) (w 0x2e622cac52309aa 0x45c29e853b19ee 0x311c13286c11022 0x3b426a85950e86)) (q (w 0x3b623780ef0e7e 0x17e43a484b704f5 0x2042077c5d50e72 0x50226ac50d1786) (w 0x136c12982550966 0x14342cd827b0a5e 0x5441b0453b89ee 0x1cfc524853a86c3))))) (q (q (q (q (w 0x3bc3a084f709aa 0x175439c87490bf2 0x5dc07686a70e76 0x29242fd827689ab) (w 0x135425b874703ca 0x14ee2918ae30dee 0x143c29d8cbb0e81 0x148c099873f095e)) (q (w 0x13563a484d50e8e 0x57a29dc4530e91 0x9ec26d82050406 0x3b4353873b11f2) (w 0x14ec27b850d0b36 0x1d242fc80ef0e82 0x1b740bb85d50e72 0x15845f08caa81df))) (q (q (w 0x12dc13b453b8dee 0x166c0a084da896f 0x12ec0a0c4f70a1a 0x9dc12982550a5e) (w 0x1d0428684f70ffe 0x3b4353873b096e 0x1d24077874702ee 0x3be26a80ef108a)) (q (w 0x2c940dc854b0e89 0x42410085b703f2 0x3b40be88f904f6 0x1ce40a28a490dee) (w 0x337442a417d83ca 0x15cc68a8d3105c2 0x16642ce87450e6e 0x13a409d814f02fa)))) (q (q (q (w 0x1bdc36084f509d6 0x175439c81451492 0xf6422b417d83ca 0x17dc2b886030426) (w 0x94c12a85e101f2 0x9ec159833d024a 0x1c3c297853111f2 0xcc2bd86a70e76)) (q (w 0x4962ea8739028a 0x1b04289852302fa 0xe3422b414583ca 0x3e42b886030b76) (w 0x1d140ad86f682fb 0x16f2109c5990b3e 0x13d4297838d8afe 0x1b042898277151a))) (q (q (w 0xf660a282130e8e 0x14c225bc0e117bd 0xe2425c84bb181a 0x13d42dd87ab0a92) (w 0x312c0ad8745151a 0x94c12682550dee 0x1a9c39d870f07b2 0x1d1c360851301da)) (q (w 0x51607781450426 0x167c37b8a9104f5 0xf6660b86c08427 0x84e39c82130066) (w 0x129c07d8109039d 0x175410941cf966e 0x1b04289856c8427 0x349424884be8977)))))) (q (q (q (q (q (w 0x1cdc29785310566 0x186c25d859d0b62 0x1cec47c82050bc2 0x1b0428985230d4e) (w 0x175439c857b0dba 0x1d04109825504a6 0xace04c8aea8427 0x12ee2c385b70a5d)) (q (w 0x12b425781cf0e7d 0x1d1c42282770976 0x148c3a081450426 0x51607786c10a26) (w 0x13dc2cd838d04ed 0x30440e3837e839f 0x107439b88251776 0x105c1788603070a))) (q (q (w 0x1bdc3458c4b0b76 0x93412b825501f2 0x65c25c81cf04a6 0x4943a3894f0a5e) (w 0x144c353873b0e1e 0x13dc2cd80ef0d82 0x5f2077c1e5028a 0x80c12a833d0682)) (q (w 0x23e42f8894f040a 0xcc39c86f71522 0x1cec38785d508a6 0x5f627b859b0d4e) (w 0x95c0cbc4b70d15 0x1ffc13b86f70492 0x148c0be88450bb2 0x1d2407786dd028a)))) (q (q (q (w 0x51602487de81df 0x1a2a109c1550bd1 0x106421287370566 0x32ac46d42b3882e) (w 0xe363a4859f0e8a 0x904229c24904ed 0x1d14655854b0372 0xf4611424181da)) (q (w 0xcdc1a287210c8e 0x22413a44bf865a 0x9d616484e7048a 0x71c13d824910cd) (w 0x14f608b821289ab 0x144439f86c10e42 0x15222b6c50f0a26 0x16563a280ed0712))) (q (q (w 0x181429982b10b09 0x13f42ef85951686 0x32ac42985bd05ea 0x1cec38784790e8a) (w 0xac62b687490d4e 0x105c58f82ab1439 0x1c3c29689fd08da 0x1d1c353873d0e76)) (q (w 0xe2c3e042f58baa 0xcd458f89b909f6 0x14bc19682f50e42 0xac439f84af0a66) (w 0x844106866b0ada 0x17543a388451626 0x3bc353873b0e1e 0x2924066824d0b3e))))) (q (q (q (q (w 0xf6217ac7490ffe 0xbd401987390bf2 0xbd63a4859f1492 0x95c12280950d15) (w 0x54c548827b0492 0x5121c5c5130d82 0x21141204145822e 0x1ce42ea8747028a)) (q (w 0x1c8423c81530716 0x144c288873f0d82 0x1d2407785c50a1e 0x15220a2c2f50dee) (w 0x34ac39c4241870e 0x9045a143878e82 0x1c3c13b858904a6 0x9062cc80ed0d4e))) (q (q (w 0x1cdc124841d10a5 0x55c3098cd1048a 0xe1423c874506fe 0x13d4120820d1686) (w 0x1a9c38785310a66 0x51417a86f70e92 0x11e43a38cab0e8a 0x241c236424181de)) (q (w 0x16240668529078e 0x17543a3827d0b0e 0x9cc158438b865a 0x1d2423c87450b32) (w 0x1d24685820f041a 0x32ac120838b108a 0x16641c385d50e8e 0x1d2407784790e8a)))) (q (q (q (w 0x9063a082f50dee 0xac629885b908b1 0x14a413a83d30929 0x3b439d870f0c5a) (w 0xacc1a0833d065a 0x1cda13ac3370e42 0x115c13a859d097e 0xac419b87210566)) (q (w 0x1ce4548827b0492 0x9d62bd85d50066 0x80442287cd1649 0x1d1c25780ed04ee) (w 0x3bc23e854504ea 0x9cc25d42b18e7e 0x9d43a384af0562 0x1cfc077847d0a8a))) (q (q (w 0x9f426a884484e7 0x151413a82730563 0x514120873f08fa 0x3bc3a482f50dee) (w 0x5f409240ef8e82 0x496286874909ee 0x93412b81970ded 0x13dc29781cf0492)) (q (w 0x143429187490bb2 0x3be07781250e8e 0x1444390804318ed 0x1b040d386470322) (w 0x292a092c0ef0336 0x4942ea87490066 0x54c5fe41458e82 0x1b040c881450dee))))))))) (q (q (q (q (q (q (q (q (w 0x3bc0d386470336 0x4943a041458e82 0x3b41c686dc824b 0x161c3a3417d8e8e) (w 0xf7c1578a54832f 0x214c2a487c10712 0x84410685ff0c1e 0x4cc39f84af032e)) (q (w 0x1cec3a28cab02fa 0x66c36080ed0d4e 0x1764226874701de 0x1d24126859f0a46) (w 0x90601f80c6839f 0x15642ee81b9021d 0x1cec2c385610ad6 0x1b7424887490d4e))) (q (q (w 0x9342cf853a821f 0x16f4139c7490dee 0x4cc422810f0a56 0x66c36081a50342) (w 0x167c291874701de 0x1bdc0e78749049a 0x29540038496821f 0x6e42f98142800f)) (q (w 0x15842b585590bc6 0x12bc00341438b3e 0x8342ee85eb000f 0x7940a18197041b) (w 0x68407686a70e76 0x934077819b034a 0x12bc09281cf0e92 0x161a0a1c1450e8e)))) (q (q (q (w 0x12bc0a1884504e6 0x1d04291810f0e7e 0x1bdc09281450e8e 0x50e01f818c821f) (w 0x15ac2f04197822e 0x12bc00385870bda 0x6940a28747024a 0x3b407781a10336)) (q (w 0x1cfc106873b0d4e 0x1a9c39d81e5032e 0x6940d0819101da 0x69c323819b0d82) (w 0x514092874701de 0x4240a140078e92 0x64425780ed092e 0x69c323819b0d82))) (q (q (w 0x1d040be84790e7e 0x49437b8007021e 0x1e07781450e8e 0x32ac2cc8b150b79) (w 0x45c23c88450e8a 0x1d243a3819b0d82 0x43c5fd873e821f 0x29a40c482490212)) (q (w 0x3b40038ae302a6 0x66c36081910a46 0x5143a3874101de 0x243c63b4007824a) (w 0x94c126815e821f 0x166c27b82b509b6 0x3b4353873b0e92 0x143407781a50336))))) (q (q (q (q (w 0x15ac2de4125800e 0x13dc2cd814104a6 0x68407686a70e76 0x506077819b034a) (w 0x1c8425c83351329 0x17fc1c78c250c0a 0x17042de82c905de 0x1cec38789f9049e)) (q (w 0x66c36080ed0d4e 0x1d1c07781a70c8e 0x93400384f70b52 0x1d2409285230bb2) (w 0x4940a0874681df 0x2c92003c0ef000e 0x3be1008845022e 0x2142003c0070e91))) (q (q (w 0x142c546412582aa 0x50e1738c348283 0x1c3a185d30925 0x1bdc54882b0828b) (w 0x175c39c85d3028a 0x219a0afc0070e86 0x9ec2a582490372 0x174c3a38cab01da)) (q (w 0x1d240af87450b32 0x1ce40a286f71522 0x51600387430bae 0x57e0c881250e81) (w 0x57c28a8d350e7d 0x1bdc12681910ba6 0x175c39c85f90e92 0x21120afc0070e86)))) (q (q (q (w 0x215413c8acf0386 0x1d0423c8c0106e6 0x57c390889d0a2e 0x1d2437b824d0ba6) (w 0x1d0c2eb87390bf2 0xcb4541415f800e 0x160c2bf845b0b7a 0x30ec0848497095a)) (q (w 0x9e44228d330e7e 0x1d1c3fb80ed02be 0x167c0a281910ba6 0x17e43a486f7049a) (w 0x1c3a185d70e72 0x48c0b0892282bf 0x295c13c85bd00b6 0x32ac42984190842))) (q (q (w 0x1cec2fc815f0e8a 0x175c39c80ed0d4e 0x167c0a285d30e8e 0x1d0c3a486f7049a) (w 0xd5c53f415f800e 0x1d0439f872108f2 0x191c28c851d0a3e 0x1d0c0b0c6c10332)) (q (w 0x2c6422b417d800e 0x68c2ef87c9032f 0x17420d0ca5704f2 0x1bdc2cf87f702fa) (w 0x1d0c0a2815f0e92 0x1834552417d800e 0x10842a5805b0376 0x1d1465588530832)))))) (q (q (q (q (q (w 0x9340af86c102fa 0x1a9c39d86f70b3e 0x1d242eb873901da 0x1c3a185d30e8e) (w 0x11e4087405b828a 0x6443a08125113a 0x3bc13c415f828a 0x174c0af85150e7e)) (q (w 0x175c39c805b1522 0x237a077c0070e86 0x1d0c0b080ef0492 0x16c0a28191000e) (w 0x5140c888a081df 0x65c13c415f80b6 0x684159872082c3 0x1a9c39d870f02c2))) (q (q (w 0x174c3a387490fee 0x175c39c805b1522 0x13ca0bec0070e86 0x334417382470aaa) (w 0x5f42ce87370142 0x16c3a4874102ae 0x57c3608193032a 0x26442e417d828a)) (q (w 0x109439087370d16 0x5840d084170832 0x6540c9817d0b36 0x1cec387815f0d82) (w 0x1d1c3a487f70d4e 0x16c54881450ba6 0x1c3a185d70e72 0x16c544874882bf)))) (q (q (q (w 0x2b7c3a0815f02c3 0x1d0c3a487f701de 0x304434540ef800e 0x1064212836b0e6e) (w 0x65c2a4815f882e 0x2a443fb80ed04f2 0x32ac2eb873900b6 0x1d142cc85d30e8e)) (q (w 0x1c3a1874901de 0x214a0b0c74102c2 0x1b020afc54902be 0x145c28c87211146) (w 0x1d142cc81610ba2 0x5140c8805b01de 0x1c3a187490fee 0x16e01e89d4800f))) (q (q (w 0x8041088a3b0cd5 0x2c6a077c007188e 0x98437b81c70136 0x1c13286c1188e) (w 0x58608b8476828b 0x1c13286c1188e 0x5f423e845082fb 0x98437b8153028a)) (q (w 0x51600382650d82 0x5f64ba8151179d 0x45c4d78b2500d2 0x98437b8d2f08f6) (w 0x1c13286c1188e 0x69603b8a3a832f 0x57a0ddc8d71821 0x1d1c0cb87451956))))) (q (q (q (q (w 0x5142e480ed0ba6 0x57e00382610dee 0x1d0c0a288e90e81 0x2645a541cf82be) (w 0x106421287370d16 0x57c3a181cf082e 0x1c13086f701da 0x257a0afc1450e82)) (q (w 0x339439f81b901de 0x1d1423f8cab0266 0x17543a18747032e 0x5140af87390bae) (w 0x3b41328c470d82 0x24459140ed800e 0x1bdc12b868b01df 0x3b4124800704c2))) (q (q (w 0x1e0038d190e92 0x9e2076c1130995 0x516126813384c2 0x17420afc5e309fd) (w 0xb5c277419784c2 0x276c1be41cf8a06 0x8240a2420d8abe 0x9ce08487ca849f)) (q (w 0x208213ac261118d 0x6f411942af834e 0x1ea45c983268563 0xad60cd8a488567) (w 0x79a177c19b0ffd 0x984118417b82f6 0xbd6130892e8463 0x1f2a139c2731619)))) (q (q (q (w 0x11e45cc422d845a 0x243c00e8ba28683 0x15c459d437389e6 0xe261268bdc870f) (w 0x13ba1c5c14b09dd 0xd8a1c6c16702de 0x1894280435d86ba 0xe3e20b8b3486c7)) (q (w 0xf4e0eb81db03f1 0x2f5a1ecc515032d 0x44457943df80d2 0x114601b8c58883b) (w 0x124e34c85630d39 0x12e63f588a50f01 0x1cc225dc20904f1 0x1d4a25fc78d0a2e))) (q (q (w 0x1a0a265c59b0b3a 0xce444044d58412 0x13ee22b83cf0e66 0x1d6227ec5990ead) (w 0x1d6227fc79d0832 0x6644894501946e 0x14ae0318c4e8a53 0x12a2296c09519a5)) (q (w 0x32fc2c444a98532 0x91c0b4825e8a63 0x166424345338486 0x18bc17985c10b86) (w 0x80c59d85df0c06 0x1a6a243c193040a 0xa141da453b917e 0x124494456b8502))))))) (q (q (q (q (q (q (w 0x165641e87888adb 0x1e3227ec59d09f9 0x1a222d8c59b0b32 0xa6c3d845b784ae) (w 0x16ee28f87248b73 0x19622e1c50d0ea9 0x13ee27d8457079e 0x177628b850d0e5d)) (q (w 0x178634d8c730fe5 0x10943ce8c710fe5 0x195227dc4fb0bc2 0x178640e8645066e) (w 0x13f43ad85a30f35 0x147c28e872a89fb 0x2ac428d876a8bc7 0x1224147848b0e52))) (q (q (w 0x17ae2cd86f08bd3 0x116c20c83390e45 0x2d1433145ed88ae 0x42425445f191e6) (w 0x17ce28b86768953 0x6322fac2650cc1 0x6b60d685f78222 0x24822fcccfb0ba1)) (q (w 0x6d408345fb8a3a 0x106c63041b38366 0x1f82306c695036b 0x227c3bb460f8412) (w 0x18960cd8a968c37 0x1cba228c19908a1 0x18fa316c51f0a26 0x664317c6590412)))) (q (q (q (w 0x13ba323c27b04f2 0x994362468385ce 0x1b4451f86ca8d4f 0x192236ec6c30d7e) (w 0x1e5a39cc65b0832 0x1c5a39dc69704ae 0x2a6a39ec711154e 0xa6c576473f8672)) (q (w 0x1f362e28a708f57 0x1fae391808b0d11 0x2bca3f9c59f0eb5 0x29043424803822a) (w 0x207609d8cd69033 0x28da422c5b304f1 0x1f8439d4881879e 0x70412347e184f2))) (q (q (w 0x1d4c1e7860c913b 0x4ec62c460d8f1e 0x7660ec8106914b 0x231e3d684791151) (w 0x235e3cb859f0e09 0x32c23f9c5ab0fe5 0x174246dc2150386 0x36c31c48df84ca)) (q (w 0x2f8c3c348f981aa 0x1e5c2cd878a920f 0x1d6c2d387909243 0xf3c2c544cb8996) (w 0x16743aa49238412 0x13dc397492f8f2e 0x135434d49618e5a 0x2d6c1048ca289ab))))) (q (q (q (q (w 0x2756132827a938f 0x1a2250ec08f1445 0x6f46074a2381aa 0x1aa438888269467) (w 0x10643a948278e9a 0x5cc2754a3f8f22 0x29562388c0e9497 0x33e20b3c167020d)) (q (w 0x1e42538c9c90b52 0x16a43964a7f8b42 0x16a43c74a898dea 0x167c3814a918e12) (w 0x31c45208c72952f 0x166c3854a9b88b6 0x132c2e84acf8b52 0x2bae03481fc95bf))) (q (q (w 0x208a579c337129d 0x208e2e887f38fe6 0x27264e4859f10b1 0x2c4e2d2859f0f35) (w 0x2c4c38585990e0d 0x2c662ce8648962b 0x196a5a1c59d0ea1 0x18343a04b199632)) (q (w 0x2d2606c8678968b 0x2d2e33685ab0cc9 0x1e0a5adc773020d 0xf743994b738536) (w 0x169c5be4b938cd2 0x2eee3a7810696fb 0x18da5e1c3dd0e11 0x2e4c19c865907ba)))) (q (q (q (w 0xc3a5e7c45708b2 0x1e725eac6e302d6 0x19925eec67f07ba 0x109434d4bc39786) (w 0x115c20c8c7097c3 0x109434b4bfb88b6 0x10645ee4bfd8f2e 0xf443a44c01979e)) (q (w 0x2f843ce4c0d8cfe 0x30066008bfa97c3 0x19225a2c5191689 0x1d1a607c723006e) (w 0x1702483c659120e 0x17a60bc73512c2 0x30d605880b70742 0x2a5a623ca2f08f5))) (q (q (w 0x16a43824a97959e 0x243c6524c4b8f16 0x56e23c815a98b3 0x16c62d88a7f0f35) (w 0x29fe5678a970f21 0x2b3e38085a90f01 0x1ce43ad89190bd9 0x1e422f6cbcf1802)) (q (w 0x2b0239cc70b027e 0xdb43e88c29153a 0x12441518bd1130e 0x200e07e8802953b) (w 0xf0a560c48b0949 0xa8c3ea4bcf8546 0x2ba657486f89803 0x30a6565883f19a1)))))) (q (q (q (q (q (w 0x2162639c4fd0b62 0x1a440834c9d8b32 0x2a561718a949957 0x1d0a39cc73911e9) (w 0x1a5a3a1c67907a2 0x178247ac639068a 0x1d0265dc32d0652 0x23c4264c37986e)) (q (w 0x19941e886f6909b 0x335e04780c4999b 0xfea57ec04715f9 0xe44b44cdd8072) (w 0xe403780c892d3 0x33de02387d299cb 0x258a51aca350e11 0x342e1bd809d113e))) (q (q (w 0x1cca689c06f1311 0x3268cc659006e 0x5d4184400d8272 0xc260378cae82eb) (w 0x29f2547c48b151d 0x112c6904a7d84c2 0x2d622480b4995f 0x1a82569c44115a5)) (q (w 0x169c50046a181be 0x280628f8be28b4f 0x68a2fec1c10bf9 0x11045f441a3888a) (w 0x1ebe13287ae888b 0x31f22dcc51b0b71 0x16a417a4be383b6 0x57e242815e85eb)))) (q (q (q (w 0x14a2312c51f0c49 0x9ac2fd452984ca 0x114628f84508bf7 0x183a3d5c51b0f55) (w 0x168c519460f84d6 0xd8e24283628b47 0x9da0bfc51f02fd 0x98c489448584ca)) (q (w 0x11062208a849227 0x3312483c51f120d 0x110c27d45a18b42 0x121e10484868887) (w 0x341227dc0491881 0x143c4c64a3384c2 0x2a162248b7c931b 0x33825becc731629))) (q (q (w 0x241c3994be98b36 0x310600d8930920f 0x41a05ec0bd0471 0x178422a416b82d6) (w 0x31f627b876098e7 0x3316380829b0de9 0x338632d859b0ca5 0x1922682c5a50c81)) (q (w 0x32ba690c6410b56 0x309c37b4d25806e 0x1be420f8684984f 0xe41ad8c969a57) (w 0xcec6574c97939a 0x1e1c68c87331a5f 0x158c64f4d198cb2 0xf3c37d4c9f9916))))) (q (q (q (q (w 0x274434746f78dee 0x1e0c28d872e9a63 0x34d62e887a58f4a 0x19fa69bc3cf189d) (w 0x31ec6034d398ac6 0x1e12603c7910f12 0x1e2269dc78d0a2a 0x1c9269ec7910a2a)) (q (w 0x1cd269fc75f0a36 0x301c3a44d418a36 0x1246524c078f36 0x1c2c40c86fa9a87) (w 0x1da41e787489033 0x351e19689949a8b 0x352638185150e01 0x352e34985150d29))) (q (q (w 0x35363a885150ea5 0x1e646a7c5990f39 0x354e02282389aa3 0x32fc2c384af1a11) (w 0x11143204b5b96b6 0x25744b888c8888b 0x3f420e4d5586f6 0x2e3c0968a9c883b)) (q (w 0xdec2074a9d930e 0xdc61b882969aaf 0x2a7a6acc5f90005 0xdec4c18d5b8c62) (w 0x357e28b872a9abb 0x6726a0cd410f11 0x143c3af4d61895e 0xf3c6834d638ec6)))) (q (q (q (w 0x1d92651c8551946 0x1c126b2c6fb0b4a 0x16943844d678b4a 0x1c226b5c7991ad3) (w 0x106c3ac46f78dee 0x192c01b817e9adb 0x35be0888c3a82ff 0x19fa63bc03b18ed)) (q (w 0x3643324d71856a 0x11ec2fe85789ae7 0x35de0e38a2f1aeb 0x254e0e38953135d) (w 0x22da5e6c0951799 0x62c277832702de 0x5be0aa82e50092 0x1b3a1c4c3890cf5))) (q (q (w 0x2546bb4d7984ca 0x35f601f8a149af7 0x158c13c824d0e0d 0x9402b4d7f8b02) (w 0x176202bc0e90076 0x1a443b40e9889a 0x354c2268c2d1b03 0x361601c80ca9b07)) (q (w 0x1a452c8a5048d 0x361e1e383cf0782 0x19720b2c36b02c9 0x34b26c4c08f00d2) (w 0x149c13e4d2d82aa 0x169437a452788b6 0x149e29385d09b17 0x3636494838d036d)))))))) (q (q (q (q (q (q (q (w 0x1e726c7c2b50f39 0x167c3ce4d918b3a 0x36443ac4d938e12 0x1e3c2cd879c9b23) (w 0x9945a285d09b2b 0x1a40784a0f941e 0x54443b885f16c2 0x352c1328adc968b)) (q (w 0x352e20d86810d32 0x352c3618d4d11bd 0x11345a28d77141e 0x91449b8b94941f) (w 0x11f45078157048e 0x11043604a0f9aee 0x9942fc4b458da2 0x3740318c2d168a))) (q (q (w 0x113402386010196 0x352e06e8c90968b 0x335442a84411381 0x842b681ab00c6) (w 0x1f745a288a10196 0x283c6a58c2d008e 0x2fec22680e91aee 0x283c6a58c2d0d42)) (q (w 0x17b22b6c44d01d2 0x1a8423e856d18b2 0x3a46bb8a0f1a96 0x33540d58bba8adb) (w 0x54402288a11252 0x2d143d786c2968b 0x15b433686490422 0x3a450786a11a96)))) (q (q (q (w 0xa341c98aa88adb 0x254c507cbb10702 0x1fec49d806f008e 0x34f22b6c56d168b) (w 0x41a5ddc4570832 0x2eec2e84cd58356 0x91c0a98d749777 0x147444b4d75838e)) (q (w 0xdbc03183b09b2f 0x11400386f70196 0x9843f887071276 0x33f42fc8d99889a) (w 0x31643954d9b8ada 0x11f42e8851d0a3e 0x36646cd8c9919fa 0x18c43a4c598ada))) (q (q (w 0x1c2e88d3b1a6e 0x15b46cc85d09a6f 0x367651b8d3c9b37 0x8540834d9f9b36) (w 0x62c00581ab010a 0x854578408596c2 0x524644810706ae 0xe041cc8111010a)) (q (w 0x1244028d871672 0x19dc396806d010b 0xf1c28a851b0ede 0x214395480587ba) (w 0x1e043d9851700da 0x367c1e388050ed6 0x36642268d371b36 0x2160748c590ada))))) (q (q (q (q (w 0x1c1e78d4317f5 0xc9c5b384ec900b 0x13b60aa82e50092 0x2f0c1ee838917b9) (w 0x13b4507806d17f6 0x2140aa8b61100a 0x15b4074847d18b2 0x33f467d8a6e810b)) (q (w 0x2f92402c56d0713 0x2bc6226893b0dee 0x352438584190ba2 0x9841e78bba96cf) (w 0x1ecc28a86769777 0x316649d800697cb 0x15b44028b671776 0x2d9e2b68a6e900b))) (q (q (w 0x1cac5ddc0470ff5 0x1c5b3851d0a3e 0x15b467e8a37079e 0x1fc42ca8cfc96cf) (w 0x13ba5b3cb670ada 0xb9409289670a72 0x1cfc37a453982aa 0x5545b0870b0c82)) (q (w 0x6bc6b7473f8a72 0x55429b810e9a6f 0x1ecc5218668821f 0xf3c1ee800711b6) (w 0x113439f826117f6 0x330429c815516c2 0x2d9c69b880b021e 0x15b40748085100a)))) (q (q (q (w 0x9b61368588810b 0x1d4229bca370e15 0x1be439fc261107a 0x202e0cb86f8900b) (w 0x353428d84ed0e45 0x33f423e87511016 0x622276c0e9100a 0x365a402c1af0222)) (q (w 0x98441e480b84c2 0x1be439f8cfc907b 0x20f641e86f88e7f 0x209c156c2ad0931) (w 0x120e35487110906 0x120c0cf80570c91 0x6441968c3b0212 0x9e4631820f0cda))) (q (q (w 0x22cc211842114ae 0x113422b845b1492 0x15e3ad824d04c2 0x353428d8d430e45) (w 0xf3c41e8cfd00ae 0x15e37c8751000e 0x2cec2c085710b7d 0x9345248a5704f2)) (q (w 0x1c8a210c3db04c2 0x1d446a6851b0a72 0x1be4130873f0ba2 0x216074856d010a) (w 0x21427e8d770fe5 0x291c0108930810b 0x6ee20b81ba8907 0x1a0224cc2e71261)))))) (q (q (q (q (q (w 0x158c63f85bf0376 0x1b3436a86cb08e2 0x21da0ddc2650da2 0x24c400d80211742) (w 0x120c12481bb0adb 0x17a42e84581810a 0x34dc0a382471986 0x24c4171801b0042)) (q (w 0x16f42568a828d53 0x1aa46ac45858b0a 0x126404280e90b02 0x645134581810a) (w 0x2146a987fb0376 0x16066ac81bb8b02 0x51c67c86331a11 0x54400d82470382))) (q (q (w 0x115c20b84131a6e 0x21407481bb0b02 0x24b20ddc0850286 0x360c2c04633882e) (w 0x6ee04281430376 0xa9a2c0c0631885 0x17e467e42a7857a 0x17e60dd8388857b)) (q (w 0x1e245248a57070d 0x23da1c3c6ad0e02 0x2142fc86a9814a 0x1c1c16687028bf3) (w 0x35fc2df824d0e02 0xf0c2be8a8a859b 0x19fc238806d0a92 0xb343c4879b0f22)))) (q (q (q (w 0x1054209836b082e 0x202c381457d878e 0x1082356c54908e2 0x1c1c3ba871b0d66) (w 0xa1c24083868843 0xb3421085490d5a 0x1ce2166c3db1afe 0x9345e1438799f6)) (q (w 0x361c20b806d10a6 0x1084166836b0822 0x33ec2be82c9070e 0xb361e7800707ba) (w 0x147428f8ba30e55 0x243c27485d1091a 0x11f42fc82cd05ce 0x2140dd87f119fa))) (q (q (w 0x158c13688e6859b 0x1c0c2b184710c66 0x98438087070e16 0x146c171872c84db) (w 0xb8c39543878a2a 0x104c1c387810a2e 0x9b444b8457082e 0x4241568570870f)) (q (w 0x4ec09e818901f2 0x16d42bf82c909ba 0x9e42c28413041e 0x64420b832d14ae) (w 0x934524845708b6 0x1c6c3598d3b0f1a 0xe1c38387850eea 0x83c1b140f984da))))) (q (q (q (q (w 0x1594115813d04f2 0x15242a784df09b2 0x1044209836b0592 0x116c238841705e2) (w 0x1c2c69e879108ae 0x3e43c486b70f36 0x1bd207cc52304da 0x3e209ec7010a36)) (q (w 0x2140dd82cd0d52 0xf3c62c40f981d2 0x33ea07cc2cd01f2 0x6ee67e8a6f05ce) (w 0xb8c43a85810de9 0x1744115c2610e02 0x34f2136cd77000e 0xb9c0c5813d10ca))) (q (q (w 0x9b400d802105c6 0x35dc00383cf0376 0x3e4208841306f6 0x337c00341bb810a) (w 0x33ec39582e1129a 0x1fc42e8851d0a3e 0x6ec6bb841719fa 0x2bc2136c08501f2)) (q (w 0xab66bb8261082e 0x361c003806d17c9 0x2941e783dd1322 0x1e02052c085089a) (w 0xf3c58442cd9abe 0xdec205800705e3 0x9b415685d1014a 0x29604280f90376)))) (q (q (q (w 0x3e62d88acb1629 0x29458a8cd10b61 0x102c57f41bb810a 0x16c458a80f90376) (w 0x3e623e8085014a 0x3e40528d7714fd 0x6ee0428991014b 0x3312136c3490645)) (q (w 0xbc2156cc7b0b3e 0x6ec1bd800705ce 0x21605280f9010a 0x2962d883890136) (w 0x2946c18bcd0109 0x1f7451b8c0681f3 0x7c07c85b109da 0x29400b818f0212))) (q (q (w 0x17b207cc085003a 0x6ee27d8a0f00da 0x740528b6101f2 0x1a07cc0e9010a) (w 0x2d8407c83cf0376 0x3a40528085003a 0x33ec0cb8818814b 0xcb44ac40f9889a)) (q (w 0x33f45b0845b1536 0x3e600e809701f2 0x296042809d0149 0x29423e890d0109) (w 0x6ee0378a0e814b 0xbc628a851b0e59 0x5c3ee42cd859a 0x280c2bc4323803e))))))) (q (q (q (q (q (w 0x2140e38a19003a 0xaf21b1c47b014a 0x2fea15ec7f10fce 0xaf400e8b610646) (w 0x3a402b8007079e 0x15e1b187e7010a 0xc2215ec3630579 0x35321c3ca050386)) (q (w 0xe263f385d11b3a 0xf6e42c88db17b9 0xf6c2e88a491a91 0x2e0c0c883870712) (w 0x5c00e8d370316 0xaf402b87e7010a 0x15e1b180e9014a 0x3e20b2c1650759))) (q (q (w 0x28453f8007079e 0x35740748057010a 0x15e052847b00ae 0x97c07e807f0749) (w 0x7404a8867116a 0x165203fc1c7003e 0x1fcc39f80f9946e 0x1fc467e8007079e)) (q (w 0x29402b808500fe 0x3e63f980f8857b 0x15c03f87f11045 0x23921b1c085014a) (w 0x1ecc3c4806d0832 0x3e41e383630a3a 0x113404487f30e7e 0xaf403f8cfd0fe2)))) (q (q (q (w 0x3e604280a500ae 0x7c00b801d1589 0x3a404280f9057b 0x167c39a40f980ae) (w 0x1744156816486c7 0x1c65283cf0bc6 0x232429a8c2282cb 0x103c21f828d0736)) (q (w 0x13bc281816506f6 0x7c00b801d012e 0x113403f87f119fa 0x29402b80e9010a) (w 0x21402b82bd01f2 0x36431b405781d2 0x1a44d3807f81b6 0x21606680c5019a))) (q (q (w 0x3646c440a580ae 0x33400b80c901aa 0x10da02bc0a500ae 0x30b462740a58c62) (w 0x11c065806300d2 0x3e62268747120e 0x1e6407c8b451931 0x3e602b86d30eb2)) (q (w 0x1c240b2ca490f39 0x19640cc80f91aee 0x3e602b86d3010a 0x19f4616841b1501) (w 0x1a8407187fb0d36 0x113407c89a70072 0x1e7207cc0570eb2 0x21d40348c2d146e))))) (q (q (w 0x21422680f91276 0x65a07cc0570eb2 0x2e7c52342bd8fe6 0x35442e843878906) (w 0x1e1c369851d04ca 0x1bc4b1438980ae 0x19640cc816487b7 0x59602b8709010a)) (q (w 0x2c241718a3d0e65 0x38c0658c2d00c6 0x1d1c0b289a70072 0x1b4c1c48d7707b6) (w 0x2143c3877b089a 0xb2c05701f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67959012582317134502898406325194252306),(1,95663820357678),(3,1753174),(6,15637610633),(25,1835103),(43,9150620989087667724382),(44,9150368735829206351897),(45,120410483581073),(46,1013422079767593006),(51,136128068501605072126751667837006543773702),(59,12416393279),(63,83572548182049),(66,100615649501217),(81,14429921343),(82,8966135556498762973388),(89,66498742218954119836795020),(90,481935193277063238),(94,968376736504094875),(116,16644964449),(117,517964540790104138),(118,1121523315976298665),(119,103366643802269),(123,194621209395299),(124,74961887300266249641795678),(134,10846928735012546469894),(135,15772434607),(142,13893157024),(144,7301964596778011540718563023716422),(146,129206509240495),(152,62871485144761566481203340),(153,32989308715040),(154,109963579097225),(158,1035941176476033082),(160,1080993118353457324),(161,129208053096635),(162,68723436617760),(163,842269349196808334),(173,9150679564477508575415),(175,277331515939561726010775109666),(176,129208119910575),(177,4612231017211802509404),(178,74961887142635314881503326),(179,1026919682966642856),(181,1067478468093370536),(183,131957167612079),(186,16108069005),(189,34760712756848120325087279),(190,9150607480492104474776),(191,554640662471487170415975325738),(194,100067437764751),(203,67077592039483),(206,508963937799495697),(208,93547250088493648476454398848311867012944910163918880),(209,544988886527975456),(210,100617260572735),(214,824254950418817166),(217,1085492866602901649),(218,436899197539844125),(221,8929260079450915717303),(230,8929260061856581927062),(231,1085496716705767594),(236,1103507265045233832),(240,1094498417932353582),(243,517946396499173414),(262,1094498968896454834),(265,129206509232294),(275,1008906383766847551),(277,38219747229179408519337802769938178111),(278,4538444011226526048294),(280,549472143847866410),(281,549472143847866394),(282,549472143847800858),(284,118210050842766),(286,73450914479689449346547758),(288,96218006110353),(295,563016477834666016),(296,4612231017210392829981),(307,8670983144970466771151),(308,279256165400182801),(310,8892357580805170086086),(313,8523413686078637793330),(314,517946946456313882),(324,14794739153262386675778),(339,126457663250569),(342,8486430117692468551751),(343,508939747201384465),(344,4501523500931586908186),(345,72543814313632103021019278),(346,563012079788089376),(350,981886980730896443),(353,1094502817254269129),(358,128658297176175),(360,1026942225236975816),(361,86321998733454),(362,4612208499212188868637),(366,1094495670428688589),(367,1094495120404332701),(374,114363102486726),(375,563012079788163119),(376,128656685785191),(378,58830180802607),(379,120410617782426),(382,129207784546474),(384,1058460825156141226),(385,1040455772025569454),(388,118209782366271),(391,1094504467595583690),(392,9003105606939157643476),(401,126458200187035),(402,4868365158278864008908126553432206),(408,53199119357155448965939336),(416,8966176092743230144678),(420,1085492868750647503),(421,806211411226935378),(423,133055538471123),(424,1058460275534569670),(428,123709487784078),(429,1026944424327389329),(430,1085492868750647441),(431,1085492869623087313),(432,102816284008621),(433,113257952690235),(438,74962256293719262833090758),(440,69823878770938177635631308),(441,8670996659618042208458),(451,8929210523360460988570),(453,1062978718233125037),(454,129206173704365),(455,995357646566055968),(456,1094498968359362743),(465,1085485721589465289),(466,73450729886136926427529384),(485,4612235521360111566877),(489,103916131229862),(492,549497985324269627),(495,123707340300430),(503,1026940026482163865),(505,4464621024824554364945),(507,1117015867454570701),(508,1008925627905581208),(509,14698152078),(526,8929061902373466005673),(540,123160135155868),(541,133606502392039),(544,4243188036150737166358),(545,74961001577306090384318496),(546,460557220555862567430465732640),(547,70428415458710187276583054),(552,43433863757841),(553,103908010033200),(569,194620672491619),(570,194621209362531),(571,15772016806),(573,15705358563),(574,16242229475),(575,16242262243),(577,8929210537654179291290),(578,32989107322927),(579,11419096704145475143537921923629227783118892949538),(585,1089956879851757596),(588,8929282597998741119130),(596,127558851551271),(600,9187573052624927908041),(602,15089999657227509891106),(603,123707676123293),(604,131957100691567),(605,544969643799273504),(606,119857237205085),(607,1089999766509469807),(608,120960977158287),(613,15705260155),(614,1080992019110232232),(615,9150634525731381903510),(616,1117024664621220008),(618,1116992773615460380),(637,132505044115611),(638,16242131067),(639,1117012562409168989),(640,74961444159539076825546784),(643,563003285842837578),(644,130307833176236),(645,131957301805228),(656,118478862892864009660907566),(659,302091525319128637396870430752),(660,544965794635972625),(661,680106771759169623),(662,8412557571358597644445),(664,614091406139237879453479272504),(665,842272098311438490),(667,6862625694617493258272),(668,132506923425967),(669,74959156763273934492074016),(670,1058472919918108847),(691,1040449725382910150),(693,51682885525526),(694,73148092724462486730170522),(695,13724936103172250435636),(697,1121529913046163637),(698,5719040153687721467986),(699,134706416484532),(700,1117026313418735794),(712,75264598406563314047271062),(720,517972787932577842),(721,4243192539750297198647),(723,481939042305957930),(727,88514847244336),(728,16242262139),(731,927827293534535741),(732,3800470679781707800623),(733,1008919573678522415),(737,1080983764786307162),(749,1121529911972421813),(750,131955220668523),(751,15089887040847405711394),(752,1080977169931051089),(753,126457662529583),(754,14499591248083033849922),(755,3187043),(756,125908444364911),(757,100063813394486),(758,614084153543460798323030212640),(759,3350823),(760,136351656902713),(761,1053925883138138136),(762,95667712679960),(763,824255500577480846),(765,463901001410535438),(766,8966135536155247419546),(767,15089945614031377539106),(768,10738704526),(769,14942313105852063088706),(770,15052993570294320398402),(771,32040223946947669793529928),(772,136355885326525),(773,9187568539678377894089),(774,614088989689479108116546773024),(775,544997681010171936),(776,508960089509019662),(777,133056746512539),(778,4243165518152532975642),(781,15369650290),(783,1089990964712218714),(784,1085496717980950733),(785,1013424276105830489),(786,508966138030972975),(787,1080993118353596618),(788,8966198612941531087050),(790,131955220668463),(791,1116992772810154000),(792,133605831188693),(794,102266997989527),(803,74960116079502274337300512),(833,129758144454826),(847,100616052613262),(848,1286289),(851,123156980039743),(867,1022377595532795942),(878,599232500292460147552742465582),(881,1094503917571096746),(891,9150593984536695742522),(925,131951865233469),(926,1053962164874272830),(929,8855401009271242760281),(975,1094495120471548102),(976,95667176218673),(977,508960089509019718),(978,131956832059503),(979,125359158403281),(980,113813011112078),(981,3837386685927263756335),(982,131956831797359),(983,30789479956497),(984,4058747620858488348719),(985,9150621011629736509529),(986,14630510679),(987,9150666047626010296409),(988,1058459725644292241),(989,508940846511685649),(990,102816283074587),(991,1094503917638443206),(992,544999334170386520),(993,12215238719),(994,544969642993778713),(995,495447642164674619),(996,123315045737123898500644930),(997,66524144877606),(998,4280162600086766542898),(999,1058466873409683663),(1000,74962256293719262832951494),(1001,8523422700980246069390),(1002,8412692695292820635790),(1003,1026937277300465809),(1004,1026937277166215368),(1005,113810192122001),(1006,1035945575932575886),(1007,1058448728514674830),(1008,8855139751011073515552),(1009,1080949679992578107),(1010,544999333096513592),(1011,128657491705979),(1012,12483739711),(1013,8043708243427744768027),(1014,128108541427911),(1015,1040440377856114857),(1016,12483674175),(1017,14631256187),(1018,36574175502948083540893744),(1019,1974367),(1020,123705125642382),(1021,118209782169742),(1022,7489941095562720534610),(1023,68723436617776),(1024,1117026313418776754),(1025,8929264565456276480169),(1026,1085468127255675049),(1027,544997684231733304),(1028,129758144102575),(1030,102266998014131),(1031,7490080713748104462364),(1032,1044962122311065775),(1033,118208238657678),(1034,118208238665881),(1035,8486331036854822174870),(1037,113811198836890),(1038,102816283074603),(1039,9597583406),(1040,32989308649504),(1042,86322065391674),(1044,8412728729038447321295),(1045,1040449725382910154),(1046,544987784935637017),(1047,563002183981989917),(1048,32438814482449),(1049,123154899664974),(1050,62129386938385),(1051,6899906535768877908119),(1052,1026941125456511118),(1053,1026944424327389391),(1055,133055739773139),(1056,3579064710501799034897),(1057,4243030392569378160662),(1058,4612240012313006374944),(1059,1040432131183337622),(1060,1490998),(1061,1117015865104793657),(1062,13892845725),(1063,13893066912),(1064,113811266068650),(1065,563016481593065532),(1066,963869287847886934),(1067,1058466323519676623),(1068,98967590600828),(1069,6936818046562217615533),(1070,120960977592474),(1071,11745362074),(1072,133606032556210),(1073,16309330098),(1074,97315168149536),(1075,12617998514),(1076,102816283836559),(1077,12550815904),(1078,120409073827982),(1079,126458401571015),(1080,65289853522526062886723734),(1081,9597206574),(1082,11745312918),(1083,12550791318),(1084,1062978718233223343),(1085,123157516910655),(1086,113811198787734),(1087,1094504467595583658),(1088,4612231007314721300512),(1089,127008023118031),(1090,36876480672772091640733722),(1091,113809990828177),(1092,13960339654),(1093,8855495625552529318092),(1094,1040432130981970062),(1095,1040443126635159694),(1096,7896143326083057901743),(1097,8929260079443331440723),(1098,10469482555),(1099,563013182722654270),(1100,102816082608270),(1101,66800604784014498437742734),(1102,842273747780321434),(1103,16309330130),(1104,12550799535),(1105,113812004274351),(1106,56523849801488973494083598),(1107,72543814295617704243101838),(1108,131957100232815),(1109,36876185524866912287866959),(1110,9150548926544216793134),(1111,1053965465556877359),(1112,1053965469784858720),(1113,123159933321309),(1114,129206173802669),(1115,131957301846188),(1116,1080987070167130256),(1117,563016481593032760),(1118,4464503913093844484121),(1119,562984042040131613),(1120,517972787127246910),(1121,508958988453486609),(1122,8855446081551400108064),(1123,1094506666081501295),(1124,8486475169637500305608),(1125,37783396483988588099002448),(1126,86321998798998),(1127,118208037339289),(1128,136351858475181),(1129,995399433578709153),(1130,8486484158686758821927),(1131,131953878589552),(1132,37783433377478385053810730),(1133,1094492919233421465),(1134,102816753819802),(1135,67077592039471),(1136,8855495625550381531290),(1137,1117021357562339383),(1140,563012083009683516),(1141,4612235524110098776114),(1142,279253416017076246),(1143,1008927826727501980),(1144,97310940299296),(1145,136349642858551),(1146,8855139796093801996316),(1148,85771571437601),(1149,508967234186854414),(1150,1067464173972308110),(1151,118210788769881),(1152,120960977617083),(1153,544999332492271641),(1154,9150287705671201398812),(1156,1062978719844098255),(1157,8523422700980582056135),(1158,15772434587),(1159,15772434575),(1160,1080987065535823905),(1161,66524144861216),(1162,279255616248348701),(1163,427874403951575069),(1164,9150566928848098377817),(1165,4501523521823851372599),(1166,1067415241476407344),(1167,1040450275608510671),(1168,131957099815024),(1169,544992736026746935),(1170,680077632351952934),(1171,103915594293390),(1172,96218677321870),(1173,96218408771726),(1175,131956026073200),(1176,8929210537655118815386),(1177,1058469622188712090),(1178,1080993118353580234),(1179,1085496717980573866),(1180,8855491120845134987324),(1181,118209782341786),(1182,8375384821547146109007),(1183,1089984367642452046),(1184,1058466323049865370),(1185,508958988453543953),(1186,131953073455153),(1187,131951059410991),(1188,14765744330),(1189,133603280773303),(1190,1094495120404332698),(1191,563012083009585200),(1192,66498742421617752537251992),(1193,8966153550553756844182),(1194,1040449725315760270),(1195,4612194978517702131759),(1196,13960339611),(1197,8412728729038447345864),(1198,1058469622188753101),(1199,544999334170386488),(1200,8855491110951476633678),(1201,8966144560948835467414),(1202,8412710711340798976150),(1203,114363102478511),(1204,13624410257),(1205,123709085106318),(1206,14698070158),(1207,1080963428250878096),(1208,1026944424662982860),(1209,4612235524110098907218),(1210,136351858401432),(1211,133056142303399),(1212,1067478470241165512),(1213,1026944424931451080),(1214,15101288655),(1215,36574175471427834958241839),(1216,123709890445454),(1217,14765744338),(1218,133605428519127),(1219,1044962122311327951),(1220,1310870),(1221,15101305039),(1222,544997684567400496),(1223,436897548205604886),(1225,8375371309099063795786),(1226,563012083009781840),(1227,1121530461661241528),(1228,113813011087535),(1229,544969643799085081),(1230,126456253759655),(1231,1035928531555958934),(1232,125908712800351),(1233,563016481593032729),(1234,1117012568180719711),(1236,981897980679020598),(1237,981897978665754648),(1238,601675433157490283339464499238),(1239,1094477526070509718),(1240,119861130412127),(1241,34156212967058508257304590),(1242,125908444364895),(1243,1094477526070542490),(1244,2535600817311215543840439949131810),(1245,963883579619401744),(1246,963883581632667694),(1247,1080981572138434655),(1248,1089970077414260850),(1249,427872754080096273),(1250,1026941125456781454),(1251,9150404814659709632569),(1252,837768498281513083),(1253,120409074057386),(1254,15100756113),(1255,134702859387036),(1256,4612231017210325721117),(1257,96768768688283),(1258,32988570443808),(1259,13892845718),(1260,1094495120471548054),(1261,133605831123122),(1262,279256166004138009),(1263,8265082711149895884847),(1264,67623992098848),(1265,1058466322915647686),(1266,7895990143215137570841),(1267,1013430326775750810),(1268,1080957378722119729),(1269,118209178165311),(1270,463043376393134016744292761661),(1271,127007620407462),(1272,120409141239986),(1273,824256049930616982),(1274,534855082416361340200658010191),(1275,614091710584585833374241325254),(1276,563012083009732682),(1277,1040428282691272873),(1278,1026944424662892697),(1279,114363101986891),(1280,3800466176182080364561),(1281,134702725243050),(1283,1013427576117665943),(1284,12617998506),(1285,131957301944492),(1286,549490836887814191),(1287,8929260079450915717270),(1288,66527433515033),(1289,9150688574425945243852),(1290,84122707042446),(1291,30239791251481),(1292,1099011914909311159),(1293,120407261945998),(1294,86321931665553),(1295,8265082694661584421016),(1296,1062978718636040394),(1297,927827291655487521),(1298,103366643761309),(1299,102815746965565),(1300,1026924631440031901),(1301,436900847076114449),(1302,129205234262173),(1303,1094503914618151066),(1304,1085494518957400233),(1305,517946396499173398),(1306,74961665795205130460020768),(1307,563003285842886688),(1308,133053592027315),(1309,101167352135833),(1311,1053962166686457949),(1312,4612122919274195189789),(1314,517963990832963654),(1315,120409141239978),(1316,68723436552224),(1317,1058470169930997930),(1318,133602676686911),(1319,508940846780244000),(1320,118761685926071),(1321,563010432869818430),(1322,36876480731324934110502962),(1323,563016478035976224),(1324,4612194984015730270287),(1325,436897547735916576),(1326,1022377595532795974),(1327,120960977576090),(1328,13892796566),(1329,120410617757883),(1330,436883252742389785),(1331,13893189830),(1332,846779546095444138),(1333,837769594638655542),(1334,3468402267055859392541),(1336,8633913994994351669371),(1337,136900875386926),(1338,927841586246377526),(1339,8486479672687237652682),(1340,10335928353),(1341,120960977207450),(1342,562999985160208413),(1343,15704998011),(1344,436900847076179993),(1346,481935743771074586),(1347,123706736050222),(1348,1053955574985613390),(1350,15839617250),(1351,1094502817254269082),(1352,1117021362931589240),(1353,8486466158589753508040),(1354,14698545359),(1355,128655343722619),(1356,114363102134414),(1358,74962330121229603585056975),(1359,1117026313418997970),(1360,581901340111485295569820836040),(1361,1085496717980852429),(1362,14315123789751940145186),(1363,58829979639870),(1364,8486475169637231820950),(1365,8486475169637231820983),(1366,1121523315976364201),(1367,1121529913046130869),(1368,8560329705974331457736),(1369,73451135912689123112706255),(1370,563010433071145022),(1371,4612231017211802476632),(1372,1080992019110232231),(1373,1026944424931295389),(1374,1026938926232289433),(1375,549497984720166974),(1376,127008962789574),(1377,69521536631065378811396296),(1379,427874403951550489),(1380,810743601982406719),(1381,129207382007995),(1382,12550668438),(1383,1053968769125146726),(1384,37782879889577884168896591),(1385,436899197137412125),(1386,102816552321087),(1387,4612194984016132825105),(1388,563017031415988253),(1389,118211460325577),(1390,517974436596113470),(1391,1053962166954868798),(1392,549501283456376894),(1393,1080993118353318063),(1394,120960977658069),(1395,544997684231733273),(1396,8265123232005697019962),(1397,101167352037529),(1398,4058752127206894788655),(1399,1094503916765667511),(1401,4612194984015663063088),(1402,118761685926041),(1403,7785075489943191248970),(1404,74962366992199753001500882),(1405,8966203116541158547657),(1406,15772287183),(1407,129207784521915),(1408,725132872629583952),(1409,1022384193407967282),(1410,8929066404873313271962),(1411,129206576603281),(1412,66196141802114401211973664),(1413,129207784669403),(1414,127008761258150),(1415,508960090113040416),(1416,1089973926376063130),(1417,16241352763),(1418,16241868923),(1419,7785440296906305273947),(1420,119856432111632),(1421,1058448728716075162),(1422,129758144315567),(1423,170161456641856318416019719584051129450530),(1424,1089992070801309908),(1425,103366643802266),(1426,1094477526137757862),(1427,32342344752912631104413710),(1428,4612122919273658318877),(1429,563016477834608665),(1430,1026942225773822109),(1431,10738679823),(1432,262473513392659557448776220706),(1433,15772385499),(1434,508960090381475872),(1435,8560329705972183711912),(1436,1089973376687325334),(1438,1121521666105204940),(1439,133055739748507),(1440,123709353738286),(1441,1035947769452257382),(1443,4612194984016132972623),(1444,1080947480969617441),(1445,981886983549706264),(1446,981868288160776225),(1447,1094478076094898330),(1448,508940846780121105),(1449,436896997979717657),(1450,851283146058317978),(1451,129205167079578),(1452,102816485294234),(1453,5030636817228663879086128573128760),(1454,123707272855606),(1455,1094503917571219669),(1456,132502896590993),(1457,1058449279075868826),(1458,562982392168710161),(1460,1085463729074946190),(1461,119861331804371),(1462,1035927981598785678),(1463,8412728729038447386839),(1464,1085463728604979342),(1465,8855473044873370263623),(1466,123705595478158),(1467,123707608768654),(1468,114363102445743),(1469,563012083009675293),(1470,16242098299),(1471,52230829309984),(1472,96218677100583),(1474,563012083009585169),(1475,1067482319471370445),(1476,4612231017210728382493),(1477,36876296263881447094837295),(1478,55314481242008778347135058),(1479,1040455773166624934),(1480,3579091739247462580241),(1481,9150512885652569923662),(1482,103915862720668),(1483,103915862761628),(1484,1040455773099507878),(1485,102816082559133),(1486,12550815914),(1489,8412701699742960402574),(1490,1008923428546551952),(1491,1094498968359354550),(1492,1035927981598662798),(1493,4243246591742992498726),(1494,8523413693780991590574),(1495,1040432681274695830),(1496,1035946125889749142),(1497,8966135553749580988598),(1498,1089973926376104090),(1499,9150269659934127218720),(1500,563012079787966481),(1501,118211393020058),(1502,968388282986971311),(1503,1121493625538412688),(1504,1085496716839960746),(1505,9150422813660022513722),(1506,1094503917571063974),(1507,508936997617008665),(1508,1094503917638443174),(1509,1044962121573064870),(1511,1040450275608486038),(1512,125908511481958),(1513,121510666354899),(1514,1094503917571096749),(1515,123705327009934),(1516,1089950282781990928),(1517,119305132736568),(1518,1116976278793887833),(1519,12617998496),(1520,1116978477548707933),(1521,103916131229846),(1523,569507427775132106981965742102),(1524,4612231017211802509372),(1525,963870386554093720),(1526,819754099772031039),(1527,100066027626524),(1528,1058470170803527855),(1529,119858981978175),(1530,100065222320144),(1531,121510666248348),(1532,72543592520302671315025980),(1534,1080949679992873053),(1535,102816149790865),(1536,69823878775441777262977166),(1537,508963937866612783),(1538,544997684567400495),(1540,53332488683545),(1541,53332488675353),(1542,963853891463290969),(1543,8043708236831480209423),(1544,990912328639144093),(1545,1094503917571219657),(1546,8523233530552564129959),(1547,72544183180912846174797884),(1548,614090803558139179633424580776),(1549,9150679559526484951190),(1550,6863017556719449718934),(1551,8892398125847945208020),(1552,1040455772025569327),(1553,1058466322915647630),(1554,1013423729169260689),(1555,9150548933144977547322),(1556,1090000317138518203),(1557,1117015863091470423),(1558,1117015867252736089),(1559,123707541291066),(1560,1080981022584717456),(1561,1053910488633172043),(1562,56826155070416369027842188),(1563,8634085150470546735193),(1564,8929233021562488823895),(1565,11812593830),(1566,12282232985),(1567,11745362070),(1568,8929210537654111912079),(1569,3800466176732373311510),(1570,34760676079558595690749990),(1571,8966153572544257908890),(1572,1008921775722152029),(1573,1080992565912625264),(1574,119861331779735),(1575,517963990832963606),(1576,1085496714558021774),(1577,563003286044213277),(1578,4501419935184466886730),(1579,4058765635258407272490),(1581,68726859481147),(1582,396364601467985990),(1583,62126165450784),(1584,436899747497443360),(1585,544988885387018265),(1586,8670983144970063831185),(1587,544997684231815238),(1588,120406858768467),(1589,73450914556265487358607560),(1590,8670996655768945770638),(1591,4612122915973982584861),(1592,927820696397815889),(1593,72543149884007797781921880),(1594,1121496924677357718),(1595,129204428857489),(1596,67707741537276728908963862),(1597,1035941172315086919),(1598,8634085101539662078048),(1600,1035945575932321934),(1601,11812593819),(1602,9150666051479267508390),(1603,3800425643785434161174),(1604,13960339627),(1605,1117019159747502185),(1606,11745362077),(1607,128657893843040),(1608,100616052621465),(1609,120960977207453),(1610,10738647183),(1611,8412728724086685048968),(1613,8265069165717538734161),(1614,810742502201974899),(1615,74962330076133126856122473),(1616,9150639029324163661929),(1617,74961665921321318558793817),(1618,1058472370632253582),(1619,73148277209932459902959638),(1620,896269658066968598),(1621,810742502202245148),(1622,10335928343),(1623,463918595744325646),(1624,968375087236792473),(1625,9150679559526753444023),(1626,134698295296056),(1627,8412728729038313152669),(1628,36573806464478319221088278),(1629,8855328947281171587153),(1630,136355684065397),(1631,9150675030637351862389),(1632,124806650757288),(1633,8412557571359201657000),(1635,1090003059340124272),(1636,1058449279075877039),(1637,1099011914909573335),(1638,7896044216647773003834),(1639,563012083009683485),(1640,129207314825403),(1641,68915671624569631903293594),(1642,8892357563210970554536),(1643,10738704534),(1644,1040432681274720431),(1645,69823878640316744065187990),(1646,14698152081),(1648,128652525133840),(1649,1040449723772100783),(1650,118209782218897),(1651,1121521114201645228),(1652,133605361377451),(1653,123705259655192),(1654,123705259589656),(1655,14832754783),(1656,4612235524110098858013),(1657,14832771167),(1658,121506236194840),(1659,1040456872678252694),(1661,128658296397871),(1662,102266259095598),(1663,569508637365048019613859307578),(1664,4243188036150669795353),(1665,128655343706227),(1666,837748703783444496),(1667,1008905284121591904),(1668,1035926881885814886),(1669,133605361377430),(1670,1094495120404390089),(1671,1008926726678200416),(1672,1008917925350826080),(1673,14429905056),(1674,1094498966815842487),(1675,36573806464468972835561497),(1676,614087780320883600220469518383),(1677,128656685785135),(1678,1099011913835569335),(1679,10805780575),(1680,981886983012835344),(1681,3468402267055859392538),(1682,3800421136337515962385),(1683,12550668433),(1684,10738647185),(1685,8043618171438351753274),(1686,129207784661167),(1687,4169428079254035374094),(1688,554644290319046350903282720827),(1689,127005875372207),(1690,8855473096552765702206),(1691,132503433502889),(1692,684613671666475032),(1693,1089999768120082543),(1694,128658296504431),(1695,1035951073422860384),(1696,126457662636143),(1697,1058472370632253615),(1698,1008923972597653593),(1699,941321049181347944),(1700,1053968769125048378),(1701,100615851294873),(1703,136347697217651),(1705,118210050842799),(1706,4929207435027467398317500863725768),(1707,1094495670428688586),(1709,1117026313419071698),(1710,1117026313419055319),(1712,4464621029225755172881),(1713,1080990369439408224),(1714,1089994267609227360),(1715,1080966173405634672),(1716,1116994970424639603),(1717,1117025760978100344),(1718,9150566911255912357917),(1719,100617126535337),(1720,5608319137604343955480),(1721,837753100084658209),(1722,74962366969657562588635290),(1724,131953073193023),(1725,9150679561725776683165),(1726,96217536315537),(1728,102816619552921),(1730,10335994001),(1733,927843786075037774),(1734,594282250702166730546974163086),(1735,9150125554641588838432),(1736,136354072584312),(1737,136351925100664),(1738,136355146326136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c246b583d90f1d 0x1e1c23e856d1a5a 0xbc42e843899276 0xb9c171822b0b3e) (w 0x35d458487090f3a 0x1d1c0348c2d0712 0x11340b2893b10ea 0x3e404280570f0e)) (q (w 0x16e1ab805a810b 0x1f0207cc1c70fdd 0x5963b58773197a 0x20d2115c9710ef6) (w 0x1ed400342f1895e 0x1d44224872a8713 0x1d54224872e87b3 0x103e224864887b7))) (q (q (w 0x108649f84490c3d 0x2982240c97d0065 0x12bc50844d9813a 0x112c399872b0cd2) (w 0x26fc01985d5000e 0x13b60a8824689bf 0x137c68f809d1921 0x17546ae44df8902)) (q (w 0x25c452845358066 0xcc29a847b12ba 0x137e26f837b113e 0xfa41f08c4d153d) (w 0x137c03783888a6b 0x11c4ac87fa8a93 0xca2b2c4df0712 0x3242b2856d88d6)))) (q (q (q (w 0x20b22b2c549008e 0x7406689ab13d2 0x1fec0648bd70ff2 0x15c601985d5134a) (w 0x33407287c51355 0x11400b8945018a 0x17544d285710072 0x15241c480330b9e)) (q (w 0x27e226fc4df0aca 0x284498454988e2 0x104c214837e8acb 0x1dea2b8c033082a) (w 0x1ddc3b7877f02c6 0x2adc3bb457d8ee6 0x16062e385bc8aff 0x1dcc3b788cb0efd))) (q (q (w 0x165604e885c8b0b 0x1cca2dac82d0cd1 0x32a2fcc7470896 0x187e04e84c18982) (w 0xb8c2b8463380de 0x1362354c4df013a 0x1cca354c6a900de 0x69c003844b0b6a)) (q (w 0x32c0638069019a 0x2744e689bb137e 0x15c22dac6a90066 0x137c04e85b50036) (w 0x3ec4ba88168b6b 0x7344cf8387172a 0x31407280e11276 0xcc2da806f013a))))) (q (q (q (q (w 0x16d601985d509be 0x11ac4b346a98712 0x8e4064801f039a 0x1aa403780470ff6) (w 0x26c20e6c4df0066 0x137c2da81cd0376 0x297a0e6c0330bae 0x2cac37a44df813a)) (q (w 0x1c22587350e66 0x1aa605084128b6b 0x1ab637a84490df1 0x1ace3ad84490e69) (w 0xe221b6cac106d9 0xfcc4dd43898902 0x33407280e70cd2 0x120622589bf0066))) (q (q (w 0x26c438dc09d14f5 0x71c45247398902 0x6c67a85710b6a 0x32444de8945006a) (w 0x2744e6885f1302 0x112c399873908c6 0xcc2e585d5000e 0xcc2eb83891362)) (q (w 0xe2444181cc8713 0xedc23f87d0839b 0x14be0cd852e8ae3 0x31423186330711) (w 0xe24019806f013a 0x1afc22486c28b6b 0x103e20786448b97 0x3341ed80e71286)))) (q (q (q (w 0x269407289ab0422 0xcc0e685b50baa 0x21a20e6c3891a26 0x16d611c81c70136) (w 0x1ce634484490d19 0x10842df473f917e 0xcc2eb81cc8843 0x25c41bb891e839b)) (q (w 0x1d1e2488bd11076 0x1bc4c4846b0399 0x2dfa0e6c3890066 0x9345ed846d019a) (w 0xe2610485630066 0xa5a3bac2e30ac9 0x1e061f483e70ef6 0x18c454f82d10c4d))) (q (q (w 0x1fbe22e80328f8b 0x3342e7873b04f1 0x1c2a405c03301c2 0x92444a825717be) (w 0x20660688636902f 0x260c1db836d02c9 0xf1c01984df12e2 0x33c5bf416588fe)) (q (w 0xf8426f87809047 0x26140b248278066 0x1a8439c4165904e 0x20b60478950904f) (w 0xfac4d588c3081d 0x20f601985d707b6 0x21762e7825713b9 0xcc35983eb1356)))))) (q (q (q (q (q (w 0x23cc0b2883d104e 0xfac0e685d71092 0x332c29841658066 0x122407f848f0206) (w 0xf1c26f8971020a 0xcc0e683eb0be2 0x1c24563869a8a63 0x19f4499809f0126)) (q (w 0x7342f885310f02 0x59401983e107d6 0x14c6105885c82cb 0x26a401983eb1356) (w 0x1e0635989a5039a 0x11a43c0882d0e71 0xfac0b289a112e2 0x1d4a0b2c03307c2))) (q (q (w 0x217439c44498892 0x5963f781648f03 0x2122224c4490e59 0x20ba3f7c1cd0412) (w 0x230c32d482d819a 0x39c405882d107b 0x158c2c0480b8066 0x19e433d84f704ae)) (q (w 0x39440586770cfe 0x230c32e45818066 0x1042405c6970c72 0xdec4ec882d8176) (w 0x394073880b0b02 0xcc23685d701c2 0x3122c0c1650fde 0x32f42df485d881a)))) (q (q (q (w 0x1a44665886984ae 0xa5c244848f0efe 0x105c2158429085a 0x160601985c70b02) (w 0x20c23683a112b5 0x8042f8806b01ca 0xe863bd81cd0066 0x11b406680e10a75)) (q (w 0xe844bd80330b9e 0x16041d0c77b0f3a 0xf0229dc1650066 0x1fbc4174581905a) (w 0x594019846d019a 0x24cc04f8684905b 0x1a4434c82970712 0x3840e68849105a))) (q (q (w 0xcc236858106ea 0x1c2a1c4c1650a76 0xa5c499809f122e 0x1fbc1c4877f0d3a) (w 0x16041ba80e1019a 0x59429d803308da 0xcc236858106f6 0x21a4348438982ca)) (q (w 0x160614b85c70efe 0xdec44f8af91191 0x10ac214842d0b02 0x14ec0198389082e) (w 0x59401983a102ca 0x334070873e8713 0xcc2e7846d0743 0x26940e689a90412))))) (q (q (q (q (w 0x10ae1c481650d66 0xf6a29dc06b1af9 0x105c22485d711d2 0x10ac55d873904ae) (w 0xe244d086b30066 0x7841828b1c8893 0xddc168897f052e 0x11bc23c88c907b2)) (q (w 0x26a42eb87c507b6 0x10ac0b289a5039a 0x112401983891342 0x2bd459f80c482cb) (w 0x59421042d180d6 0x105c55d873904ae 0x26844d286b30856 0x59601985c70712))) (q (q (w 0x26d44bd84df052d 0xe260b280331362 0xf66003844b0e69 0xe2423683931305) (w 0x25ec2eb80070902 0x17e401989b51362 0x35c31c416582ca 0x14d44eb4389819e)) (q (w 0x1086019882b08f6 0x33407389430cb5 0x73437882090066 0x3942f888be8857) (w 0x73401985cf019a 0x1e345bd87568893 0x12062498563198e 0x95c39d895f0d25)))) (q (q (q (w 0x137e2e384810b7e 0x193a29ac1cd1779 0x394073867307e6 0x1e5a2c0c033019a) (w 0x3842eb86970892 0x2dec34947398066 0x78239dc7510f12 0x7860e68033177a)) (q (w 0x23cc0668c5f0e71 0xcc0e6884901ca 0x137a0f0c16503c2 0x1e5c3aa84df883e) (w 0x12042c347398d2e 0x120441e867e8903 0x175c39c873b095e 0x137c3a944818066))) (q (q (w 0x175c24086950f22 0x2dec3ca44818066 0x1d643ce878f0d36 0x220c0f0848109bf) (w 0x38407280e711e6 0x73442485d702ca 0x262c23641e18066 0xb6421045878066)) (q (w 0xcc0b2858712e2 0x824240442183c2 0x10426f81cd1092 0x11b455d82d11532) (w 0x175c0b28a9d03c2 0xb46210847f0066 0x331a240c8190cb9 0x175c2c4858b193e))))))) (q (q (q (q (q (q (w 0x35c33c44df8066 0xeec3ea473b8caa 0x1cfe01983e10192 0x11fc2eb8a9d09bd) (w 0xcc0e6884911e6 0x19644e186d289bf 0x1cfc02084df0cfa 0xf1c1f5853511e6)) (q (w 0x21240b2842105a2 0xb460f08033039a 0x10862c383b7113d 0x10842be86230afd) (w 0x1dfc5e887731112 0x175c0f082d10ef6 0x18e20f0c1650066 0x171c5ec865b15b2))) (q (q (w 0x59457e81e085a3 0x10864bd859483c3 0x137e0b2803303c2 0x271c665898716b5) (w 0x123c081848b0ef6 0x734082848901fe 0xcc0f085d709be 0x1c406541e182ca)) (q (w 0x594210803289bf 0x14d60f080070f6a 0x73459b82e312cd 0x78400387b502ca) (w 0x14d424580ff0912 0x14d41718a928a6b 0x5940f080070f6a 0x317c06b89aa82cb)))) (q (q (q (w 0x11406285cb00d6 0x1a84300808f081e 0xf6c4d8846317ee 0xe820f0c0330bae) (w 0x11b21d0c0330b9e 0x1fbc35983a103c2 0x5944d883e7134a 0x2b6c00341e18066)) (q (w 0x7860f087b502ca 0x19621d0c0cd1285 0x27a413e42d185a2 0x2ec05f84130042) (w 0x17c407380cd0b9e 0x118c0e685d701ca 0xcc231861f0066 0x33c13e40bb83c2))) (q (q (w 0x3374022880b128a 0x17c467a809d1302 0x7342eb85cf00d6 0xf0229ac033085a) (w 0x2ec236853510ba 0x7840b2803307ce 0x39c1d089ba8177 0x73401980e50be2)) (q (w 0x1a2c22586888743 0xf6407084490a6b 0x19a22bec0330176 0x26ea2bfc44b1186) (w 0xb14104857f192e 0x20ba1fac9bf07ea 0x2464b457f8412 0x33d42bf80d11376))))) (q (q (q (q (w 0x205c42482091046 0x734019842d0a6a 0x17e40b2828f051a 0x78405d83d90afa) (w 0x1c1fa88488aff 0xcc2bf85d708da 0x594147828d039a 0x2ee2be80bb0bf2)) (q (w 0x9f20b2c4491015 0x33bc05d43f58be2 0x7842ca80ba8afb 0x242c3cf40bb8afa) (w 0x19a4225866a83c3 0x1bd441a87048afb 0x333c385457f8c82 0x161e34287030e0a))) (q (q (w 0x2ee01985d50175 0x2ea2e3c5c715b1 0x23cc46145cb99e6 0x39407389ab081e) (w 0x187e0e689a90066 0x209c0e685311351 0x26a410588c3081e 0x1fdc1ed89a5039a)) (q (w 0x1ac64a83588a63 0xcc29889ab0c47 0xf6c359861f1362 0x82c46145318fee) (w 0x14c230fc1cd1352 0x1e52298c0330baa 0xcc29883530e72 0x1eec168466b8176)))) (q (q (q (w 0x173c2f883890cd6 0xcc2988355039a 0x1d1a2e7c0730176 0x1ce601980bb068e) (w 0x73403985f11285 0x15b62b680ba8e7f 0x734063809b174d 0xddc1df83210ada)) (q (w 0x2ec1a3883b12e2 0x14c439c847b0066 0x1dec2c28bd08adb 0x14c41a9832d0ada) (w 0x18e22b6c0bb0066 0x1cfc324865b083e 0x334070866b0b9e 0x2ec019853106aa))) (q (q (w 0x16160e680730be2 0x173e298884d0cd5 0x1522335c0d70e7d 0x19440b1c1630802) (w 0x194c324865b0cae 0x2a741aa866b0cb2 0x14c41a9856d08fe 0x16142e780bb0066)) (q (w 0x11fc54e81cd0be2 0xcc29883530ada 0x8aa200c0730176 0x11fc54e8347078e) (w 0x8ae05d803306a6 0x19b433b8b7b0cf1 0x384072865d0cfe 0x2ec019853106a6)))))) (q (q (q (q (q (w 0x1e5410485ce8a93 0x2ec019853106a6 0x19dc0b1867a8b0b 0x19f433f86750cda) (w 0xcc1a9847f153a 0x14c42b684010176 0x2af4190835882c7 0x2a741a3858502c6)) (q (w 0x212405d835308fe 0x14c42b684010a92 0x21a0b1c1cd0066 0x19cc112800b00d6) (w 0x15240b1810501fe 0x7342b6822b0802 0x2ec019834d06aa 0x35c1f9400b8a62))) (q (q (w 0x1ed4005800682c7 0x8960a88b6c8017 0x2e01985d50015 0x2ec2308ae506bd) (w 0x1a5a115c0330016 0xcc070822b0892 0x8ac22486908457 0x260a115c03301c2)) (q (w 0xcc686837b12f6 0x1a5a190c00b0176 0xcc20b842d0b8e 0x1fdc3ca8cc70e36) (w 0x8ae115800b0642 0x8ac1acc5d70ee5 0x1fdc3cb422b8066 0x17c40b2422b8456)))) (q (q (q (w 0x39c07280e1039a 0x59611585230066 0x33d42f888c305a1 0x25ec1ad82b7157a) (w 0x105c17f8429085a 0x2c05d81cd0066 0x2a168c3210456 0x59416883218e36)) (q (w 0x205c55e8bb682cb 0x1a7415b865b01a2 0x10a4216897b06b6 0x2ec019846105fe) (w 0xc840e686f10016 0x8ac0b2879d0856 0xade0738cdc82cb 0xa3c14983670066))) (q (q (w 0x2ec115852302ca 0x2ea4063422b8016 0x16044bf86c90096 0x27044c3876b08e2) (w 0x1b943b787731996 0x123c081848b0ef6 0x594082848901fe 0x734019822b06a6)) (q (w 0xcc2ea800b0176 0x8ae3b9829682cb 0x26fc2e583a10641 0x28ca0b2c1650fee) (w 0xc8610582d180ca 0x172c005859502c9 0x2692005c0330baa 0x1e0435941658c3e))))) (q (q (q (q (w 0xd9e0e689a90416 0x26ac20780d7055d 0x1a8401985d707b6 0x2694359824d06ce) (w 0xcc2ea86ad1356 0xd9e1738d56855f 0x11ac38d43a18016 0xabc1f9c0bb0066)) (q (w 0x26c4e642af8b96 0xf6c0b2840f0803 0xabc01989ab0bae 0x26fc0b189ba82cb) (w 0x17e41bc835f06b6 0xe8420889b50afa 0xcc0b2809f0b96 0x13ba0b1c2af0176))) (q (q (w 0x28e45ab435b82ae 0x11845ef800b039a 0xfcc04f80bb0066 0x58e157816302ca) (w 0x58a0b2c2490909 0x285a0b1c0330baa 0x25fc33c42af8712 0x11bc157867d0cea)) (q (w 0x180411e8945121a 0x11ac023816f018e 0xd4c1a381cd1092 0x2ec019834d06aa) (w 0x17540b187390016 0xde413341cd8066 0x222c31484891542 0x73400387b505c2)))) (q (q (q (w 0xd341a983470016 0x73605d803302c6 0x31c4aa847d1219 0x11ac005804705ca) (w 0x1ed400380bb0066 0x10820e6c1cd02c6 0x2c0e6888b0912 0x58c1a68353068e)) (q (w 0x2f5a0b1c0bb0066 0xcc03580e5192a 0x122424684e8839b 0x7360e68162847b) (w 0x10b429a80d113a9 0x104c3d089bb137a 0x27466e82e710be 0x2c019816301ca))) (q (q (w 0x1fdc29881cd137e 0x112c37a83d9049a 0x1820b1c1cd000e 0x186040808703ba) (w 0x14c40b1845f1595 0x58e019800b0176 0x16520e6c1cd000d 0x1ed444584891052)) (q (w 0x58c1a38353039a 0x2e00580bb0066 0x9da019c3890901 0x33c34240bb912a) (w 0x2c2e841638cca 0xba2133cd1b039b 0x14443c542af85f6 0x2fe43a9435f8bba)))))))) (q (q (q (q (q (q (q (w 0xf662f882788743 0x2c021edc00b1155 0x28ac3b443f38016 0x36c322440f8016) (w 0x36c32944218e4a 0x112600584588857 0x29b2225c0891509 0x2c0cb44598016)) (q (w 0x12060358cd688c3 0xe82298c00b08ad 0x28743204535849a 0x15266b980db00d6) (w 0x15b6005826114a5 0x11e418286310879 0x17c40a2457d8876 0xa2c14684368b03))) (q (q (w 0x171e06e84808b0b 0x174c3998c630cd2 0x10e41308725049a 0x10ac3b045cb8bae) (w 0x173e0058b908857 0x29c06e893b0b01 0x187e24084388bf3 0x17e430f8d130b01)) (q (w 0x17e62e985d70872 0x193432181a10cb1 0x934130864b0c76 0x6540c986a10016) (w 0x17e467e8a490332 0x175c21c82290fe6 0x64e00585d30b96 0x1fc33780d70c95)))) (q (q (q (w 0x1fa0d0c6a100ff 0x120635080cd0902 0x64e2eb84390326 0x172e06e808f1921) (w 0x1da4638840f0cb5 0x175c21c84170d42 0x145c39141938326 0xc14052440f8ea6)) (q (w 0xf02052c43b08f2 0x11bc6ad45f995ee 0x2c11482bc8c3f 0xdc644f8370857b) (w 0x1cb231dc00b15a1 0xaf41afc5dd06be 0xdac3fe45dd8326 0x11e43188a9f0c4e))) (q (q (w 0x192600584170f4a 0x2c57c8b170c51 0x64c32482bc8c9b 0x12242bc45dd8bba) (w 0x14440cb4649820a 0x8a43f9800b0e46 0x65e0c985dd0eaa 0x17760c9835f0ad9)) (q (w 0x15f4052848d1575 0x65c2ee843b0962 0x8a43f982611a6a 0x65a21dc00b0326) (w 0x11416944b18baa 0x12c4052853485a7 0x14d621d8193082e 0x11245a6806b1551))))) (q (q (q (q (w 0xcdc2c28535082e 0x1d5439184b10e96 0x1e4221dc1930876 0x12c63bf8aa70c9a) (w 0x1e5c39a85110579 0x1dba0c9c1930876 0x11740c942bd8c76 0xff42e384388877)) (q (w 0x64c21d85850736 0x14d663e876287fb 0x14d45408ae10cf1 0x1d822eec00b0b82) (w 0xe4061464d91d2 0x1c9454086688187 0x9342ee466b8016 0xfc41e38261082e))) (q (q (w 0x65c1f8866b0ba6 0x1fcc0c983c70876 0x33f22eec4170452 0x2c1148b1d056a) (w 0xfc42e987630342 0x174c5708b488d5b 0xf1c13084170a62 0x29c06446b387e2)) (q (w 0x1ab238dc06f0ff6 0xfc433584390d66 0x177420b87f3078e 0x10dc18282fb032e) (w 0x8a40c9839b0876 0x17765538790832f 0xff41f88a810cfd 0x65c3b483c7082e)))) (q (q (q (w 0x64e00581930876 0x122407f848b166d 0x1c9428b8760832f 0x4ce125813287fb) (w 0x11e421dc2a10605 0x1ca4553876e8cd7 0x1ace2eb84388d5b 0x33c06884010c6d)) (q (w 0x26c4e683888803 0x2f7a200c4010cba 0x344c56a83d90492 0x16de2db873487b3) (w 0x64c35983d90b0d 0x100421c8463082e 0x64c35985870872 0x1ac56643d9882e))) (q (q (w 0x118c21c440181ca 0x2c1af8ade8e73 0x161c20083d88e7f 0x105c21c86b30326) (w 0x1c2c52c870487b3 0x1742200c6f50e06 0x1ace00585878fd2 0x2b0a3a3c7f31a26)) (q (w 0x1ce43a34781872a 0xf642be85d70f4a 0xc1417d835b0872 0x10e42be8781087a) (w 0x293a1ecc3d917ee 0x333c382457d84ca 0x1944085863e8e73 0x10e42ea83d88c7f)))))) (q (q (q (q (q (w 0x10e6022802287b3 0x174c21c81511469 0x1e062e786fa8e8f 0x17423d0c6f50c82) (w 0x16d43e180031a36 0x2c3a387a10b6b 0x64c20b80dd01be 0x29c06682af0996)) (q (w 0x29e1ec85d7015a 0x2b62e786a10c81 0x2b22e8c1b11a65 0x2b62eb86fb082e) (w 0x35cc06d853b0c81 0x175c37a86fb015a 0x17b2056c19307b2 0x5f465945ed8016))) (q (q (w 0x45c0ff8b2500da 0x2e6c056417d838e 0x1e82056c3d9014e 0x16d23a3c4170bae) (w 0x132c0c987470016 0x2c2fc40ad815a 0xf6435080ac8b6b 0x17e600588de815b)) (q (w 0x1d1e36187530a2e 0x1fa2a4c5490df5 0x24435080c500d6 0xf6405380ad0bae) (w 0x2b40c985d70a92 0x2bc07740a787b2 0x1bc2c840ad9736 0x100a2c8caab038e)))) (q (q (q (w 0x24446744038016 0x10d465b83708f43 0x187c52c47b58866 0x1c2c382863b06d6) (w 0x187e20b86f50e06 0x1eee00589ed182d 0x1e2c20287bd163d 0x1c5c357876d0f1e)) (q (w 0xaac3dd84b107b6 0x105c24485551576 0x2c1b584350866 0x2aec0dc827287b7) (w 0x1ca439986db0f76 0x28a40774273882e 0x44e55d8b0d0226 0xf6c13984b1057a))) (q (q (w 0x117456a837106d6 0x10cc20b817d08c6 0x1f0c1ed4371886a 0x1ed415083c300de) (w 0xdc42448cb71576 0xdc421d8aba87b7 0x9cc25882bd07b6 0xdc421a84170f86)) (q (w 0x10cc1ed8a9f06d6 0x2864304894a84e7 0x187c2ec83db04e6 0x64c1ec84cb014e) (w 0xaf619b878a84e7 0x11d430c85ff129d 0x23a419b825313f2 0x1c2c38286fb059e))))) (q (q (q (q (w 0x1a8c37a87030dfa 0x92460b42538922 0x1d8452c876286e3 0x2a427643db8ed2) (w 0x17540568252880b 0x10e2056c4170a8a 0x258426d42538122 0x10e61af87350e5a)) (q (w 0x9cc05381930159 0x4ec21c40ad87b2 0x251c13e4439848a 0x88461a86a1019a) (w 0x4c2a985970402 0x176c660809510ce 0x53400587c30006 0xefc24e894b144a))) (q (q (w 0xf64056846f0802 0x10ee1398193014e 0x1b6c33480d9178d 0xf6a258c7250e5e) (w 0x25461a80cd08ae 0x115e00583c708de 0xc6c18c82cf0579 0x115c25842bd8016)) (q (w 0x105c4a587c30006 0xc1c1f885db0baa 0x10ec0058489167a 0x9cc056846f0802) (w 0x10ee0c980a707b2 0x90c00584170ae9 0x115e29a87688487 0x10ec1b585550485)))) (q (q (q (w 0x29c23784010996 0xa6415e42438326 0x641238555077e 0xf6c1af80c7006a) (w 0x64c2008c1708de 0xaf620b846f0996 0x71c673811503f1 0x2c3508c72877f)) (q (w 0xf1c1f884b107b6 0x2bc0548249057a 0x33041df87c30006 0x1004121825b04b2) (w 0x29c1ec85d508de 0x2b413984170326 0x66c57940a98016 0x1c1437d8cfd0487))) (q (q (w 0x2c37a87030e16 0x41c08f84b4857b 0x10e423a814d0c32 0x12442a28095048a) (w 0x23a439a86a50e4e 0x1cbc39687350ae6 0xfca04ac41706e2 0x251c09d817f0bc2)) (q (w 0x2445ef80df048a 0xaf404a800b0006 0x1f0c14984170baa 0x2562ea82bd1296) (w 0x24e42f0807f0891 0x25412487a10d42 0x10dc20b85d5057a 0x175405680a90c62))))))) (q (q (q (q (q (q (w 0x132c1ec819304e6 0x20741d04095814e 0x44c237855509b6 0x1d4c27b84cb082e) (w 0x1d3c3da87550eb6 0x2a44f581cc8153 0x32dc55d82a10786 0x2b82054c74f0996)) (q (w 0x5f43a340ad97e6 0x132c054874b015a 0xe82054c7550df2 0x3be07781138492) (w 0x1d2c07786250d85 0x1d5427b80a90baa 0x1c8c3ad86f90ea6 0xf640c98417012a))) (q (q (w 0x1c2a04ac0a706be 0x105c37a87030c76 0x1e3c4dc878a8153 0x47c2e085bf0d5e) (w 0x2aec0838aa70556 0x1ab460b85dd0e7a 0x2bc3048a1915aa 0x105c124825904b6)) (q (w 0x2a425b847b0996 0x11ec3188a9f06d6 0xf640c980a7012a 0x2a405385d88153) (w 0x12dc20b81128153 0x2d1c3a540ef8eb6 0x1d643a884af01de 0x1d6c37c87530eaa)))) (q (q (q (w 0xf640c980a90e46 0x2a9a054c095014e 0x11438d40ef8fd2 0x1bd438182bd01de) (w 0x175405440ef8baa 0xabc0a882528227 0x11ec3188437060e 0x2a40c980ef0226)) (q (w 0x47e1ec80a7012a 0x29c08f87c30e7d 0x71c202894a823f 0x3bc2c8811e82fb) (w 0x64c1ec80a70152 0x25423d81130b0a 0x1d2c0be80ac812b 0x1c8c26583d90226))) (q (q (w 0x25437c80a70eaa 0x18943a540ad8326 0x1d6c27b87230baa 0x1d4c3aa80ad0d86) (w 0x25605380a9012a 0x29409e87f30b0d 0x29e0058193012a 0x29c02bc00b00ad)) (q (w 0x2542eb80a50df6 0x2e02053c1930e12 0x12bc2bf84970076 0x43c23784790e02) (w 0x144404a870902aa 0x64c37a80a70e0a 0x1fc45068cfc814f 0x64c3f9800b0dea))))) (q (q (q (q (w 0x92453440a7814e 0x2e6a054c2790322 0x21e2056c3d908c6 0x2322077c30505f6) (w 0x10dc089c3950736 0x2b42c280a501de 0x1f12077c0a7012a 0x47e23c81970cd6)) (q (w 0x25407785d71a6a 0x5f607787c30016 0x42c0bfc2091359 0x1e24378879d1916) (w 0xc0be859d125e 0x175c08f87a50f86 0x3be005809501de 0xf64077815b1af5))) (q (q (w 0xd6a077c0a7012a 0x44c21b830505f6 0x2942c280a7023f 0x47a053c09501de) (w 0x29a077c0a50b0a 0x42c375411f8baa 0x36459a415b8f06 0x152459a870482fb)) (q (w 0x64c20b86f50df6 0x47c05385d307b2 0xc1417d84ef02ae 0x2942c28113086e) (w 0x5fa052c095023e 0x1d543a8810b095e 0x175c33586c30f4a 0x2541ec8abb015a)))) (q (q (q (w 0x1b7c0c986f90e9e 0x25407780a50eb2 0x29e05281930df2 0x1e8433640ad8baa) (w 0x174c3aa40ef82fa 0x1d2c37c841701de 0x64c39183d9015a 0x28ba053c0a7014a)) (q (w 0x29c1ec86f9104a 0x25605280950326 0x9f2052c06b1429 0x288c39240a78152) (w 0x1a5c06a87628153 0x3be06a8b34815b 0x1e3a089c93f0e65 0x1e4208fc7330a2e))) (q (q (w 0xeb20bec7350a2e 0x2c22d417f8016 0x65e00584068327 0xeca129c00b08a9) (w 0x2c1da42738016 0xabe00583b08557 0xeba15ec00b0811 0x2c18b42fb8016)) (q (w 0xc660058318862f 0xc4a18ac00b0629 0x2c18d43138016 0xd6e00588968637) (w 0x2b72000c00b0001 0x2c4fa43718016 0xe860058b288737 0x316a001c00b0005)))))) (q (q (q (q (q (w 0x2c62943ad8016 0xec60058cfc875f 0x294a1d9c00b1a45 0x2c17a43b58016) (w 0xefe00587c685eb 0x2afa1ecc00b0ad5 0x2c44243db8016 0x10060058a4087e7)) (q (w 0x2c22202c00b0a4d 0x2c04244078016 0x21628a81cc8017 0x1162204c18b0005) (w 0x1941394437883e 0x10ee14c82728873 0xaaa22ac035195d 0x1a6222dc29b06de))) (q (q (w 0x174c3c943a18742 0x125e2ea876488eb 0x15f205ac2990169 0x51438344b58492) (w 0x136e20c85ce896f 0x15f40c88d330005 0x29243cd452784f6 0x152662f86d08a6b)) (q (w 0x1e4a2a9c0d70f5d 0x10643cd456b8bae 0x15d619684488ae7 0xc622bfc94f0f19) (w 0x2646694585866e 0x1076097841c8b0f 0x64a2c8c0db04f9 0x174c3cc45bf865a)))) (q (q (q (w 0x7322edc2110b9f 0x1a8432b45dd8a26 0x186606a80db0d32 0x187e1308ad50e0d) (w 0x1145b44625839a 0x1a9628881cc8cd7 0x1892356c09b16ad 0x118438380911a96)) (q (w 0x34434c842d09fa 0x144430c8765019a 0x175c3c9898b0e62 0x1abe30c87650cae) (w 0x32427e80690c49 0x334357803919ba 0x262c39846258a22 0x15ac30c87650c4a))) (q (q (w 0x25a2312c6190eca 0x11b44fe830b019a 0x1d943bb8625019a 0x11b44fe80290c32) (w 0x1d943bb80cd0c4a 0x1f406440298c32 0xa40ba803900a6 0x18942eb80cd08da)) (q (w 0x1e4a014c6190eca 0x13cc2bf407d923a 0x273400f8613003a 0x1444196879b00fa) (w 0x1e4c01483550e62 0xa630c87650bae 0x66c00181911905 0x18643b285d70f26))))) (q (q (q (q (w 0xc120802904de 0x1e4c014826f0336 0x18643b280cd0bae 0x82422980b68053) (w 0x1bb430f800f034e 0x352c06387990f26 0x1d9406685d50bae 0x34434c86250c32)) (q (w 0x1a6404780290cae 0xa6014865701a2 0x195c06786a10d31 0xa6014867b01ae) (w 0x15f203ec0e30d3d 0x102c31340b784ae 0x9be5e386ec82eb 0x278a185c5130bf1))) (q (q (w 0x9ca15cc2bf0572 0xd418d42bf80c6 0xd561ea82728637 0xc62229c0630555) (w 0x10b412f457f8676 0x2e5c0c346199646 0x187e14c82aa830f 0x169a201c36f0805)) (q (w 0x41a312c13b08de 0x1abe0a88929028e 0x310238dc3d1161d 0x13c1b44727813e) (w 0x1cf66898ad486d3 0x41a39fcb970315 0x124640474798a2 0x64640476d82b2)))) (q (q (q (w 0x1ed601085648f1b 0xa13ac24b04e9 0x1ed40ac47bb9022 0x1c1c07586f88f6b) (w 0x1bec48a868e8f7b 0x1f1e28a87608f8b 0x9e23f7c7c30005 0x2d0c3c447f780fe)) (q (w 0x29e0a980a68ffb 0x2ca3fac7f504f9 0x6426f480b9862 0x205e2cd81cc89bf) (w 0x73240cc5131365 0x143c0e6481d8a1a 0x6160c283289047 0xca2412c5190399))) (q (q (w 0x135c0cb48278082 0x14740e644d78b82 0xf241e686049053 0x20be1bd81ca905b) (w 0x20c241ec24d0469 0x146c0e64831834e 0x9342cf85c090bb 0x221604d84ec90d3)) (q (w 0x63a44bc12f1875 0x22140fa889f808a 0x1c22442c15110ee 0x205c3b048a58412) (w 0x2c8c0ab88b1044e 0x212c13c4227848a 0x31c43d8249019a 0x1936356864c9157))))))))) (q (q (q (q (q (q (q (q (w 0x5c401188e91a1d 0x1d8c3268237172a 0x92405788ab0ba6 0x31c3b48417044e) (w 0x1abc2fc86c482e3 0xff4123824503ae 0x2b2c2ca8d110042 0x1da43ae81710d52)) (q (w 0x1ab40ab8b0482e3 0x10e61ea8438844f 0x1e4a326c3cf0a61 0x55427948ab8616) (w 0xb841b948bf85ca 0x230e256892286e7 0x1f7a465c0d9161d 0x237e0a9818b024e))) (q (q (w 0x2bb2472c1571411 0x7040fd48e7895e 0x23bc20a48f7842a 0x1eb40e648ef8826) (w 0x1cac52a8720920f 0x13f439187310e5a 0x242e1e88c428e57 0x24562988c69055d)) (q (w 0x19ea48bc19b129d 0x73248ec67f0b32 0xbe4180492d89fa 0x1b0462786c28603) (w 0x9944f249318da2 0x229a49cc5f50d4e 0x2262233c32908ce 0x12e42fc48a7808e)))) (q (q (q (w 0x1bc27e89310ba6 0x71c03181f5114e 0x1d8c22b852e927f 0x1d8a4a1cc0d0a5f) (w 0x11c444947438e86 0x30e4238c54b0a9a 0x224e61b84fd000e 0x1fb44a18d470651)) (q (w 0x224c2b08597095a 0xf1c0238c370e86 0x7c40dc85d50972 0x71c03785d300d2) (w 0xf4453947ed927e 0x24fc3f686610d82 0x7d4453806900de 0xac01380f08fdb))) (q (q (w 0x1545cb8244804f 0x26c00680c701e2 0x26c2458cd2801b 0x8c18e800d029a) (w 0x41c0a685d5004e 0x12ac2538aad0916 0x70402380c70fda 0x11fc04d806903ea)) (q (w 0x17e4498400d838e 0x14ba013c35f09fa 0x1d0c61b8943168e 0x165c2b084708057) (w 0x1c61c802b095a 0x1cac61b83c709fa 0x2e6401389390006 0x1bc031835f08fe))))) (q (q (q (q (w 0x7d42e9800d00d2 0x360dc81c703e2 0x34013c151113d 0x17e4368400d83ea) (w 0x1562fc86ce8057 0x1102006c5d50019 0xc36284719272 0x1b4436185d50d82)) (q (w 0x12ac27e830a8957 0x13bc45a88b68957 0x1543168afd05ca 0x55c27e84ab0d9e) (w 0x71c006847711ca 0x1bc2e981f500c6 0x16c42fc400d80d2 0x12642e9877506be))) (q (q (w 0x26c03781c7001a 0x1afc48586ca80ab 0x63c5cc86c50cc2 0x1dd402a85d5000e) (w 0x120c23f82371882 0x1a404d800d0932 0x7d403181c700de 0x1560cd8796801b)) (q (w 0x120e2f08c9b0ec5 0x1d8a24cc62d0399 0xb9423f44ab8a26 0x17e2297cb8f12aa) (w 0x24e429845e19a36 0x13ae0a984ea8e57 0x1fb6380859f0f11 0x1c1438584450df1)))) (q (q (q (w 0x224e2d5874a888b 0x83244fc25b1295 0x86408348b7838e 0x4a446e81069217) (w 0x24fe66685309263 0x1c124a1c5d50df5 0x45c5cc49518ba6 0x115e22b84dc92b7)) (q (w 0x1aea26ec94f0e69 0x313a4aec2610136 0x11c4353405980b2 0x14ac1ea8a8688e3) (w 0x15143ba86c308e2 0x18c33082610d76 0x11c635c806f0d82 0xa643538939131d))) (q (q (w 0x84644832b08d6 0x31c23886d1136e 0x18c03780470d82 0x298435c82610d76) (w 0x14ae0348a6088e3 0x1ae435f895d08e2 0x98c424447184c6 0x1aee13284708d73)) (q (w 0x1afe11f8927036d 0x157c0a380eb0e0d 0x175c0fa81b7000e 0x24a40c7837d08f6) (w 0x3224146829f10a2 0x984037801f1122 0x2de44b382c90096 0x2240cb40eb87fe)))))) (q (q (q (q (q (w 0x1724075c0eb10fa 0x65e26989670592 0x1be24aec95910f9 0x322454a818f106e) (w 0x9840cb895d003e 0x1d4a0cbc9670096 0x3aa4aecafd152a 0x259c16485c915fa)) (q (w 0x2232075c19712ba 0x12c0378d4302aa 0x257e025896b032f 0x1afa39cc7390e05) (w 0x544453892903ea 0x1afe43b88a30136 0x3ac1a9895f0e72 0x1aec02586b904c2))) (q (q (w 0x1afe02586be81d7 0x19043818b850e09 0x98419683530d7e 0x1afa39cc6b90d76) (w 0x2a5437c86bf8bae 0x1aec35c82610e72 0x65c4b5895c8e73 0x3ac20f873909a6)) (q (w 0x3ae35d804b0d72 0x206c300809b0d09 0x1a1239cc04b04c2 0x98439c80e10d7e) (w 0x3ae35d86b901d6 0x3ac35f82610e15 0x229a075c6bb0d72 0x1ae404d8151106e)))) (q (q (q (w 0x32a44cc46bf8d76 0x83422087068e73 0x223437c81f508f6 0x1ce401082e3031e) (w 0x1afc37d8007199a 0x18c0378069032e 0x1aec02586b904c2 0x23c43e444181d6)) (q (w 0x256457485748d7f 0x98437d809d011e 0x12c06480cd10fa 0x3ac35d844110ee) (w 0x74446832281d7 0x3224027818c8883 0x1ef239cc88d022e 0x165c0038c491406))) (q (q (w 0x31e24aec261155e 0x41c4ae8c2d0016 0x21bc146828f06fa 0x7cc5bc88910532) (w 0x63c22381a9009e 0xb2401082e310a2 0x273439c847b0fba 0x65c35084411036)) (q (w 0x6b4031806f00d2 0x13c4ac41a98096 0x12c06481ad9906 0x1aec07581a910fa) (w 0x21dc35d40eb8d72 0x6a613080eb0dea 0x21cc13088990de9 0x20dc07586bb02ee))))) (q (q (q (q (w 0x1bd40d4809b02a2 0x98435d86b901d6 0x41a0d4c1cd01d7 0xbe419441f39ade) (w 0x22cc47442f98656 0x12862508ab8888f 0x101a35dc00d03f9 0x227c34447398042)) (q (w 0x21be10c83af1982 0x1cd40e385791476 0x1c943998721079e 0x21cc03488f690e7) (w 0x318a439c5d30bae 0x19a444fc94b0492 0x1ccc2eb872510e6 0x227a439c0eb0ba6))) (q (q (w 0x128c47f489f81d6 0x1b42bc81ff10de 0x227c33488db1962 0x1cd4399887300ae) (w 0x174c2eb81c70e4a 0x41c1b0899e90df 0x236c658806d0432 0x192455980570cfa)) (q (w 0x845d14873838e 0x23de191800a913f 0x128c59283d31215 0x841a4832b13b6) (w 0x26dc64481690032 0x30b447b894b0136 0x71c32483c710e6 0x18c4c748ff8ba6)))) (q (q (q (w 0xa642518007135e 0xd24195895513b6 0x192464480190042 0x71c5ce85d3038e) (w 0x54c0e748ff91fe 0xfbc2bc899f08f6 0x23dc43988db00da 0x192447f80570cfa)) (q (w 0x150a0e7c5d3038e 0x6ac28288b5063e 0x133c683885b124e 0x15e410c899f08f6) (w 0x71c46d8cb100da 0xc8c3c689b6863f 0x73c33785d3063e 0x32244ac8246863f))) (q (q (w 0x9244ef8484899f 0x8040e3894b099e 0x1a442381fb0006 0x71c0e7866f063e) (w 0x9241ab87f6839f 0x1d9c108894b099e 0x73c03985d3038e 0xe741c98d1c863f)) (q (w 0x19242678ab30692 0x16fc267439d838e 0xe7461681c701b2 0xc7c0e780730ba6) (w 0x26c62389da839f 0x19240e784cf0692 0x64a0e7c5d3038e 0x73c437431f879e))))))) (q (q (q (q (q (q (w 0x2e720e7c0eb0bae 0x64063439d838e 0xc0cd827b019a 0x9241ce823b02a2) (w 0x219c0e7872f01d6 0x339c50c439d838e 0x2ddc12f44858b1e 0x12144a583d30bb2)) (q (w 0x252c0b48019164a 0xe42242c1c7173a 0xcac3ee847b077a 0x17f424781068723) (w 0xe4408a84a30ab2 0x5a400c80210656 0x121404d89b7145e 0x21821c8c94b038e))) (q (q (w 0x5a449884859982 0x76c09481c7136e 0x33041b0899c899f 0x5c1958d150946) (w 0x4a40ed84cf003e 0x252c1c881ff03f6 0x73e0e7839d038e 0x7ec0ff84cf169d)) (q (w 0x324433b4391838e 0x7e21cec0cd019e 0x252c2d841f98d76 0x1e2c1ae8542899f) (w 0x9ec32981910336 0x104c1ce850908a2 0x1cb4265876f0b92 0x4ec00c80211746)))) (q (q (q (w 0x127c0508003136e 0x1a541bc847b022e 0x9642658a191a3a 0x133c12481e307a6) (w 0x1dbc2d885c90202 0x1aa40578a1a86bb 0xd741cec4cb04be 0xd7601081690032)) (q (w 0x16c41ae80a1136d 0x284265435d8996 0x16c41ae894a87a7 0x1da4606840686bb) (w 0x31c0348981019a 0x8ec2658ce90826 0x8400c85b11296 0x8ee0fd835d0b36))) (q (q (w 0x8ec1aec3d3136d 0xd742d8423b8b62 0x5ae246816a86bb 0xe721e9c485020d) (w 0x252c0b480190042 0xd744a581db0b62 0x5a653f823b0b62 0x8ee32085a90ca5)) (q (w 0xd7634285a90d29 0x196a1ceccdd0ca5 0x121606680d119ba 0x26412380191435) (w 0x334242869d093f 0x127a242c4cb14fe 0x127e2658a7f019a 0x127c34a80d10739))))) (q (q (q (q (w 0x132c06684850b36 0x11c62388002873b 0x19aa242c14f126d 0x14442bf449f8292) (w 0x142659380ea899f 0x3aa2bfc84101d5 0x32e4075458f990e 0x3d607a8b308bfb)) (q (w 0xe1a220c0170881 0x26c35743878136 0x191e13286468c93 0x2ea335c2650fc1) (w 0x9c424340bb84c2 0x15e2bd8056890f 0x19222bdc59911d5 0x17ac3744649808a))) (q (q (w 0x1abe0a88a7e8bd7 0x16c235dc5d30f1d 0x132c04f824719d2 0x1374396478d94fe) (w 0x24844a38cbb166a 0xa2c15285d302e2 0x3744e2841711de 0x31c20980e501c6)) (q (w 0x1abc00180190042 0x1e341ce81690b92 0x27c12385b110c6 0x5a426f8a7f0996) (w 0x132c04f82470f1a 0x394063417194fe 0x91c0b4801909be 0x1e3453f84cb013e)))) (q (q (q (w 0x91c1ce873882d3 0xf3c53f84cb013e 0x1e3400381711b2a 0x23320b4c169191e) (w 0x214400141718126 0xe7613e8c5f0322 0x137638b85a90de5 0xc9a26fc0a109d9)) (q (w 0x1a3a276c7a912f2 0x167c0e646af8116 0x1f763f981cc8f1b 0x12823f0c10903f1) (w 0xdc69744a18576 0x1bec2b6874a8fef 0x167c37d456d8ed2 0x106433648418ed2))) (q (q (w 0x64c22483d1181a 0x35cc37d485b874e 0x21be2ce86f090c3 0x21ce33282110e11) (w 0x1d6a093c12713e5 0x69c3fa48cd9866 0x229645286d68feb 0x23ae37582090f29)) (q (w 0xc5e18b86111935 0x1cd2308cbc70cd1 0x184436d48f78832 0x23fe1e38a368c23) (w 0x1c2a485c5a70e05 0x225644a868504ae 0x1ff4085886f11a9 0x235647b872290df)))))) (q (q (q (q (q (w 0x1e1a47bc1af19a9 0x1052498c7330a36 0x13ca41fc413107e 0x36320b5c4e902d6) (w 0x49c0db495d8096 0x324027895d0296 0x350c5b6806f0096 0x320c00e8afd05ca)) (q (w 0x1eb43d2804b0972 0x21f403c881a824f 0x25765b9872e80f3 0x257e36b85a50dd9) (w 0x1bfa4b0ca6b0de1 0x192a4b5c74f0b56 0x23e647c868f01a2 0x19920bac1750aad))) (q (q (w 0x5d24bac67f0b3e 0x12b42e985c514ba 0xb044f182ad0fda 0xb0c00382bb14fe) (w 0x5d626487f3162a 0xaee3be859f0df9 0x25d20bac58d02e9 0xfb43cf42c381b2)) (q (w 0xa643df82ad000e 0xfb653f87f3162a 0xa16fc2e705bd 0xd8c37a458d96da) (w 0x17142c2879686c7 0x1614382479f9082 0x21042e2879f0b3e 0x1fcc0668a1a8b0b)))) (q (q (q (w 0x105c382879f966a 0x1e7c3cb4979806a 0xd420b89790b3e 0x1754420843f0b0a) (w 0xfb4146828b0ba6 0x25021f6c36302ea 0x222c2cb8551012e 0x175421f83ed0572)) (q (w 0x2c54145828d02ea 0x25e53f87f30ba6 0x3ec285801d09dd 0x23bc1cf8597099a) (w 0x12245968479052e 0x28820bac2e10c4e 0xb840ba830505fe 0x29dc4ac894c82eb))) (q (q (w 0x122423c81750f4e 0x174c58a82e10c4e 0x5d604b8a7f0fe6 0x1dfc59680ef0d39) (w 0x25c3f984170b3e 0xd8c42085d311ae 0x2cd446b40ef82ea 0x1a1406a83631082)) (q (w 0x5d407786ff165a 0x1fcc2e984171082 0x225413c40ef812e 0x2cb434e85c901aa) (w 0x25ec07782011082 0x5d62cf877f0fe6 0x2c203ac07502e1 0xc0cd807502ca))))) (q (q (q (q (w 0x2164049802f0482 0x36c110821f0cb6 0x1fcc2e480cd0586 0x596420820111ae) (w 0x21042cf88d7166a 0xa2c2e98417087e 0xd8c0ba8097051a 0x10c32d42b98baa)) (q (w 0x317c13e8003034e 0x594100859f0b92 0xb843d485d5087e 0xa2c14680970572) (w 0x29fc3f9859f02ea 0xd8a021c5d311ae 0x235c0238097966a 0x105c2ba8c2282cb))) (q (q (w 0x25c4208a7f0fe6 0x174c46b841702ca 0xe419840979082 0x1d401780b102da) (w 0x87c32089c90012 0x24c16180db0442 0x33406a8685165a 0x10c37f87f3012e)) (q (w 0x262ea80ef1082 0x2722017c3370e09 0x10e08280ff0206 0x1d6320859f0cb5) (w 0x25e3f982e714fd 0x2c6342859f0d39 0x2522077c4791219 0x2604b87f30012)))) (q (q (q (w 0x25e3978caf0f05 0x1f220b2c0dd1435 0x5d629881930666 0x3d6118815d01e9) (w 0xa741a482ed0745 0x8c609d85a682bb 0x159a15cc51d0bf1 0xa8c48f83951076)) (q (w 0xbfe287876a8587 0x1912198c51b0cd1 0x1eaa199c651195e 0x77404043ed895e) (w 0x6e40b441dd810e 0x13361258688887f 0x19622b3c2070cd9 0x5a22bac76701b6))) (q (q (w 0xf022c2c5b1038a 0x19ba2d3c37707ca 0x1a3a3cfc65d01aa 0x14743d847a9819e) (w 0x90400e8b608f57 0x1f260578b948f63 0x13c65ca817309e1 0x142c27188b50489)) (q (w 0x2662271c627060a 0x25ee151897985ca 0x25f62b181bd0f99 0xdb6252859306d9) (w 0x164e5af8c13052d 0x6a22dfc3cf0b7d 0xc340e741a9861a 0x2061c9808092ff)))))))) (q (q (q (q (q (q (q (w 0x196a4c0c3cf02fd 0x1eb42fc49858f5e 0x262e17a876e9313 0x1bec3b182b50ed1) (w 0x26461a783c4931f 0x1bea040c3990101 0x28644b548939126 0x167433f499d89fa)) (q (w 0x9b427149a18cda 0x2841de837509de 0x1dd45318acb02ae 0x16c427e82e1047a) (w 0x25fc27e84d912fe 0x1fca4bfcb1509c7 0x1b8c65249a589c6 0x104c00e801714fe))) (q (q (w 0x269e17184e31aae 0x25924d4c4e314fd 0x31b41938ca5081a 0x26a41b98479008e) (w 0x10364bf82e3134e 0x40c24684e914e1 0x1034082848901fe 0x10364d284e305c6)) (q (w 0x32924b2c2e51639 0xdcc23c897f808e 0x103403782e1047a 0x26a42718b15134a) (w 0x8960248224847b 0x91a206c51f0bf1 0x60c04d8877001a 0x1a1434081f91142)))) (q (q (q (w 0x60e130826517de 0x1a52271c81d0d29 0x166c40749a5929e 0x289c474480f8b3a) (w 0x1a5c27b88690d0a 0x22cc4d3c69d0ba6 0x1a5419382e31353 0x2c1c4ac8c89007a)) (q (w 0x1a3c2e9832d11ea 0x26a434a403d8baa 0x7c01082e505c6 0x225422348f58baa) (w 0xec64188a31746 0x66c0d380030c72 0x1754348894f0322 0x60c34e85d30d2e))) (q (q (w 0x84a01dc8f5007a 0x1a4c08789990946 0x1a5c289850f0006 0x1a5447a81830ba6) (w 0x1b8c0a1403d8076 0x2c434c868d02ae 0x111e34e85990b3a 0x228e20b84130979)) (q (w 0x1a5401e84470399 0xee0c188f50076 0xf6066896911f1 0x23e43cf80391025) (w 0x1a52409c0cd01b2 0x111c34a48f58dc6 0x734223c69d0b36 0xf62ea803c9353))))) (q (q (q (q (w 0x16744d5c2e70d19 0x1a744d381cd0d2a 0xec34485110306 0x8400f85d30d2e) (w 0x6440cd8408934f 0x12f41738695129e 0x1a74010801b134e 0xec34483370306)) (q (w 0x175434785d30d2e 0x1a2428881831352 0xee2e986970076 0xcb40c8838d1349) (w 0x4403d805300a2 0x88406380c9020e 0x23e43cf8039043e 0x1a3c34880cd01b2))) (q (q (w 0x1a742e986970baa 0x2ffc31c40118076 0x6440d380030d0a 0x1a5c13e866b028a) (w 0xec100869d0ba6 0x1922008c01100a3 0x1a1403dc681042e 0x44130826517de)) (q (w 0x2362008c03b0d22 0x1a5409d859b0a1a 0x99403d8bee8307 0x4203dc03b0d22) (w 0x60c534421f807a 0x64400182491992 0x87c13e866b04f2 0x1a742e9869700f6)))) (q (q (q (w 0x44164803b0402 0x98401e80508077 0x46008803b0d0a 0x31c31c80cd1771) (w 0x7c29185d9139a 0xee008869d0036 0x4646028c850d25 0x249c5f780fb0006)) (q (w 0x9144db81c504be 0x124c2ac803b0d0a 0x27e42de846f0ac2 0xb2429180110d36) (w 0x166c00d8021003e 0x1ab201dc69d09ee 0x1a1434086490382 0x1a94130826517de))) (q (q (w 0x1a54173868d0b3a 0xee34e86910076 0x1a14340889d0c91 0x1a44130826517de) (w 0x1a5201ec021003e 0xec4d440519356 0x3f44b7403b8a22 0x192445089cd00f7)) (q (w 0x99434286810136 0x1a442ec803b04c2 0x192201dc5230022 0x60e0a8809b16b2) (w 0x16742cd8051088d 0x146288869d0bf2 0x14434081831129 0x1a0201dc6910076)))))) (q (q (q (q (q (w 0x111a028c6850306 0x87e01d869d101e 0xa110c09d1745 0x1a2407580490bba) (w 0x8841c6c21f0076 0x88601d86890d22 0x1a4c10984a3117d 0x143428786810d2a)) (q (w 0xed401d86890a26 0x1a3434e838d0656 0xec07586890442 0x84c17284e28427) (w 0xec0758689043e 0x9244a588948077 0x1a5405883da8427 0xb8c17389b70d12))) (q (q (w 0x104c01ec021007a 0x1a3c20b84bd013a 0x87e01d86970bae 0x1a2a01ec09d0079) (w 0x27401e894d0c9a 0xec34b85d70d1e 0xf610f80110d36 0x45c4b385411875)) (q (w 0x146428b86810d12 0x1a5c2eb868f00ae 0x886008869b0076 0x32ac0e188db0419) (w 0x1a5423c8bd51462 0x318c32e83b50442 0x175c34780570d3a 0x1a5c10980110d36)))) (q (q (q (w 0x84e01e868d0076 0x1a44130826500a1 0x1a44cd865c80a3 0x1a6c124825f17c6) (w 0x28c2195c0510022 0x219c0dc8cc31606 0x124c34c84470656 0x1a3c02b80510426)) (q (w 0x1a5c008869b0bae 0x13ba195c6910076 0x8844d4438d8a0a 0xcac0a6838d0d2a) (w 0x88601d869700a2 0x1a3c25e809d1145 0x214c01d86970bae 0x1a6434e80110d36))) (q (q (w 0x88444a80510426 0x1a6c429869c8427 0x14ac34442218022 0xf434683b50a3e) (w 0x7c34e82210d32 0x8400d888d0006 0x318c32e80570426 0x4434d85d70d1e)) (q (w 0xf6028803b0d2e 0x88612482451129 0xb8c17385b104cd 0x88401e84bd043e) (w 0x8400d888d0006 0x1a6c02b8213003e 0x1a5c2eb868f0022 0x1a5201ec0510076))))) (q (q (q (q (w 0x55c0018447104a 0x225402881510042 0x9e412488951412 0x144008803d09aa) (w 0x146447a86928023 0x185434c81cd0a3a 0x22400e809b0d0a 0x31c34688b30006)) (q (w 0x337434584470f62 0x23e440989690072 0x1a3c0288011019a 0x4601d86970bae) (w 0xee25381371909 0xf6163813909a1 0x1702028c5ab0d19 0x23c06141378a4a))) (q (q (w 0xc0c1de8ba68273 0x19240a88b548427 0x14fc0c2421f9646 0x6161518987171e) (w 0x2322110c2f9052d 0x99e14683e306ee 0xb1e24480471801 0x88209cc0df0271)) (q (w 0xddc110c2a317a2 0x268c369432b923e 0x544485438d8cc2 0x984022888d0276) (w 0x45c23b846f01d6 0x4ec62b43db8d72 0xb3c2e6809b136e 0x1b4423c86cd01d6)))) (q (q (q (w 0x99423783db0fe2 0xc2445b43db8d72 0x9943f886d1038e 0x3ac1868b988813) (w 0x338a249c117088f 0x45c5cc84e38146 0x1ae41ed84090a4b 0xf6e075830d07fe)) (q (w 0x1496075830d0a49 0x1b041b7863b0d99 0x330a295c681083e 0x1ab447281571496) (w 0x14ac2a0c6c9022a 0x14943f880eb088e 0xe32295c26507b6 0x1b141e383e907d6))) (q (q (w 0x167416785090b6a 0x994340841f01d6 0xe342a086cc871b 0x8e401a80390c7a) (w 0x14ac051806f03fa 0xf6c13285250fe2 0x25dc4c883c2871b 0x1426051806f03fa)) (q (w 0x1ab2295c34b03f5 0x14ac5c687f103de 0xdbc23f846f0b3a 0x15141c685090d82) (w 0x7be1ed826507fe 0x1984356800d00b1 0x1b040f7806300d2 0x9941ff87f10a12))))))) (w 0xf6c2a2838d08fe 0x3df 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8295777898883607280199393268129810),(1,11677450286),(3,1753174),(4,16711630971),(5,1117019163707261025),(6,1121499123834839191),(8,1277980),(19,12550791334),(20,16241279009),(21,1089966775523491950),(23,8855274878243026100282),(25,85772108693537),(29,9150666051479267647654),(30,136355549880457),(33,15369453691),(40,981870488928608284),(42,131949717233711),(43,126456119107681),(44,614070852001862865070195941398),(45,132505849684113),(46,1013422079767593006),(48,65289816399338940839149704),(51,136128068501605072126751667837006543773702),(58,102264246067216),(59,12416393279),(60,977394930338185369),(61,131953543487632),(62,100615582785678),(63,123155504037921),(64,7859263322892843270280),(66,67077390786622),(74,1094496220117393614),(75,72544035606954758604718094),(81,14429921343),(82,118207768830094),(83,8670811983985236181024),(84,1008919576698273825),(86,1080987066341130273),(88,102265051373596),(89,66498742218954119836795020),(90,896275155826376783),(91,563012078982660125),(93,85765866848304),(94,968376736504094875),(97,87971266216081),(116,16644964449),(117,639039),(118,1121523315976298665),(119,133606435250331),(122,20272877118744098060168285864786772008),(123,194621209395299),(124,8966158060200966676649),(134,10846928735012546469894),(135,15772434607),(137,1117025762320228430),(142,13893157024),(143,1117021364273741935),(144,7301964596778011540718563023716422),(146,129206509240495),(147,131956831641711),(152,62871485144761566481203340),(153,32439351377949),(154,109963579097225),(155,37783433377478933802876977),(156,10537320593),(158,1035941176476033082),(160,1080993118353457324),(161,129208053096635),(162,68723436617760),(163,842269349196808334),(173,8855473083357954695207),(174,8892357582454773113033),(175,277331515939561726010775109666),(176,129208119910575),(177,837755302798901281),(178,120407060586638),(179,1026919682966642856),(180,15704932475),(181,1058470170803470504),(183,131957167612079),(184,120407060586646),(186,1010196854678518973768973959200),(189,34760712756848120325087279),(190,128656685891695),(191,48384350765126),(193,15302353071),(194,72846304045475188767637681),(195,57128349699393020943892622),(201,53332220182560),(203,1058459724167897239),(206,508963937799495697),(208,123155839647777),(209,544988886527975456),(210,100617260572735),(212,13892534382),(214,932341340938920081),(217,1085492866602901649),(218,436899197539844125),(221,8929260079450915717303),(230,8188182590),(231,133603213631566),(236,1103507265045233832),(238,7969808679346279465096),(240,601708682971479263127449272524),(243,517946396499173414),(247,69822218374787917993959487),(249,8412539555311223431340),(252,1121499123901980838),(262,1094498968896454834),(265,601708682897674255939212263575),(271,125356876357786),(272,69823399137573463825432678),(274,1035941726299537583),(275,1090000314990772378),(277,1080980472493310064),(278,4538444011226526048294),(280,770174366729855055),(281,549472143847866394),(282,549472143847800858),(284,118210050842766),(285,1053944577050763280),(286,13893034107),(288,96218006110353),(289,4612194984015663063087),(295,563016477834666016),(296,4612231017210392829981),(297,53332488683600),(307,9187573049875075080398),(308,279256165400182801),(310,8892357580805170086086),(311,73146727215000378428096537),(313,48384350666774),(314,517946396431851546),(324,14794739153262386675778),(339,126457663250569),(341,47834259308566),(342,8486430117692468551751),(343,48384350765078),(344,4501523500931586908186),(345,72543814313632103021019278),(346,563012079788089376),(347,15101288593),(348,8188125231),(349,12483256421),(350,549489187821797402),(351,83019034189894),(353,69823878811473873085325519),(355,8523418198480667705551),(358,128658297176175),(360,4243142982560129671193),(361,96217804783761),(362,4612208499212188868637),(366,1094495670428688589),(367,1094503916765896861),(374,114363102486726),(375,563012079788163119),(376,544997684231659537),(378,7181131823),(379,120410617782426),(380,113813212414094),(381,396364601467912214),(382,129207784546474),(383,126459206049903),(384,129206643695786),(385,1040455772025569454),(388,118209782366271),(389,8188207151),(391,1094504467595583690),(392,9003105606939157643476),(393,495439944778072134),(394,360331405865566222),(395,554659402592731777021990486030),(396,495439944778039310),(397,644075225155715142),(399,544988887064903712),(400,4464630027627574779929),(401,126458200187035),(402,4868365158278864008908126553432206),(405,601708682528739386011101020262),(408,927825093571960856),(409,69520835334965726346870798),(416,8966176092743230144678),(420,1085492868750647503),(421,806211411226935378),(423,133055538471123),(424,1058460275534569670),(426,544983388365463574),(428,15369773168),(429,68727195156542),(430,1053944577856069660),(431,131957100494959),(432,102816284008621),(433,113262180917326),(435,1094503916833038551),(436,72543814259587258091184289),(438,1080990919330308294),(440,63229301317694),(441,1058471271926030543),(451,1089991518964900023),(452,85771570913305),(453,1062978718233125037),(454,69823804835310653661732927),(455,995357646566055968),(456,1094477526070411414),(461,65289927052778483911098447),(462,7637717720578975531040),(464,73145768033848694544138272),(465,1085485721589465289),(466,73450729886136926427529384),(470,8389509179),(471,68725987016733),(472,12483674158),(473,414381198463688730),(474,68726859456574),(479,60479246942267),(485,4612235521360111566877),(489,1094473677444317352),(492,5839020054),(493,127001244164159),(495,123707340300430),(502,36574175471421786570547247),(503,1026940026482163865),(505,4501523518525920698394),(506,9150404799259163885600),(507,1117015867454570701),(508,1008925627905581208),(509,14698152078),(510,1053965471932342368),(512,563003285641101341),(513,4501523518525920698442),(514,36876406899304394714972192),(515,8080583716078418067488),(516,8338910206652475916351),(518,8187928623),(519,1053962173397459034),(526,8929061901823307538601),(528,1008919575892967457),(533,1053965467771551777),(539,562999986166915101),(540,544983388365709337),(541,109407313256470),(543,15704481843),(544,963884131993116827),(545,74961001577306090384318496),(546,72543592795042589885022240),(547,1040455773099180095),(548,53332488618016),(549,698116772289273935),(552,43433863757841),(553,83018967040070),(554,644071377401937999),(555,4868357728519133859144001338818602),(556,414381198463688733),(557,4243215057748434214934),(560,8188182587),(563,72543555996159725750321294),(568,11677581358),(569,194620672491619),(570,136905438937200),(571,15772016806),(573,15705358563),(574,16242229475),(575,16242262243),(576,123159732002849),(577,1080987069696835665),(578,1085496717980688557),(579,1393932703142758196232656484804509070822596642),(585,8523413693229625106495),(587,136905438937184),(588,1080977168454369327),(591,16174669997),(592,131957033328807),(596,127558851551271),(597,1080987063321100335),(600,72543814246064361359130671),(602,103911432511520),(603,8929061869933241499680),(604,131957100691567),(605,544969643799273504),(606,119857237205085),(607,1089999766509469807),(608,120960977158294),(613,15705260155),(614,927827290380279867),(615,508950193299922958),(616,1117024664621220008),(618,1116992773615460380),(619,309521886154502435021900972058),(620,14698537110),(621,4612122917624323768337),(622,128655343706179),(623,120409074057391),(625,1040449723704926271),(629,1062978719843836079),(630,8744783628215493673102),(632,71032730740511821322862748),(637,132505044115611),(638,16242131067),(639,1117012562409168989),(640,74961444159539076825546784),(643,563003285842837578),(645,131957301805228),(656,118478862892864009660907566),(658,1040455771018879039),(659,8523219982912189857824),(660,544965794635972625),(662,8412557571358597644445),(663,8929264581400738447502),(664,53332488683552),(665,842272098311438490),(666,1089933785946259488),(667,6862625694617493258272),(668,132506923425967),(669,118209245290641),(670,1058472919918108847),(676,8929007820690331992096),(681,30789479899153),(690,1089991520709853371),(691,981868287690743863),(693,133056007389296),(694,1008926175781568608),(695,13724936103172250435636),(696,41210976806738425305113303942096904392),(697,1089933788496765019),(698,1117015862554853409),(699,134706416484532),(700,1117026313418735794),(701,563016481592983602),(702,62126433886240),(703,436897546594680849),(704,9150404799263391834144),(706,128655411290235),(707,68916852234211894783967389),(710,8486322022506593501230),(711,463919145969770518),(712,436883252473888785),(713,8966176092744169758924),(714,14765744335),(720,517972787932577842),(721,4243192539750297198647),(723,1094492921246458006),(727,88514847244336),(728,16242262139),(731,113260167282749),(732,3800470679781707800623),(733,1008919573678522415),(735,941318849084186656),(737,1080983764786307162),(739,14429692057),(741,12282208409),(743,133057081180274),(744,1085494516071653521),(749,1090003608625684505),(750,67077793103919),(751,15089887040847405711394),(752,128656685875247),(753,126457662529583),(754,14499591248083033849922),(755,3187043),(756,125908444364911),(757,128655075270710),(758,74961444524348241982791712),(759,3350823),(760,136351656902713),(761,1053925883138138136),(762,95667712679960),(763,824255500577480846),(764,8188182575),(765,463901001410535438),(766,4464575984432314523670),(767,15089945614031377539106),(768,10738704526),(769,14942313105852063088706),(770,15052993570294320398402),(771,32040223946947669793529928),(772,136355885326525),(773,9187568539678377894089),(774,614088989689479108116546773024),(775,544997681010171936),(776,62266395009605503776317472),(777,133056746512539),(780,557139818910471008349402267802),(781,15369650290),(783,109407246106646),(784,1085496717980950733),(785,123709487841433),(786,1022411130838671439),(787,1080993118353596618),(788,8966198612941531087050),(790,131955220668463),(791,1116992772810154000),(792,133605831188693),(793,120960977658039),(794,102266997989527),(799,8486322008206566809616),(803,9150404794860983148576),(806,544988887400505376),(833,129758144454826),(847,100616052613262),(848,1286289),(850,67077793243198),(851,123156980039743),(852,120960977551547),(854,15772115122),(855,8264843959346414444571),(857,102266796195950),(860,1491007),(861,132506855604330),(863,113811198812310),(867,1022377595532795942),(878,599232500292460147552742465582),(881,1094503917571096746),(891,9150593984536695742522),(909,4169401057656271274009),(915,1089991520709730447),(917,554661821551351283942427189280),(924,8080444104489969582112),(925,1080947483117223969),(926,118210050654271),(927,6973675500414187045006),(929,8855446079355061403737),(931,72846451628415734097707150),(950,70730646913613845308473515),(954,1089991520709894331),(960,67706708501589254056706065),(966,68726859219003),(975,1008892088638775320),(976,118210050629785),(977,508960089509019718),(978,131956832059503),(979,125359158403281),(980,1008892084880678937),(981,463924642386993199),(982,131956831797359),(983,30789479956497),(984,132502896509073),(985,9150621011629736509529),(986,73148646149317538956542123),(987,9150666047626010296409),(988,1058459725644292241),(989,8560329705972249903150),(990,73148055704821316499095610),(991,1094503917638443206),(992,544999334170386520),(993,12215238719),(994,67706708789828976325885984),(995,1053965465556934752),(996,995399433511600289),(997,66524144877606),(998,4280162600086766542898),(999,1058466873409683663),(1000,74962256293719262832951494),(1001,8523422700980246069390),(1002,8412692695292820635790),(1003,1026937277300465809),(1004,1026937277166215368),(1005,113810192122001),(1006,119859250577470),(1007,1058448728514674830),(1008,1121499123901980711),(1009,1080949679992578107),(1010,544999333096513592),(1011,128657491705979),(1012,12483739711),(1013,8043708243427744768027),(1014,126456320450662),(1015,12215238702),(1016,12483674175),(1017,14631256187),(1018,299615645720150700367336964113),(1019,4169428079254035619857),(1020,123705125642382),(1021,118209782169742),(1022,126458467934310),(1023,68723436617776),(1024,1117026313418776754),(1025,8929264565456276480169),(1026,1085468127255675049),(1027,544997684231733304),(1028,129758144102575),(1029,39881302521181481559271841915175305356),(1030,102266998014131),(1032,1044962122311065775),(1034,118208238665881),(1035,68726859587646),(1036,4169243409676329164814),(1037,113811198836890),(1038,67077793472574),(1039,9597583406),(1040,32989308649504),(1041,67077793439806),(1042,67077390450735),(1043,114363102445713),(1044,67077122015279),(1045,1040449725382910154),(1046,123314123386405015691821122),(1047,8080642294215360282803),(1048,62126366629905),(1049,123154899664974),(1050,62129386938385),(1051,6899906535768877908119),(1052,1026941125456511118),(1053,1026944424327389391),(1054,563017027590373402),(1055,1089991520709853338),(1056,123157785567328),(1057,4243030392569378160662),(1058,4612240012313006374944),(1059,1040432131183337622),(1060,1490998),(1061,1117015865104793657),(1062,13892845725),(1063,13893066912),(1064,113811266068650),(1065,563016481593065532),(1066,963869287847886934),(1067,1058466323519676623),(1068,98967590600828),(1069,8043465016612877893664),(1070,67077122154558),(1071,11745362074),(1072,1008908581313396769),(1073,16309330098),(1074,97315168149536),(1076,68726725247035),(1077,12550815904),(1078,120409073827982),(1079,8486484158688973414439),(1080,65289853522526062886723734),(1081,1116994972370288697),(1082,11745312918),(1083,12550791318),(1084,1062978718233223343),(1085,123157516910655),(1086,113811198787734),(1087,1094504467595583658),(1088,4612231007314721300512),(1089,127008023118031),(1090,12550856879),(1091,113809990828177),(1092,13960339654),(1093,8855495625552529318092),(1094,1040432130981970062),(1095,1040443126635159694),(1096,7896143326083057901743),(1097,1008926175781675104),(1098,12483526717),(1099,101716571005094),(1100,102816082608270),(1101,66800604784014498437742734),(1103,8412701699740880027790),(1104,12550799535),(1106,1116994974383554617),(1107,113812004266150),(1108,131957100232815),(1109,1090003059407208495),(1110,9150548926544216793134),(1111,1053965465556877359),(1112,1053965469784858720),(1113,123159933321309),(1114,129206173802669),(1116,1080987070167130256),(1117,563016481593032760),(1118,4464503913093844484121),(1119,129207784562863),(1120,517972787127246910),(1121,1049405240141078583),(1122,8855446081551400108064),(1123,1094506666081501295),(1125,508960090113040409),(1126,1053962167894270027),(1127,118208037339289),(1128,136351858475181),(1129,995399433578709153),(1130,981897974974750798),(1131,131953878589552),(1133,1094492919233421465),(1134,102816753819802),(1135,1058448728514699406),(1136,8855495625550381531290),(1137,1117021357562339383),(1138,15772123323),(1139,36574175502955779451183151),(1140,563012083009683516),(1141,1117024661197946937),(1142,279253416017076246),(1143,8265127745504016564378),(1144,97310940299296),(1145,136349642858551),(1147,1085492866602901679),(1148,123155772473377),(1149,508967234186854414),(1150,1067464173972308110),(1151,977349845126438944),(1152,120960977617083),(1153,544999332492271641),(1154,9150287705671201398812),(1155,1080990366084055102),(1156,1062978719844098255),(1158,15772434587),(1159,15772434575),(1160,1080987065535823905),(1161,66524144861216),(1162,66194370657973198062354454),(1163,563012083009585199),(1164,9150566928848098377817),(1165,4501523521823851372599),(1166,133051108515864),(1167,1040450275608510671),(1168,131957099815024),(1169,544992736026746935),(1170,680077632351952934),(1172,96218677321870),(1173,96218408771726),(1174,133055537594430),(1175,131956026073200),(1176,1117019165250486383),(1177,1058469622188712090),(1178,1080993118353580234),(1179,1085496717980573866),(1180,8265105211009849303103),(1181,118209782341786),(1182,8375384821547146109007),(1183,64684394222778556648734752),(1184,1058466323049865370),(1185,136901680693306),(1186,131953073455153),(1187,131951059410991),(1188,14765744330),(1189,133603280773303),(1190,1094495120404332698),(1192,136901680824378),(1193,8966153550553756844182),(1194,1040449725315760270),(1195,4612194978517702131759),(1196,13960339611),(1197,8523413693231168676015),(1198,8855473096552094556231),(1199,1089973376619864118),(1200,102266796204086),(1201,8966144560948835467414),(1202,129758144356527),(1203,114363102478511),(1204,13624410257),(1205,125908712636539),(1206,14698070158),(1208,1026944424662982860),(1209,4612235524110098907218),(1210,102264782938136),(1211,133056142303399),(1212,129206509420719),(1213,1058472920455176367),(1214,309521584070639497802768932919),(1215,129208053055695),(1216,544988887064920134),(1217,14765744338),(1218,648586519820754976),(1219,1044962122311327951),(1220,1080990366084055087),(1221,128658228863023),(1222,544997684567400496),(1223,8855446063958139985952),(1225,8375371309099063795786),(1226,563012083009781840),(1227,1121530461661241528),(1228,113813011087535),(1229,544969643799085081),(1230,9003042556544374202491),(1231,1035928531555958934),(1232,119856968982552),(1243,1094477526070542490),(1251,9150404814659709632569),(1253,120409074057386),(1254,15100756113),(1255,134702859387036),(1256,4612231017210325721117),(1257,96768768688283),(1258,32988570443808),(1259,13892845718),(1260,1094495120471548054),(1261,133605831123122),(1263,8265082711149895884847),(1264,67623992098848),(1267,1013430326775750810),(1269,118209178165311),(1271,127007620407462),(1272,120409141239986),(1275,614091710584585833374241325254),(1276,563012083009732682),(1277,1040428282691272873),(1279,114363101986891),(1280,3800466176182080364561),(1283,1013427576117665943),(1285,131957301944492),(1287,8929260079450915717270),(1289,9150688574425945243852),(1291,30239791251481),(1292,1099011914909311159),(1295,8265082694661584421016),(1302,129205234262173),(1303,1094503914618151066),(1304,1085494518957400233),(1307,563003285842886688),(1311,1053962166686457949),(1314,517963990832963654),(1315,120409141239978),(1316,68723436552224),(1318,133602676686911),(1323,563016478035976224),(1324,4612194984015730270287),(1325,436897547735916576),(1326,1022377595532795974),(1328,13892796566),(1329,120410617757883),(1330,436883252742389785),(1331,13893189830),(1338,927841586246377526),(1340,10335928353),(1341,120960977207450),(1342,562999985160208413),(1343,15704998011),(1348,1053955574985613390),(1350,15839617250),(1351,1094502817254269082),(1352,1117021362931589240),(1354,14698545359),(1355,128655343722619),(1359,1117026313418997970),(1361,1085496717980852429),(1362,14315123789751940145186),(1363,58829979639870),(1366,1121523315976364201),(1367,1121529913046130869),(1368,8560329705974331457736),(1370,563010433071145022),(1374,1026938926232289433),(1380,810743601982406719),(1381,129207382007995),(1383,1053968769125146726),(1385,436899197137412125),(1386,102816552321087),(1387,4612194984016132825105),(1393,1080993118353318063),(1395,544997684231733273),(1397,101167352037529),(1399,1094503916765667511),(1402,118761685926041),(1404,74962366992199753001500882),(1405,8966203116541158547657),(1406,15772287183),(1407,129207784521915),(1411,129206576603281),(1413,129207784669403),(1414,127008761258150),(1415,508960090113040416),(1416,1089973926376063130),(1417,16241352763),(1418,16241868923),(1420,119856432111632),(1421,1058448728716075162),(1424,1089992070801309908),(1425,103366643802266),(1426,1094477526137757862),(1430,1026942225773822109),(1431,10738679823),(1433,15772385499),(1434,508960090381475872),(1435,8560329705972183711912),(1436,1089973376687325334),(1438,1121521666105204940),(1440,123709353738286),(1444,1080947480969617441),(1445,981886983549706264),(1447,1094478076094898330),(1448,508940846780121105),(1449,436896997979717657),(1452,102816485294234),(1454,123707272855606),(1456,132502896590993),(1457,1058449279075868826),(1458,562982392168710161),(1461,119861331804371),(1462,1035927981598785678),(1463,8412728729038447386839),(1464,1085463728604979342),(1466,123705595478158),(1467,123707608768654),(1468,114363102445743),(1469,563012083009675293),(1470,16242098299),(1475,1067482319471370445),(1476,4612231017210728382493),(1477,36876296263881447094837295),(1479,1040455773166624934),(1481,9150512885652569923662),(1482,103915862720668),(1490,1008923428546551952),(1491,1094498968359354550),(1493,4243246591742992498726),(1494,8523413693780991590574),(1495,1040432681274695830),(1496,1035946125889749142),(1497,8966135553749580988598),(1498,1089973926376104090),(1501,118211393020058),(1502,968388282986971311),(1503,1121493625538412688),(1504,1085496716839960746),(1505,9150422813660022513722),(1506,1094503917571063974),(1507,508936997617008665),(1508,1094503917638443174),(1509,1044962121573064870),(1511,1040450275608486038),(1512,125908511481958),(1513,121510666354899),(1514,1094503917571096749),(1518,1116976278793887833),(1519,12617998496),(1520,1116978477548707933),(1523,569507427775132106981965742102),(1524,4612231017211802509372),(1525,963870386554093720),(1526,819754099772031039),(1528,1058470170803527855),(1530,100065222320144),(1534,1080949679992873053),(1537,508963937866612783),(1540,53332488683545),(1541,53332488675353),(1542,963853891463290969),(1543,8043708236831480209423),(1544,990912328639144093),(1546,8523233530552564129959),(1548,614090803558139179633424580776),(1549,9150679559526484951190),(1550,6863017556719449718934),(1551,8892398125847945208020),(1552,1040455772025569327),(1554,1013423729169260689),(1555,9150548933144977547322),(1556,1090000317138518203),(1557,1117015863091470423),(1558,1117015867252736089),(1559,123707541291066),(1565,11812593830),(1566,12282232985),(1567,11745362070),(1569,3800466176732373311510),(1570,34760676079558595690749990),(1571,8966153572544257908890),(1573,1080992565912625264),(1578,4501419935184466886730),(1582,396364601467985990),(1583,62126165450784),(1584,436899747497443360),(1585,544988885387018265),(1586,8670983144970063831185),(1587,544997684231815238),(1589,73450914556265487358607560),(1590,8670996655768945770638),(1591,4612122915973982584861),(1592,927820696397815889),(1594,1121496924677357718),(1595,129204428857489),(1597,1035941172315086919),(1601,11812593819),(1602,9150666051479267508390),(1604,13960339627),(1605,1117019159747502185),(1606,11745362077),(1607,128657893843040),(1608,100616052621465),(1609,120960977207453),(1614,810742502201974899),(1616,9150639029324163661929),(1617,74961665921321318558793817),(1619,73148277209932459902959638),(1622,10335928343),(1623,463918595744325646),(1626,134698295296056),(1627,8412728729038313152669),(1631,9150675030637351862389),(1632,124806650757288),(1633,8412557571359201657000),(1635,1090003059340124272),(1636,1058449279075877039),(1637,1099011914909573335),(1638,7896044216647773003834),(1639,563012083009683485),(1640,129207314825403),(1644,1040432681274720431),(1645,69823878640316744065187990),(1646,14698152081),(1648,128652525133840),(1649,1040449723772100783),(1650,118209782218897),(1652,133605361377451),(1653,123705259655192),(1654,123705259589656),(1656,4612235524110098858013),(1659,1040456872678252694),(1661,128658296397871),(1663,569508637365048019613859307578),(1664,4243188036150669795353),(1665,128655343706227),(1666,837748703783444496),(1668,1035926881885814886),(1669,133605361377430),(1670,1094495120404390089),(1673,14429905056),(1675,36573806464468972835561497),(1676,614087780320883600220469518383),(1677,128656685785135),(1678,1099011913835569335),(1680,981886983012835344),(1682,3800421136337515962385),(1683,12550668433),(1684,10738647185),(1685,8043618171438351753274),(1686,129207784661167),(1688,554644290319046350903282720827),(1689,127005875372207),(1691,132503433502889),(1692,684613671666475032),(1693,1089999768120082543),(1694,128658296504431),(1695,1035951073422860384),(1696,126457662636143),(1697,1058472370632253615),(1698,1008923972597653593),(1700,1053968769125048378),(1701,100615851294873),(1703,136347697217651),(1705,118210050842799),(1706,4929207435027467398317500863725768),(1707,1094495670428688586),(1712,4464621029225755172881),(1713,1080990369439408224),(1714,1089994267609227360),(1715,1080966173405634672),(1716,1116994970424639603),(1718,9150566911255912357917),(1720,5608319137604343955480),(1724,131953073193023),(1728,102816619552921),(1730,10335994001),(1733,927843786075037774),(1735,9150125554641588838432),(1736,136354072584312),(1737,136351925100664),(1738,136355146326136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c2a2847708fd 0x21241ed838d03de 0x136c5fa41ef84c6 0x33407080df10f6) (w 0x3ac3f4838d95aa 0x11fc29243db83de 0x71c431821e89b7 0x45c048847709b6)) (q (w 0x114118888c8a13 0x3ac381849308de 0x142423b84e304c2 0x18942044231822e) (w 0x3ac1ff8545136e 0x99436687f10122 0x3ec0a6852c8927 0x138e051806f19b6))) (q (q (w 0x384292c72b0d4d 0x2446a580c5019a 0x175402c452b8fe2 0x99436086610a4a) (w 0x1b44517849280b3 0x1a8431e80d700b2 0x1984271852b00c6 0x1b243f880911a96)) (q (w 0xf6c0f782650462 0x352c00780b280b3 0x2440708b4116ee 0x8c613287f10d8a) (w 0x142437d80e11919 0x16420b84190462 0x16613081ef07b6 0x7be06680dd127d)))) (q (q (q (w 0x3040348861127d 0x2dd437d841903de 0x1fa4047893b008a 0x2c65340c184c2) (w 0x91c031800d185a 0x2ddc4db8d4b10ea 0x354c048804502a2 0x3041c680ea83df)) (q (w 0x1641ff80c103de 0x173418d80ca8183 0xe3614d845283df 0x32421edc0e70481) (w 0xa6c0f7445381ca 0x61a0f7c0eb059e 0x26c591824703ea 0x21dc060804502a2))) (q (q (w 0x15720c3c2631092 0x309c3848873196a 0x1ef455781c306d6 0x34dc24f810718aa) (w 0xffc0378069000e 0x98437f87e90b3a 0x127e0e1820c8927 0x124c075844b10e9)) (q (w 0x61c1ff82611a56 0x11ec07582cf0182 0x1c12225c05909a6 0x984695844b11d2) (w 0x3040c3889507fe 0x9fc2ea88728897 0x39c0728641034e 0x1bea13fc0cd04c2))))) (q (q (q (q (w 0x34ac075827f166a 0x334060889507fe 0x2d8213fc261030e 0x9fc617449382aa) (w 0x19043c08261030e 0x30469580eb0926 0x112c38180cd07fe 0x9840c3827f0e0a)) (q (w 0x112e0728c2684ff 0x344c1ff8d2b127d 0x3040b187e904fe 0x1c12060c261030e) (w 0x1c2461385d715ce 0x1c043f4827f1a26 0x30437d866500b2 0x1bec2ea818704c2))) (q (q (w 0x30613081870182 0x3043f480450d3d 0x1b02060c18704fe 0xc341b5836f1762) (w 0x2394366418781d6 0x46c07d825f0b42 0x7ec0fe81b90382 0x99436587ef030e)) (q (w 0x116c36041878fe2 0x1b2c075806313d6 0x97e02c80c104ca 0x1b3400c84f111c9) (w 0xdbc62a81ef0592 0x61c4cf80a30d82 0x151423e825f0196 0x16436587ef0b3a)))) (q (q (q (w 0x994340841f0fe2 0x311c20441878182 0x1fc413287ef0da2 0x1641ff818703df) (w 0x3043f8809b0182 0xc340dd86c0830f 0x151413287ef01d6 0x106411841bb83de)) (q (w 0x99406087ef082e 0xe343654231830e 0x6ec1b780eb04ca 0x1fc40c3809103de) (w 0x14ac1ff80590182 0x2440dd83a70462 0x3043f787f1030e 0x1661ff826500b2))) (q (q (w 0x1182060c15516d9 0x1c243c7850d1522 0x172426f802a830f 0x1d5c13087070b9a) (w 0x1b42015c79b00b2 0x98438382651646 0x1e642fe867a8463 0x18c034800d0f0a)) (q (w 0x1d1402280cb111a 0x1b4411b86ed1aa6 0x1c1c132823104c6 0x1c1a015c02b04c2) (w 0xae01582610136 0x8de2898231839a 0xac0e6851308e9 0x8dc368425f8da2)))))) (q (q (q (q (q (w 0x84406c8548846f 0x9fc02d879284ff 0x318c2d6879a80b7 0x1cc428f82310b12) (w 0xac10883dd00b6 0x1cc202dc67b0da2 0x174c3c98b35160e 0x3642d88449065a)) (q (w 0x97c02d87990cf6 0x173a1c6c05b0f32 0xffe36888ab00b6 0x3644ea85b30f35) (w 0xffc23a86d10336 0x19ec02d8799071a 0x1d5c2b98c0880b7 0xf7412f8798871b))) (q (q (w 0x16c27e867b071a 0x1bb43f0881880b7 0x1b440158201040e 0x9fc3cc80090f5e) (w 0x19ec06c8037046e 0x97e02d86570da2 0x1b4406c823d04dd 0x19ec12f8731046e)) (q (w 0x3642ed87ae846f 0x1e4c02d86570cf6 0x1d9202dc6d1046e 0x1e4a11bc05b0bae) (w 0xa4368823718be 0x1e6402d8496846f 0x16e33d82370422 0x8de36885130ad5)))) (q (q (q (w 0x97e21680b70d31 0x2c5427e8acb0b61 0x1e4c12f82370462 0x13f401485d70f36) (w 0x8de36882370462 0x16c12fc0e319b9 0x1a6406e8bde84df 0x92412682570e0e)) (q (w 0xe3613d827f80b6 0x1cc41ab86570332 0xac289851f0f26 0xffe3cd80290da2) (w 0x73438387a116f9 0x1a8432b81991492 0x16c01486d10056 0x1d941d083ff0f36))) (q (q (w 0x1e6c19682370052 0xa4015838c846f 0x9a61348656871b 0xa4368802b0d42) (w 0x9bc13443a184fe 0x9fc01486d10056 0x10dc02089fe84d3 0x1c1c0e6851f0e62)) (q (w 0x66432b80e31a4e 0x9a427e8757071a 0x1b4401583a10d32 0x16e3cd823700b6) (w 0x323211bc0a116c5 0x9be02d826981ba 0x87a13fcb7101e1 0xe3602d809b0eee))))) (q (q (q (q (w 0x7321d0c2110289 0xffe383802b1626 0x10263cd859f1079 0xc6220fc21d03f5) (w 0x75442343198756 0xeae0348bae83ab 0x16c01580a7096d 0x45c02b40a78052)) (q (w 0x72c08b8142886f 0x274c0c48b1b03ae 0x13f41ff8cc902a6 0x62602d82310b62) (w 0x644014802b04f5 0x16c11b82490312 0x2c5411884fd0b62 0x25dc27941898462))) (q (q (w 0xa429a41cb9332 0xa61c687070322 0x496014812500b5 0x23b20ebc8a100b5) (w 0x1c1c2048089195a 0x34ec08b86ed03ae 0x4ec0c68109024a 0x16c01588510096)) (q (w 0xae33d80290312 0x19ec10380a70f35 0x29e0c4802b097e 0x1e140148d3300b5) (w 0x4960c487310a36 0xac09280a70dd9 0x214409d84088057 0xa40c4805b097e)))) (q (q (q (w 0x16a053c38d0e0e 0x62a092c0291906 0x16c0aa805b008a 0x227c3ab418b8052) (w 0x29c428804b0116 0x1c1c092818b097e 0xac1378699071a 0x62402d87770052)) (q (w 0xae1a383508053 0x26460889330ae1 0x23da02dc3e907ce 0x29e66c8d330386) (w 0x49633485110cf1 0x19f40c4cd390f81 0xa452e8a9e8317 0xedc33a84af0316))) (q (q (w 0xb5c1a8882b0532 0xf843398971078e 0x62e33483e90cfa 0x145407588170cfd) (w 0x20aa0ebc6750cee 0x20ec4b881d705b2 0x75e1f086730cd2 0x175c33c850f0315)) (q (w 0x75c16b882b0cea 0x19cc4b886691076 0x26840e6418b87c2 0x19f40c4802883af) (w 0x19fc02c81d68313 0xf1c0c48d550cda 0x146c186867307ce 0x33b41f486750316))))))) (q (q (q (q (q (q (w 0x14441ad80288313 0x75e0c585d70cf2 0x75c4fb83b715f1 0xf841f383e90ce6) (w 0x62633f85d70312 0x98433284690e79 0x2d43e841898312 0x2d649e85230676)) (q (w 0xdb414c831b0261 0xb3c28b8a5908de 0xc633f86790062 0x197401880b50c6d) (w 0x19cc4b883e716f6 0x11a4232818b07d2 0x19dc33f85d70cf2 0xdec02d40318312))) (q (q (w 0x2fa4014405b9822 0x16c332824d05ba 0xfa433e867312e2 0x19fc2eb867908ba) (w 0xc433681890cee 0xb244c98a9e80b7 0x2fa40148d5706f6 0x19b402d801104ae)) (q (w 0x19e42cd84f70062 0xf842eb845d0cfe 0x19dc28b83e90cfa 0x2632018c18b0312) (w 0x7442b486050bfe 0x26542c587c1066a 0x19c4333865f09ee 0x19cc4b882eb078e)))) (q (q (q (w 0x12bc0c4818b0cee 0xc433a83e90cfa 0xc62eb86790cfe 0x17d202dc28d02b9) (w 0x98c33286631aa6 0x19cc0c140b584c2 0x198c2fd86748263 0x253437184ca82bb)) (q (w 0x5740e681899622 0xd400d801900de 0x144c05a80c7018a 0x19e409886610336) (w 0xe6a0aec09b0bae 0x11c334833b0a26 0x33aa05fc09b017e 0x19e40cd86631226))) (q (q (w 0x33405f82390bae 0x26c4e6863702ba 0x19e401881310cc2 0x35c433c40bf8bae) (w 0x4c605f86650bae 0x2dd431b88310cb9 0x19942eb867907b6 0x4c4330415d817e)) (q (w 0x10a40f0413182ba 0x4c20aec2c3012a 0x25ec334413194f2 0x144433b86750006) (w 0x62e286850f0a26 0x4c404e8b4b08c1 0x2d40c580bf0cca 0xe6a05fc5d70cf2))))) (q (q (q (q (w 0x12a4267413180de 0x19d460184ad0302 0xcec09886630bf6 0x18dc3348661128a) (w 0xe40238045002e 0xc40c580bf006a 0xc605a85d70cf2 0xa205ac8f303d5)) (q (w 0x10641d940bf978a 0x74603881388317 0x75e03f86a10f3d 0x1f5c14b829d104d) (w 0x8de19886748463 0x1d7c3258d250e49 0x1baa11cc4830d8a 0x25a137c67900ca))) (q (q (w 0x25e1868655006e 0x762161cd010eb5 0x157c01441d9891e 0xdac237854705bb) (w 0x25e04b872e85d7 0x32a198c09d10bd 0x166c33f4335807e 0x166c396433b8cee)) (q (w 0x16438543518e6a 0x6f410180f486db 0x21fc01440f58246 0xe3613581cc8247) (w 0xa21bdc37b0051 0x71401441c38386 0xe6e2ac8028838b 0xa21d9c5570051)))) (q (q (q (w 0x11e401443b78ab6 0xfa62a2857687cf 0xa21ffc54508fd 0x154401444098aaa) (w 0xe062a2838088b7 0xa21bbc3770051 0x15141bf437986f2 0xe0e2a2838286ff)) (q (w 0x184a0e3c1c70051 0x2534014445d8a8a 0x11a62a2847c88cb 0xa223aca9f0051) (w 0x28bc0144479949a 0x11fe57c802888fb 0xa2249cafb0051 0x18c401444978f7e))) (q (q (w 0x12de4ed80288953 0x2c82187c30f0051 0xc4401444bf8a8a 0xe961d280288623) (w 0x182a267c9f70051 0x2ecc01444df8a8a 0x13c62a28b3889c7 0x2ed227bc6290051)) (q (w 0x200401445098a8a 0x14ae2bc80288a4b 0xa2296cc6b0051 0x151466345359996) (w 0x151e2a28cbe8a83 0xa22a4ca190051 0x34740144551964a 0x155e5d380288aab)))))) (q (q (q (q (q (w 0xa22accce90051 0x2a3c014455b93b2 0x157e68680288abb 0xa22b4c9630051) (w 0x834014456b955e 0x15c63718028841b 0xa22b9cc1b0051 0x151436e457791b6)) (q (w 0x162e46380288af3 0x2c522d0cbd50051 0x15145be45b38a8a 0x173e68580288b6b) (w 0x1c9a2edc5451005 0x15146b245fb8a8a 0x17fe2a28a0e8bfb 0x15921c3c545070d))) (q (q (w 0x15143ba45658a8a 0x25604a80288c17 0xa2309c94b0051 0x151408941e183c2) (w 0x18562a28c288227 0x1072312c9b70051 0x15143da441d8a8a 0x18c65e480288c53)) (q (w 0x89a31dcb4f0051 0x73c01442278a8a 0xf4e1e98028839f 0x2c421c8c3910051) (w 0x15141a7463d8a8a 0x13f62a284fc869f 0x24722d8c5450b61 0x151429746498a8a)))) (q (q (q (w 0x195e43180288a5f 0xa232ec545107d 0xd9c01440f981f2 0x197e2a2895e86cf) (w 0xa2330c5451259 0x254c01442df85be 0x127e24f80288cd7 0xa22c9c5930051)) (q (w 0x151426d40ef81de 0x84e109802889b7 0xa2195c32b0051 0x169c014467195de) (w 0x99e13380288b4f 0xa20e5c5450395 0xd0401440a7814e 0xa60ae80288683))) (q (q (w 0xa5a0aec7e30e09 0x5ac16b822b05fe 0x1f4a115c4b90f4a 0x14442b642ff8096) (w 0x35b43b345458ec6 0x19ee13181cc8adb 0x732345cbdd0ed1 0x1643c8468d8f4a)) (q (w 0x186c10f46938ea6 0x26c49d850906f6 0x51c660810e8c37 0x5445ac804511be) (w 0x6dc0c282e8828f 0x2db449484890526 0x51c30d81831142 0x8c12d86a11276))))) (q (q (q (q (w 0x26c42f82450156 0x11439f8151008a 0x26c0a88245048e 0xb9c44d84128157) (w 0x30602280c0828f 0x1e7a0c1c08f10e9 0x64405d41858062 0xe2410382411906)) (q (w 0x3340558163030a 0x30fc0668c8d00d6 0x8442840bb819a 0x1c0a0c2c04b12aa) (w 0x21d2120c6f50a2e 0x9f40c88c83124a 0x58a174c10904c6 0x324646806b03ce))) (q (q (w 0x11405582e9019a 0x16bc42f42e98212 0x30ec0c78191003a 0xba6131804505d2) (w 0x23c641889511e1 0x17c400486b28713 0x21d403580ab1276 0x1ac10386790a22)) (q (w 0xba4103866910ea 0x19922d7c87500d6 0x98c031806b1086 0x32406683888c37) (w 0x81c084861b0196 0x98c02282e9094e 0x742d743898156 0x7b4084818f171e)))) (q (q (q (w 0x1141c481bd0986 0x18c10385f10cca 0x2ac03787e900d6 0x146400142e985d2) (w 0x16436143898b9a 0x1be2261c6d50006 0x1a6a1b6c26106da 0x1d4a2d7c76715a6)) (q (w 0x33fc07545c38b86 0x3640eb461b84c2 0x1ace58786fa8d33 0x1c1437d8b0f0de9) (w 0x1b1645481cc8d87 0x972368c42504a1 0x2b8c59b425d82da 0x1b8e1f38ae28dbb))) (q (q (w 0x1bb644980db1a41 0x1c1e34280d50df5 0x9d2393c14910a1 0x1abc3a5472b8116) (w 0x1a6c04587588d5f 0x1cc61c485f88e5b 0x1cf60eb80d90f51 0x153411981d30add)) (q (w 0x1c12046c1bf011a 0x151439241bf8a22 0xa3c2458ab083a7 0x31c406984488467) (w 0x1c12069c7690cb6 0x14222a2c6f50d4a 0x1f7c1ff45098136 0x1c1456986968a9b)))))))) (q (q (q (q (q (q (q (w 0x8ce24482328adf 0x11c239fc4ff0ecd 0x229a238c3d51196 0x3aa284c509022e) (w 0x23c44504745961e 0x26c06380cd0492 0x110c37047578d72 0x39407181b903da)) (q (w 0x8fc03180cd01ba 0x21dc04d885f00e2 0x1ae4003810902a2 0x11428487571132) (w 0x1b7c2b381ea847f 0x1bc4476867e8acf 0x1c40718bbe8d73 0x21dc450809b10be))) (q (q (w 0x2d62076c3ff01da 0x54c46f81070136 0x142411f823301da 0x15344ad40ed808a) (w 0x142402280ed022e 0x2ddc23886a681db 0x2e5436786d30bea 0x32c5188aad00d2)) (q (w 0x272c2fd863d1986 0xc1ff8629148e 0x130c04f86c10d92 0x3b4261861501da) (w 0x8ce30c84be81db 0x11c63a780590efd 0x360420b8c0b0ce5 0xa543ae8471097e)))) (q (q (q (w 0x123c2a48d5310aa 0x40c24482610dfe 0x8ca25fc10501fe 0x123c2a48295013e) (w 0x98437f84891aa6 0x3fc5f68ac9097e 0x8ce2388103020a 0x9343bf4471839a)) (q (w 0x123c2448310897f 0x13ac0014509852a 0x122428a851d0ede 0x143c1ac454d891a) (w 0x1bfc4b5846086b3 0x3fc0818d0906b2 0xdc42a44619820a 0x122468483590c32))) (q (q (w 0x40c08280ff091e 0x73230cc74f0466 0x12244ce4629847a 0x1dcc28981cd091e) (w 0x186440880030bae 0x1866119848b0912 0x3fc08285d5138d 0x16743bf46c98206)) (q (w 0x8cc0e686cf8e9e 0xd64253876a8eaf 0x2bd23b2c48b0912 0x2ec372477587d6) (w 0x122c1ac876b166e 0x1d5c07f86190912 0x22425f82b08177 0x17a411f881b0dfe))))) (q (q (q (q (w 0x175406680bb0a12 0x1dac59b86cf0dca 0x1864244848b06b2 0x1bfa05dc75701fe) (w 0x1b94284823f03ce 0x1d9408485d50d92 0x122c1ac876b166e 0x1d5c07f86190912)) (q (w 0x1bfc25f84ba847f 0x2cdc05d823f0156 0x1dec3ab83590ed6 0x122430c86e50baa) (w 0x2ee11980ff0916 0x1dba11fc23306b5 0x144428687291116 0xac614984890ee6))) (q (q (w 0x34221acc0bb0bae 0x222c394852d07da 0x1dec00185d70ee6 0x215437285d509d6) (w 0x166c29a85490ede 0xd642388c9d0086 0xa3c24480bb10b2 0x12342458293091e)) (q (w 0x8cc081810501fe 0x7b4031886c8177 0x3424657810b006a 0x6e43728003066e) (w 0x13ac394852d10aa 0x222c29a86570a92 0xa3c2448c9d0086 0x12342458293091e)))) (q (q (q (w 0x8cc081810501fe 0xd663b980bb0eba 0x12fe24684891211 0x142608587cb0ef5) (w 0x1dfa1acc3590d9d 0xd661ac876f0b36 0x1d3c3b78d2d166d 0x10c2ce859b0a92)) (q (w 0x123c07f810510b2 0x3274244848b0206 0x17a608180ff020a 0x40c07f81051939) (w 0xc2e985088c33 0x15243b786e509d6 0x6e442c80430b36 0x17a468486190cae))) (q (q (w 0x1234247848906b2 0x8cc081810501fe 0x2cdc4148d088087 0x3fc24584890006) (w 0x10c1198103020a 0x1940b8867286b3 0xebc34881e900c6 0x8cc2e989c71946)) (q (w 0x195c0dc80bb0eba 0x414081853510aa 0x123c2a486e501fe 0x10c23845098912) (w 0x17a628e835a88e3 0x147c3b784bf0e51 0x12fe001823f0712 0x3fc42c85090466)))))) (q (q (q (q (q (w 0xd6a30cc1050206 0x18644088d090a9a 0x1424119848b0912 0x41408180ff10b2) (w 0x8fe11f850886b7 0x1ca44c38ca30b11 0x8fc2a685170ed6 0x122c24484eb0ede)) (q (w 0x1dec05d8233091a 0x271c42c85090a8e 0x40c1ad80ff020a 0x21642848233097e) (w 0x174c082810301fe 0x6c42c8864e847f 0x2ec3ae82330322 0x15345e88ca286b7))) (q (q (w 0xa3c1b281cd0b12 0x40c08280ff0526 0x1dec02180bb0466 0xd5c46087288527) (w 0x150c2e985470526 0x1d3c119848b06b6 0x41408180ff047e 0x123424484eb0ede)) (q (w 0xa4c2e989c68527 0x40c08280ff03ca 0x34242a683b48527 0x122414986e51022) (w 0x3fc42c82330916 0x8fc3a781050206 0xd6e11983708527 0x2f4442a8ca31489)))) (q (q (q (w 0xa641ad851f0e52 0x1224082876b094a 0x2ec245810301fe 0x174c2f482330006) (w 0x3fc42c823f0e9e 0xa4c00181050206 0x15340e642938466 0x1dbc553872917a2)) (q (w 0x1524188835909d6 0x122411f874f0526 0x8cc2468295091e 0x37440d423f8086) (w 0x318c04486910ce6 0x1d3c20c818b08b2 0x1ca40b582c905c2 0x122428a851b0ede))) (q (q (w 0x93405d875d0466 0x1bfc1d6810501fe 0x40c07f8859047e 0x62e2e9877b020a) (w 0xa4e0018a8d1315 0x8cc24684890316 0xa4a0c5c23f0dfe 0x8fc37f8233091a)) (q (w 0x72432b42938912 0x271c0f38359820a 0x42414988110dca 0x174c0c5876b094e) (w 0x8fc37f848b0912 0x62e082810301fe 0x41411585130f75 0xa5407f828f0912))))) (q (q (q (q (w 0x62c3b982330916 0x8241e7840483cf 0x2164119878c8457 0x40c684850f0dfe) (w 0x62c3b9810501fe 0xc289878c847f 0x21640c587730466 0x1bfc081810501fe)) (q (w 0x18c35f8690851f 0x1d3c39481ed14fa 0x6f423882b10a22 0x42414788110dca) (w 0x8cc2458489094e 0x216437f818b0ee6 0x8fc082810301fe 0xa3e40e876e847f))) (q (q (w 0x8fc1ac81e70759 0x40c08280ff10b2 0xac40e640ff8dfe 0x40e0c580430466) (w 0x122427589570005 0x2ec3ae8233091a 0x1d3c07f818b0ee6 0x10c119828f0206)) (q (w 0x10e3bf818b0ee6 0xc340e7860b0705 0x16c3ec826c8177 0x8f40d4405b8086) (w 0x40e1728cfa81ff 0x124429789ef0655 0x62e3e3875e820b 0x79e0038c2d055d)))) (q (q (q (w 0x1c14c836b0555 0x1e72119c3bd00c6 0x284c1cd423f9a8a 0xa4e2ca8382851f) (w 0x18c30f846b0239 0x20ec1bb800706d6 0x1ac14942958086 0x1c41de811c8563)) (q (w 0xe5414a846b0562 0x281a14ac0431076 0x256419480c7077a 0x1b1214ac295008e) (w 0x2a541be828d1122 0xc3407585d715fa 0xac614a806f047a 0xe0c27b84410d89))) (q (q (w 0x165418e82a9018e 0x3ac235811d008e 0xd4c1a6823d061a 0x10c41d8395068e) (w 0xc7603780068553 0x63439381170ed9 0x1bc15482b0868f 0xd1c4284295852a)) (q (w 0x20e41be42a98096 0xda444842b18086 0xaa4158828d0522 0x65c05d8441018e) (w 0xaa603782950096 0x15f44ef856f0ea9 0x225418680eb04f6 0x3ac001836b0e7a))))))) (q (q (q (q (q (q (w 0x1a8403780bb061a 0xde41548069052a 0x1bc14980430fae 0xa4e02187d7072a) (w 0x22e41be809d0561 0x11c03782950526 0xf446b88ccc8527 0x31c06682fb0e86)) (q (w 0x18c19489590532 0xc74034829506d6 0x11c18680eb0006 0xaa4149806f0176) (w 0xc9c16484568563 0x4fc4548047047a 0xc03780bb0df6 0x1d8418680eb0552))) (q (q (w 0xa541498afd0562 0x174c61582ae8177 0x18c034831d0176 0x2f4a05dc29506d6) (w 0xe9c038413f8816 0x3ac1ce42938176 0x2143af42a9861a 0xba418140858ec2)) (q (w 0x16c1bb83ff010a 0x8426582a90ec6 0x1c1de82e305ca 0x1b8433782070526) (w 0x2ec14a830d01d6 0xdac03181e680b7 0x2e44824085852a 0x112412489190836)))) (q (q (q (w 0x7c00a82790326 0xd241cc839506ea 0x10c18680eb065a 0x5604283bd05da) (w 0x21600181030399 0x5602d85d30029 0x2ec00a85d30be1 0x159c55a86b8802b)) (q (w 0x2f1c33a41e780c6 0x79e0f3810b02b6 0x79c36f8ab50de1 0xc3407584b90b1a) (w 0x217a0f3c0470176 0x2eb4160818506d2 0x265c05a4293930e 0x24a403d88490446))) (q (q (w 0x11c18680eb030a 0x4a44cb83f4816b 0x2d40018119128e 0x116c1bb832b0462) (w 0x414084829307fe 0x3ac0f384911106 0x2ec14a8063061a 0x8402180470772)) (q (w 0xb8c172801f05b2 0x19fa00ac01500b6 0x54038405b942e 0x2db404240158176) (w 0x84023830d01d6 0x7b40dc839a810b 0x222205ac1090946 0x214442480b5174a))))) (q (q (q (q (w 0xe5c18680eb031e 0x183205ac021008e 0x22a445883890ba6 0x132c04281a9016a) (w 0x18c06380e301ba 0xe0c05d8007052a 0x1ac00f804706fa 0x5617182e5002a)) (q (w 0x5600a823314cd 0x5411980cd0239 0xeec1f287d4802b 0xe0404a40858086) (w 0x2ee2d981cc816b 0x4163a98a3f18c1 0xa5a08cc58514fd 0x10c1f741a98086))) (q (q (w 0x8c6021897083cf 0x41a119c04308fd 0x10c59e41078086 0xa5602187a68527) (w 0x133a14bc0431659 0x10c55e42a98086 0xb0602187d28563 0x15a216cc04319b5)) (q (w 0x10c67b42ed8086 0x9b6021826c85f7 0x7820d9c0430365 0x10c65b41e18086) (w 0xcae0218746863b 0x59a1a3c0430b0d 0x10c1b941678086 0x7ce02181f28693)))) (q (q (q (w 0x23da1a6c04309d9 0x10c63643598086 0xd96021859286b7 0xa210fc043043d) (w 0x10c05340298086 0xbfe02182fe814f 0x25ca021c04316dd 0x1c7c1b4c285050e)) (q (w 0xec41c48b8a86e3 0x134c26e82870506 0x260438943738de6 0x545e743818e3a) (w 0x174c38e4397923e 0xe762cd871e8737 0xe7438685170cf5 0x79439887ee875b))) (q (q (w 0xd640a889fa8763 0xec60e2839d0762 0x19ea1acc3590e4d 0xd641dcc389073a) (w 0xeb40e283b1020e 0xec6149839686b3 0x5441d684fb048d 0x1c721acc3590772)) (q (w 0xd641ce85d306e2 0x1c4c569871086b3 0x374072809d0d0e 0x19443e80c90cce) (w 0x12c379828500c6 0xf641d6835906e6 0x1fc50b866686e3 0x6440d8806b06a6)))))) (q (q (q (q (q (w 0xa8c0c282ff16f2 0xd641b983710e1e 0xce418a4359875a 0xda62cc8368862b) (w 0xdc61f38aa306c9 0x246a136c85704d9 0xdce14282870b4a 0x14d40d4839f06cd)) (q (w 0xeb61f384930c42 0xb841cb82a304d9 0x174c2eb838084db 0xe0638782850502) (w 0x147c3868371072d 0x175c38f8713156a 0xeb43e186bd0e22 0x1c5c0f283810156))) (q (q (w 0x141c38f437186b2 0xa1414185d70e26 0xf9c27183ad8e22 0xdc40f283590e2e) (w 0xda438f43598702 0xd642e983718e3a 0x1af429c870c86b3 0x1c4455a851d0a36)) (q (w 0xf1c38f806b0ab6 0x175c38983dd0cce 0x190a1c0c5d30e3a 0x150c12981b30672) (w 0x139c270870d16b2 0x11944a0855f08ea 0x105c14b842f0aba 0x2661bd8c110132)))) (q (q (q (w 0x1c4404c878d0de5 0x1c7c1d78687156a 0x1f3c1d182968133 0x190a0d9c37b05c2) (w 0x14c406d86990a76 0x1c340d987110832 0x26428e851b0d7a 0x174c1c083af0d0e)) (q (w 0x26638f85d70e26 0xdec23a84a91305 0x11ec28a8ab50e22 0x174c38a80990e2e) (w 0x26638f85d70e26 0xda404c89810e1d 0x98c38e87130e3e 0xa1414085d30bae))) (q (q (w 0xa044c0409986b2 0x1eac35e41b3850a 0x1c72129c2870502 0x175438942e198ce) (w 0xa1c14189f886b3 0xda638f80990e32 0x9ac04c85dd0e31 0xe06289838c84d7)) (q (w 0x9ac1c6c5990e3d 0x55c470426b8d7a 0x1c7c2ce8711013e 0x264129871507ce) (w 0x94e1b4871704d6 0x26438c83810d79 0x1e8a129c25304d7 0x1c7a1b4c2830502))))) (q (q (q (q (w 0x1bcc13583818b3e 0xf9c1a4425384a6 0xe8e3c6871e84d7 0xe8a1dcc3e71759) (w 0x894379830d01d6 0x1c6438a850f03ca 0xefa1d1c2530132 0x1c721ddc30d01d6)) (q (w 0xa0463387a306b2 0xe8c38682870506 0xd6604c87190e2a 0x1bca170c5d505c1) (w 0x94c04c86e30702 0xe041ce87168703 0x22fa1c0c359071a 0x1c34129839d87ce))) (q (q (w 0x143438b83590a22 0x7341b980990e32 0x1f7a1b9c2630702 0x259445f82e5064a) (w 0x153c0dc804906c2 0x1c341b986f30dc6 0x73428685110e2e 0x26438c8285050e)) (q (w 0xe04129835904c6 0xae01582308093 0x2240458b750d0d 0x94e1f38b0a8133) (w 0x1bcc18784f510d1 0x105c38f867105ce 0x94e02486d904a6 0x175c38f89f90e31)))) (q (q (q (w 0x94c38b82870506 0x175c170871884a7 0x94c38a82870502 0x1b641b481ce84a7) (w 0xb8612987130092 0xc9602486290db1 0x143435e853d0e2d 0x12436c83250a26)) (q (w 0xc944118714864b 0x9841b4870d047a 0x12436c82e10de6 0xb8638c82530e26) (w 0x173a192c3690e25 0x12436c835980de 0x6ce0d9839a86c3 0x1c3c17082530e26))) (q (q (w 0x14141c5425386c2 0x13cc4028cc085c3 0x94c1d642e185c2 0x184c0ed82d886c3) (w 0x70c080884702b2 0x167435281ce82b3 0x12436c871f00b2 0xd8438c82530e22)) (q (w 0x76c1dd86f283b7 0x1c5a1b4c2530e22 0x143438a86bd073a 0xd8438c850f0a26) (w 0xc941b4c70d06d2 0x1c42192c3610e32 0x76c37982530132 0xa1414182bd064a))))))))) (q (q (q (q (q (q (q (q (w 0x1c440ed86f30b56 0xda4288831b04a6 0xa0c14083610e32 0x296c1e381308133) (w 0x33406f86430672 0x12436c806f018a 0x18a43864131811e 0x12436c813101d6)) (q (w 0x1c4447f871e8263 0x1c6438a826d072e 0xe24289851d0e2e 0x1c320edc04b0d7a) (w 0x190c09881db062a 0x31401a80cd01be 0xa04037808f0ff6 0x4c602486d90506))) (q (q (w 0x1c5438b81610d79 0x1b6428d85170a3e 0xf440bf41618092 0x1c3442680dd0cce) (w 0x1c3c142828102c2 0x1b620bfc7130262 0x3172129c04901fe 0x4c438782850502)) (q (w 0xd2a129c2530e1a 0x1a40b8841f09fa 0xf3c1e8871d0cce 0x1b64142828704a6) (w 0x264098870f0092 0xf446c086668263 0x99435e82610de6 0x94e62e80490db2)))) (q (q (q (w 0x4c6389817f0261 0x1af46a982530e1d 0x98407582650de6 0x12436c82850502) (w 0x7341c6809882ff 0xb020bfc71302fe 0x1af428f870d03b6 0x12436c806f108e)) (q (w 0x144c0d9871883b7 0x287c64441b38d7a 0x1a461d801d10be 0x12c4238117111a) (w 0x1c3c0b0870d0366 0x4c434380d503b6 0x5fc38980490db2 0x7dc10a827e803b))) (q (q (w 0x10dc63a871c82c3 0x1c64098871302c2 0x65c02580c90a1e 0x147435e85150e2e) (w 0x146c38680490db2 0x6bc2fb413182fe 0x1af402581310656 0x147438c87170e1a)) (q (w 0x1b6428785150a36 0x1c52024c17f0092 0x17141a58049003a 0x264142828702fe) (w 0x7604c83710baa 0x126146837d0465 0x2661f3810f0605 0x1754154828d0465))))) (q (q (q (q (w 0xecc16e81d9126e 0x2fc24b812d07ce 0x175449b82a88263 0xa341bb849f020e) (w 0x2fc24b812d07ce 0xa3a0b0c0990262 0x307c1e184c903ea 0x4c40b0837d0352)) (q (w 0xf9c09182fd06ca 0x4c604c8497017e 0x307c268828b09ed 0x5ac0e1856b096e) (w 0xf9c0988021061e 0x26405f8497025a 0xdf42ea82328133 0xf9c17e81a90542))) (q (q (w 0xb9429640bf8132 0x4b628580fb09a2 0x15c409183770bae 0xf9c05f828d05fa) (w 0x1b742ab41318baa 0xf0464284d103ea 0x175c285812d01f6 0xbf41b285710246)) (q (w 0xf9c05f84b7051a 0x6a205fc1310baa 0xc3a091c29f05ae 0x13da096c0bf0042) (w 0x139414881318bae 0x2cda0b0c0bf025a 0x5fe1f380fd0386 0x18c40bf8c1502d5)))) (q (q (q (w 0x3f460e417f87ce 0x5fc25084d10076 0x3f460c403b87ce 0x55c01d852b0ae6) (w 0x8cc15283bd021e 0xf9c0d485030baa 0x2fc09684e50132 0xa2c098403b82c2)) (q (w 0x26605f812d09ca 0xec1f38b870351 0xee0b0812d0132 0x18f204cc8850e09) (w 0x6542ef40bf8142 0x16cc05084fc825b 0x91c0068d4e8263 0x1b432481570422))) (q (q (w 0x5862d981310b62 0x13f45ca81730d05 0x5840ab824503f6 0x16cc09885b10402) (w 0xd1c08a814282ff 0x5840fe815702fe 0x16cc2d884fd0402 0xe4066898482c3)) (q (w 0x1bc3fd80c502c2 0x282a0b0c1310b32 0x21e420982e1116a 0xb9c0a98b5916c6) (w 0x172409881610006 0x2fc2d985b109fa 0x16cc0ab84fd0b66 0x37c67240bf8b62)))))) (q (q (q (q (q (w 0x4c61f3852a81bf 0x1a7422684bd01a5 0x54e067869c81a7 0x31c06b80391631) (w 0x54c3f980cd0122 0x1a740e8865a82a7 0x79403980cf01ae 0x1a7404989e680e7)) (q (w 0x1da20b0c37b019e 0x1cc05f816101b2 0xec265407382a6 0x243c48680ca82a7) (w 0x5dc4c4416187ce 0x98404c8d7882ff 0x1c613858e8133 0xdb419887f0832b))) (q (q (w 0x1fc404e8334835f 0x6cc2bf86408367 0x33437d827300c6 0x3ac13087010536) (w 0x6ce13086f90bae 0x9843848873100d 0x1c0407285d503a3 0x6bc30d81b30132)) (q (w 0x1acc13182610dae 0x3ac30d81b30132 0x6bc06682630dae 0x27443a41b384c2) (w 0xc3403785ff03b3 0x98c13086d701d6 0x112c37b41db8fe2 0x7643f841f784c2)))) (q (q (q (w 0x1a4666894283b3 0x1c0d981f703b2 0x98436b81af03b6 0x2baa0d9c36d04c6) (w 0x33343a241d9843a 0x76e130895104c2 0x1b5c0d9835906d9 0xdb20d9c26304c2)) (q (w 0x8563f8804512da 0x33410a806903b5 0x98436b81b3035e 0x6ce13086fb04c6) (w 0x1bec0d980570e11 0x6ce13182610dae 0x1c0407582f10e11 0x2640d780e70c82))) (q (q (w 0x98436b81b30bae 0x39e0d985d504c6 0xd644468ccd0e71 0x175437d8045013a) (w 0x45c0ec81af019a 0x98436b80e70fe2 0x136a0d9c36d04c6 0x45c0d981d988ee)) (q (w 0x98c13086d701ce 0xabc00341b38fe2 0x56403181af03ee 0x22340b3892b0ff6) (w 0x11dc26d8c3b008a 0x1b5c07387f1022e 0x5660d9826104c6 0x77c0ac836b076d))))) (q (q (q (q (w 0x136c0b381c319b2 0x11423b8c3b111a 0x98436b80e7022e 0xdb20acc7f104c6) (w 0x22344958021082a 0x98c36b8111008a 0x6be13081590fe2 0x18c034806f0329)) (q (w 0x1b5c0ac811103fa 0x1c0413087f104c6 0x74404c419584c2 0x1b5c69b81588387) (w 0x70c3f8826304c2 0x65410c80a3184e 0x5640d787010366 0x65613182610dae))) (q (q (w 0x1fc40ac8111112d 0x6be13182610dae 0x338c2ed8409088d 0x6540d780e719b2) (w 0x1b5c3f881590222 0x101a073c26304c2 0x118c06786a71272 0x130c00883fb0826)) (q (w 0xf4c01085f504b2 0x69408a8019029a 0x71c2a8862519b2 0x39c04d82650c76) (w 0x3344568c6e8223 0x1b5434086a7001a 0x34cc02e886d018e 0xa34148801b0a66)))) (q (q (q (w 0xe1c080825b02da 0x3b41bf83830aca 0x39c132809b0222 0x105c667868080bb) (w 0x18544c183470d9a 0x1740a684c30daa 0x99407380ed01f6 0x56408b81d882b3)) (q (w 0x20dc0a6810682b3 0x454309809b03c6 0x15540e3855103f6 0x176073805d02b2) (w 0x17ec0a6883710d9 0x994261811101da 0x130a088c0e70136 0x154422383ff0c2a))) (q (q (w 0x44607382650222 0x44408b81d9014d 0x1b4a02ec05d0132 0x333c04c85d30af6) (w 0xdac20b84ef0d9a 0x298c35481730d02 0x1b5400d8387068e 0x53405e87fb0986)) (q (w 0xb640dc847901f6 0x1bc68983090156 0x176073826500ba 0x18cc1c380fb0f91) (w 0x19ac05e81bb0236 0x344c18480ab03fa 0x17407383a700de 0x39c2fd886c8133))))))) (q (q (q (q (q (q (w 0x2f604c82650986 0x7d43568bab0d99 0xa6c07385cd017a 0x99436580990d82) (w 0x2f608480eb00ba 0x17d2088c86d01cd 0x1b4c031806906aa 0x39c05e81f903fa)) (q (w 0x1b2c04c86c10536 0x2f6075805d04ca 0x31c20980af139d 0x11ec00c80210a92) (w 0x26c23e81ef0c4a 0x39c1d2861301f6 0x21dc010c0bd00ba 0x2eac3c440bd81ce))) (q (q (w 0x173402c874918f6 0x1cda02cc0eb061a 0x1a4c02c8751188a 0x2c6c0a889cb0c4a) (w 0x17407380eb0b9a 0x7d401081090132 0x9c073809b017a 0x39a010c02101ce)) (q (w 0x28c00340278136 0x54407340598042 0x41c21d80f880bb 0x3b41c888dd00c6) (w 0x8402c80270146 0x26613280e7029a 0xc341c881110af1 0x16401380e701d6)))) (q (q (q (w 0x1b2c14d82bf04ca 0x16407583d50132 0x99401080770bea 0x85c083405980ba) (w 0x53402c86d30436 0x17401080e704ca 0x91c07340598032 0x32c2fd84c280bb)) (q (w 0x28c132805d03e2 0x8401380590c4a 0x7c443b405d81ce 0x39c02c8021048e) (w 0x98c424805d004e 0x14033810c8043 0x126c09084b301e6 0x185c30e80f7092a))) (q (q (w 0xa6c30286030bde 0x7416582cf0a36 0x9e010885c800b 0x2402cc0210399) (w 0x19e01083b480bb 0x205a03bc0210cc1 0x840f440998042 0x5a40e38c4a8147)) (q (w 0x7c47040bd8b62 0x39e0ab857107ce 0x1262075c0210d19 0x15043ca40ed8042) (w 0x3de25c805881e7 0x154a07cc4830891 0x1d0c51b410d840e 0x46e0108d168223))))) (q (q (q (q (w 0x12ea090c92f00b1 0x84483414d8042 0x5b6010818082b3 0x9ea0c0c02104f9) (w 0x8413b41958042 0x6be01081ea834b 0x7b20d9c02104f1 0x7414441bb8042)) (q (w 0x73600e86048387 0x20e8c01d0bc9 0x846314001803a 0xe010800283b3) (w 0x29920edc02114ad 0x8445e41df8042 0x7a600e848683c7 0xfd20f5c0210809))) (q (q (w 0x8429341ed8042 0x7c601087c483df 0x2d420fac01d1059 0x843fa41f78042) (w 0x7600e817483f3 0x21120bac0211335 0x8441242158042 0x866010822a842f)) (q (w 0x2ea10dc0210a89 0x8440e40bb8042 0x8601087dc8457 0x6ca10fc09b043d) (w 0x162129c6130492 0x284176425986be 0x9860dc80a284b7 0xe7c07d82230b2d)))) (q (q (q (w 0x56414981e1172a 0x81c0ec89e10f2a 0x19e45a48249015e 0x31c4e58a4716b2) (w 0xbdc3b180ab00d6 0x105400d825b0aba 0x1894375837b0822 0x3aa057c0a10ab2)) (q (w 0x334417180291242 0x240453182f70086 0xa6057837b0136 0xc340e7822502b1) (w 0x2be06886968087 0x10e014892f0085 0x24bc5d6858b00b1 0x10c18681cf0052))) (q (q (w 0x1b8c1af40438156 0xa409040fb8f4a 0x17e207dc04301f6 0x1cbc28f8029125e) (w 0xa607d80030086 0x184a021c0b517a5 0x143c47340b5870e 0x566186831681f7)) (q (w 0x27426c80150829 0xae4380422385c6 0x96e67d8058844b 0x6da131c94713a9) (w 0x4d40414265883a 0x2061c983990102 0x1e3a041c50d0d29 0x1ba43818135849e)))))) (q (q (q (q (q (w 0x340c02c42778f22 0x9ee1bd841084f3 0x6ca129c20104a5 0x7643ce427d8402) (w 0x196c4e687690ba6 0xc4ea845100aa 0x19fc123813b02a2 0x184c03482490136)) (q (w 0x71c0e7825303f6 0x3340e3886a80ab 0x3034621405580aa 0x19fc03282538e92) (w 0x274466427f8e92 0x280400180c70182 0xce46578313006a 0x1d2414d851b0922))) (q (q (w 0xc34069428183ca 0x8a069c0dd009a 0x1aa4477830702a2 0x17411f4023813e) (w 0x8c0c9851b089a 0x113418982c901a6 0xc06e851b0536 0xce413f82811a4a)) (q (w 0x1d2419c84550e92 0x21b45f888cc8047 0xc4c00180350592 0x1542348a01195e) (w 0xa6c28d84910672 0x15601186f10e92 0x70c002862b0119 0xf341e483a90002)))) (q (q (q (w 0xb2c18f819303ea 0xd44b6875b0fe6 0x1c2c5008caf0626 0x1adc3be806300aa) (w 0x1d2414d851b0672 0x8fc02a805c8003 0x41298c4300d2 0x1d2428d80230de2)) (q (w 0xc2c3cb4001889a 0x8e2888796800b 0x13463880db0325 0x1560c88180809b) (w 0x23e2046c0cd1099 0x23447c409f84d2 0xc28f8645011b 0x113406c81d7013e))) (q (q (w 0x1a84344409f81b6 0x3343d880030a3e 0x2a2069c09f01aa 0x155a0a8c0ad0a22) (w 0x32340a841c387ce 0x334069862d0006 0x10430040d3889a 0x27c06a8011019a)) (q (w 0x33040b540d381a6 0x5ae0aa868282a3 0x27402288fd1415 0x8fe599816b05ce) (w 0x3ce089851101e5 0x44e39185110ea9 0x94e3cb85110e69 0x44c20c802311a9))))) (q (q (q (q (w 0x7560ea8bae8047 0x1c245e189030cc9 0x6bc0848bca84ff 0x8a611480ba8503) (w 0x2ce1f0831d0165 0x2cda141c2cd00b1 0x132c02c428587ce 0x2fe05f8058850f)) (q (w 0x2161608085072d 0x1da2144c2a10351 0xf12145c65b01b6 0x1d7a147c3c3069e) (w 0x59a149c65101b6 0x59e0c6818f025e 0xca150c7e700b1 0xa96066881519ba))) (q (q (w 0x274152842d14f5 0x103421042a5819a 0x88c03581390553 0xabe0668c8d0006) (w 0x75c11480d90b75 0x88c0668c8d0006 0x7841628052857b 0x10c414b847b0abe)) (q (w 0x9ec27182df085e 0x339401c8025057a 0x334157807f10c2 0x1ac0614025854a) (w 0x334012873d11f2 0x23e2012c09d054a 0x33439e806b1a52 0x6a2061c48100a7)))) (q (q (q (w 0xac41e0829d0102 0x2060f3806b019a 0x10f41ca87750065 0xa5e06b864083c3) (w 0x93442688530129 0x105c06b86590cb6 0x10a04ac297019a 0x25401887750102)) (q (w 0x175423681e10866 0x2ca021c0cd0462 0x11b41f5808f005a 0xca016c0cd086a) (w 0x25606680818c46 0xb604a802d0085 0x117c46785d71015 0x23c4268601001e))) (q (q (w 0x334040802d019a 0x42007c0c3004a 0x3c3508031019e 0x1ac3fc40258186) (w 0x3c01c80c3004a 0x960d88002801f 0x3c016c2a50fe5 0x167c03988488087)) (q (w 0x1fc39e886101be 0x10e007804303ae 0x1bb409c80510e0d 0x3c2e7889301aa) (w 0x3c2d9804300d6 0x162007c00f005a 0xc0b6863f0312 0x1bc06380350156)))))))) (q (q (q (q (q (q (q (w 0x35c066800f018a 0x6c00c806b0062 0x273406380c5128e 0xc31680cd0136) (w 0x213c2eb800f0156 0x14c00dc0cd001e 0xb43d081a0805b 0x6ba007c00f0036)) (q (w 0x1a8434a401b840e 0xb6226842b01aa 0xcb4227843b0651 0x10e53f80588063) (w 0x28a028c26102d1 0x82c028405380ca 0x20645d879080a3 0x1da204ac1ab0005))) (q (q (w 0x6e417540ab80ce 0x2ce08585b90376 0x8440ec85ad0fc9 0xa6c21c40c380b2) (w 0x5b610a853081bf 0x6ba0c4c24d03dd 0x256c00141ab8212 0x2ae055874a8363)) (q (w 0x1d5207ac27101e9 0x4dc0ca41e18432 0x82e3788419049a 0x14da10aca750dcd) (w 0x162118c6f90dee 0x14543c742718316 0x3d40a242978f0e 0x1bdc36140f59492)))) (q (q (q (w 0x20e0418696853b 0x1bea0b3c167175d 0x19c38542318462 0x1e5c2868790854b) (w 0xac61158760855f 0x8741d542bd8ec6 0x1ba411586ea843b 0xb061248194857f)) (q (w 0x59e08b81d502cd 0x14920eac24f0ed1 0x29c1f381610c6a 0xb2e6958cf0858b) (w 0xb9424f85a102a1 0x2a8c1b2839707ce 0x6020a8c3e71462 0xe5c37b42cf834e))) (q (q (w 0x14f400142d9878e 0xf3c1cb800685bb 0xb860f582df878e 0x1bea091c3850245) (w 0xb640f5c8a503d6 0xe5c151802a85c7 0x59e0b380028057 0x7d2175c2af00b1)) (q (w 0x108c22441f58bbe 0x22545c442f7865e 0x1cd217ec70b0d0a 0x1032181c64516ca) (w 0x16cc10d43078b4a 0xc3e2d2830a8613 0xa189cd8f0f29 0xc2c38242c5858a))))) (q (q (q (q (w 0x7be44a81ee862b 0x8ca18bc8950299 0xf9c2148627027e 0x8ce1bc81c2827f) (w 0x68c0e683d70039 0xb8c382401d85ee 0xbcc27c81f48347 0x1c2a0e6c4490b82)) (q (w 0x14343ca41f59176 0x174400142e38f1e 0xbde15a873485e7 0xc6e4758209030d) (w 0xabe171824f055d 0x1d7a000c0010cb5 0x15c42042e38bae 0x16242d6814c863b))) (q (q (w 0xc964258144863f 0xa194c5390005 0x15c69f432b9a86 0xa9615286f8865f) (w 0x1cba017c02f0de9 0x197c02c42f785ee 0xf0c1ba8288866b 0xf8c11042898782)) (q (w 0x1d8a110c491072e 0x1bd21a3c7250a22 0x79c14441bf837e 0x1d6c2b1875883cf) (w 0x25e400142898a96 0xd3e1fb83648697 0x1ba21aac0150385 0x1da21b0c6e10076)))) (q (q (q (w 0x144439943659a62 0xb445843698f2a 0xb43b0436b8712 0x8cc31081a8805b) (w 0x88c3f9423387ce 0x1fcc363834886db 0xdce03386f086e3 0xa1bacbc30d85)) (q (w 0xcc4001423f847e 0x274173865c8663 0x13f42d1828886ef 0x23543264289837a) (w 0xf1c1cb87b286f3 0x88626f822086ff 0xa1c0c9670005 0xe74001410f821e))) (q (q (w 0xb0e161867e8707 0xc8633f83210f39 0x30b2028c06500a1 0x2b5c320437f86fe) (w 0xa1c3c70b0dea 0x52c001415582aa 0x6360c680028297 0xa0c7c18f0005)) (q (w 0x5dc3d64117822e 0x11602280028713 0xa01fc03f0005 0x524001404b8096) (w 0xe2e0bb88a88293 0xa1c6c8910005 0x11dc00143939332 0xe660bb8b36872b)))))) (q (q (q (q (q (w 0xa1cdc7b90005 0x5dc5d6439d977a 0xe8e6128002873f 0xa1d2cc3b0005) (w 0x13ec00143a790fa 0xeae5bc80028753 0xa1d6c88d0005 0x204400143b39012)) (q (w 0xede6328002876b 0xa0b7c16f0005 0x34dc00143bb90ea 0xefe63b8002877b) (w 0xa1e0c8510005 0x14ec00143c59036 0x6b60d6800287a7 0xa0f9c1f30005))) (q (q (w 0x1e40014197832e 0xf564b2800280f3 0xa109c1770425 0x87c00143d78f62) (w 0xf666468002843f 0x8e21edc3db0005 0x72c001423982ee 0x29e05380028397)) (q (w 0xa134c2690005 0xba400142ff85fe 0xf86393800285d3 0xa060c0c10005) (w 0x24ac00141838306 0x6160c2800287c7 0xa1dcc1770771 0x99400142d385a6)))) (q (q (q (w 0x87610e800284cb 0xa120b5c16b0005 0x5dc1b5428582ee 0xe447800282ef) (w 0x821b5c00f000d 0xfae1c483e58446 0x1621f7c0cd0661 0xd943a543f582ee)) (q (w 0x3345f543658ece 0x37442643f7801e 0x10161e9864087f7 0x235a204c1330d35) (w 0x4cc34e440b98be 0xc432641338412 0xfec33f806516a6 0x10460f280c08063))) (q (q (w 0x1e221adc09d06b5 0x93c11244138572 0xdb4112c4110826 0x7412a812c86db) (w 0x3040a6818103b6 0x8240f286a30e16 0x8941b683630576 0x1360268074803b)) (q (w 0x304085822d0299 0x79411287ed003a 0x740ea86fa803b 0x1040818326803b) (w 0x16404f85e306ae 0x7942ec801d0182 0x6bc03181388083 0x2c403a810b0412))))) (q (q (q (q (w 0x36c06080410fda 0x7600e81e501aa 0x2104020c2b90821 0x1e7200ec01d0ebe) (w 0x1043c340b1828a 0xcc200ec01d1b26 0xe24208404181ca 0x30600e80590bae)) (q (w 0x1fcc1db82cf00e9 0xcc4231836680eb 0x1d41b180df000e 0x16cc46b804112ea) (w 0x1d62eb82090fe6 0x1d42eb860f11ad 0x1d600e80c10fda 0x3ea060c17f0821))) (q (q (w 0x42c2578371055a 0xe2406087ed11ae 0x175c208807506d6 0x364c0604075803a) (w 0x175c00e407580ea 0x81c168401d80ea 0x35609b8a4880eb 0x36c320808f05a5)) (q (w 0x30206dc6fb0e0e 0x1d52060c01d0012 0x1a7207dc2b500ce 0xdbc16183fb15a6) (w 0x40e38587690eb6 0x7600e85d30181 0x512060c0e307ad 0x81c0d9412d840e)))) (q (q (q (w 0x12c1ad84fc826f 0xa8c1a541398346 0x7860f087588347 0x8961fd80710305) (w 0x7843a5422d83ca 0x2b4c10c869a83c3 0x16940f0836f0ade 0x1abc13a41e1800e)) (q (w 0x88c11681e10d1e 0x68c0f2801d0272 0x7e42024139803a 0x1c240f58375053a) (w 0x6fc37d802f0e0a 0x69c1df8d0483c3 0x1c140f081810322 0x8fc03b41a7914a))) (q (q (w 0x2e4c28887b683c3 0x120c1348193068e 0x420c9c3470d42 0x78408981930e56) (w 0x79409c81a7047e 0x64e07083d88273 0x44c1b489d104a5 0x86c0c9801100b2)) (q (w 0x74015823f09fa 0x384426402b8272 0x88c165870a834f 0x1640df81a70d0a) (w 0x7862d987090272 0x64c20481450265 0x135453e879c83d7 0x8243ac836907f6))))))) (q (q (q (q (w 0x8a41bb81eb11e6 0xac09c81e1037a 0x72c1ca402b83ca 0xf1400fc01f02aa) (w 0x72e06983468273 0x33409c80db0452 0x4e418441e18056 0x8a40f5c02b019a)) (q (w 0x104067812483f3 0x10606681390022 0x3cc12982d50021 0x7e41ec80410226) (w 0x33409c81e103d6 0x171c13f402b8056 0x1f9400340418df6 0x229438486fb0082))) (q (q (w 0xf2c342404183ca 0x158c02085b3112a 0x10637d87090e16 0x51a079c5610fc9) (w 0x24c40f833102aa 0x17b209cc209028a 0x75413481390346 0x9a419041398d42)) (q (w 0x4e40038209028a 0x4e6020801d062e 0x2c6058826911e5 0x51e3ac872d07e5) (w 0xe041d5812303a1 0xce41a187330a42 0x1964224832d067e 0x2f840a288f30182)))) (q (q (q (w 0x1de43b380b10f3a 0x134c02082290272 0xac291801d0922 0x48e06683d88163) (w 0x4e647c80c10e79 0x2c601580b10246 0xae05885d70055 0x2c634e80d10cb5)) (q (w 0xac384860f0e09 0x6040bd846082ab 0x5ee01582090b4a 0xc2c3ca41a382aa) (w 0x5542d2802b0346 0x68e06984aa82ab 0xd220e8c3150055 0x152c3aa81e188de))) (w 0x144c31685410f9a 0x16cc0e881bd0452 0x5560aa836b0056 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,64682844570178874350624800),(1,1040443126634889262),(2,131949717831727),(3,1753174),(4,16711630971),(5,1117019163707261025),(6,1121499123834839191),(7,1761313),(8,1277980),(10,14161666199),(13,30239120105494),(14,129208052826167),(15,1058459722288357422),(16,14631256174),(17,8855419053356499083357),(18,132503030603822),(19,8188125263),(20,1080982120619196528),(21,9150643508734669021230),(22,128657893703713),(23,8855364999164914704442),(24,4198847544049673321001902076780576),(25,85772108693537),(29,1058472921126355058),(30,136355549880457),(31,9731956782),(32,9150593969138767970359),(33,15704997998),(34,1171502),(36,74962071826273027373998194),(37,13892706350),(38,62266542547535346768027736),(40,8633630235776529129497),(41,391843957598208025),(42,11878727712),(43,126456119107681),(44,999534),(45,684615316772618272),(46,16711630958),(48,65289816399338940839149704),(51,8389509211),(57,558513977450307609),(58,517961789863288857),(59,14630674542),(60,977394928928890926),(61,131953543487632),(62,100615582785678),(63,123155504037921),(64,8633621225280014843960),(65,1080992563899260956),(66,1040449725315358862),(70,123159195025441),(74,132503030833198),(75,594280739692317511422292131887),(76,8389509227),(79,79172287078433),(81,30790016974870),(82,118207768830094),(83,8892371076209278074926),(84,1008919576698273825),(85,123159932944480),(86,1080987066341130273),(87,1080949679992348689),(88,85771571658785),(89,31133049962387730183086102),(90,120409141239991),(91,563012078982660125),(93,12483190894),(94,1080992565711298672),(95,14429347950),(96,132501419991086),(97,4612231014461949534233),(105,7449878561),(106,309521886228307425713168277536),(109,1008908575005065249),(111,4464575984433388511257),(115,1080993118688862322),(116,16644964449),(117,131956832059514),(118,131955220758575),(119,129208119681138),(121,1103448435669524536),(122,2535603292586572909837099016241184),(123,131957100691578),(124,72543814246043466947330080),(125,72543592520304318367522848),(127,13893034094),(129,554663031694809144668713574455),(130,8634058069495463477280),(131,12081004712),(134,30239724085265),(135,15772434478),(136,4868332966697140474703096249540640),(137,1080983771161682010),(139,127005875298350),(140,15704957051),(141,4464575984431777832985),(142,13893157024),(143,1117021364273741935),(144,131956025983086),(145,10536468513),(146,1080977170468036632),(147,131956831641711),(150,562982392705581081),(152,9150643533478043730034),(153,5755942663875587399712),(154,74962034455341736399396896),(155,32989040082969),(156,1085490665967960097),(158,1035941176476033082),(159,5030631863957386559223814617219186),(160,1080993118353457324),(161,129208053096635),(162,68723436617760),(163,5030577370715351201958480659013691),(164,11611234350),(165,129204227498030),(166,66524480462880),(168,72846451641947425848352882),(169,1040455223611449458),(170,74962256311710564551122999),(172,67705159069679698469011470),(173,8855473083357954695207),(174,1080966175620202557),(175,277331515939561726010775109666),(176,129208119640178),(177,837755302798901281),(178,120407060586638),(179,1040432129304018990),(180,15704932475),(181,129758144454702),(182,4612240014513774460960),(183,131957167611950),(184,120407060586646),(186,66524480274457),(187,1053965465556475937),(189,614089290740184770014723104800),(190,128656685891695),(191,131956831371311),(192,3758489632),(193,10537320494),(194,1040449725315547182),(195,1117021362931564657),(196,8523219989512682168352),(197,1053968771675185248),(198,96768164479022),(199,93469629595694),(201,15100780590),(202,4026925088),(203,1058459724167700526),(206,508963937799495697),(208,123155839647777),(209,1080987063320698913),(210,4026990640),(211,15101190301),(212,14228750536),(213,91812979466262),(214,932333643954790446),(215,30790016876566),(216,8523413693231168675886),(217,4026990624),(218,436899197539844125),(221,30239925518358),(223,1080977172749738042),(225,8671010161618616500338),(226,102816485367922),(227,102816619585650),(229,1080987069696565281),(230,11419342032762259776208434668396253442521178587168),(231,102816619053134),(233,8855446081557709144160),(234,8264686333357308960800),(235,123155503128600),(236,66526963531801),(237,68727597342752),(238,7969808679346279465096),(239,53330340937753),(240,129207314800739),(241,544983387358937113),(243,8523382168583398432918),(244,170157800676606225126056659271741363052578),(246,1116992773346951200),(247,8523233532200287608864),(248,8264979100320919912480),(249,824257699667869742),(250,6862733794202689683512),(251,62126433763345),(261,3691700639390439668142308420141088),(262,1017933376915914866),(265,571996610391591634843256897583),(266,1035941176207597622),(267,8188157999),(269,1080977172749828154),(270,1121523313090437166),(271,1531950),(272,75264155648675650097758323),(273,1794255),(274,963884131925860398),(275,1058448728984338547),(276,7718420539),(277,8188207211),(280,74961665939354409704570912),(281,596758131850837812301245366386),(282,549472143847800858),(283,1035941174194331672),(284,594280740356679538845523042351),(285,1053944577050763280),(286,13893034107),(287,131957167710254),(288,1053955574985515066),(289,4612194984015663063087),(295,563016477834666016),(296,4612231017210392829981),(297,131955220775023),(300,131957100494970),(301,128658296487983),(302,103916332548273),(303,14698094737),(304,98410049232918),(305,1080943079433035808),(306,594267440659900174887608541230),(307,9187514494833447780466),(308,10537345070),(309,1058472920723611762),(310,8892389116448727556303),(311,8855256894083166822423),(312,1053968771675275360),(313,48384350666774),(315,9150639005139538362400),(316,128655343640686),(317,990912328974418034),(318,12415631392),(320,70126220901798269042483222),(321,128658297176186),(322,71032952232041246001872943),(323,15705260142),(324,74961444114490985252610103),(325,123154967003169),(327,981902929555538035),(329,1035951069262037025),(330,14832836817),(331,1117021365884354671),(336,128657491705966),(338,119859250577466),(339,126457663250569),(340,8265069165718142312481),(341,47834259308566),(343,74962256307165729076469792),(344,1053965466295214176),(345,72543814313632103021019278),(346,563012079788089376),(347,15101288593),(348,8188125231),(350,1080992568462753888),(351,1080992565644181558),(352,12683968544),(354,614091105937190546182016745518),(355,8523418198480667705551),(358,128658297176175),(359,62126165327889),(361,86321998733358),(364,74961924220789191112073274),(366,1058472919918108718),(367,1040445321497026649),(368,571990864562561295732145848352),(369,132506587021408),(372,69823804979423092287135790),(373,131957099823226),(374,986406526230118514),(375,563012079788163119),(376,544997684231659537),(377,1085494516071407662),(378,7181131823),(379,8855364939788736389152),(380,113813212414094),(381,127008023109782),(382,6862891423489994793018),(383,1040449725315334190),(384,129206643695786),(385,7600707119599589908512),(387,63227220680751),(389,8188207151),(391,63229502382127),(392,9003029041347177382002),(393,9150665990445163995168),(394,1080966173338058799),(395,837755300718501920),(396,33248743951704575952740366),(397,74962256307206969016918071),(398,8486511182489788047481),(399,37783470306983231441264672),(401,126458200187035),(402,74961665777175888812007456),(404,132506923425838),(405,1058472370632253486),(407,8486511193484904308847),(408,14698151982),(409,69520835334965726346870798),(410,837769593967460406),(413,128653062004760),(416,8671010163818981802098),(419,1080987069696565344),(420,129207784661199),(422,1067469673812541582),(423,74962071826276326110314610),(424,128656685883470),(426,71032915230468907488960626),(428,120410953146482),(430,1053944577856069660),(431,131957100494959),(432,69823509682878783662325814),(434,74961665939322519102947387),(437,704545),(441,100062940848182),(443,129207314858099),(444,65894057772544545421639712),(445,120410953375858),(447,9150593980686123450457),(448,114363102478382),(449,1058472919917543470),(451,62266542547529298380390458),(452,131956831281199),(453,131957099716655),(454,7896143326083057901614),(455,995357646566055968),(456,842273745968218226),(457,113813011087406),(458,15771942958),(459,127008090284239),(460,8560329705972183662639),(461,1058459725644046382),(462,968388282986971182),(463,8523413693780991590447),(464,563016477834477593),(465,1013423729169014830),(466,11812519982),(467,113809789468718),(468,132505043951662),(469,114363102445614),(470,1040432130646196270),(471,68725987016733),(472,1121523315238363340),(473,129758144102446),(474,1044962122311065646),(476,71032915266509249379713071),(477,10335993902),(478,132503433453614),(479,129204428611630),(480,113811266027566),(482,113810192154670),(489,118207768829998),(490,129758144356398),(492,10738704430),(493,123705394077742),(495,123707340300430),(496,113811266052142),(497,91269868142638),(498,13893058670),(499,129208120270962),(500,134704402956403),(501,1080990368299171887),(502,36574175471421786570547247),(503,14697218081),(506,1053965466294673441),(507,100065894137889),(508,1008925627905581208),(509,13892821145),(510,1053965471932342368),(511,15705333875),(512,563003285641101341),(513,4501523518525920698442),(515,8080583716078418067488),(517,8855274892534999277600),(518,8187928623),(519,1053962173397459034),(528,1008919575892967457),(540,544983388365709337),(543,15704481843),(545,74961001577306090384318496),(546,72543592795042589885022240),(548,53332488618016),(553,123707340308633),(554,644071377401937999),(558,129757607059571),(560,8188182587),(563,72543555996159725750321294),(569,194620672491619),(573,15705358563),(577,1080987069696835665),(578,1085496717980688557),(591,8338910223695510675570),(600,72543814246064361359130671),(602,103911432511520),(603,124259109585010),(604,131957100691567),(608,120960977158294),(613,15705260155),(614,927827290380279867),(616,1117024664621220008),(618,1116992773615460380),(619,309521886154502435021900972058),(632,837770147146154099),(638,14630740083),(639,1117012562409168989),(640,74961444159539076825546784),(645,131957301805228),(660,544965794635972625),(662,71032952232058840738758770),(664,53332488683552),(666,1099002568590942322),(684,120410953048178),(694,9150593986731289845789),(698,1117015862554853409),(699,968374537346556018),(702,62126433886240),(704,9150404799263391834144),(723,968391028141899890),(727,74961665660079549385949243),(728,15704481907),(729,12483256435),(730,14362304627),(731,113260167282749),(733,1008919573678522415),(735,941318849084186656),(737,1080992568060010586),(739,14429692057),(741,12282208409),(752,128656685875247),(753,126457662529583),(755,3187043),(757,128655075270710),(758,74961444524348241982791712),(760,136351656902713),(761,1053925883138138136),(764,8188182575),(766,1008908579367706720),(767,8486484176836486152307),(771,32040223946947669793529928),(772,136355885326525),(775,544997681010171936),(776,62266395009605503776317472),(784,1085496717980950733),(790,131955220668463),(791,1116992772810154000),(792,1058473471284396146),(803,9150404794860983148576),(806,544988887400505376),(815,837769594504372278),(837,1117015863091757145),(844,123155503652897),(847,100616052613262),(848,1286289),(854,15772115122),(861,132506855604330),(872,4612231017210728374301),(899,1008908581581832225),(909,4169401057656271274009),(925,1080947483117223969),(926,123155772538913),(927,1117015867520909405),(929,8855446079355061403737),(978,131956832059503),(1005,113810192122001),(1011,128657491705979),(1013,8043708243427744768027),(1017,14631256187),(1019,4169428079254035619857),(1021,118209782169742),(1022,126458467934310),(1023,68723436617776),(1030,102266998014131),(1040,32989308649504),(1047,8080642294215360282803),(1049,123154899664974),(1050,62129386938385),(1056,123157785567328),(1060,1490998),(1062,13892845725),(1063,13893066912),(1069,8043465016612877893664),(1074,97315168149536),(1079,8486484158688973414439),(1080,65289853522526062886723734),(1088,4612231007314721300512),(1091,113809990828177),(1098,12483526717),(1106,1116994974383554617),(1111,1053965465556877359),(1113,123159933321309),(1114,129206173802669),(1116,1080987070167130256),(1121,1049405240141078583),(1122,8855446081551400108064),(1128,136351858475181),(1129,995399433578709153),(1134,102816753819802),(1137,1117021357562339383),(1138,15772123323),(1143,8265127745504016564378),(1145,136349642858551),(1148,123155772473377),(1149,508967234186854414),(1158,15772434587),(1159,15772434575),(1160,1080987065535823905),(1162,66194370657973198062354454),(1163,563012083009585199),(1164,9150566928848098377817),(1168,131957099815024),(1169,544992736026746935),(1175,131956026073200),(1176,1117019165250486383),(1178,1080993118353580234),(1187,131951059410991),(1188,14765744330),(1194,1040449725315760270),(1198,8855473096552094556231),(1200,102266796204086),(1204,13624410257),(1206,14698070158),(1210,102264782938136),(1214,309521584070639497802768932919),(1215,129208053055695),(1217,14765744338),(1223,8855446063958139985952),(1232,119856968982552),(1254,15100756113),(1259,13892845718),(1264,67623992098848),(1272,120409141239986),(1285,131957301944492),(1291,30239791251481),(1302,129205234262173),(1304,1085494518957400233),(1307,563003285842886688),(1311,1053962166686457949),(1315,120409141239978),(1316,68723436552224),(1328,13892796566),(1342,562999985160208413),(1343,15704998011),(1348,1053955574985613390),(1350,15839617250),(1352,1117021362931589240),(1355,128655343722619),(1361,1085496717980852429),(1362,14315123789751940145186),(1383,1053968769125146726),(1406,15772287183),(1407,129207784521915),(1414,127008761258150),(1415,508960090113040416),(1420,119856432111632),(1431,10738679823),(1433,15772385499),(1444,1080947480969617441),(1454,123707272855606),(1461,119861331804371),(1479,1040455773166624934),(1481,9150512885652569923662),(1501,118211393020058),(1504,1085496716839960746),(1507,508936997617008665),(1519,12617998496),(1520,1116978477548707933),(1523,569507427775132106981965742102),(1534,1080949679992873053),(1537,508963937866612783),(1543,8043708236831480209423),(1552,1040455772025569327),(1558,1117015867252736089),(1566,12282232985),(1573,1080992565912625264),(1583,62126165450784),(1584,436899747497443360),(1604,13960339627),(1605,1117019159747502185),(1607,128657893843040),(1608,100616052621465),(1609,120960977207453),(1616,9150639029324163661929),(1623,463918595744325646),(1640,129207314825403),(1648,128652525133840),(1661,128658296397871),(1665,128655343706227),(1676,614087780320883600220469518383),(1677,128656685785135),(1694,128658296504431),(1696,126457662636143),(1700,1053968769125048378),(1701,100615851294873),(1712,4464621029225755172881),(1713,1080990369439408224),(1715,1080966173405634672),(1716,1116994970424639603),(1730,10335994001),(1733,927843786075037774),(1736,136354072584312),(1737,136351925100664),(1738,136355146326136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x554384830f0f29 0xb640fa41558056 0x74638488a50dea 0xe5c13683c70a01) (w 0x29220f5c51f0e66 0x11220fac5e7154a 0x11cc14441e983d2 0x88c0a2820303ea)) (q (w 0x1ccc3ce81eb000e 0x5ec35a87790ece 0x124426981e503a2 0x2ec28f8155003a) (w 0x5ee0aa85d70056 0x74637d80d30175 0x25f42a581e10e95 0x34c39287690ac6))) (q (q (w 0x147c2d281bd06d6 0x5ec01581d10452 0xac06987668057 0x175c0bd81d10452) (w 0x38c038402b82aa 0xf9c109816082ab 0x9cc14c8c2082f7 0x134414241d180c6)) (q (w 0xdf40e4828d01fa 0x18b41a481c3041a 0x43a0f0c17b07ce 0x102c02c410f87ce) (w 0x79408781e10412 0x1c220f5c01d0056 0xac08781eb0626 0x72409841eb803a)))) (q (q (q (w 0x8cc262839901fa 0x3082098c10f07ce 0x8c20d4c1a9053e 0x7d6098810f02f6) (w 0x12b41cc80fd0391 0x7940bd80071246 0xac00e83e7096e 0x3f600e802b021e)) (q (w 0xc420d4caa30351 0x1c1f380fd01e6 0x794087813102f6 0x754104801d0056) (w 0x7401581eb03ea 0x7a40ca40f383ca 0x3f41e68a3681fb 0x1ccc0d48385028a))) (q (q (w 0x1e7412680670a3e 0x1c2435a87790ece 0x4c407987590e7e 0x5ec00383e703d6) (w 0x79400e802b021e 0x4c409f8b3281e7 0x5ec079813f8076 0xac0f2801d021e)) (q (w 0x18c4095839881e7 0x41a01ec3e7007a 0x21c0ee88d10252 0x18c2043c1e503a2) (w 0xf3c0eb80871186 0xdac06683e701b2 0x1d8a01ec1e5007a 0xf437d876905de))))) (q (q (q (q (w 0x3cc007834f0412 0xf600e802b021e 0x78401e8d9300b1 0xac0f2801d021e) (w 0x21e0698058807b 0x12dc0e1880d10e1 0xd544eb412987ce 0x21c02c851f0e4a)) (q (w 0x1fcc079810f019a 0x74015803d0262 0x3cc007813f03ca 0xae00e81e50056) (w 0x242fc403d80ba 0x5ac111862c81e7 0xac2e9850b007a 0x24230821a8257))) (q (q (w 0xc144a441318056 0x4ae09582db02d6 0x4ac111862d0261 0x100a095c02b0ba6) (w 0x1bec38586f90832 0x1122098c02b0012 0x4fe1868607067a 0xa920b5c50b07a9)) (q (w 0x285c09241a9837e 0xecc1dd819100d6 0x420e8ca8d08ba 0x1d453e812504d2) (w 0x6f40e8800700eb 0x6a401e82530226 0x44e0b5850b0256 0x36c015800908c1)))) (q (q (q (w 0x5ac08981cb0226 0x5ae22286fa8227 0xfec04488950469 0xfa42cb83f900f2) (w 0x6340db807b025e 0x13a409d849d0946 0xe4c1cd80090602 0x12c1a682210702)) (q (w 0xac0b582d70522 0x74089839b0256 0x1e6089839b011a 0x2263a680f50eb5) (w 0x3e41e981370249 0xd1c1298023049a 0x1d4129402380b2 0x8c003808900b2))) (q (q (w 0x2426981a9037a 0x72c02c40238056 0xac00480790046 0x144c01e40758256) (w 0x2418a403d8e0a 0x5141e680fc80f3 0x10641268c610792 0x1c02382208113)) (q (w 0x1dc43cb87550112 0xf402c85130d62 0xac004801d131e 0x2240d180588113) (w 0x3b4044c02b0012 0x3d60158009011b 0xac004808d00e9 0x1d601585d30256)))))) (q (q (q (q (q (w 0x4c41e683c9027d 0xe6c1d8800718c2 0x1c2c37c816b0832 0x134c37e87050df6) (w 0x236111802b003a 0xac00e804b0441 0x21941e040f98446 0x23407c80070206)) (q (w 0x1d603a814b0446 0x174c03a82230111 0x3b411f40758056 0x236015800900ea) (w 0x1d404680f50045 0xfba011c02b0ba6 0x8c015800901da 0x1d601585d30446))) (q (q (w 0x1a3a046c0d30451 0x1da43a58a7d07b2 0x33406d81bd011a 0x222046c0750046) (w 0x1d4015808d0ba6 0x2404381d28113 0x22403a80230056 0xac2ea802b0ba6)) (q (w 0x1607d80048047 0x29f409480dd0d2d 0x541be8b6b0372 0x1d5408881c3041a) (w 0xf400285130f2e 0x88c1c1817b131e 0x7401583e70012 0x72002c02303ca)))) (q (q (q (w 0x560768023021e 0x17540158009000a 0xa440a040058056 0x8340e4837d0202) (w 0xf61f382230386 0x74011800f002a 0x14015800903ca 0x561738934800b)) (q (w 0x1601585d30009 0x2d2200ec42501a9 0x14343b180ad07f6 0x162011c35f005a) (w 0x29fc115402b8716 0x1d638280050e06 0x12c15182f90761 0x2261638396810f))) (q (q (w 0xe7a046ca370df1 0xec41cb8291058e 0x18c0d583e2815b 0x35600280f681a7) (w 0x92c1ae809305a5 0x317c16786530366 0x16a43f38209005a 0x1406a8a911896)) (q (w 0x13c23340d580ea 0xe5c0c2839d023a 0x53206dc04b0546 0xd7c06d822502ba) (w 0x1e5400281e500b2 0x3d61f8839681b7 0x3da011c02300b1 0xb8415840f994fe))))) (q (q (q (q (w 0x36c0028a7f030e 0x1453f81e50636 0x1453f825901aa 0x36e53f802a81ab) (w 0x31a06ac0d5000a 0x33402280c901a6 0x1453f802281a7 0x3e206ac0d50047)) (q (w 0x29fc17540f9800a 0x1402140fb800a 0x3d409686768087 0x93400e40f586be) (w 0x741128082803b 0x1d40f2850d01ea 0x3ec07c80d514fe 0x76002804306be))) (q (q (w 0x1a5c5fe808b09ad 0xfec0884083849a 0x21c11185c30106 0x10c1af801d0f16) (w 0x1453f807501f6 0x29fc15e80f901aa 0x8c00280db000a 0x1d41578042803b)) (q (w 0x8e00e85d5000a 0x1d632980d10d29 0x20e32d80d70cfd 0x1d4043c9690745) (w 0x10c1af850d034e 0x8c066801d000a 0x19541ec80ae8117 0x21c1af40af819a)))) (q (q (q (w 0x1404580af0086 0x36c01180cd003a 0xf8c1d3401d800a 0xba417f40238096) (w 0x1a6c2b68146810f 0x22e68183fb0446 0xa5a057c2170f1d 0x146a48d3d049e)) (q (w 0x34600e80430ba6 0x36404f80c10ce9 0x10c0bb818b0a2a 0x7400280d1005a) (w 0x15d204fc01d0bae 0x34c10488f30182 0xc400340c1803a 0x1e7404381330096))) (q (q (w 0xc61ff876902fa 0x5141048087023d 0x141ff8043013e 0x23cc045811e810f) (w 0x21c00381450412 0x10c04f80050062 0x4d43c840318082 0x1402080310a32)) (q (w 0x5dc06040318086 0x10c00280310083 0x23c13d808c8063 0xa8c1cb83ab052a) (w 0x14120870b013e 0xebc34282250086 0x90438586fb05b2 0x10c04f800503ca))))))) (q (q (q (q (q (q (w 0x64402d40318062 0x16e0258185010a 0x8a043c269062d 0x19fc0f1810900e2) (w 0x1e7402d8007010e 0x27c00281e502fa 0x14fc14040238086 0x21403183ab0be2)) (q (w 0x12c17f82a3030a 0x17cc5c9405b83ca 0x47a038c11f07ba 0x16e02d8085849e) (w 0x2f841d7824d0399 0x238c26a87790d6a 0x5141048203040a 0x1c2c081e507f6))) (q (q (w 0x10c018802300b6 0x1400e8a7f013e 0xc4011832503ca 0xc4011808503ca) (w 0x9da011c043000a 0x140f280230a32 0x10c00280410086 0x742e9801d0bae)) (q (w 0x1bec6b18460800b 0x14424823d01d2 0x8e0028848803b 0x22e402f82c10171) (w 0x13c07882b300f6 0x4c64483c50322 0xf8c001818d00d2 0x8c08b8167075a)))) (q (q (q (w 0x17400ec01d0096 0x7ca018c16f0972 0x82c03b404187c2 0x1bac37082230dbe) (w 0x7400480050dae 0x322402782648087 0xf8c0c68149078a 0x12c0218117075a)) (q (w 0x2415f40438062 0x7401880430706 0x97405c4043800a 0x1ec15980f100be) (w 0x3224009804f1172 0x63c0c68003078a 0x45c025821d07c6 0xe00e80310086))) (q (q (w 0x4e001800f0655 0x212400984b901fd 0xf8c1e24013800a 0x4c00ec117008a) (w 0x1400180cd1092 0xe9c09383e48007 0x8f407b8023032e 0x11ac1e240138046)) (q (w 0x12c0c783e31912 0x4c0018023022e 0xc8c00582708007 0x7c1d34013847a) (w 0x1fea00fc023032e 0x7c2eb80130752 0x174c02580230006 0x25402040138006))))) (q (q (q (q (w 0x7e00183bd020e 0x3240c181ad01e1 0x12c03787fb0aee 0x175c111801f093e) (w 0x4c001832908f6 0x8c16e80138046 0xe9429f838c803f 0xffc1da8b8f161a)) (q (w 0x4c08b8003003e 0x1540c6401f8046 0x29c10081170096 0x8c0018013003e) (w 0x33400e80128007 0xe00280031092 0x23c0b1401387d6 0x1415c86e6803b))) (q (q (w 0x144b0401f8006 0xc607f801f803e 0x14743c3805705c5 0x7c00980030062) (w 0xc632f830a803f 0x1bc17d4041800a 0x16fc57e4043803e 0x12e0118043000e)) (q (w 0x13e06e88330d3d 0x93402781750cdd 0x8c402583650ed2 0xc3401182230086) (w 0xdfc2e585ae8097 0x1d9c27f836f18c2 0x1c118804b0eb2 0x8c24882230086)))) (q (q (q (w 0x9ac0a84043803e 0x17640118043003e 0x85c16f81048087 0x7c11e80430006) (w 0x162025c2230046 0x12c057404f915e 0x8f40218003009e 0x1045ae40438046)) (q (w 0x10600280430006 0x134c020826b06c1 0x10c226801f000a 0x7c17a86e8803f) (w 0x7e00180050dae 0x10633c804707bd 0xc5418587970742 0x7c021823d0006))) (q (q (w 0x2bf200fc0430bae 0x1e7415a879506a6 0x7c38480430006 0x7c377823d015e) (w 0x1cf200fc003000a 0x1f6a021c6a10d3e 0x33447c873d00d2 0x102025c0cd109a)) (q (w 0x8f400180cf0616 0x12c066884d0022 0x175c002801f1092 0x7c00288490096) (w 0xf61dc803c803f 0x1060018079003d 0xc00280310dd5 0xc60098003007a)))))) (q (q (q (q (q (w 0x31844a3807d0e85 0x1d543cb84191492 0x11c11189550616 0x263c004804105ca) (w 0x4c00f80310006 0x7c00480030056 0x7c2ea801f0ba6 0x21242ea804a8007)) (q (w 0xe00f8003000a 0x94a009c05d01d1 0x1740df87a50312 0x7e01180e90006) (w 0x17fc037809d0775 0xc03784f1022e 0x2401387828063 0x3a400f80030e5e))) (q (q (w 0x6c41ca83fe804f 0x8c0188027022e 0x17f402c40278006 0x9e0018027068e) (w 0x160c601403d8616 0x362c0178c5f161e 0x66c01e8d690b4a 0x18b40798003004e)) (q (w 0x3b2017c003004e 0xbc0138d670006 0x59a013c027131e 0xc1a0402f808a) (w 0x312c02c403d822e 0xf4037802e8083 0x1bac013800301d6 0x3a40048005003e)))) (q (q (q (w 0xc1af8012803f 0x2746c24013803e 0x3a400480ec803f 0x162004c0030026) (w 0x2400183471082 0x1c0417886408013 0x4e00187090dea 0xe1a013c09d07b5)) (q (w 0xc3848703095e 0xf6004823f004e 0x8ec5448ca11069 0xf400180590b52) (w 0x8fc01380030f4a 0x2b3c02c40278012 0x8fc00187a5004e 0x9c11f8040804f))) (q (q (w 0x242ea80030f4a 0xc3d28020804f 0x1c12013c027007b 0xc17b40418026) (w 0x2401382b70082 0x3842168c92808f 0x18e401b88fa8097 0x1642be822f0496)) (q (w 0x11c01380030f4a 0x2415b804b0082 0x1040ae82628083 0x9c00482b70096) (w 0xf400187a500ba 0x9c0c981ee804f 0x16201ec0090046 0xf41ca835f017a))))) (q (q (q (q (w 0x9c0018023022e 0x1a7a01ec00301da 0xea00bc453002e 0x9c00483e7002a) (w 0x2601e85b314fe 0x5606680390085 0x9e00280091092 0xa4c24184550d3d)) (q (w 0x334001842100fe 0x14004884906d6 0x118400e403d804e 0x1fcc01c89cd0d3e) (w 0x1442480cd056e 0xf400480030f4a 0xcc022869e803b 0x1442480cd0326))) (q (q (w 0x10600e803d0012 0x19d431b8d610cd1 0x67432d40438422 0x4c3ff8c8b0e6a) (w 0x33400b40138006 0x1160028849002f 0x11400980431a31 0x251c004800306d6)) (q (w 0x4e01e8041003a 0xf8a00ecc3d0e79 0xf61ed8117007e 0x18b415b80bb0075) (w 0x21240098027007a 0x18b41508003000a 0xc01382b7007a 0x9e00288490026)))) (q (q (q (w 0xf647c85cb00fd 0x9c00280091092 0xcc034802e807f 0x5c01f40418326) (w 0x5e00480051092 0x104001862d0175 0x144248013007e 0xea021c0270012)) (q (w 0x2a5c02c40458096 0x10c0198083008a 0xfc020862d002e 0x21240018013004e) (w 0x1cea009c0050012 0x33c33c4017987a 0x1a8401c86970d3e 0x3340098017019a))) (q (q (w 0x4e00280091092 0x1442480150079 0x2600480130baa 0x1410a40138bae) (w 0x941df40158006 0xb3413c40178012 0xcd200bc003002e 0x16f200ac005002a)) (q (w 0x76c107819f02be 0x208412884270ac6 0x1a3c3b481f10c96 0x110c37d86ab0ece) (w 0x16cc00485230006 0x5c40038025912a 0x9e00a80690062 0x1a019c0690305)))))))) (q (q (q (q (q (q (q (w 0xcc00180250bfe 0x5600a8069004e 0x1d9c3b483a10cdd 0xe8411b40258df6) (w 0xc09e89311a82 0x134c00a85b300b2 0xc1414015802e 0x17e200ac0151a06)) (q (w 0x5400185e30b66 0x5e08b8394802b 0x5c1ff80310361 0x5600a80030046) (w 0x1436d865f0819 0x1c2200bc0150006 0x1b4439a402785fa 0x16cc00180590a3e))) (q (q (w 0x9e00a86a1004e 0x7a018c069003d 0x10043ce401f80de 0x7c6168025004e) (w 0x5c01886a10022 0x147c18186f4802f 0x5c00180bb003f 0x9603b8017802a)) (q (w 0x133411a81790329 0x9428f86f50fd6 0x5c27e80150006 0x7c01240178d42) (w 0x175c00b80150006 0x4e400440158012 0x242eb80178246 0x352c03f401f802a)))) (q (q (q (w 0x2124350809d0026 0x172c0d04025800a 0x4c00280151092 0x1c1c18380a8804f) (w 0x9c00f80150006 0x4e00485d30026 0xbb200ac3730dbd 0x18c260401f80de)) (q (w 0x1c2988915082e 0x7e0098093003e 0x8c02c832f1261 0xc746c940278006) (w 0x242eb8023004e 0x80402a83a4804f 0x8c00480a7022e 0x16ea019c013004e))) (q (q (w 0xc1738059080e 0xd640498d4b185a 0xf601980130046 0x30b401e801f009d) (w 0xd640498d4b0066 0x13200fc0230026 0x25d46c980c30d42 0x30b400f85c51082)) (q (w 0x1c00180931a96 0x7e009802306b2 0xbc03480f10661 0x23ba019c00905e6) (w 0xf9c310890d05ce 0x9c009801f007b 0xcc00185e10012 0xce0118027003e))))) (q (q (q (q (w 0x7c019803d14fd 0x7e00480270026 0x5f40348071146d 0xb14017840f07fa) (w 0x9c00980030042 0xbe00f80230012 0x1fec282849f020d 0x3bc518890f151a)) (q (w 0x4e009800907ce 0x346a010c01f0041 0x7c01780210026 0x175c01180270006) (w 0x7e01280138012 0x7c47c80310e79 0x175c00280131092 0x1a84154401f8012))) (q (q (w 0x5c00f87f30006 0x2124066801d0026 0x242eb80050026 0x600087888007) (w 0xe00485d30005 0x70400140058286 0x4e0e280028013 0xa00bc14f0005)) (q (w 0x284001401d82ae 0x8604d8002803f 0xa011c0910005 0x91c0014025848a) (w 0xbe0e38002804f 0xa018ca2d0005 0x23740014033948e 0xfe6688002807b)))) (q (q (q (w 0xa020cbdf0005 0x1ab4001404395fe 0x11e1138002808b 0xa026c8e50005) (w 0x34001404f839e 0x1561c88002801b 0xa02bc4850005 0x87c001405b93e2)) (q (w 0x17e05a800280bb 0xa038c84f0005 0xa4001407981ce 0x16c401781688007) (w 0x1ee12b87688053 0x1f63b480010e69 0xaaa041c33b00b1 0xc2c02e40858166))) (q (q (w 0xb9c00e84ee810f 0x2362f0805c8117 0x22c01281731415 0x96599801f003a) (w 0xc612480310b6d 0xf408a8017020d 0x5e0fd81ff004e 0x1b40f385030115)) (q (w 0x1ccc0c082110cd2 0x1b61728042807b 0x31a045c01f00ed 0x23e01c80cb02aa) (w 0x24605f85b500b1 0x112049c021008d 0x24c0108a61001a 0x174048862d0716)))))) (q (q (q (q (q (w 0x22d4469400d8bb2 0x2402f82e71666 0x1403780c5002e 0x92413e81fc8013) (w 0xa3c487804d0946 0x174c005806f0ff6 0x2600483768017 0x7457e82e51781)) (q (w 0xa6c0424017801a 0x66401e800a803b 0x11c3fd80390c8a 0x2e01085d300ba) (w 0xf602e80471a35 0x1ccc01e800906f1 0x1c9400587210ba6 0x147c00685e31a36))) (q (q (w 0x1a22004c05d0122 0x7c0118723036a 0x2c39083cf0012 0x346c39285d30e66) (w 0x24428f800d0bc6 0xe7c67d400980ba 0x24402e804707fe 0xf3c040400b8012)) (q (w 0x1ba42e988e30f1e 0x2c0038047115e 0x1740488519001a 0x5e00b80088017) (w 0x1d4c3c888810d75 0x5c45782230e82 0x1464006800b1776 0x84004805d0122)))) (q (q (q (w 0x324401c807e8013 0x2406680c7008e 0x2c2d883f48017 0x2a2005c00900ba) (w 0x2c011808b0a3e 0x1c2005c00900ba 0x24005800d819a 0x2e2eb80248013)) (q (w 0x175c31640178012 0x5c004805d00ee 0x1c42358afc802f 0xe2a00bc009002e) (w 0x17400b80910bae 0x7433a40098012 0xa00bc05d040e 0x103402e401d98be))) (q (q (w 0x960148009009e 0xa600485d300f1 0x9ea01ec37b007d 0x23a01fc01f071e) (w 0x11e39e807f0046 0x11202fc4171291 0x132017c009005e 0xc02e800f096a)) (q (w 0x2403c40458012 0xf445e38be680df 0x198c00b8c5e80ef 0x5e003805d00ee) (w 0x1de3378bc70dc1 0x7c02e83f7002e 0x56c00d407980c6 0x1e437586790037))))) (q (q (q (q (w 0x2c3a03cc05d00c6 0x1c19b80170632 0x1dc02e80cd0c5a 0x3344b6803500ba) (w 0x6a00bc01f018a 0x5c375867904de 0x12c4003805d00f2 0x5e022805d00de)) (q (w 0x2ac34c833710b5 0x18b4090805d0c5a 0x1c00b84b100ba 0x1e5200bc05d008a) (w 0xfa00dc95d0872 0x317a01fc00f0012 0x81c00a4045801e 0x19da00ac05d0c5a))) (q (q (w 0x11400a867f0486 0x24001805d007e 0xc007805d00ee 0x3c30880170012) (w 0x5602e80090006 0xc2a01fc71b0105 0xd441854045991e 0x16201fc045007e)) (q (w 0x11c01f862d1242 0x1c02e862d002e 0x5e2e98015802a 0x13412489e100b1) (w 0x1a84459403f801e 0x3c34585310bda 0x7642d68588808b 0x1142ce87591232)))) (q (q (q (w 0x2401e80591342 0x1ccc01881d8808b 0x174022851f0cd2 0x1c9428f803e8063) (w 0xca018c05d0062 0x132c4f085590492 0xca01fc00f0012 0xfc02c40338ab2)) (q (w 0x5c2f880311a36 0x18244c1403180ba 0x132c41785350066 0x10a019c1690232) (w 0xfe00483e705ce 0x41c26380490a59 0x15c01f820d0026 0x16a009c00907ce))) (q (q (w 0x1940ef824904c2 0x19fc18f867c8087 0x46c3af40438086 0x11602e866f0ece) (w 0x17c402286990085 0xc40098c2d000e 0x1bc2021c015002e 0x198c37086ef0186)) (q (w 0x4c2f180070086 0x17400a80170062 0x268403281ae8087 0x1c2f8805d10de) (w 0x5400b80310026 0x178c02c88490086 0x5400b80310026 0x14419d401580ba))))))) (q (q (q (q (q (q (w 0x5c00380591b2a 0xc400a805d1a36 0x5e2ea80159092 0xc64978bc71341) (w 0x273402e894703d9 0x175c00a8017003e 0x7402e4043802a 0x17c400a85d70012)) (q (w 0x317c00d4045802e 0x317c33c401b80ba 0x1c2eb805d0036 0x24021803b008a) (w 0x6e00b85f1002a 0x1d62021c01f07ed 0x1ff42ce872301be 0x178c02c836b00e6))) (q (q (w 0xfb433a404580ba 0x114334867d0cf2 0x52022c05d06d6 0x10c01d80450bae) (w 0x5c00a80090036 0x14c19d401b9092 0x178421f8d1b00b2 0x6c00380170be2)) (q (w 0x17ac2f0404380ba 0x7402e801b0086 0x7c02e83f70012 0x542eb80170be2) (w 0x6c68d8286802b 0x9200ac01500ba 0x132a00ac015005e 0x88c00a40178446)))) (q (q (q (w 0x765e3805c8037 0x1b2012c51d00cd 0x2400a802f87ce 0x231200dc01b050e) (w 0x268418540438e86 0x1741118043003a 0x17405685d50ba6 0x54186804f1092)) (q (w 0x24017401d8012 0x221c0868652805f 0x22bc1d786950046 0x19dc2eb879106fe) (w 0xbc00d85190716 0x1742488849003a 0x2400a830d009e 0x2124018805c8037))) (q (q (w 0x88c004830d009e 0x1741c48059002a 0xc62e9801d8036 0x18c021c02114c1) (w 0x17401e886f035e 0x13c00d80310be2 0x25fc00a8009061a 0x1e1a022c0150036)) (q (w 0x132023c05d0572 0x1d7a024c1d90492 0x11a028c05d0572 0x175c02880310092) (w 0x7600d8045003a 0x19fc33a80250cd9 0x6c02e803d003a 0x5400d897f0012))))) (q (q (q (q (w 0x54186804f1092 0x5c00a401d8012 0x7412d4025803a 0x3402e801b004a) (w 0x6e40dd4015802a 0x761968afc8037 0x12012c3cf02d9 0x183c6c84005807e)) (q (w 0xae015805c8063 0x1166ca860f1241 0x17a023c2091b29 0xdc0ac84490592) (w 0x17146708037868a 0x97c024c4cb191e 0x132c490801706a2 0xa42e9801500ba))) (q (q (w 0x4c0358160802f 0x54004802f0bb2 0x38c2948ce08027 0x7c0518063018a) (w 0x17ac2658d95008e 0x5c00981690372 0xac00bc01500ba 0x84047402980de)) (q (w 0xbe06e80408057 0x169c0468089073d 0x54004805d00d6 0x44221807a809f) (w 0xac3238249005e 0x46003801500ba 0x22bc3c78a3f0c99 0x4411180590a32)))) (q (q (q (w 0x174c009804f000e 0x4602e80170052 0x166c00f808f0515 0x5e016800f0996) (w 0x2442007c00f0055 0x3c1458483122e 0x34037802d00ba 0x16200fc5d30022)) (q (w 0x7c0098177002e 0xaa008c05d0022 0x52009c0090006 0xa9c030401784be) (w 0x171c1f882670786 0x54071800900d6 0x5407180710056 0x22cc22480aa803f))) (q (q (w 0xe2400a85c7007a 0xa602e80110012 0xb634480370c71 0x92401a81f70665) (w 0xb406e804102ca 0xb602e80b7002a 0x1d446078caf0e45 0x1f411c8067005a)) (q (w 0x1741c48029000e 0xb6008801f0906 0xb40018097000d 0x4400f80090906) (w 0x74014400380ba 0xc008897f0006 0x132c04340038bb2 0x760018013002e)))))) (q (q (q (q (w 0xc0088389050d 0x124490401f80ba 0x7c111817f06a2 0x4402e8003003a) (w 0x2cba00ec00f0007 0x10842418caf0046 0x3400e829311f2 0x4400180cd06d6)) (q (w 0x5401c80a48007 0x14a46c8400d8056 0x212402c801d9632 0x3400185d3000a) (w 0x16008805d0bc6 0x1a001c5d30005 0x17ac0238001004a 0x36541a88c8f0066))) (q (q (w 0x14001805908f6 0x44004805d0bc6 0x1ac0214001801a 0x4008897f002a) (w 0x33ec11182868007 0x4402e80010006 0x6400d80268003 0x42c06280c700c6)) (q (w 0x23e406688490046 0x4400680010526 0x1fdc399400180ba 0xea001c7870f2a) (w 0x2002c009007e 0xc442440078baa 0x3602e8013002e 0x2122005c00b0001)))) (q (q (q (w 0x5fc006800b003a 0x4002800700ba 0x17aa005c0010bae 0x2c02e85e1008a) (w 0x1c400085d7000e 0x1e00a800101ca 0x2e02682490349 0x12c058809900e9)) (q (w 0x340a980ec801b 0x1c0048005001e 0x16000805d0c5a 0xa007c0211399) (w 0x1754005862f0412 0x251c002884906d6 0x1740008007001e 0xc00682868007))) (q (w 0x1c007805d0c5a 0x1c400085d70002 0x600a800101ca 0x4034802100a9) (w 0x150012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h32 h59 h67 h69 h79 h95 h96 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1394,Z2278,Z3637⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z2779,Z4059⟩,⟨(R Z1154 u151 151),(R (R Z2115 u73 73) u97 97),Z3087,Z4153⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1440,Z2341,Z3813⟩,⟨(R u69 Z664 69),Z1780,Z2630,Z3983⟩,⟨(R u18 Z974 18),Z1991,Z2829,Z4103⟩,⟨(R u32 Z1197 32),(R u98 Z2161 98),(R u63 Z3135 63),(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3902⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1837 98),Z2673,Z4023⟩,⟨(R Z1044 u5 5),Z2028,(R u128 Z2905 128),Z4119⟩,⟨Z1262,(R (R Z2219 u111 111) u123 123),(R (R Z3201 u64 64) u190 190),Z1262⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 (R u32 Z1557 32) 63),Z2476,Z3922⟩,⟨(R u79 Z807 79),Z1892,Z2732,Z4041⟩,⟨(R u18 Z1089 18),Z2055,Z2965,Z4136⟩,⟨(R u82 Z1331 82),Z2250,Z3488,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1401 32),(R Z2302 u173 173),Z3663⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3949⟩,⟨Z917,(R u98 Z1950 98),(R Z2804 u126 126),Z4063⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4157 u126 126)⟩⟩,⟨⟨(R u69 Z277 69),Z1447,Z2356,Z3823⟩,⟨Z707,(R (R Z1796 u67 67) u97 97),(R (R Z2645 u119 119) u123 123),Z3997⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z2871,Z4107⟩,⟨Z1211,Z2174,(R u63 Z3139 63),Z1211⟩⟩,⟨⟨(R u69 Z342 69),Z1500,(R u63 Z2396 63),Z3908⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1852,Z2681,Z4027⟩,⟨(R u69 Z1052 69),Z2040,(R (R Z2933 u59 59) u185 185),(R Z4123 u126 126)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2224,(R u63 Z3240 63),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z544 79),(R u63 Z1568 63),(R u128 Z2480 128),Z3928⟩,⟨Z814,(R Z1899 u97 97),(R (R Z2747 u119 119) u125 125),Z4045⟩,⟨(R u82 Z1107 82),Z2063,Z2977,(R Z4140 u126 126)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2255,Z3496,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1413 32),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨(R u79 Z647 79),(R u98 Z1739 98),Z2594,Z3954⟩,⟨Z948,Z1964,(R u63 Z2814 63),Z4083⟩,⟨Z1182,(R u34 Z2137 34),Z3113,(R Z4161 u126 126)⟩⟩,⟨⟨Z288,(R Z1469 u157 157),Z2364,Z3854⟩,⟨Z718,(R u34 Z1810 34),Z2653,Z4009⟩,⟨(R u82 Z1008 82),Z2014,(R (R Z2883 u64 64) u184 184),Z4111⟩,⟨Z1218,(R (R Z2193 u59 59) u171 171),Z3186,Z1218⟩⟩,⟨⟨Z400,Z1510,Z2448,Z3912⟩,⟨(R u32 Z791 32),(R Z1875 u5 5),Z2699,Z4031⟩,⟨(R u69 Z1063 69),Z2044,Z2946,Z4127⟩,⟨(R u18 Z1303 18),Z2230,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u32 Z1617 32),Z2499,Z3932⟩,⟨(R Z829 u96 96),(R u34 Z1916 34),(R Z2751 u125 125),(R Z4049 u126 126)⟩,⟨(R u82 Z1119 82),Z2086,Z2994,Z4145⟩,⟨Z1370,Z2259,Z3517,Z1370⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1428,Z2332,Z3774⟩,⟨Z654,Z1746,(R (R Z2619 u59 59) u179 179),Z3958⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1983 u167 167),(R u63 Z2821 63),Z4095⟩,⟨(R u32 Z1190 32),(R u98 Z2152 98),(R u63 Z3125 63),Z4165⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1479,(R Z2378 u126 126),Z3896⟩,⟨Z722,(R u98 Z1827 98),Z2664,Z4017⟩,⟨(R u82 Z1012 82),Z2020,Z2901,Z4115⟩,⟨Z1235,Z2200,Z3197,Z1235⟩⟩,⟨⟨(R u1 Z421 1),Z1532,(R (R Z2459 u64 64) u176 176),Z3916⟩,⟨(R u32 Z796 32),(R u69 Z1882 69),(R Z2721 u181 181),Z4036⟩,⟨(R Z1071 u81 81),Z2051,(R (R Z2960 u123 123) u125 125),Z4131⟩,⟨(R u82 Z1323 82),Z2236,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 Z1323 82)⟩⟩,⟨⟨Z598,(R (R (R u32 Z1629 32) u64 64) u160 160),Z2525,Z3936⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2762,Z4055⟩,⟨Z1133,Z2096,(R Z3017 u126 126),Z4149⟩,⟨(R (R Z1389 u95 95) u123 123),Z2271,Z3613,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u32 Z1395 32),(R Z2297 u173 173),Z3639⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3944⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z2782,Z4060⟩,⟨Z1156,(R (R Z2116 u73 73) u97 97),Z3091,Z4154⟩⟩,⟨⟨(R u69 Z244 69),(R Z1441 u96 96),Z2343,Z3816⟩,⟨(R Z694 u142 142),Z1789,Z2636,Z3985⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z2859,Z4104⟩,⟨(R u32 Z1199 32),(R u98 Z2163 98),(R u63 Z3136 63),(R u32 Z1199 32)⟩⟩,⟨⟨Z336,(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3904⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1839 98),Z2678,Z4024⟩,⟨(R Z1046 u5 5),Z2029,(R Z2908 u119 119),Z4120⟩,⟨Z1265,(R (R Z2221 u111 111) u123 123),(R (R Z3203 u64 64) u190 190),Z1265⟩⟩,⟨⟨Z512,(R u63 (R u32 Z1560 32) 63),(R u128 Z2477 128),Z3923⟩,⟨(R u79 Z808 79),(R u69 Z1893 69),Z2733,Z4042⟩,⟨(R u18 Z1094 18),Z2056,Z2966,Z4137⟩,⟨(R u82 Z1332 82),Z2252,Z3489,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1404,Z2307,Z3665⟩,⟨Z628,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3950⟩,⟨Z935,Z1955,(R Z2805 u126 126),(R Z4064 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4158⟩⟩,⟨⟨(R u69 Z281 69),Z1452,Z2357,Z3847⟩,⟨Z711,Z1799,(R (R Z2646 u119 119) u123 123),Z3999⟩,⟨(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),Z2872,Z4108⟩,⟨Z1212,Z2179,(R u63 Z3140 63),Z1212⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1503 32),(R u63 Z2399 63),Z3909⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1854,Z2682,Z4028⟩,⟨Z1053,Z2041,(R (R Z2934 u59 59) u185 185),Z4124⟩,⟨(R (R Z1285 u73 73) u81 81),Z2226,(R u63 Z3244 63),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z545 79),(R u63 Z1571 63),(R u128 Z2481 128),Z3929⟩,⟨Z816,Z1905,(R (R Z2748 u119 119) u125 125),Z4046⟩,⟨(R u82 Z1109 82),Z2064,Z2978,Z4142⟩,⟨(R (R Z1366 u59 59) u155 155),Z2256,Z3498,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1418,(R (R Z2326 u111 111) u125 125),Z3765⟩,⟨(R u79 Z648 79),(R u98 Z1740 98),Z2595,Z3955⟩,⟨Z950,(R Z1979 u167 167),(R u63 Z2815 63),Z4085⟩,⟨(R u32 Z1184 32),(R u98 Z2145 98),(R u128 Z3114 128),Z4162⟩⟩,⟨⟨(R Z299 u66 66),(R Z1470 u157 157),Z2368,Z3866⟩,⟨Z719,(R u34 Z1811 34),Z2654,Z4011⟩,⟨(R u82 Z1009 82),Z2016,(R (R Z2884 u64 64) u184 184),Z4112⟩,⟨Z1224,(R (R Z2195 u59 59) u171 171),Z3187,Z1224⟩⟩,⟨⟨Z401,(R u32 Z1513 32),Z2450,Z3913⟩,⟨Z792,(R Z1877 u5 5),Z2700,Z4032⟩,⟨Z1064,Z2045,Z2947,Z4128⟩,⟨(R u18 Z1306 18),Z2231,(R u128 (R u127 Z3295 127) 128),(R u18 Z1306 18)⟩⟩,⟨⟨Z565,(R u32 Z1618 32),Z2511,Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R (R Z2752 u119 119) u125 125),Z4051⟩,⟨(R u82 Z1120 82),Z2089,Z2995,Z4146⟩,⟨Z1375,Z2262,Z3521,Z1375⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1429,Z2333,Z3794⟩,⟨(R u79 (R u69 Z658 69) 79),Z1763,(R (R Z2620 u59 59) u179 179),Z3959⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1984 u167 167),(R u63 Z2823 63),Z4097⟩,⟨(R u32 Z1191 32),(R u98 Z2154 98),(R u63 Z3126 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R u69 Z329 69),Z1481,(R Z2379 u126 126),Z3898⟩,⟨(R u79 Z751 79),(R u98 Z1828 98),Z2665,Z4018⟩,⟨Z1023,Z2021,(R u128 Z2902 128),Z4116⟩,⟨Z1242,Z2205,(R (R Z3198 u64 64) u190 190),Z1242⟩⟩,⟨⟨(R u1 Z426 1),Z1534,(R (R Z2460 u64 64) u176 176),(R Z3917 u126 126)⟩,⟨(R u32 Z797 32),Z1886,(R Z2722 u181 181),Z4038⟩,⟨Z1076,Z2052,(R (R Z2961 u123 123) u125 125),(R Z4132 u126 126)⟩,⟨(R u82 Z1325 82),Z2240,Z3317,(R u82 Z1325 82)⟩⟩,⟨⟨Z599,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2537 u81 81) u97 97),Z3937⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2767,Z4056⟩,⟨Z1136,Z2102,Z3071,Z4150⟩,⟨(R (R Z1390 u95 95) u123 123),Z2274,Z3632,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u32 Z1399 32),(R Z2299 u173 173),Z3641⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3945⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z2783,Z4061⟩,⟨Z1161,Z2117,(R (R (R Z3092 u59 59) u64 64) u188 188),Z4155⟩⟩,⟨⟨(R u69 Z275 69),(R Z1442 u96 96),Z2345,Z3817⟩,⟨(R Z695 u142 142),(R (R Z1794 u67 67) u97 97),(R (R Z2641 u119 119) u123 123),Z3993⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),Z2863,Z4105⟩,⟨(R u32 Z1200 32),Z2166,(R u63 Z3137 63),(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3906⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1840 98),Z2679,Z4025⟩,⟨(R Z1048 u5 5),Z2031,Z2912,Z4121⟩,⟨Z1268,(R (R Z2222 u111 111) u123 123),(R u63 Z3238 63),Z1268⟩⟩,⟨⟨Z522,(R u63 (R u32 Z1562 32) 63),(R u128 Z2478 128),Z3924⟩,⟨(R u79 Z810 79),(R u69 Z1894 69),Z2736,Z4043⟩,⟨(R u18 Z1095 18),Z2059,Z2969,Z4138⟩,⟨Z1341,Z2253,Z3491,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1407 32),Z2309,Z3697⟩,⟨Z637,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3951⟩,⟨Z938,Z1958,(R u63 Z2808 63),Z4079⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),(R u128 Z3108 128),Z4159⟩⟩,⟨⟨(R u69 Z282 69),Z1454,Z2359,Z3848⟩,⟨Z712,(R u34 Z1800 34),Z2647,Z4005⟩,⟨(R u82 Z1000 82),Z2011,(R (R Z2880 u64 64) u184 184),Z4109⟩,⟨Z1214,(R (R Z2191 u59 59) u171 171),Z3184,Z1214⟩⟩,⟨⟨Z353,(R u32 Z1504 32),Z2435,Z3910⟩,⟨Z777,Z1860,Z2696,Z4029⟩,⟨(R u69 Z1057 69),Z2042,(R (R Z2935 u59 59) u185 185),Z4125⟩,⟨(R (R Z1286 u73 73) u81 81),Z2228,(R u63 Z3245 63),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z548,(R u32 Z1607 32),(R Z2483 u111 111),Z3930⟩,⟨Z818,(R u34 Z1906 34),(R Z2749 u119 119),Z4047⟩,⟨(R u82 Z1113 82),Z2067,Z2989,Z4143⟩,⟨(R (R Z1367 u59 59) u155 155),Z2257,Z3500,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1423,(R (R Z2328 u111 111) u125 125),Z3769⟩,⟨(R u69 Z652 69),(R u98 Z1742 98),(R (R Z2615 u59 59) u179 179),Z3956⟩,⟨Z952,(R Z1980 u167 167),(R u63 Z2817 63),Z4091⟩,⟨(R u32 Z1187 32),(R u98 Z2148 98),(R u128 Z3115 128),Z4163⟩⟩,⟨⟨Z300,(R Z1471 u157 157),Z2370,Z3868⟩,⟨Z720,(R u34 Z1813 34),Z2655,Z4013⟩,⟨(R u82 Z1010 82),Z2017,(R u128 Z2899 128),(R Z4113 u126 126)⟩,⟨Z1227,(R (R Z2196 u59 59) u171 171),Z3194,Z1227⟩⟩,⟨⟨Z402,(R u32 Z1515 32),(R (R Z2456 u64 64) u176 176),Z3914⟩,⟨(R u32 Z793 32),Z1880,Z2701,(R Z4033 u126 126)⟩,⟨(R u69 Z1065 69),Z2046,Z2958,Z4129⟩,⟨(R u82 Z1316 82),Z2233,(R u128 (R u127 Z3296 127) 128),(R u82 Z1316 82)⟩⟩,⟨⟨Z594,(R u32 Z1623 32),Z2512,Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),Z2753,Z4053⟩,⟨(R u82 Z1121 82),Z2091,Z3001,Z4147⟩,⟨Z1381,Z2267,Z3525,Z1381⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1430,Z2335,Z3799⟩,⟨(R u79 (R u69 Z659 69) 79),Z1777,Z2623,(R Z3960 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),Z1985,(R u63 Z2824 63),Z4099⟩,⟨Z1192,(R u98 Z2157 98),(R u63 Z3127 63),(R Z4167 u126 126)⟩⟩,⟨⟨(R u69 Z330 69),Z1490,(R Z2380 u126 126),Z3900⟩,⟨(R u79 Z752 79),(R u98 Z1829 98),Z2670,Z4020⟩,⟨Z1032,Z2025,(R u128 Z2903 128),Z4117⟩,⟨Z1248,Z2211,(R (R Z3199 u64 64) u190 190),Z1248⟩⟩,⟨⟨Z498,(R (R Z1548 u96 96) u126 126),(R u128 Z2473 128),Z3918⟩,⟨(R u79 Z804 79),(R u69 Z1887 69),(R Z2724 u181 181),Z4039⟩,⟨(R u18 Z1077 18),Z2053,(R Z2962 u123 123),Z4134⟩,⟨(R u82 Z1328 82),Z2242,Z3327,(R u82 Z1328 82)⟩⟩,⟨⟨Z600,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R Z2538 u81 81) u97 97),Z3938⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2768,Z4057⟩,⟨(R Z1151 u151 151),(R (R Z2112 u73 73) u97 97),Z3085,(R Z4151 u126 126)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2275,Z3633,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u32 Z1400 32),(R Z2300 u173 173),Z3661⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1949 98),Z2789,Z4062⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4156⟩⟩,⟨⟨(R u69 Z276 69),(R Z1446 u96 96),Z2349,Z3820⟩,⟨Z701,(R (R Z1795 u67 67) u97 97),(R (R Z2642 u119 119) u123 123),Z3995⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z2869,Z4106⟩,⟨(R u32 Z1202 32),Z2170,(R u63 Z3138 63),(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3907⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1841 98),Z2680,Z4026⟩,⟨Z1051,Z2039,Z2932,Z4122⟩,⟨Z1274,Z2223,(R u63 Z3239 63),Z1274⟩⟩,⟨⟨Z528,(R u63 Z1566 63),Z2479,Z3926⟩,⟨(R u79 Z812 79),(R u69 Z1898 69),Z2745,Z4044⟩,⟨(R u82 Z1103 82),Z2060,Z2971,Z4139⟩,⟨(R (R Z1363 u59 59) u155 155),Z2254,Z3495,(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u32 Z1412 32),(R (R Z2323 u111 111) u125 125),Z3732⟩,⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3952⟩,⟨Z940,Z1961,(R u63 Z2811 63),Z4081⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),(R u128 Z3110 128),Z4160⟩⟩,⟨⟨Z287,Z1456,Z2362,Z3849⟩,⟨Z713,(R u34 Z1801 34),Z2652,Z4007⟩,⟨(R u82 Z1007 82),Z2013,(R (R Z2881 u64 64) u184 184),Z4110⟩,⟨Z1215,(R Z2192 u171 171),Z3185,Z1215⟩⟩,⟨⟨Z399,Z1507,Z2446,Z3911⟩,⟨(R u32 Z789 32),Z1866,Z2697,Z4030⟩,⟨Z1058,Z2043,(R (R Z2938 u59 59) u185 185),Z4126⟩,⟨(R u18 Z1290 18),Z2229,(R u63 Z3246 63),(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z557 79),(R u32 Z1614 32),Z2488,Z3931⟩,⟨Z821,(R u34 Z1910 34),(R (R Z2750 u119 119) u125 125),Z4048⟩,⟨(R u82 Z1115 82),Z2076,Z2991,Z4144⟩,⟨Z1369,Z2258,Z3506,Z1369⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1424,Z2329,Z3773⟩,⟨(R u69 Z653 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u59 59) u179 179),Z3957⟩,⟨Z961,(R Z1982 u167 167),(R u63 Z2820 63),Z4093⟩,⟨Z1189,(R u98 Z2151 98),(R Z3121 u123 123),(R Z4164 u126 126)⟩⟩,⟨⟨Z310,Z1478,(R Z2376 u126 126),Z3895⟩,⟨Z721,(R u98 Z1826 98),Z2656,(R Z4015 u126 126)⟩,⟨(R u82 Z1011 82),Z2019,(R u128 Z2900 128),Z4114⟩,⟨(R Z1234 u96 96),Z2198,Z3195,(R Z1234 u96 96)⟩⟩,⟨⟨Z403,(R u32 Z1516 32),(R (R Z2458 u64 64) u176 176),Z3915⟩,⟨(R u32 Z794 32),Z1881,Z2703,Z4034⟩,⟨(R u69 Z1069 69),Z2047,(R (R Z2959 u123 123) u125 125),Z4130⟩,⟨(R u82 Z1319 82),Z2235,(R u128 (R u127 Z3298 127) 128),(R u82 Z1319 82)⟩⟩,⟨⟨Z597,(R (R (R u32 Z1628 32) u64 64) u160 160),Z2513,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),Z2755,Z4054⟩,⟨Z1129,Z2093,(R Z3016 u126 126),Z4148⟩,⟨(R Z1388 u95 95),Z2270,Z3582,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1436,Z2339,Z3800⟩,⟨(R u79 Z660 79),Z1778,Z2624,Z3981⟩,⟨Z970,Z1988,(R u63 Z2826 63),(R Z4101 u126 126)⟩,⟨(R u32 Z1196 32),(R u98 Z2160 98),(R u63 Z3128 63),(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1494 u95 95),(R Z2381 u126 126),Z3901⟩,⟨(R u79 Z755 79),(R u98 Z1836 98),Z2671,Z4022⟩,⟨Z1038,Z2026,Z2904,Z4118⟩,⟨Z1254,(R (R Z2217 u111 111) u123 123),(R (R Z3200 u64 64) u190 190),Z1254⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1552 u96 96) u126 126),(R u128 Z2475 128),Z3920⟩,⟨(R u79 Z805 79),(R u69 Z1888 69),(R Z2726 u181 181),Z4040⟩,⟨(R u18 Z1081 18),Z2054,(R (R Z2964 u123 123) u125 125),Z4135⟩,⟨(R u82 Z1329 82),Z2245,Z3328,(R u82 Z1329 82)⟩⟩,⟨⟨Z610,(R (R (R u32 Z1632 32) u64 64) u160 160),(R (R Z2539 u81 81) u97 97),(R Z3939 u126 126)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z2776,Z4058⟩,⟨(R Z1153 u151 151),(R (R Z2114 u73 73) u97 97),Z3086,(R Z4152 u126 126)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2276,Z3635,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
