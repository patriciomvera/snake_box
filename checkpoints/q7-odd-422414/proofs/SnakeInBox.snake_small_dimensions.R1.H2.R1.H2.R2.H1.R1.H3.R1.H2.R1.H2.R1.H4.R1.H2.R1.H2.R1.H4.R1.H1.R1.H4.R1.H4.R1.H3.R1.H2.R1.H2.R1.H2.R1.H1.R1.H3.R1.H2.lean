import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981376) (lf 90119) (lf 90119)) (lf 1482921) (lf 120410416455883) (lf 67627817787443)) (node (lf 2080514063) (lf 15906218125) (lf 132505178579089) (lf 1999036)) (node (lf 30238650343447) (lf 65424633258023) (lf 53332555767837) (lf 3178869)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 132506789159081) (lf 113260301500446))) (node (node (node (lf 10134560903) (lf 136353267253326) (lf 10134560903) (lf 10134560903)) (lf 3825541159) (lf 6241787981) (lf 134156727763122)) (node (lf 927820697673220230) (lf 7583703057) (lf 133605361361107) (lf 8658034753)) (node (lf 12282159239) (lf 66524279136309) (lf 1843360) (lf 100065222246416)) (node (lf 1318945) (lf 576496490458251296) (lf 130307900137643) (lf 13825064995))) (node (node (node (lf 92919001325703) (lf 16107044965) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 114912858300615) (lf 8121147447)) (node (lf 7674638256168252850316) (lf 92487031301390908245950482) (lf 14295916693) (lf 3227941)) (node (lf 1269787) (lf 136901614297241) (lf 65427989127267) (lf 100065759117336)) (node (lf 35736342700049) (lf 56630151012359) (lf 15906726061) (lf 102266795671606))) (node (node (lf 11476787339) (lf 3288703019) (lf 62128917192781) (lf 16712106216)) (node (lf 14161436819) (lf 3825639445) (lf 1794139) (lf 3293509)) (node (lf 120409073901723) (lf 549471593488007194) (lf 127008761233574) (lf 102265050841116)) (node (lf 1008894837821505680) (lf 7047028807) (lf 1974385) (lf 123157785346106)))) (node (node (node (node (lf 1138823) (lf 15435874371) (lf 1138823) (lf 1138823)) (lf 6912663591) (lf 120410282221707) (lf 67627683438643)) (node (lf 43432789794827) (lf 7449485351) (lf 132506252353681) (lf 1056887)) (node (lf 100615582834835) (lf 531454995955236886) (lf 6510338079) (lf 3162487)) (node (lf 846763051944411276) (lf 12685107373) (lf 1117020816129196200) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 128657491050586) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 14027432139) (lf 16712114419)) (node (lf 2951695242168969052168) (lf 132503030833297) (lf 14698569875) (lf 3162371)) (node (lf 3246771085906328846344) (lf 31339772715033) (lf 63229100089443) (lf 113259361976336)) (node (lf 53328528793629) (lf 680003) (lf 1062978719843958954) (lf 15033172003))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 3959775243) (lf 114363102478534) (lf 13798705064518622167094)) (node (lf 3422724115) (lf 133603213615283) (lf 1720518) (lf 3162407)) (node (lf 50029859659787) (lf 1116994424628740264) (lf 65427854647335) (lf 113259898847256)) (node (lf 88521357631641) (lf 127007486189767) (lf 15906480301) (lf 119858981978166))) (node (node (lf 13624500363) (lf 3288702989) (lf 62128917192721) (lf 16712007864)) (node (lf 10182981059645553156114) (lf 12685058227) (lf 4501428942933745877018) (lf 3211609)) (node (lf 8043492070650799079562) (lf 103916399648939) (lf 62129454243881) (lf 123155772080156)) (node (lf 417827) (lf 7047159881) (lf 4722875450107926216752) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 16643981379) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 129207314768011) (lf 4501537042520552914994)) (node (lf 87420906365067) (lf 60475958411278) (lf 8855446076609906966672) (lf 1007727)) (node (lf 10671562903) (lf 12416639127) (lf 1843297) (lf 3342711)) (node (lf 10805829787) (lf 851282596235411612) (lf 67627280850987) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 15033213024) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 14027432077) (lf 16443662517)) (node (lf 88520417992841) (lf 131953275011216) (lf 1744981) (lf 3326211)) (node (lf 84122774184073) (lf 66524816023605) (lf 128658297348258) (lf 128652524994576)) (node (lf 35736342749201) (lf 696397) (lf 62129722712141) (lf 15704342563))) (node (node (node (lf 1138699) (lf 133056611369066) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 113813011087502) (lf 66528440164409)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 1622166) (lf 3162419)) (node (lf 120407194837147) (lf 1531963) (lf 4353927053985891008550) (lf 126454038577176)) (node (lf 123705863954585) (lf 127007083520135) (lf 7584211023) (lf 128655075131446))) (node (node (lf 112709673787531) (lf 12684992683) (lf 123709085573321) (lf 8255332411)) (node (lf 117108525703317) (lf 12416622741) (lf 14698561738) (lf 3228003)) (node (lf 8043618172539877081226) (lf 12550758555) (lf 136905372803303) (lf 133051376877596)) (node (lf 1466531) (lf 13490512009) (lf 132507057856689) (lf 13825065024)))) (node (node (node (node (lf 2617319431) (lf 126457662455886) (lf 2617319431) (lf 2617319431)) (lf 1035920284480454790) (lf 1053962173263995018) (lf 134706483585203)) (node (lf 113810124972175) (lf 4362477609) (lf 63228026183699) (lf 909407)) (node (lf 10671546515) (lf 828762948696850582) (lf 4722803383716721328160) (lf 83572547584016)) (node (lf 10671579287) (lf 12483739806) (lf 4501501009324950503466) (lf 12483584058))) (node (node (node (lf 40133852274697) (lf 133055940280416) (lf 40133852274697) (lf 40133852274697)) (lf 15637815465) (lf 4058707078566841499718) (lf 16443416757)) (node (lf 97316510998665) (lf 63225878454323) (lf 7852499029) (lf 3277077)) (node (lf 828750302635278484) (lf 101717107974297) (lf 860261) (lf 85772107743256)) (node (lf 53328528777241) (lf 1745101) (lf 16175177963) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 136355683172466) (lf 10403029131) (lf 10403029131)) (lf 837764100167843978) (lf 53331750412361) (lf 4722911483303528431672)) (node (lf 12013723795) (lf 3825639475) (lf 66526963769417) (lf 3178821)) (node (lf 120407060603019) (lf 67623924883483) (lf 127558852821190) (lf 136349643374616)) (node (lf 123705863938193) (lf 15503777927) (lf 909419) (lf 12482773050))) (node (node (lf 918828891648401546) (lf 11879686285) (lf 123709085573265) (lf 13946292525157864652858)) (node (lf 954862087519248530) (lf 16443154581) (lf 120410617757850) (lf 3342697)) (node (lf 103914654638235) (lf 35738222026797) (lf 136904835915945) (lf 100066161770526)) (node (lf 1384611) (lf 1044949476249747592) (lf 132506990543024) (lf 15435874368))))) (node (node (node (node (node (lf 155655) (lf 13825065027) (lf 155655) (lf 155655)) (lf 1482925) (lf 129206509478091) (lf 64329148424243)) (node (lf 43432789811215) (lf 8707709976289488486540) (lf 132506252353737) (lf 1933500)) (node (lf 30238650327059) (lf 531455546046693414) (lf 53332555702301) (lf 3277173)) (node (lf 720662262378037388) (lf 11658617006051033448476) (lf 136904835670185) (lf 119857371365406))) (node (node (node (lf 11208302727) (lf 123159932829786) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 7315529805) (lf 133605831098546)) (node (lf 927828394254614662) (lf 62126769446957) (lf 120410819158163) (lf 8657969249)) (node (lf 6715326495144419672198) (lf 35737953558569) (lf 15101198496) (lf 102264245534736)) (node (lf 18144022470681) (lf 576496490189815840) (lf 129207851638955) (lf 13825761358))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 114912858300559) (lf 7986896999)) (node (lf 7674638256168252850312) (lf 92487031319405306755432466) (lf 16443416725) (lf 3260709)) (node (lf 32437673631771) (lf 136901614280857) (lf 65427989127239) (lf 102264782405656)) (node (lf 53328528744465) (lf 12027628456416746422278) (lf 16175177933) (lf 12214337590))) (node (node (lf 13624270987) (lf 4094009387) (lf 53331750395921) (lf 136905574121656)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 67626206978123) (lf 3342661)) (node (lf 120409073868947) (lf 12685107379) (lf 1908841) (lf 10469507100)) (node (lf 1008894837821472912) (lf 5973352521) (lf 62129856716849) (lf 12483076154)))) (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 88859811120682653817520134) (lf 129207314800843) (lf 63228563054643)) (node (lf 2080497671) (lf 60476361097254) (lf 8855446076609906966728) (lf 1056879)) (node (lf 10268893331) (lf 12416639155) (lf 6376087631) (lf 3252619)) (node (lf 846764701413179532) (lf 12685107357) (lf 1117024664621220008) (lf 128653464518686))) (node (node (node (lf 13355835527) (lf 131956025983066) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 15906480331) (lf 136905641320661)) (node (lf 79724190736521) (lf 132503030800529) (lf 16309182611) (lf 3187075)) (node (lf 3246879176145877778452) (lf 66524279136297) (lf 106994141352965631956762658) (lf 119856431841296)) (node (lf 18144022437905) (lf 811075) (lf 129758144315562) (lf 15033720928))) (node (node (node (lf 110512261177481) (lf 133056342933606) (lf 110512261177481) (lf 110512261177481)) (lf 7181131819) (lf 936862535504150670) (lf 2039929)) (node (lf 3422773267) (lf 133603213631667) (lf 14094483606) (lf 3211559)) (node (lf 50031738740763) (lf 1116994424628740248) (lf 4353927054535982596166) (lf 119856968712216)) (node (lf 88521357631633) (lf 113812943986823) (lf 1080994218401956012) (lf 123157516910646))) (node (node (lf 7453250302387237781643) (lf 4094009357) (lf 123709085573325) (lf 136905574121656)) (node (lf 86321931657363) (lf 12148170901) (lf 4501428942933745811482) (lf 3277145)) (node (lf 8043618172539944263826) (lf 103916399648923) (lf 108807456308923179341512744) (lf 126454307012636)) (node (lf 811043) (lf 7047028745) (lf 4722875450107926020144) (lf 133053390143546)))) (node (node (node (node (lf 1335443) (lf 119860592590926) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 1053962173398221003) (lf 4501537041969656250418)) (node (lf 113809185431691) (lf 1450033) (lf 8855446076609906933904) (lf 1007711)) (node (lf 100615582834823) (lf 101717107859607) (lf 53332555800657) (lf 3187075)) (node (lf 10805829783) (lf 1532087) (lf 67627146371115) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 126458870415456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 15906480269) (lf 16712114389)) (node (lf 97316511015049) (lf 131953274978448) (lf 6241853525) (lf 3350935)) (node (lf 101715631349911) (lf 35737953443865) (lf 133056343859362) (lf 131951059927056)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 62129722712109) (lf 15704809578))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 1712209) (lf 66527500640313)) (node (lf 12013707411) (lf 8929043885775664726162) (lf 14094483606) (lf 3277107)) (node (lf 102814874558611) (lf 67624059232307) (lf 128108608643271) (lf 128653061865496)) (node (lf 123705863954577) (lf 15503843527) (lf 925807) (lf 131953610063926))) (node (node (lf 95118293049483) (lf 11611234445) (lf 132505178595529) (lf 8255266907)) (node (lf 117110136348821) (lf 16443187381) (lf 120410617757850) (lf 3178857)) (node (lf 1286173) (lf 846779546229620890) (lf 132506789404873) (lf 136349911810076)) (node (lf 1859747) (lf 15638077641) (lf 132506789224625) (lf 14630469696)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 1035927981061849222) (lf 1053962173398212746) (lf 133605898215603)) (node (lf 113810124955787) (lf 7583703081) (lf 14698586323) (lf 576527830432464990)) (node (lf 12282159251) (lf 1515577) (lf 4722803383716452892704) (lf 85771570872336)) (node (lf 10671579279) (lf 35738222010417) (lf 4501501008774590709802) (lf 524323))) (node (node (node (lf 9740205152083120300038) (lf 136354475212896) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524425) (lf 4058707078566841499662) (lf 1117027414004367540)) (node (lf 6493974569610265067656) (lf 63225878470707) (lf 6241820693) (lf 3293461)) (node (lf 828746454143238280) (lf 136901614297269) (lf 893029) (lf 86871619387416)) (node (lf 35736342732817) (lf 14228750536) (lf 132507057873101) (lf 16241680498))) (node (node (lf 11476770955) (lf 1053944578930204834) (lf 62128917192783) (lf 4722911483302723125304)) (node (lf 14161207443) (lf 4094074931) (lf 53332287234073) (lf 3195205)) (node (lf 120409073885339) (lf 549472143847866410) (lf 127558852821158) (lf 86871887822876)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 7449927759) (lf 12482797626))) (node (node (lf 918828892453707914) (lf 15906250925) (lf 132505178595473) (lf 16443613373)) (node (lf 954862087519273109) (lf 1499191) (lf 53332555817045) (lf 3178861)) (node (lf 86322065875085) (lf 35738222026781) (lf 128108608430249) (lf 102265185058846)) (node (lf 1417379) (lf 1663051) (lf 132506722107568) (lf 15704342592))))) (node (node (node (node (node (lf 286727) (lf 14630469699) (lf 286727) (lf 286727)) (lf 98967590600866) (lf 113813212455051) (lf 65428660183123)) (node (lf 5301739535) (lf 7449485355) (lf 123709085524113) (lf 16376496316)) (node (lf 30238650327047) (lf 531455546046693398) (lf 6510338139) (lf 3309941)) (node (lf 846764701413228692) (lf 12685107381) (lf 1117024664621465768) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 14630559834) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 5436448781) (lf 2007157)) (node (lf 1187857) (lf 62126769446953) (lf 133604958691475) (lf 8657969217)) (node (lf 1253401) (lf 35737953558553) (lf 15101198496) (lf 9664200720)) (node (lf 18144022470673) (lf 581699) (lf 129758144512202) (lf 14630469667))) (node (node (node (lf 110512261111943) (lf 16643981413) (lf 110512261111943) (lf 110512261111943)) (lf 7181017131) (lf 114912858267791) (lf 7986896951)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 134154714497172) (lf 3309861)) (node (lf 50029859676187) (lf 136901614182553) (lf 65427989127207) (lf 10201071640)) (node (lf 53330676293657) (lf 12027736542807803314182) (lf 16175177901) (lf 12214362166))) (node (node (lf 11476885643) (lf 7315234859) (lf 62128917192777) (lf 16712106168)) (node (lf 29138736029715) (lf 4094074901) (lf 67626206978075) (lf 3162439)) (node (lf 120409073868939) (lf 12685107371) (lf 66528037642343) (lf 113260167282716)) (node (lf 319523) (lf 7047094345) (lf 62129454063665) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 120410416439435) (lf 4501537042520553046098)) (node (lf 43432789794823) (lf 60476361097230) (lf 8265082710607389065360) (lf 1056863)) (node (lf 87421443301511) (lf 101717107957911) (lf 6376087583) (lf 3277175)) (node (lf 1302559) (lf 12685058205) (lf 1925227) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 13758980237) (lf 136905641320629)) (node (lf 97316511015053) (lf 97318323159184) (lf 133605361344659) (lf 3285391)) (node (lf 3246879176145877778440) (lf 66524279136281) (lf 106994141370980030466244642) (lf 123154966773776)) (node (lf 35736342749209) (lf 630857) (lf 129207784521898) (lf 15435874339))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 114363102478478) (lf 66528440295513)) (node (lf 3025491222364862709779) (lf 133602945163411) (lf 1720470) (lf 3162411)) (node (lf 87421711769747) (lf 1116994424628641944) (lf 4353927054535982596134) (lf 123155503644696)) (node (lf 123705863954589) (lf 15503794375) (lf 7584211051) (lf 12214640694))) (node (node (lf 86321394720907) (lf 7315365933) (lf 132505178595533) (lf 8255332459)) (node (lf 117108257235091) (lf 16443154611) (lf 4501428942383386017818) (lf 3318163)) (node (lf 8043618172539944263818) (lf 12550824107) (lf 108807751456828358694338600) (lf 128653330300956)) (node (lf 1368227) (lf 14027399367) (lf 4722875450107657584688) (lf 136351925076026)))) (node (node (node (node (lf 89070240874630) (lf 123159127523406) (lf 89070240874630) (lf 89070240874630)) (lf 819747502366670982) (lf 981897982156300426) (lf 134706483716307)) (node (lf 87420906365063) (lf 4362477613) (lf 8855446076609772716176) (lf 974959)) (node (lf 10268893319) (lf 12282388631) (lf 53332287299617) (lf 3219847)) (node (lf 10805829775) (lf 1532063) (lf 4501501009324950700106) (lf 12215148598))) (node (node (node (lf 13745036271623) (lf 128657893703776) (lf 13745036271623) (lf 13745036271623)) (lf 12416589993) (lf 1062963875027697804) (lf 16712114357)) (node (lf 97317584773263) (lf 1466419) (lf 7852466261) (lf 3293449)) (node (lf 6789122479188201341064) (lf 66524816023593) (lf 133056612294818) (lf 133050571571216)) (node (lf 53330676293663) (lf 1679561) (lf 13429720636300764741676) (lf 16107044899))) (node (node (node (lf 5033517067) (lf 133057014022256) (lf 5033517067) (lf 5033517067)) (lf 129204227498123) (lf 53331750412365) (lf 4722911483303528562776)) (node (lf 14161191059) (lf 8929061900174174208146) (lf 66526963769429) (lf 3277117)) (node (lf 120407060603027) (lf 67624059232299) (lf 128108608643239) (lf 131951596797976)) (node (lf 88521223381137) (lf 13893165191) (lf 7449960551) (lf 133053121708086))) (node (node (lf 95118293082253) (lf 15906218155) (lf 114912858284177) (lf 8255266875)) (node (lf 810733705035423890) (lf 12685058197) (lf 14698561690) (lf 3211625)) (node (lf 3394471143134332141588) (lf 1548349) (lf 132506789404841) (lf 10603487262)) (node (lf 368681) (lf 14027399305) (lf 132506990739664) (lf 15033172032)))) (node (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 1679437) (lf 134156727894226)) (node (lf 113810124955783) (lf 4362477585) (lf 16309199059) (lf 8658034801)) (node (lf 10671546503) (lf 35737953558581) (lf 1843408) (lf 86871082516496)) (node (lf 10671546511) (lf 576496490458316848) (lf 130307900334283) (lf 1335360))) (node (node (node (lf 84122371432583) (lf 15435874405) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 4058707078566841466894) (lf 8121147507)) (node (lf 7674566190327676371080) (lf 63225610002451) (lf 7852433429) (lf 3178789)) (node (lf 828750302635278472) (lf 101717107875993) (lf 958565) (lf 10200834072)) (node (lf 53328528777233) (lf 1630279) (lf 132507057873069) (lf 16643981347))) (node (node (lf 13624254603) (lf 1053936882281627786) (lf 53331750412305) (lf 4722911482203211497528)) (node (lf 12013756563) (lf 7852171315) (lf 66526963769369) (lf 3227973)) (node (lf 120407194820755) (lf 549472143847866394) (lf 1044962122311188646) (lf 10940022812)) (node (lf 725166411895472272) (lf 1646665) (lf 909415) (lf 113262180548666))) (node (node (lf 1171471) (lf 12684992653) (lf 132506252353741) (lf 1999084)) (node (lf 1237015) (lf 65424767508531) (lf 53332555817037) (lf 3244397)) (node (lf 103914386186389) (lf 33539064504349) (lf 136905372803273) (lf 10603724830)) (node (lf 1482915) (lf 58829979639883) (lf 1085497268139327664) (lf 16107044928))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033172035) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 129207314784459) (lf 65428660052019)) (node (lf 2080497675) (lf 3288653839) (lf 132505178546321) (lf 1056891)) (node (lf 87421443301523) (lf 531455546046595094) (lf 6510338127) (lf 3342709)) (node (lf 846764701413228684) (lf 103916399599773) (lf 1080992019110232232) (lf 10604027934))) (node (node (node (lf 10134610055) (lf 126458467762266) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 7315628109) (lf 13724904574675183108148)) (node (lf 2951695242168969052172) (lf 62126769446929) (lf 16309248211) (lf 8657838145)) (node (lf 48932092846089) (lf 66524816023607) (lf 1859683) (lf 9664225296)) (node (lf 35736342749213) (lf 614467) (lf 129758144512170) (lf 14631067738))) (node (node (node (lf 92919001391241) (lf 128658296356966) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 113813078204559) (lf 7986798647)) (node (lf 1204243) (lf 102816485367955) (lf 14161600663) (lf 3326245)) (node (lf 50031738724379) (lf 833265998702641304) (lf 65427854876711) (lf 10201096216)) (node (lf 53330676293649) (lf 13893181639) (lf 132507057627309) (lf 113261912113206))) (node (node (lf 13624369291) (lf 4094042157) (lf 53331750363153) (lf 136905574121656)) (node (lf 46730922074131) (lf 12416622771) (lf 67626072629275) (lf 3293515)) (node (lf 6862900449933387776138) (lf 12685107355) (lf 62129454243913) (lf 119857237147676)) (node (lf 352291) (lf 5436416009) (lf 4722875450107926216784) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 16241279043) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 129206509461643) (lf 4501537042520553046066)) (node (lf 5301854223) (lf 60476361064462) (lf 8855378520966094717072) (lf 1007735)) (node (lf 100615985504407) (lf 12416639143) (lf 6375989279) (lf 3309943)) (node (lf 88521357615255) (lf 12684992669) (lf 67627280851019) (lf 133051511095326))) (node (node (node (lf 13355901063) (lf 136354072559706) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 15906513101) (lf 16443662549)) (node (lf 114908697059469) (lf 131953275011240) (lf 1089990970819895442) (lf 3293443)) (node (lf 88520954929301) (lf 35737953542169) (lf 133606435250403) (lf 126453501706256)) (node (lf 53328528793625) (lf 696393) (lf 1941613) (lf 15436374118))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884532266470469812234) (lf 114363102445710) (lf 66528440295481)) (node (lf 10134659219) (lf 133603213598867) (lf 14094483606) (lf 3244331)) (node (lf 87421711769739) (lf 1116994424494424216) (lf 4353927054535982366758) (lf 10201374744)) (node (lf 88521357598865) (lf 13490512007) (lf 7584211047) (lf 126456051843126))) (node (node (lf 95117487743115) (lf 11879686315) (lf 114912858316945) (lf 8255332443)) (node (lf 99516339658901) (lf 12685090997) (lf 120410684874907) (lf 3162467)) (node (lf 8043618171440365453450) (lf 12550824091) (lf 108807751488355205353373736) (lf 131951865233436)) (node (lf 1400995) (lf 15638012103) (lf 132507057856721) (lf 548928)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 1035927981128999074) (lf 1053955576194228362) (lf 134706483716275)) (node (lf 113809185431687) (lf 7583703085) (lf 1728595) (lf 974943)) (node (lf 12282175639) (lf 12282290327) (lf 4722803383716721393696) (lf 3309947)) (node (lf 87421577519247) (lf 1499295) (lf 4501501009324950700074) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 11879653513) (lf 1695823) (lf 136905641074869)) (node (lf 114909770817679) (lf 63225610018867) (lf 5973385237) (lf 3178773)) (node (lf 720660063086346376) (lf 66524816023577) (lf 827491) (lf 136349106503696)) (node (lf 35736342732825) (lf 1745097) (lf 13429734148748914294828) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 136355548954736) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 62127843434573) (lf 4722911483303528562744)) (node (lf 10403111059) (lf 1482805) (lf 53332287332377) (lf 3350935)) (node (lf 102814874558603) (lf 67624059232283) (lf 128108608413863) (lf 133051108442136)) (node (lf 123705863938201) (lf 127007486173319) (lf 7449960527) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 12685025453) (lf 132506252353743) (lf 8255135803)) (node (lf 954862087250813074) (lf 16443220149) (lf 14698496154) (lf 3228009)) (node (lf 3394471143134332141580) (lf 35738222026805) (lf 136904835915977) (lf 10940039198)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 132506990739632) (lf 827456)))) (node (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 3288670247) (lf 6241755211) (lf 134156727894194)) (node (lf 711647915559436422) (lf 7583834161) (lf 14295916691) (lf 8658034785)) (node (lf 12282224791) (lf 31339772813337) (lf 15101198496) (lf 10939924496)) (node (lf 720663361889681550) (lf 576496490458316832) (lf 130307900334251) (lf 1335363))) (node (node (node (lf 110510650499207) (lf 15704342629) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 4058707078016750108686) (lf 8121147495)) (node (lf 7674638247921714299016) (lf 63225878437907) (lf 16443416787) (lf 3195173)) (node (lf 828750302635262088) (lf 136901614297257) (lf 1892455) (lf 10939990040)) (node (lf 53330676293661) (lf 43435608825863) (lf 15906726093) (lf 16644333688))) (node (node (lf 10403045515) (lf 1417261) (lf 62127843434513) (lf 136905641238713)) (node (lf 14161240211) (lf 4094107701) (lf 12691900403601361141784) (lf 3260741)) (node (lf 120407194820747) (lf 549472143847800858) (lf 127558852591782) (lf 100066027552796)) (node (lf 1008894837821505688) (lf 5973286983) (lf 909391) (lf 119859250413626))) (node (node (lf 43431850270727) (lf 15906349229) (lf 123709085556881) (lf 16376496316)) (node (lf 17044108140563) (lf 65424767508519) (lf 53332555816989) (lf 3285391)) (node (lf 103914386186381) (lf 35738221977629) (lf 136905372803241) (lf 10603749406)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 1990771) (lf 16241279040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16d242dc4a70991 0xa7c392485d8a76 0x141c21c485f8542 0x2062430c45b0ba2) (w 0x1532431c5cf0ba2 0x1132432c1e503d6 0x1322433c45107da 0x18fc2a54869877a)) (q (w 0x21b642f85ec90d7 0x21be2ee85d31091 0xe8a438c0810519 0x8242a84873853a) (w 0x20cc2b2883a90eb 0x21e626e875090ef 0x1d5243dc37b0741 0x21f642b883709ba))) (q (q (w 0x113243fc061013d 0x21e4419488188de 0xa9c1d14879909a 0x1562442c3251107) (w 0xcdc1d148878a5e 0x222e284851a9113 0x19dc34d488d836a 0x2124234872e911f)) (q (w 0x1e34234871c9123 0x22562e7869a9127 0x13c244bc3270605 0x8cc2c548998816) (w 0x227632086569137 0x5244fc027089d 0xf1c1ea83bb080a 0x11bc23a83ba9143)))) (q (q (q (w 0x229620283ba9147 0x1b04453c70b0df9 0x229c36e48a98b6a 0xa2a2dac3b30b6a) (w 0xa7c1d148a78412 0x20ac27f876e9157 0x22be1bd876e915b 0x22c61cf837b0ecd)) (q (w 0x1342459c8a30891 0x19d43ef48b5822a 0x175442448b78ce6 0x19043e748b98b9a) (w 0x191c42648bb8c7e 0x13da45dc8bb0fae 0x159443648bd80be 0x1414284878290db))) (q (q (w 0x208c2868784917f 0x92c14648c1917e 0x1cb2462c77b1187 0x17b2463c1b50362) (w 0x194e1d1851b0ca6 0x23260f882cf0029 0x1af4368c7130da1 0xa2a160c1f70582)) (q (w 0xfb426848cb853e 0x233e2b2854e919b 0xf6c468c46d0775 0xb9c16848d387da) (w 0x9c413a867e91ab 0x23662dc85f491af 0x188246dc5b90b55 0x16e42d248dd8c52))))) (q (q (q (q (w 0x23861c587d891bf 0x238e3c286a70ef9 0x23963a286a70e99 0x52473c5090a31) (w 0x1f82474c15502b2 0x1fca475c7d90d4e 0x1f7a476c8230d4e 0x52477c79911d2)) (q (w 0x54c0ab87a78f4e 0x52477c8ef02b6 0x1eac00a48f18f3a 0x1e663cc801491e7) (w 0x1b1c1d986b30dc5 0x23de1e9844891eb 0x13da47cc40d0fe1 0x26c40948fb8802))) (q (q (w 0x26c40a48fd8f4e 0x3c0b548ff91e6 0x11ac1dd416b82da 0x52480c7f102db) (w 0x1f1a481c15d02be 0x52482c8210c82 0xc9c41d47958f2a 0x24263e589078fea)) (q (w 0x1b0c16186ad0da5 0x1b4e36c83b28d5b 0x1b663bc86410f21 0x1ace0fb86b30d8d) (w 0xb861d982e10dc6 0x13d2363c40d09ed 0x18a4332490b81b6 0x243e2638450921b)))) (q (q (q (w 0x23c2488c4a90999 0x170c2fa49138136 0x244e48987f0922b 0x245e400863d0ffd) (w 0x24663e186411001 0x246e3e586411075 0x187a454c8a903ed 0x14bc2d3491d8c52)) (q (w 0x1df43508790923f 0xeec23e851c9243 0x19a4491c6330afa 0xf4c22749258cca) (w 0x24a63148660924f 0x24ae34e86a51001 0x2002496c5c30bf1 0x20ea497c7f50d3e))) (q (q (w 0x24be49786a70d42 0x1124498c063013d 0x19dc4144933889e 0x13c249ac8b70fce) (w 0x17343c54937881a 0x176c3c049398f1a 0xdec3b5493b8f12 0xdec3f5493d8fca)) (q (w 0x177c3f8493f8ee2 0x1e44286882e9283 0x1e4428788209287 0x1e8e3d18014928b) (w 0x251e41985090f11 0x25263c785290f15 0x142441c85291069 0xbac07c494b9292)))))) (q (q (q (q (q (w 0x1eac2848776929b 0x253e24f84cc8f57 0x17ea10cc1ed0431 0x16224a8c22d0466) (w 0x254e2fc85f707e6 0x25562ea85cf109d 0x1f943c481430ed5 0x174c2ec884e92af)) (q (w 0x19c2d5853492b3 0x25762ec883492b7 0x257e138827f0b55 0x25861db83b90929) (w 0xd7a4b1c3d7089d 0x8041a549658496 0x1a34439434b869a 0x259e15d835c869b))) (q (q (w 0x25a60ff82030691 0x1caa4b5c2350559 0x204c3f98099069a 0x209a4b6c5070a0a) (w 0x18324b7c7c90412 0x137432c4971892e 0x25d611e83f892e7 0x17aa4bbc2930519)) (q (w 0x524bcc4690542 0xa424bdc11d0232 0x142c411497d8496 0x404183497f902a) (w 0x1aac35480069303 0x1aae23485ea8d53 0x113a4b9c32d12e5 0x114c2f54983805e)))) (q (q (q (w 0x261e0ae88f2930b 0xc124c4c325060d 0xdd41cf498b856a 0x263e14983a2931b) (w 0x264619283270eb1 0x85a4c9c5290b35 0x92c3f6421783da 0x20e4283881e932b)) (q (w 0x1f2c28387c6932f 0x20ec28388209333 0x26760b084f49337 0x25fc28285071025) (w 0x267e104830692ff 0xa424d0c4730775 0x7cc29949a38412 0x19403385ac8a67))) (q (q (w 0x269e2058450934b 0x17dc2fc83f30919 0x18403185ac9353 0x26b619383a29357) (w 0x1a3423482a10bd9 0x16e42d349af8d32 0x141c28487809363 0x205428787849367)) (q (w 0x230420589b39366 0x26de312867c936b 0x1a344dcc37b073d 0x26f615d83029377) (w 0x18944dfc3750d01 0x270e2dc867c9383 0x271639d85090e99 0x1de24e3c3270ef9))))) (q (q (q (q (w 0x184a4e4c7cb0a12 0x16bc2f549cb8576 0x273e150828c939b 0x27460b184a909f1) (w 0xa3a3d5c7ab0029 0x40418249d38412 0xc124ebc32d13ab 0x16bc4db49d98576)) (q (w 0x58c27a49db8c1a 0x20d4284878a93bb 0x1a0c17b867c93bf 0x278e34c855093c3) (w 0x1e8a4f2c52910e9 0x113a4f3c8f30a0e 0x16bc34149e988e6 0x27b62b985f493d7))) (q (q (w 0x23f24f7c3750741 0x10dc04e88ff0a0a 0xc9c1a648fd92fe 0x1f7c28287e093e3) (w 0x20cc282882693e7 0x20d4282882893eb 0x20cc283881893ef 0xc9c28387f093f3)) (q (w 0x1472483c99b120e 0x102c27c499b88ee 0x27f6346888293f7 0x9024ffc6330d01) (w 0x1cca500c3f107de 0x1982501c29f053a 0x21b42f688010ac6 0x281e125828a940b)))) (q (q (q (w 0x2002481c90309ed 0xf242274a09865a 0x283607e83089417 0x1342507c3c709a1) (w 0x1342508c51d0882 0x13e2509c02d0062 0xf4c2284a15894e 0x1fc42388900942f)) (q (w 0x286602f844c9203 0x159432b4a1b89ee 0x287e1e38448943b 0x244e3f8809d1225) (w 0x1fd2510c0d70999 0x24042274a238a3a 0x23e43f94a258fe2 0x162247cc5050a0e))) (q (q (w 0x289e2fa85f90472 0x1064514c4ef0999 0x6442914a2b80ce 0x1fcc0b585050fea) (w 0x288a516c4290802 0x10a451687f10a0e 0x142c3f94a2b9456 0x28b620184070fe2)) (q (w 0x28a60338a290829 0x1fcc2828a110fe9 0x28b4514840b145f 0x28b613b83909453) (w 0x134a515ca291455 0x13bc4748a3187aa 0x73429148e98f3a 0x143421487f50efa))))))) (q (q (q (q (q (q (w 0x28ce3f984190a0a 0x23a43be850f0fe1 0x28a40338a3302a2 0x143c0b0877c91d3) (w 0x28ce03387f10836 0x13bc0b18a3111e1 0xe543be4a3580ce 0x28cc51a87f30a1a)) (q (w 0x23a651488e91456 0x134421483ed0775 0x28ae24d8a298a3a 0x142c3fa87f309ea) (w 0x1342519c8e90a0e 0x1e7424d84a91142 0x28cc3f888e909ea 0x228651987f1145e))) (q (q (w 0x1f62474c4a909e9 0x37c2784a2f8496 0xacc0ff82b09467 0x1a643468a048563) (w 0x64429042b390be 0x1fe425f82b2940b 0x240422983d3099a 0x11dc3fe847909a2)) (q (w 0xa32159c51d0fe2 0x281427b4a35810a 0x2284159850b0fe6 0x240424d84cc8567) (w 0x1df4286850f0fe6 0x240a159c51d0566 0x1e74284877d07aa 0x1fc428287f31142)))) (q (q (q (w 0xacc26887f50a0e 0x23e404d890e8567 0x14243be879d12f6 0xacc3fa85070fe2) (w 0x25ec47c815f09f2 0x1e743fa85090efa 0x8242a648a18566 0x240e200844a91f3)) (q (w 0x35c478802f0991 0x281622084c8921f 0x28de159890f09e9 0x13d451cc06709e1) (w 0x24042254a37946e 0x17c3be850f0fe2 0x1652480c06702be 0x64c29049db93b6))) (q (q (w 0x143c51ec77d1477 0x240427b840d0fe2 0x126c15984c71142 0x143c5124901946e) (w 0x25ec478877d004e 0x131c06d849b1202 0xacc3ce88a1146e 0x22862b1854e8f3b)) (q (w 0x240618d85630cd1 0xd1a4bdc5650bd1 0x8f42c34a2585ce 0x28f251bc6610cca) (w 0x14143fa82b30a1a 0x17b2159c79d0fe6 0x5b23cec6990d1a 0x65c228416d88e2))))) (q (q (q (q (w 0x28f623b8448832f 0x23e239fc73f0029 0x142c41748f98aca 0x1a5c47c4a3f9042) (w 0x7e400a48f98d32 0x290624183ba83f3 0x290e3e4850b0f8d 0x29163a4850b0e95)) (q (w 0x7da523c2a1051d 0xdd434148f591ea 0x292e34683a29493 0x20d2025c04b0775) (w 0x146a526c81b0a0e 0x19c2284a4f88d2 0x294e04d819f14a3 0x13da52ac4a70999))) (q (q (w 0x128427a4a57880e 0x296e205844894b3 0x199252ec5830cc1 0x7da52fc661047a) (w 0x129c41546ad8d5a 0x2986338867710aa 0x25ca531c4a709e1 0xdac0b349738c82)) (q (w 0xfb42af436b81ba 0x14bc30e4a6587e6 0x1a0413f867c94cf 0x13c4033841694d3) (w 0x186431d4a6b89ea 0x1a841cf4a6d85da 0x14840ec848e94df 0x29c61dc83b70a3a)))) (q (q (q (w 0x10ea539c6a50d35 0x13a53ac5d108b6 0x8ec1f8c02507e2 0x29e62b885fa94ef) (w 0x290253dc14b09d5 0x5142754a4188fa 0x166a53ec67307fa 0x137432d4a7f87fa)) (q (w 0x126c20a4a818aca 0x7c0274a838776 0x134a00fc0c50182 0x19c50c4a8587a6) (w 0x2a1e2ef869a9433 0x1a6a544c23b0099 0x16fc2d24a8b8c7e 0x113a547c403151b))) (q (q (w 0x116c2f34a918132 0x2a5622e843a9527 0x15d42ad4a978106 0x116428d4a99841e) (w 0x2a762b1854a9537 0xeca54fc22d0431 0xc5426646e38dc6 0x2a8e2f786609543)) (q (w 0x1a6a552c3db0991 0xbc2664aa790de 0xac2244aa98992 0x9c2284aab889a) (w 0x2aaa556ca3107aa 0x2aa45524aaf88ee 0x2ac622d85ea954b 0x2a4a559c5bf0775)))))) (q (q (q (q (q (w 0x10bc28e4a938d46 0x2ade24e83bb156b 0x15e42ad822f0cd1 0xc2e185861e9573) (w 0x2aee2bc820f0ab5 0x158236ec6dd0765 0xd7a44dc5591136 0x15c43304abd8296)) (q (w 0x2b06314867c957f 0xd82561c40709e1 0xf405e4ac58296 0x1b8637083b2958f) (w 0x1952564c1b7073d 0x2b2e2b2863f0d3a 0x17e2566c0830875 0x20c21e4acf84de))) (q (q (w 0x2b4e0b284f895a3 0x29ea54eca9d0cc1 0x51c2754a7b8cee 0x18fc5534ad58cee) (w 0x2b5e07884c4954f 0x169c2d280690829 0x2b6e317867c95b3 0x17d256ec3d30991)) (q (w 0xc941d14adf8ae2 0x2536069894c95c3 0xb52298c1f30a61 0x7b410a42d583e2) (w 0x86e0f6821a842b 0xb4a29ac1f30a69 0x7bc12c42d383e2 0x96e0f7825a84b3)))) (q (q (q (w 0xb4212ec1ef04b9 0x7c446a42d183e2 0x23f647e88c091ab 0x189a2b5c5390ad5) (w 0x1a9c44646278a7a 0xf161d283c4911b 0x93a1ffc3a707fd 0x14e42b6424f83ce)) (q (w 0x15be29c856e8adb 0x16da161c1e90585 0x79410545b78a76 0xf0e1d283c28417) (w 0x14b2295c1eb0a55 0x42c4a741eb83d6 0x25ce34f89728a5b 0xb02527c6a3149d))) (q (q (w 0x173c43642c183d2 0x256e0f9895a90db 0x145a45fc96d117d 0x141c28d496d8d4e) (w 0x2b9628284e895c7 0x2a02568c50f15a1 0x1a843294a818d3e 0x1abe35780068ca7)) (q (w 0x7da003c6b1000d 0x1afc0fb46b18d7a 0x1afe36081f68d7b 0x7da360c6c303ed) (w 0x1b6c1d941f78d8a 0xece36f83b28d87 0x1922362c70d0c91 0x1c4432446db8e1e))))) (q (q (q (q (w 0x192638486488dbf 0x1bba33cc7170cf1 0x1c4c37246ef8e26 0x1b2638986c88dcb) (w 0x1922366c7130d99 0x1c5435e46498e26 0x1b0e38a86c28d7b 0x1bda378c70b0de1)) (q (w 0x1c2c35f46f78e16 0x1b7638586dc8d7f 0xeca360c6ff0d81 0x1bb435a43b38dfe) (w 0x1aee37686ba8d6b 0x1aba373c6ed0dcd 0x1bb437046af8dda 0x1e36b80068dc3))) (q (q (w 0x520f6c1ed0029 0x7cc00a41fd83fa 0x7be0f7801483e7 0x520f8c1f10029) (w 0x1e7c00a41fb83f6 0x1bb63bb80148daf 0x5237fc7af0029 0x1edc00a47098f76)) (q (w 0x1c363ae80148e17 0x52387c7bf0029 0x1c7c00a47118f66 0x360068204802b) (w 0x812008c0110409 0xeac29540138026 0x7ae1d581ea840b 0x7aa102c5370409)))) (q (q (q (w 0x12fc53641eb8a6e 0x1c4e32088968a57 0x29ea38ac50714e9 0x1a7443647178a1a) (w 0x1d762e988ca8e3f 0x2a023bbc06512b5 0x12fc33e479f8c7e 0x1ece214851c8f5f)) (q (w 0xb423dbc3bd0891 0xc3446a47bb8426 0x4400681f08f7f 0x225e235851c90db) (w 0x19f24adc6730d35 0x170c5134a6d8b86 0x29ee1fe84ec94eb 0x1872540c40909ed))) (q (q (w 0x12fc3114ae78c52 0x175c4ad4ae98c3e 0x2bae2eb869a92b7 0x1124576c0630831) (w 0xcdc1cf4aef889e 0x1a0413f85ca95e3 0x64427a4af38cfa 0x2bde3158abe95eb)) (q (w 0x2b3257cc49d15b9 0x7642914acd88be 0x2bf64c785f895f7 0x1a6a57fc00b02dd) (w 0x10a45314b018cea 0x1a0c1ba8a6e9607 0x2c1e21484f0960b 0x1832584c3d909a5)))))))) (q (q (q (q (q (q (q (w 0x19bc34d4b0b8a52 0x149c3064b0d8c7a 0x2c462e8869a961f 0x2762589c4bf0d01) (w 0x27bc3404b158202 0xe2c3404b17897e 0x2c6e2dc8ad89633 0x15ae35e86f50ad5)) (q (w 0xe8a58ec5290b29 0x19c434d4b1f8636 0x175c1fe84389643 0x2c960e083a29647) (w 0x2c9e25f8b1f0cc9 0x2bca594c3110cc9 0x18cc33e4b2b8c66 0x2cbe24b84cc965b))) (q (q (w 0x18ea598c2f70d05 0xac2694b3385ee 0x19f45998682966b 0x165413285b69667) (w 0x2ce60df896c966f 0x133259dc3fd1639 0x149c3094b3d8222 0x2d0613b8682967f)) (q (w 0x127456b4b438bf2 0x36c2574ad78c5e 0xf345a2c4d10992 0xf342b98558968f) (w 0x2d2e1e685589693 0x17d25a6c3cd09a1 0x17da5a7c3ef07da 0x13425a8c5f907e6)))) (q (q (q (w 0x12742664b538222 0xf64109856096ab 0x2d661ec88b496af 0x16925adc5c30775) (w 0xb8c3134b5d8a5e 0x127430e42e38cb6 0x2d86107855e96bf 0x19525afc62f16bd)) (q (w 0x45c26842e385c6 0x2d961e6855e96c7 0xb145b3c6310c3d 0x15ee2bd855e96d3) (w 0x16925b5c42b082d 0x2f25b6c5bb080e 0x4845844b6f885a 0x109c20f85949613))) (q (q (w 0x1be635986f896e3 0x61a5b9c27104b1 0x56450a4b7580da 0x2de608b8a5496ef) (w 0x5945bdc41109ed 0x2dfe023824096fb 0x16b25c0c6251595 0x10445c1c4f700ca)) (q (w 0x15841f7855a970b 0x2e261b38682970f 0xe7a5c5c45b0a35 0x1a412e4b8d8636) (w 0x13425c8c275171f 0xf3c1dd4b9387b2 0x13225cbc8b5172b 0x18041824b99969e))))) (q (q (q (q (w 0x2e662dc8b989737 0x2e7631882c90c3d 0x2e7e1db83ed1689 0x2cba5a3c3b7168d) (w 0xee45994b2f81fa 0x170c5994ba1885e 0x4fc06780f89747 0x27041cf40cf827a)) (q (w 0x2e961fe843a9383 0x2e4a5d3ca030745 0x116c28c4ba9823a 0x2eb611a86689757) (w 0x276a5d7c0310429 0x13d427b849707f6 0x156c5d7855893b7 0x2ae4334830f175f))) (q (q (w 0x12042fa430f8ab6 0x15f41dd4bb18b76 0x2ed62bb85589767 0x2e4a5a5c5771695) (w 0x16ec2fa4bb78242 0x17044af86829773 0x2eee0aa84f492bf 0x15c41874bbd8952)) (q (w 0x18d419d8662977f 0x2a362038a8c9783 0x17045e1c3890d05 0x2f1e1c28680978b) (w 0x16fc5c44bc98c6a 0x45c0ee4bcb94ae 0x2f3e19d8664979b 0xe3c3414bd18c6e)))) (q (q (q (w 0xcfc3344bd38b82 0x17da5ebc57917ab 0x2eb62dc857f175a 0x23625ecc0470279) (w 0x17243414bdb9482 0x2ee65208bb897bb 0x2eba5e7c62d179d 0x12b43114bdf9572)) (q (w 0x2f8e0e2896c97c3 0x171c5f2c2a90bf9 0x2fa621584f097cf 0x2b025f5c5c50cfd) (w 0x12845f6c3bb0b86 0x2fc61f9851c97df 0x15623dbc3fb0f6d 0x100c1dd4bf387a6))) (q (q (w 0x2fde13a825897eb 0x227e1ea889f09a1 0xeec5fcc633146d 0x2fe61db8bf897f7) (w 0xeea5fec09308a1 0x18cc1dd4bff897e 0x300e25f88989803 0x2f7e334834117bd)) (q (w 0xeea595cb2b0775 0x16fc5994c05965a 0x12fc4e14c078776 0xedc1e38b449813) (w 0x3036030844c9817 0x237a607c40f0b5a 0x3b40714c118a66 0xa8c15286b281db)))))) (q (q (q (q (q (w 0x305622988d89827 0x113260bc2d90581 0x10345314c1987f6 0x3076207844c9837) (w 0x307e255811b0999 0x2202610c3d316c5 0x741e148818806 0x100c224401d8a9a)) (q (w 0x268623689a08787 0x133250fc473143d 0x8d42fd4c238956 0x309e13b867e984b) (w 0x2bb42274c298bf2 0x2bba576c3d311ee 0xb42577c3b5078e 0x2d7c1dd4c2b85d2))) (q (q (w 0xba61748680985b 0x2fca617c5b916a1 0x111c2794c318ae2 0xf5c22844f389a6) (w 0x128e25184f49867 0x2eea61ac2130abd 0x36c56e4bbb895a 0x157a61bc3d309a2)) (q (w 0x12fc56e422d845a 0x37c06b8a849873 0xc4e18986649877 0x2e8a61ec6250c21) (w 0xd143344ba38772 0x2ed2620c579187f 0x10bc1dd4bb58792 0x1b8438282e29887)))) (q (q (q (w 0x7600e886a85c7 0x67a435c3cb089d 0x5b428e4c45829a 0x312631a8664988f) (w 0x3002625c6350d01 0x1a0c626c6810b86 0x18cc2f7867c989f 0x290431986611482)) (q (w 0x314e07e830498a3 0x1e24b8c9710991 0x14bc44d4c55885a 0xb406d81ec98af) (w 0x316e1ea84d098b3 0xb8262ec6730fa1 0x8941348425096e 0x1e520bac17702ea))) (q (q (w 0x90c1464177829a 0x102c25684f884d3 0x109625484f285c3 0x194a25bc3370fad) (w 0xa7c32944f388b6 0x318627f851898bf 0x1142631c52f0b59 0x319651883d509de)) (q (w 0xe820bbc14f02ed 0x23c1464c67854e 0x31ae14f83a098d3 0x31b614a82990d61) (w 0xe7a59cc4ff1671 0x24b2637c377065e 0xa640fb492d8902 0x8fc3344c71852a))))) (q (q (q (q (w 0x1e52639c3f114ee 0x31d600680130022 0x13da63bc5db0f8d 0x29241d04a339466) (w 0x31ee1c6868098f3 0x148a63ec4290831 0x54c0c24c7f88f2 0x1a9c34d4c818716)) (q (w 0x30411b83f09907 0x3440c54c85817a 0xfdc00f4c87830e 0x1a0a00fc0c5047e) (w 0x187a644c27704f6 0x17e2645c2c90c5a 0x9f403c4c8d84ee 0x13aa13ec183030a))) (q (q (w 0x1c143134c8f87fa 0x12a4510470585ba 0x11b44d7878c9923 0x157c38e83bb0ac6) (w 0xa404b849b119a 0x17c3d58aad004e 0x30ec47b83d308a2 0x26be28488c11366)) (q (w 0x296c2d288cd1885 0x8241c989c8955b 0x1e3415088c5051e 0x25c1dd871d08da) (w 0x2aac22888cd00fa 0x2ab44ef89470d32 0x126c4d784a70a66 0x230428483d51462)))) (q (q (q (w 0x26dc30648c59366 0x13da61dc6930d2e 0x23163c288c1118a 0xeec649c49b09e1) (w 0x126c4d98a051182 0x11bc23a88c10776 0x92c2cb4c959366 0x10d43bd85af192f)) (q (w 0x3266349869902ca 0x32544d980930899 0xf5404b844a9937 0x327e51988c0993b) (w 0x327464f8c9b0f55 0x113a64dcc951366 0x1eaa64ec3d5012e 0x103464a8c9d1922))) (q (q (w 0x13d44d988c11936 0x325464e87ab0952 0x23044d98c9b081a 0x326e103828e992b) (w 0x1eaa64fc5270b35 0x276a650c11b0242 0x328e34986970d32 0x13241ea8a210f55)) (q (w 0x9c4624ca589ea 0xeec2178c0e918b 0x16941ea83c70f56 0x1eaa653c9b51366) (w 0x2ab4228802700c2 0x126c29985ad194e 0x26d444c84a9094e 0xb4a556c8c11366))))))) (q (q (q (q (q (q (w 0x22f43d54ca985da 0x26cc22888c5117b 0x30ea462c8c10952 0x16424b8c99085e) (w 0x252c3c789df09ee 0x1eac29f8aad094e 0xf1c1dd84a907aa 0x230424d89b3118a)) (q (w 0x1e3c65189de918b 0x14fc55684a71296 0x231646088c509de 0x23044d989371949) (w 0x17b2462c8c513bf 0x27342d54aad854e 0x81c523878c9933 0x23ec1dd8a65143e))) (q (q (w 0x23dc22889af00fa 0x325438e87850d32 0x26cc462878907a6 0x26be46089df0936) (w 0x14d41dd8c59170d 0x26bc4da8401081a 0x277c253849b09a2 0x23143c483d31182)) (q (w 0x316426848c59366 0x8244c449af8992 0x3256125859a936b 0x2602651c699051d) (w 0x287c4684ca5865a 0x17c47d48d18892 0x134422880270f56 0x26cc46089df0952)))) (q (q (q (w 0x20e424b8c3a9957 0x142446089df094e 0x14cc653894b118a 0x10bc65583d3128e) (w 0xeec25384a91366 0x251e46089df0936 0x251c44f88bd0899 0x23044ef84a91366)) (q (w 0x114401388bc928f 0x26cc4a383c709a2 0x22f646089df0952 0x272415983250699) (w 0x1cb40d584d11942 0x1eac45a89c508ea 0xeec1e384a9081a 0x100428489df0936))) (q (q (w 0x231446089b3117a 0x22f420687ab113e 0x23044ef84a91366 0x1eae214848c8a13) (w 0xc1245ec325073d 0x47447948c1864a 0x251e06c81f0918b 0x18744a5c2ed05a1)) (q (w 0x31f422749b38c46 0x27262948550938b 0x22f24efc9890565 0x129c31148bd86f6) (w 0xad415d88391877 0x1874176862298fb 0xb443114ca1894e 0x2302650c4a71942))))) (q (q (q (q (w 0x5744f348c18d2e 0x329e4bf850902be 0x32ae08e81190f4d 0x15642b082330429) (w 0x32be1e984d0995b 0x32544144cb192fe 0x114429383fb081e 0x474655819d195a)) (q (w 0xe5c1ca87df1962 0x1424349869907a6 0x11ec3954cb192fe 0x32ce14f829d1056) (w 0x2d4c3a581c515c1 0x134265ac44f1966 0xacc3468cb5033a 0x30a65ac3970f92))) (q (q (w 0x17ec3958589047e 0xeec29687a68b13 0x30c215805d18e6 0x1cac22685f90182) (w 0xa7c14e8cb31056 0xacc45f8a4b0526 0x67a65bc3c707aa 0x1e9c07c8cb9829e)) (q (w 0x12fc06a82f911fa 0x1d2c0888b3d0272 0x1f2418d83250cca 0x32d41ea82b3072e) (w 0x32ee284897f1046 0x67c06f814f0f4d 0x1d9c04c8111167a 0x7140df872b0e96)))) (q (q (q (w 0x16244154cbd838e 0xa4c14f829d1966 0xacc65b88bf1496 0x32ec4174589878e) (w 0xf5465e8589064e 0xe5c3e482b3196a 0x32c4411897f0a12 0x22fe0e2874a8b13)) (q (w 0x328a658c1bb10f5 0x264396829d00fa 0x1414159850912fe 0x272c41c4ca38b12) (w 0x2a1429384970956 0x82441983d3195a 0x25fc34986971946 0xe543f083970f96))) (q (q (w 0x46400585890a0a 0x37c2664ca38a12 0x464651819f1967 0x28644794ca38a12) (w 0x1cb465ac47b193a 0x32de14f829d106e 0x113c50c83d511e5 0x2cf426081389977)) (q (w 0xc6c192874d197b 0x53c3b481bb1496 0x11b41dd8c5b11e6 0xe5c3e58cb50e5a) (w 0x32ec46682b3196e 0x328c47e8509033e 0x32d64bf85890a0a 0xeec0dd846f0e59)))))) (q (q (q (q (q (w 0x28dc18d84bf1496 0x1e7443b85630cd2 0x133429f883708a6 0xacc65b814f0ed2) (w 0x23f40cf8cbb119a 0x32d4284897f1946 0x20ca43bc5890a0a 0x23cc529887707a6)) (q (w 0x14144bf850918b6 0x27f243bcca30b12 0x267c4fa49fd8382 0x3f44bf869707a6) (w 0x21dc088874d064a 0x14241cb87cb0566 0x1cb265ac5890a0a 0xa7c14e883708f6))) (q (q (w 0x32ee34b8306996f 0x8244198c9f1959 0x103c41a824b1976 0xc9465a845107f6) (w 0x47408888f30e9a 0x328c47e887701fa 0xe5c1ca87cb0fc2 0x25fc2c485050566)) (q (w 0x162628486930d32 0x26422883fb0b35 0x21de28486930d32 0x149c43b8b250e59) (w 0x23f665b868d0ac2 0x20d4205819709ed 0x162428483d311fa 0x23cc04e8c32832f)))) (q (q (q (w 0x102c27b815f02ba 0x57c4c34b258a12 0xf5c222819f130f 0x20d4284819711fa) (w 0x13da0cbc589164a 0x14241eb8441130e 0x41c47948fd8b12 0x1034221819f021a)) (q (w 0x30ce2c4850909ee 0x328e3f08cb10ed1 0x1424346816102a2 0x1d341928196996b) (w 0x21dc3968cb51866 0x20d447e85610a4e 0x16241048833164a 0x14220cbccb7040e))) (q (q (w 0xe543f04877872e 0x65c59288350496 0x82441985890a12 0x13da0cbc8770f96) (w 0x92c41a88fd8816 0xa741ca87e1051a 0x1a6403e80990e5a 0x23ca65ac5890a12)) (q (w 0x11341eb840d1216 0x142465a819f089e 0x1f2c10488330b12 0x258a65ac19710ee) (w 0x32d44c38cbb813a 0x14241048833032e 0x65e43b87cb0b12 0x2aac20589651069))))) (q (q (q (q (w 0x1da41bd81410d26 0x261c0b087e102a2 0xe824b2c5090b12 0x23e441d4cb58d1a) (w 0x300c2938833146e 0x20d420585ad164a 0xa2c41b82430496 0x11ec23784750776)) (q (w 0x32dc65a81bb0e5a 0x1f843b4837b12ca 0x142434c816102a2 0x65c43b87cb0b12) (w 0xc94619874c832f 0x23e60cb88770f96 0x67c479810d01ed 0x110c06a84c105f2))) (q (q (w 0x13dc0c28681081a 0xdd41bd876909ea 0x1a3465b88f9073a 0x23e60cb85890a12) (w 0x27402482ab0185 0x3dc00680790b96 0xbe414088f30776 0x102c20680d50982)) (q (w 0x6140c386810d06 0x1da447d84f509ee 0x1a341ce837506f6 0x23e40cb85890a12) (w 0x41c20688f292cb 0x14240cf844d021a 0x3ac09c4b258b12 0x1cb447f8cb10ed2)))) (q (q (q (w 0x2c9404c809d033a 0x259418d83250e9a 0x1f2c21b85090d1a 0x21de47c819710ee) (w 0x8fc2278b2507e1 0x1cb42fd80990186 0xa4c14f829d106e 0x65c28488f910ee)) (q (w 0x65e28483950fc2 0x25404888e911e5 0xac26848778a12 0x142447fc19d11f3) (w 0x2c9603184f692cb 0x162443b89650142 0x27644cb4877832e 0x1f8434b84a712cb))) (q (q (w 0x1d3419280fd072a 0x14241cb89990222 0x266434b896493b3 0x14241ca87e1072e) (w 0x259464f8ca092cb 0xfec2088a4d0496 0x279c19289d909f2 0x47408881190e9a)) (q (w 0x1a6443b819f01fa 0xe5c4cc85890d26 0x14241ca87e1032e 0x82434b89e290ef) (w 0x149c63e835c92cb 0xef41ec89f912ca 0x25964cc869309a6 0x82441983d90ac1))))))))) (q (q (q (q (q (q (q (q (w 0x259c4cb49d9840e 0x1da41bd8965094e 0x5040a88ca70332 0xe544cc87e110ee) (w 0x16242848693072e 0x2fdc2d24197832e 0x65c3fa48778b5a 0x25960cd8508832f)) (q (w 0x16242548b250f45 0x23e40cb850712ca 0x6744b2858909ea 0x46439f48f98a12) (w 0x278e1e9856092cb 0x26404d834d0029 0x14221a6c509013a 0xf1c02649f9833a))) (q (q (w 0xd3418d84d1027a 0x26400a8197038e 0x142404d809d03f2 0x1cfc4fc88f90566) (w 0x142447c809d0136 0x10960ae842497ef 0x142447c858917ee 0x10942c44bf793f2)) (q (w 0x10964fc850911f2 0x1e5415983250699 0x142404e809b072e 0x2fdc21280150386) (w 0x23e404d8099013a 0x3e204ec1970a12 0x1cfc59e81390936 0x26ea1a6c31b064a)))) (q (q (q (w 0x1c340fe834d037e 0x4f21a6c7950f32 0xc943a484d1004a 0x1d940df89bb0636) (w 0xd3463289990fba 0xe541cb81970a0e 0x16240cf815f02a2 0xd36284809d0566)) (q (w 0x13da212c3bd0aa1 0x277a47cc40d02be 0x1bfc3ca82090d2e 0x23e40f681f30ac2) (w 0x131c0cc84f49377 0x4444b280fd1376 0x66608e88f9023e 0x13d24ddc3cd0775))) (q (q (w 0xaec4cb89df894e 0xe5415987dd1182 0x66465389990e92 0x3f408f8111023a) (w 0x141c2c48509069a 0x242c0cf4197832e 0x142404e819702ba 0xf4c656409d8b12)) (q (w 0x66620585ac832f 0xaca1a6c2a10515 0x149c2a845898742 0x2740c885089183) (w 0x27e61508722932f 0x2fde04e81930a11 0x30ce33485630bd1 0x2740d08a4b0565))))) (q (q (q (q (w 0x316c363873e9497 0x31963a584f50952 0x10041dd83c716a5 0x31f627a849b09ee) (w 0x1e7264fc6cd0d61 0x2b823cec6690ac6 0x64c04e4ca7853e 0x12a42068794996b)) (q (w 0xe5c27a8c5b09ee 0x1f2c28287c90326 0x14244cb8397013a 0x1cb4282872a997f) (w 0x1d34282874a9983 0x31940d08ae09987 0x329a632c4e118fa 0xacc04e81a10d1a))) (q (q (w 0x1a342828ca298fb 0xc9c3ce882e9947 0x208c52584690636 0x7240e78cc11946) (w 0xa7c6328c7d1986 0xe5465f809d0d1a 0x14244cb8bf70566 0x1f2c28287c88f3b)) (q (w 0x20dc282882a9497 0x92c149828a98cb 0x100c21589f70bf2 0x27de1dd88d3089a) (w 0xc9466081cf1985 0x1a341d0839f053a 0x1424159809d0342 0xf1c4fb84bf137e)))) (q (q (q (w 0x27d410484cd09a2 0xe5462d89f3195e 0x14241cb8a4b0d32 0x157a3cec79d18ca) (w 0x64c3ce49f387a6 0x264a3cec509013a 0x283c1dd49938496 0x23ec27a849b13eb)) (q (w 0x1e764cb879d17ee 0x241a4cbc3ef09a1 0xe5c4cc831b0cd2 0x25fa483c3a30a12) (w 0x1e7404e819109ee 0x1a3448349f78a12 0x241e159809d0342 0x14d452689d9140d))) (q (q (w 0xeec204840713ce 0x126c34c8907132e 0x13d425383950fc2 0x26644bf809d0322) (w 0x1da2483c509072e 0x73c0e5874d117a 0x1f84483829d0e5a 0x26641ca81a10d1a)) (q (w 0x142404e82b3072e 0x1d2445e8764920f 0xa7439481cf0396 0x7243b248bd8342) (w 0xe84192837b0e92 0x141c3ee88bd0746 0x68434689f7120e 0xacc1cb8999072a)))))) (q (q (q (q (q (w 0x22f63ce8509013a 0x23a2483c085051d 0x142445e899982ba 0x142465a879d12fe) (w 0x297c17783468f3b 0xac2b048bd8cca 0xa7c14640298052 0x276613485aa92ff)) (q (w 0x10924f3c44710ed 0x6543ce49f78412 0x13da04ec09d0a12 0xe5c3e5419582a2) (w 0x1e762298c188a13 0x27a2503c2091065 0x29641dd49e98796 0x12b625684f49497))) (q (q (w 0x156a526cb1309e9 0xa741d04a598ae2 0x1a4c34b8b0a9627 0x306658f866897ef) (w 0x1a02632c57d0be9 0xe2433f4c7d86c6 0x2354173886d0b82 0x1874070866514be)) (q (w 0x16b2651c6290c3e 0x2ab265ac5a70856 0x2ab62e886a508be 0x1c7265fc45f15a1) (w 0x1ca2660c085011e 0x330666087810102 0x1f2a661c45f0bd9 0x1a8c5c54a07940e)))) (q (q (q (w 0x1df40d98724998b 0x17445494cc78fea 0x1e340a1876e9527 0x16f42d34cc98fd2) (w 0x333614f87f09997 0x179e2f385e908b6 0x1df2667c3f30ccd 0x1c22668c7f1011e)) (q (w 0x1e62669c011001a 0x33560098011001a 0x4c00680110dd9 0x4400988f099af) (w 0x14bc2b04cd9801a 0x3376297855a99b7 0x207266fc5c10b4d 0x1ff2670c45d08d2))) (q (q (w 0x137439c4ce38f3e 0x13743a54ce58ee6 0x29042fd4ce7905e 0x1f8427f876099d3) (w 0x33b62dc85f699d7 0x19fa677c49f0775 0x2aa40914cf18c52 0x12141dd4cf3899a)) (q (w 0x16f42d54cf588fe 0x33e60ac84f699ef 0x174c2f64cfb8822 0x12441da849299fb) (w 0x124e1dc848c8923 0x33fe2ee829f12f5 0x340615482ab19ad 0x4da30bc6170a65))))) (q (q (q (q (w 0x19bc3c14d038092 0x1a9c1d14d058f1e 0x30e661c89a09a0f 0x2cc62dc8b311385) (w 0x3232684c5710bed 0x17143414d0b8b8a 0x343413b8b509a1b 0x257c3c54d0f8b8a)) (q (w 0x1dec3d5828d0496 0x33043c085df0712 0x1a0c3be871d053a 0x32c2688c5c51a1e) (w 0x290433e86331242 0xe243bd829d1a22 0x1df41c7875b0e3a 0x254a688c5c50d06))) (q (q (w 0x11b4602867d1872 0x1a0c13b81ff1a22 0x318261cc5c51a1e 0x59a688c6a7037e) (w 0x344e27884f500ce 0x146c26e873b0a5a 0x301433e84bf0f22 0x6fc3538d110f06)) (q (w 0x120404e87850776 0x1d6c3be8c390912 0x343c3418389071e 0x19fa61cc5c508a6) (w 0x2f8a687c635070a 0x14725f1c511013a 0x25243074d119482 0x25241f689708c1f)))) (q (q (q (w 0x156c2e187890776 0x19b432285f70bf6 0x8d43c785350ef2 0x18a4319822f067e) (w 0x297c334878b0c4a 0x2f2466b857f175a 0x1e2415d860e9293 0x8bc19f855b0ef2)) (q (w 0x15fc5d686690a6a 0x18a43c786710c4a 0x1de2307c9490ef6 0x183c3228669067e) (w 0x297c2bf86290f1e 0x18d417786808c1f 0x34562dc867e9293 0x345e31a89490cc9))) (q (q (w 0xa32307c60f19ae 0x18d433e4d199982 0x347624383ba9a37 0xf6a68fc15b09e9) (w 0x34862578b450016 0xc2e297830b1945 0x1a0a691c06904b1 0x16846918d2584e2)) (q (w 0x349c1b486829a4f 0x12ac37643698b42 0x1a41b4862307b2 0xf3461643698a5e) (w 0xda62978369196a 0x2acc616c52f16bd 0xda61e6836916ba 0x335c2e088d7123d))))))) (q (q (q (q (q (q (w 0x328c30f82c51576 0x335a559c52f0c52 0x2412a8cad16d2 0x221c29785610466) (w 0xb2412c4d2786d2 0x335c694c6310c3e 0x14bc2b0823304ea 0x34ae6938369110e)) (q (w 0x349c29782031a51 0x1eee3dd86ec9a53 0x1eec00582cd1959 0x12ac31147bb8ac2) (w 0x335c1298d270f76 0x14bc2b082331a52 0x17e2696c369110e 0xd3438e4d2f9872))) (q (q (w 0xfdc3768029017e 0x162c69685d307e6 0x187c3148d2f0f1a 0x9bc13982530f76) (w 0x349c6958d2919ae 0x158411982070486 0x9ce1b488870a5e 0x4ec39d832d0605)) (q (w 0x15841038cad005a 0xb9c17586d90ef2 0x18c430f82b5058a 0x1e442c58cd707ee) (w 0x8cc55985b90b82 0x169c1b488870ac2 0xeea139c52f04e6 0x19c0b842c58aee)))) (q (q (q (w 0xc5e18b84d085d7 0x1e421a6c40b0899 0xe3c34243698cd2 0x2ace1f9858a8f77) (w 0xb52693c4dd0e75 0x34a6176861901c2 0x34ae1db83b9091d 0x34b626483ef1549)) (q (w 0x252a697c16d0899 0x133430e80d9062a 0x1e3a4a5cae9093a 0xa9c2f54d3184e6) (w 0xe4c1cb877a9a67 0x1c740e387849a6b 0x18c463d48c7918e 0x34de2df868298f7))) (q (q (w 0x34e63e9845b0f8d 0x16aa69dc9ff0775 0x10bc3414d3d8486 0x35063518cfc9a7f) (w 0x1f2a6a1c6370775 0x10bc2d54d458a42 0x6cc6a24d478852 0x3516290809c8367)) (q (w 0x1f1a6a4c14306b9 0x18e41dd4d4b811e 0x353621786810c73 0xe826a7c5d91185) (w 0x1e526a8c37b037e 0x148a6a9c107021a 0x17462a4d5583a6 0x231e4638cc698ab))))) (q (q (q (q (w 0x2f9a663c10f1aa5 0x4c4364be78902 0x1c16300870490db 0x29f2239c47318c9) (w 0x1a8c5d54a7d8a16 0x31962e88cc29757 0x33fa64bc675192d 0x143c5664cc38d3a)) (q (w 0x33fe34f8af0959b 0x27222f3c6a30bcd 0x1a7c28d49c98baa 0x276e33689da9aa7) (w 0x325a5d5c5071755 0x141459c4c978bb2 0x33162838cc49673 0x29fa653c6a5194d))) (q (q (w 0x142c4ad4a7f8bae 0x2b362e88acc92b7 0x179a67fc1c519fd 0x190c4e445e78ba6) (w 0x355e35288aa9393 0x59a59ac0271669 0x2bfa6acc0090016 0x10a420a4aff8012)) (q (w 0x35761ed84d09ab7 0x1d8a6afc45b15c5 0x2e1c2c54d618372 0x348c2d2458b8ab6) (w 0x1fc0544d238b4e 0x358e37c856c80ff 0x3596396845f1029 0x359e425856510b1)))) (q (q (q (w 0x35a6423856510a5 0x3400880130e1d 0x35b625f84cc9ad7 0x1ea6b7c3f7009d) (w 0x4c0f94d718866 0x7b26b9c00d0022 0x117c40f4d758026 0x14a43094d778e6a)) (q (w 0x1b5636086d49af3 0x2aa26bdc3f30b0d 0x56c27b4d7d894e 0x2b4e2088ad29aff) (w 0x19a26c0cc650e39 0x107c3704d8387e6 0x361e08b873a9b0b 0x1c726c4c2a118c9))) (q (q (w 0x9cc3c54d8b8542 0xcfc6b942738f1e 0x4744b24d8d8676 0x44009873e92cb) (w 0x5041b04d8f801a 0x343884d9189ee 0x31926c9c0130022 0x19dc568869b0a86)) (q (w 0x340f74d9588be 0x343d14d978026 0x1f1a6ccc0130022 0x1a0a6cdc8190412) (w 0x367e1dd8d9d8b86 0x36862ee85d9108d 0x2eba6d1c1430ecd 0x2041474baf8ae2)))))) (q (q (q (q (q (w 0x198e31486629b4b 0x19d412585d90b31 0x20541fe88228b33 0x36a633a835e9b4f) (w 0x368a4b3c67112cd 0x21440f4da38296 0x19c433687e69b57 0x36be323884a9b5b)) (q (w 0x153e10486470a9d 0x36c615d86450609 0x23ca6d9c69f0d35 0x36d60088013001a) (w 0x36de0a3814b0eb5 0x36e6285850d0f01 0x44009800d0dfd 0x334e0098cd29b77))) (q (q (w 0x1f943bd808113a5 0x8244264dbd8e46 0x92c4384dbf8fae 0x11ec2fd4dc18bb2) (w 0x37161f6885a9b87 0x14726e3c50f087d 0x94c66f4dc987da 0xc940d6839e9b97)) (q (w 0x1514111856c9b9b 0x42c08a81ee8447 0x374631a892e9b9f 0xa3a6e9c08f1029) (w 0x1a6a6eac5df011e 0x2ed41dd4dd78bba 0x280c42f87fc976b 0x177c2ec881a9bb3)))) (q (q (q (w 0x377611a82ae9bb7 0x377e35286a110ad 0x30405e8237055d 0xd0c1a28d989bc3) (w 0x379606c84cc9bc7 0x302275c67709d5 0x1c1a6f3c28104f6 0x93a6f4c6271826)) (q (w 0x15042f4405380a6 0xa2c029828e8a83 0x2a6e26c8a9a80a7 0xa2c146801b0415) (w 0xcac19086b28037 0xcae5c383ba8643 0x6e35886c90035 0x37ae1058001049d))) (q (q (w 0x16d24b1c09712c5 0x102c51945b5884e 0x37be1fd87149bdb 0x2aaa6f8c40d18b1) (w 0x10342264df38816 0x100c2d54df58126 0x101c2d54df78b76 0x37ee1fe85949bf3)) (q (w 0x1aa217ec2fd06b9 0x15d46764105820a 0x37fe35089ac9bfb 0x38062b889c30a61) (w 0xeea701c6290d01 0x1a941d14e059a6e 0x35463538d509c0f 0x3422704c1d70a41))))) (q (q (q (q (w 0xdec6a44e0b8b72 0xbf617e839e9a93 0x1662706c5d10bd5 0xf842b74e0f87fa) (w 0x325a2b7c54d0aa2 0x12242914e118b5e 0x1a544de4e1383a6 0x40c08242898512)) (q (w 0x26f631989a0820b 0x1a0a70ac52f1945 0xee45954e178b72 0x21c3574e19876e) (w 0x18bc3404e1b8116 0x17e270fc3bb1c3b 0x18bc1954e218b72 0x122457d432b8a5e))) (q (q (w 0x388e0e8852095f7 0x273a712c37512cd 0x2e0c43b49cf8102 0xecc3624e278816) (w 0x1b0c37484de8d8b 0x9bc13d85aa8dd3 0x17ec2e38bb29c53 0x120468e45c78bf2)) (q (w 0x305a2e3c5c71767 0x32e1af835b0196 0x19fa60bc0750181 0x301268ec2f305de) (w 0x9c46864e2b96da 0x38be2978b689c5b 0x330a718c48713d9 0xcaa719c6830b5e)))) (q (q (q (w 0x121c2fd432b8b7e 0x12046024e358ae6 0x34ee2bb8d3a9c6f 0x33f271cc5c10d05) (w 0x15dc3344e3b8aca 0xa7c2794e3d8682 0x38fe2c083ba89e7 0x311a5f0c2cd17c1)) (q (w 0x15141474e4197f2 0x39162d78e0e9c87 0x211a723c1db0a41 0xe7a45cc8b912aa) (w 0xa744d64955864e 0x392e1de855e9c93 0x370a726c31b131d 0x118c3714dc38aea))) (q (q (w 0xe0e36a83829c9f 0xeea36ac29d10e1 0x160c3344e51883a 0x342272ac3bb1ca7) (w 0x205272bc27f04ee 0x173440e4e598bbe 0xfdc0264e5b8bae 0x1ca422d873287ef)) (q (w 0x177440c4ce199c2 0x397272fc5df1cbb 0x17ea72ec69b150e 0x398623d857f0556) (w 0x1de2731cca710a9 0x33143f84d4b9a96 0x264425b87409ccb 0x26445048744896f)))))))) (q (q (q (q (q (q (q (w 0x392e1038e4a9413 0x19926cbc0111b2d 0x2142733c6350686 0x1692734c66f0ce6) (w 0x3e409d4bf597ea 0x39b66d0869a9cd7 0xa32737c5dd13a5 0xe040fb4e7184c6)) (q (w 0x22ac1d083350662 0xc9c4554e73853e 0x39de33988349ceb 0x39e640d866d103d) (w 0x206a558c29f1561 0x28d273dc8130ce6 0x174c40e4a35853a 0xc9c3904e7d8bbe))) (q (q (w 0xe841cf829d0e6e 0x1a42d08b6a9cff 0x1fc4042872496d7 0x3a0e1558dfc9d03) (w 0x177473e8d991032 0x3e2742c5df1bb6 0x20aa743c0d10986 0x1bea744c76f028a)) (q (w 0x8841c146fb8d52 0xe0a745c2df04c6 0x25ac3344e8d84c6 0x3a4627f8a7c9d1f) (w 0x3a4e28185010dc5 0x2e3274ac6510745 0xa141d04b8d86ea 0x1d92142c69106be)))) (q (q (q (w 0x9cc3c4487b90f6 0x14f429c86549d2f 0x3a665a887aa8cab 0x3a6e3af86410ee5) (w 0x19a2289c51309d1 0xaa460b4e9d8ae2 0x341e0da8d06982f 0x3a3618e83231d19)) (q (w 0x20b274fc6a71155 0x39a673488290cda 0x5c2750c075030d 0x2562751c0090016) (w 0x1992752c86f0a5e 0x52c3e04d439a86 0x3aa62e08b2a9d4f 0x1992755c0770305))) (q (q (w 0xe3c7504ead8c66 0x10d464382ea9d43 0x3abe078818285d7 0x3702758c0ef0269) (w 0xe340c24eb3853a 0x1a9c1424eb581de 0x26544294eb7836a 0x3ae617f8dd4932b)) (q (w 0x8246ea4ebb8746 0x3afe2ba85fa9d7b 0x2f62760c63d103d 0xe9c6e34bd9867a) (w 0x1a8473a4ec3874a 0x370e1558dc29ceb 0x2f2762c2d718e1 0x1a946354ec780da))))) (q (q (q (q (w 0xa1634582849d93 0x1c4a175c2eb030d 0x3b363c48ecb8412 0x1c6a767c66d0f1d) (w 0x1992768c1bf038e 0x20aa316c3430c5a 0x2082769c84f0ce6 0x335276ac7c7064e)) (q (w 0x1e2276bc38f071a 0x1c2a76cc7910c7e 0x3b6e008800d0026 0x23d276ec1bf0ec9) (w 0x3b7e3da8841101a 0x2fd61dd85bf17e9 0x1a6a72acbf91ca9 0x18fc6eb4ee19232))) (q (q (w 0x3b960d487629dc7 0x1d8a562c24b1589 0x19c43ec4ee789fe 0x3bae1378d969dd3) (w 0x19143844eed8472 0x31d400680110026 0x1e3c32287789ddf 0x191432187ce9de3)) (q (w 0x3bcc6d787d49de7 0x335433a8d929b5f 0x1fac33a88509deb 0x3be634d8ef79b5a) (w 0x3bee3ee86751035 0x1f943f48a1d0fd9 0x20bc32087c8943b 0x1fb433a88529dfb)))) (q (q (q (w 0x1e2c33a877a9dff 0x214c339882e9e03 0x3c1633988269e07 0x1f426c5cd8b0f19) (w 0x213a783c7c10cea 0x1dea784c7e90496 0x1fa2785c7dd011e 0x190c42349f993f2)) (q (w 0x3c3e338878e9e1b 0x1e0a788c6410e6d 0x122a789c77b0cee 0x30405d84290092) (w 0x1f0432087ec9e2b 0x1e2454587909e2f 0x3c6e20881f89e33 0x3c7633786770fd5))) (q (q (w 0x3c7e0da81af0e89 0x3c743ef86711059 0x6d40e2873a9e43 0x1d2c33b87429e47) (w 0x1f4c32088569e4b 0x1d0432387509e4f 0x1d2c33787569e53 0x1f2433b87c09e57)) (q (w 0x3cbe1c68cd89e5b 0x4c008800d0f4d 0x3cce795869a9e63 0x323a767cecf0f15) (w 0x13743f64c8f8ce6 0x3cde19d8c489e6b 0x3ce6631827516b9 0x2fa79acf350e85)))))) (q (q (q (q (q (w 0x102c43b4f3b8502 0x3cfe436891c9e7b 0x3d0642786750fd1 0x119421084b905c5) (w 0x16e469142e39596 0x1f9433a88469e87 0x23dc21585f89e8b 0x1cc0c44aed95da)) (q (w 0x1f9431f87ec9e8f 0x18f431f884a9e93 0x3d3632188589e97 0x3d3e39a863d0e6d) (w 0x3d4640f845d0e69 0x23da5fec40f17f9 0x2acc56e8b471be2 0x162c1e98bf31136))) (q (q (w 0x23c22d843c9137 0x3d2c7a6884c9be3 0x3d4e5d588549e9b 0x215a7aacf4d0d35) (w 0x3b044104f578c7a 0x3d6632188489d83 0x3d6e40c8643103d 0xf4c56e84bf1689)) (q (w 0x3d7e12b85ac9ebb 0x35d6008800d1ae9 0x204a7b0cf4d1cd9 0x1fa27b1c7dd0cee) (w 0x12fc5354f6594c2 0x1a04341863b0b92 0x33ae67587de9ecf 0xeea77ccf4d1df1)))) (q (q (q (w 0x35b431d4f6987f2 0x3dae5db870e9adb 0x150e67e85430879 0x18fc6a982e30a2d) (w 0x116c3a442e38aca 0x3dbe0a287de9edb 0x276a7b8c0310431 0x7bc2d649db8a52)) (q (w 0x1cdc35588569ee7 0x1c8c52787e89eeb 0x3de60af89de9eef 0x13a7bdc63f10a5) (w 0x3df605d80c107ea 0x35ba6d5cdab0e69 0xa046b84d6f847e 0x35c617c8e868503))) (q (q (w 0x3b5a4b2c11112c9 0x142c5914e878716 0x29fe3398a7e9647 0x25ea283c5071535) (w 0x14e46b1469d8d3a 0x16d629d85b492f7 0x2ac254dc1d50a41 0x177c51a4ab18bbe)) (q (w 0x358e0d88b12946b 0x2b1276bc1b110e5 0x1a7c32c4ac58ce6 0x3e062ef828c9eff) (w 0x3182543c50f150d 0x143c58845058a0a 0x31863388d909623 0x36526c8c6a51ce5))))) (q (q (q (q (w 0x1a7c2834d958ba2 0x1a762e7869c8a0f 0x2bca647c50b191d 0x1a945584e738c5e) (w 0x39263508e489563 0x14122e3c2a90b8d 0xe3c68645058352 0x36562858d949f07)) (q (w 0x1c6a249c3b70925 0x365a7c2c72b09fe 0x2e8c31c4f8784ea 0xa846a74f898d02) (w 0x1cd433887229f17 0x3e3e33887429f1b 0x19d43a14f918eae 0x19dc3954f938ea6))) (q (q (w 0x2045234f958e46 0x3e2e0408f8a948f 0x3c247cbc2a10e61 0x174c1474f998496) (w 0x3e7606d86229f37 0x3e7e3b58147104d 0x218c42485db1039 0x3e86519870890c7)) (q (w 0x159e2b4856711e9 0x226a2b4cce50ed1 0x2fcc4f18caf0466 0x23d6466848e9137) (w 0xb0436580030415 0x325a001c1e90d7a 0x87c00185370a76 0x36a4148826705b6)))) (q (q (q (w 0xe1258d4f158a 0x2062160c14b0bb2 0x2b2c3c445378bae 0x209a35ec78d0f22) (w 0x209a365c7e50cee 0x3c3c3bd4fa3911e 0x33543388cd29e1f 0x3e9e33887e49f4b)) (q (w 0x3ea63f086711071 0x21547d5c6710fd1 0x3ebe33887ec9f5b 0x13fc4174fb190b2) (w 0x1f8433a88349f67 0x36dc6d187829f6b 0xb0604782c09f6f 0x129c7dcc41109e1))) (q (q (w 0x215c2e7884c9f77 0x3efe2088a149f7b 0x355a7e0c11b1221 0x1c2c39f8fc3866e) (w 0x3c8c3be4fc591e2 0x1b40ef4fc79e3e 0x8627e4c0c3017e 0x70c39242318462)) (q (w 0x3f2e19b8f7e8387 0x3f363ec81c50e85 0x3f3e38585cf0dfd 0x1fe27e8c3970f11) (w 0x38ec7e84fd39516 0x145614f8515036a 0x1fca7e8c45b1645 0x18fc7994fd58ce6))))))) (q (q (q (q (q (q (w 0x3f5e7e187509e67 0x3f661e388fb0775 0x364428b84b90dc1 0x222c23084651596) (w 0x207c33788128973 0x2e2c36387f09597 0x1d1c1714b8b8fe6 0x36466ab83370e9e)) (q (w 0x18fc26e888f1715 0x2e2e3fc87d90e8a 0x364419b85ff1e65 0x3e8c3f24d919aae) (w 0x3cd44478ce69e67 0x3f5a6c8cf331b22 0x1d226c8cd910c7e 0x355c19b86c709e6))) (q (q (w 0x13ce27988189e67 0x21bc5c58f331b21 0x223a5c5c1170726 0x1fe43ec87f30c7e) (w 0x24c60e4f3390de 0x114c22d8f63183b 0x29cc7ca893519fa 0x159431f829f149e)) (q (w 0x3f5e31f8a729f47 0x114c2348c1d1f29 0x3d8a7edc653126a 0x3f5c7898fdb1be2) (w 0x37c614f84d1077a 0x1b47edcea11bc1 0x114c448809303aa 0x1dac28d845b1032)))) (q (q (q (w 0x19dc28948919672 0x133424b8c5f0fca 0x1e24413814b1122 0x3ccc6c88df10fca) (w 0xe4c5c5839710de 0x277c59087fe8a27 0x22463fc87d90c7e 0x1f7433a8b7b1035)) (q (w 0x29cc67e845b0d8e 0x2c862b2863f053e 0x13ca59cccc51031 0x1334268849b1fb2) (w 0x2e2c28988911642 0xeea279c39310de 0x3f6c23a846f1d5e 0x1e22289c06d0126))) (q (q (w 0x144c3c0845b1c76 0xe5c7e388c70eb6 0x224614f81bf036a 0x2c860d085111e66) (w 0x38ea0e1c1c30e89 0x18c78a845b0526 0x1b428984f70fe2 0x231c3be81a90ec6)) (q (w 0x14443fc83971f8e 0x6844488b210342 0x13ce1c9851109e6 0xfec20589930ff5) (w 0x1fdc3f782e309ee 0x1d1408b891085c7 0xb843ff489189ba 0xb8c33a86710ff6))))) (q (q (q (q (w 0x223c3f988911cca 0xb86478863f0fb2 0x11c7508f2f0309 0x1d41c7818085c7) (w 0x4d419c833d0026 0x6a43b180eb05c6 0x3f1c463877d0212 0x23c417081a1072e)) (q (w 0xe4c43785110ff2 0x19dc3d3410989e6 0x75409a42e18f32 0x7b418c42e381d6) (w 0x3cf477b489183e2 0x307c17049118a66 0x277c7d249939e42 0x3f040fc81fb03fa))) (q (q (w 0x3d2a4c9cfd71326 0x212a590ca73183e 0x19dc3388827095a 0x264c3f286ff1642) (w 0x424279839310de 0x6141c680128213 0x13ce07580471d42 0x114c22d8c1d0fe1)) (q (w 0x264e52787250a36 0x264c26e8b790e89 0x19c43f987fb0ffe 0x1f647e986770cea) (w 0x2c865c086209327 0x23c45bcc0d71965 0x309c6f049939326 0x1a7422985af0182)))) (q (q (q (w 0x2a9c3fc4b819c76 0x1d8c0ac87f30cee 0x1f641cb877d0352 0x1df20d4c86f1326) (w 0x5740aa8b8b9dca 0x309c44787f2984f 0x18fc4c981a911e2 0x6a643787f90fb2)) (q (w 0x264e12582b506c1 0x114c22d8a191031 0x6a44378fd718be 0x37c2613c3930212) (w 0x13747928117072e 0x1ce2659c6cb1f46 0x1cf43a3873b0972 0x45c6ab83370e9e))) (q (q (w 0x19d41a687308973 0x2fa3a3cf770e52 0xc62118ca9f0462 0x207c2d684f10c36) (w 0x1f7433a86711036 0x12e43a38231089a 0x33f418d845308b6 0xa7c2b28d57149e)) (q (w 0x57c032805900ce 0x17c6138cb302b2 0x42443783930352 0x8c449e83a08463) (w 0x309c6598159053e 0x42443783930352 0x3e447dd8f928463 0x16b477b44b9822e)))))) (q (q (q (q (q (w 0x12e426684a70a66 0x309c659823109ba 0x6a4437806700ca 0x1bfa118c3930212) (w 0x6a44378fd716f2 0x12e611883930212 0x1cfa3a3cb7905c1 0x2442613c0d7022e)) (q (w 0x21ec3ee49119642 0x59c06e80df1222 0x21ec0aa889090f7 0xcdc22d8c27072e) (w 0x15946ab8cfd0636 0x226459c487b853e 0x21ec37f8f4501be 0x1e64338870890f7))) (q (q (w 0x309c26680df094e 0x12e43a3887b09ba 0xe4c08481a90462 0x1af43128b808463) (w 0x14441cb88c70f12 0x8c40da81a1053e 0x17c02c83930352 0x5643ad44b98212)) (q (w 0x8c428a84b88d7b 0x12e61c981090352 0x2a2c37f814d0ed5 0x21bc25c8f19037e) (w 0x4240d48231036a 0x1af478944b98726 0x5543ad4515872e 0x14541cb8f130dda)))) (q (q (q (w 0x8c40df81b50972 0x4261c981090352 0x213a0d4c1d50a25 0x19dc33a882b16f6) (w 0xe4c3f4886f1516 0x2122118c1091092 0x3d9427844b9954e 0x12e43f486771056)) (q (w 0xe4c084823100ce 0x12e619b88728463 0x19c441584ad10a9 0x1c2c3f48a8b0cee) (w 0x13c42ce86828a27 0xc6410c81ff0722 0x18c41bd8a6f0636 0x55431186210ede))) (q (q (w 0x19c4415884f10aa 0x37c54586770cea 0x1c2c28980dd01ae 0x1fa43fe886f0462) (w 0x8c608488490726 0x8c40da83970f19 0x17b2084c1090ffa 0x1882118c3a30c9e)) (q (w 0x7540c04513893a 0x146c2f183a28a2b 0x1fec33687fe8bc7 0x1f6433b87f28d7b) (w 0x14c45f08ef68e8f 0x224633887dc90f7 0x1a6a488cee70fe5 0x6d43ad45e38bc6))))) (q (q (q (q (w 0x2a9e5c58a8b837e 0x2c863f881b50f01 0x1e2259cc8cd07b5 0x1fc25c0c7f9036a) (w 0x29ee3fd87f314f6 0x2e2e47881b50dd9 0x20aa613c1b50e8d 0x2f2659c7e90cee)) (q (w 0x225442b4d918092 0x1fb414f8d509be3 0x399607b81889c77 0x370439b806d0352) (w 0x14c44298b5f16d2 0x3c4008857053e 0x3dd20d4c7ed1e9a 0x21c412185ab0b5e))) (q (q (w 0x23c2a14eaf8e6e 0x387a2a1c5cf08b6 0x3abc04988671102 0x3d342e781a9081e) (w 0x150c4108e3b0ee6 0x2134400829f1be2 0xe5c3c889ef10ae 0x20041c98857053e)) (q (w 0x307c7a641a98212 0x215c0d4870f112a 0x239a0d4c109109a 0x1fb43c887170f3a) (w 0xddc2b34543905e 0x173c1d085ed06f2 0x19dc1c987ec8acf 0xe4c5bd8efe8f3b)))) (q (q (q (w 0x20ba44ac79d105e 0x2eac410479d8f3a 0xe4c2568fb09be3 0x42444a870f0f3a) (w 0x150c6f841a98352 0x6a41c9805f072e 0x159a256c10910ae 0x20443de8a1908a6)) (q (w 0x159a2a1c7ed108a 0xa7c2a1882108b6 0x1fb442288110f7a 0x20bc25684fb09fa) (w 0x20040d48393109a 0x215a256c10910ae 0x5643b9837b18d6 0x20041c987ed095a))) (q (q (w 0x1c3a256c1a90212 0x6a408484ad16f2 0x6d41cb87908353 0x42608488010352) (w 0x6a625783b71ab9 0x12b63fc85d50ff5 0x1c422a1c0691819 0x13322b3c6ff0baa)) (q (w 0x103c46f41a98352 0x3d542ee85df1032 0x1e7608485331ec2 0x2bbc44aca750775) (w 0xb0440c88df9342 0x211c17d83971db2 0x3d2431f8b5f15df 0xe4c0848c0d9cda)))))))))) (q (q (q (q (q (q (w 0x3576298879d0bfe 0x375e7a48dd70fc9 0x1e240a58a491d6d 0xe5c34d85dd0ff2) (w 0x35746eb81090b72 0x234c44a4dd78726 0x18545cc84c91be3 0x1dac3178bd31e86)) (q (w 0x37c270fc4ff1386 0x1334268849d169e 0x145c43c8b4f822e 0x375c31f85b91c3e) (w 0x35743ce83930a22 0x17fc606479d8212 0xe4c08485311ec2 0x357671689b0981b))) (q (q (w 0xe4c2998dd79e86 0x26c26f8c109181a 0x307c70fc1f303de 0x1e740848c0d1be2) (w 0x303677188268f3b 0xe4c78e479d8f3a 0x38b670b89349be3 0x254c119823d0631)) (q (w 0x1d1a71dc5b919da 0x2a7c71d496d92da 0x3abe08b8a9f8632 0xcdc7a18f250c2e) (w 0x270c1cf838f0636 0x38b41ba896d19d6 0x24d433b87470a22 0x2d3c79a496d8212)))) (q (q (q (w 0xe4c49a85b912da 0x1e7408486771be2 0x2d3e1c98f2092db 0x37c64d882711e85) (w 0x3c9430b831b1d5d 0x37c467f89c3073e 0x24d43f98e2d06ea 0x1e744b683930212)) (q (w 0x1e764ed87fa8c2f 0xba24b6c49b1341 0x375c73642e985da 0xe4c7a685330212) (w 0x1fe43ce87fe85db 0x14de29b88468f3b 0xbb630b89df05d9 0x38b63a9866d0ead))) (q (q (w 0x3abe425866d108d 0x4241c98dd71ded 0xfe2176c53305da 0x185a025c5810096) (w 0x206a176c2ed13be 0x14de29b85d50bb6 0x16063c485d50f15 0x185e6d083931df1)) (q (w 0x185a75bc2ef0721 0x42429983931bae 0xe4c49a8e6c8c2f 0x3d2431f8aee9cdb) (w 0x17fc0848b5f1cda 0x185c49a8c0d0a62 0x37c3114aef8726 0x28e40f84c0d81ba))))) (q (q (q (q (w 0x30342538c3b1473 0xbb430b853115de 0x39b6221841495df 0x387c033806511b5) (w 0x3b96577810905da 0x38ec11a8c891ae5 0x30343108631153e 0x3b9406e80d701be)) (q (w 0x185c57782ed0212 0x71c0e2871885db 0x2a7e6138f128c2f 0x3072577cb811dc6) (w 0xe5c5774c2788f6 0x1c32577c39305da 0x375c3ce470d837e 0x2e042ee863f0a66))) (q (q (w 0xbb45778393072e 0x276c3c5479d8212 0x1e740da878f1bae 0x18fc08485330726) (w 0x2bbc1cb8b810bba 0x1e7657789df05da 0x1e740ac81551715 0xbb45778397154e)) (q (w 0x1d8c0de872482ab 0x11ec6fa41bd9da2 0x1e761fd8dc685db 0x276e53483910d01) (w 0x1a0a577ce410139 0x37d604e83bb156a 0x5e41c983971ab1 0x126c1e785211bea)))) (q (q (q (w 0x27409084cd09a2 0xe4c1cb8ea29c77 0x1ecc27b4e3b9c76 0x134424d83cf0776) (w 0x38ec04e8121099a 0x1e0c28788129c77 0x3a8e1cb8db99b72 0x38ec09084d107aa)) (q (w 0x21dc1eb85329c77 0x3b46004840b134e 0x5b2771c1790d01 0x316a772c46b1ce6) (w 0x126c5ca4ee78242 0x1cea5cacaa909a2 0x206277cc78d1f86 0x207278ac7890a1e))) (q (q (w 0x96278cc78d0a1e 0x17e4797c5ab1c52 0x209c28687889e67 0x20ac285881c9e87) (w 0x142e285872a9e97 0x3d56376850f0f45 0x3d862538aa10c45 0x14c460f8fb903e5)) (q (w 0x3d8671d84a71ec2 0x3d96376850d0f4d 0x3dd6415850d0f19 0x20a43ef8f8b0e55) (w 0x18bc2894f778a1a 0x36e418a8c470a27 0x3e2e7b0811f013a 0x28da7d1c063089d)))))) (q (q (q (q (w 0x362c6a74fbb8c56 0x3dd47bb878b0ef6 0x3f4e28e809c9eef 0xe4c03e80931eed) (w 0x12741dd8405089a 0x283c71d8c1f1eca 0x303c2668f611f16 0x3d847c58c1f1eca)) (q (w 0x2d540b64f779c76 0x133455b809c9faf 0x14c420785430b56 0x38ec60f8f651eee) (w 0x3d847c58fd7141e 0x3d847518397013a 0x1cfc0d68fc4956f 0xacc71d870f022e))) (q (q (w 0x14840eb83909d47 0x35b41c9834f0d02 0x1bb455b8ea30632 0x7ec0f881fd03da) (w 0x390471d809d03f2 0x3f0404e8e3b1eaa 0x283c67784cc869f 0x3d9408d889719df)) (q (w 0x38ec04e834f1b72 0x225e50284f0869f 0x34ba502c16d0936 0x24dc27b849b00be) (w 0x3d9a697c09d081a 0x2ccc2e5820304fe 0x2e846b6ca6b0936 0x3d1a5d0c09d0a3a)))) (q (q (w 0x3dc0088159071e 0x3c5e08bd503ba 0x13dc0ac81dc9c83 0x39041f98b2b0812) (w 0x2fe428e852119ea 0x34bc04e81171742 0x2cca5d0cab7069e 0x35b604e8d6d156a)) (q (w 0x2e8428e8b3909a1 0xd3c71d809d1a5e 0x2e8620484f09673 0x206a697c50f103d) (w 0x1e3a751c78b0a1e 0x126c5524d2f9a5e 0x1e8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,18943730269941452245670600161051754510),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,18278953995426495997129022812151152674),(14,6612365147947322050992098935160904),(15,70427603630808318149271692),(20,127008760782983),(37,596751179678757247349001887889),(41,90069032322399539177029670),(63,24181431194046605044023303),(78,1835103),(101,20273039378020927273554197639621591080),(103,64079857652130375701569672),(118,64383048328715367900954771),(130,117570471175457090184601610),(132,614090803521052000414520320094),(170,614087779472288341232139903070),(181,981886983952629915),(182,123709286916303),(186,9135411188751258165245873797788206449078548275226),(187,6715331001493094449206),(202,120410080534685),(203,1040455772629549190),(204,1058470171944542378),(212,73148498570856949995421830),(217,6715335448459684864017),(222,85771571437601),(225,684626314707599393),(245,194621209395299),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(258,194621209362531),(261,10847144912192706764806),(266,100066833784966),(267,126456052383911),(268,126455112851590),(269,126456052375686),(273,13282196230454150496295),(278,1044962120431968425),(280,2596448046726633469427593897181216),(295,10994736881380184383498),(300,102266125508746),(301,128655344107691),(302,128654404575370),(308,94015626543118),(313,1040418382992457758),(318,61661120465599488792330378),(320,130302598029450),(322,4095469951328608059418),(324,4243251068951186563121),(344,16107577488),(345,778304),(352,282282671486287056044932120607),(353,11289920815357093109778),(354,1121524415823773900),(360,837769598330101906),(361,1089971177462849682),(362,1089973376486105234),(368,8043618165941666365563),(369,55616380669045303061651592),(372,1482931),(373,39216647955993635042601702099306913932),(374,1085487920612253835),(382,2596450522604940927565540666638362),(389,9187577560622870356153),(391,136904768807138),(393,1121530459916132503),(395,13289054375),(400,123617129618052973334986786),(405,9039999101135031689382),(421,136351858475160),(422,1058466322915647630),(423,8855473083910798262367),(436,1044936279223894046),(437,6973675491067398676618),(449,247606446115881701997610811420),(473,14794739153262386675778),(481,1058460275534569670),(482,1468229558448218118),(504,109412682498185),(507,1049431081818857606),(511,12175328519691929477130),(530,7342335626572483805222),(569,1121528814205788361),(584,1080987069898670224),(585,1008923428546789520),(593,120410818691219),(598,128658296397888),(603,1116992773347090489),(604,4722911454160832634897),(629,3468402267055859392538),(633,48362825755862776908226697),(642,4722803382066648178717),(643,544988886527975456),(644,123155973406774),(645,981863889979957264),(649,16309199026),(650,56825306493165181198278796),(661,136355885244595),(662,14295441555),(664,15705358563),(665,16242229475),(666,16242262243),(667,128658297176175),(672,316948619769650501590033653808),(673,114363102224523),(679,495453140528185399),(691,8634112134683976319087),(692,9150593952648576835612),(693,2271889873848535090615370251567138),(694,13282196222757367775272),(695,7301964598591474088643648282755110),(701,1040442028130115750),(704,1053968767246000158),(708,576512983132667936),(709,9150666051479267508390),(716,59380809154619),(730,32947139713123221101887532),(731,1639371844329504812),(739,1121528812594897041),(753,21270122678718304475098229727021170720),(755,927803652893900897),(775,1121528809910419486),(779,684626314707607585),(787,1675403390463148084),(790,136905506594969),(796,134703866249397),(804,14352107386729908715574),(809,2454451369739769748374696365522976),(810,576527280676577368),(817,136905507012792),(828,14905523216990761336890),(846,544997684567400496),(852,14351864145614343323654),(853,38689795687284131097870353),(854,2312442300355490579888528234397714),(855,14942159955973048975366),(856,14315123789751604543522),(857,15089887040847405711394),(858,3318025),(861,3318037),(862,133056611442752),(863,14647165183078376472610),(864,14794739135668052885538),(865,14499591248083033849922),(866,19940833825797732897531590244947214390),(867,120410416038027),(868,3186983),(869,1035947773545898086),(870,3186987),(872,3186995),(873,14315123807345938333762),(874,495431695957483537),(875,80273610948675),(876,1116992773750186014),(877,14905509708941195264054),(878,14647165200672710262850),(879,15053083661530871676982),(880,14942313105852063088706),(881,15052993570294320398402),(882,3187015),(883,3318091),(884,297135835857880420980431011864),(886,711649014735487006),(887,3187043),(888,3252579),(891,3252585),(892,13318999609771288756258),(893,13466420430076284846086),(895,1035908187906162790),(898,1819521877275213875),(900,1089951383434608754),(901,1080944184179867760),(902,47153494035810483368894497),(903,1116972981198831736),(904,1053922586415644778),(905,544971292731129894),(906,508960089509019662),(907,414381198463688735),(911,648584874378977360),(927,684627416971264024),(931,119859250683968),(942,62126769389606),(955,1090000867430719627),(970,819735405792378934),(972,837749804301860922),(974,7489873533320495882254),(975,4464621029226963206169),(977,927821796849270862),(979,981864992377716826),(981,8265082710607321956496),(983,15839437011),(985,15101173963),(987,114363101438023),(989,134156257697949),(991,837771247530205330),(1069,16309248198),(1070,1639370194860736556),(1071,9664602161),(1072,508960089509019718),(1073,131956832059503),(1074,531485236149411875),(1075,113813011112078),(1076,1720391),(1077,936862535436583047),(1078,98968060395688),(1079,16108011631),(1080,495422350108647441),(1081,576496490189684753),(1082,4353927053985891008567),(1083,1058470170803519626),(1084,9150621011629736509529),(1085,70730646936120298371702907),(1086,9150666047626010296409),(1087,770202407363797126),(1088,1058459725644046478),(1089,4722875425365424341009),(1090,38689795484593006445797393),(1091,1094503917638443206),(1092,4722911454161906434073),(1093,4722803380417380745247),(1094,436897547735801887),(1095,4722897968105123438651),(1096,927843786075037774),(1097,8855148803293056737310),(1098,9150670554528199868616),(1099,120410617815247),(1100,129207314825423),(1101,9150675063626660593871),(1102,4722911482203211235383),(1103,13960339591),(1104,8596714223584733085734),(1105,116562259992721),(1106,954876934080757899),(1107,495452587550965802),(1108,269902968788123804504984715298),(1109,576522879072927776),(1110,8855419025868775497821),(1111,8855139778499468304443),(1112,539789009958162612968028045344),(1113,954876934013632657),(1114,13288808583),(1115,119859250684011),(1116,131957100691567),(1117,136354878374007),(1118,1121530460318908568),(1119,8043465016613079097377),(1120,8375353294700218466342),(1121,495454786842656782),(1122,8264857500385557954656),(1123,123155906691105),(1124,1094477525801844870),(1125,508967235394813990),(1126,14027399318),(1127,36574359983911165934223398),(1128,1085484072322023622),(1129,8892366588004559020166),(1130,837771247731761298),(1131,16375980203),(1132,132506923630800),(1133,132506923385002),(1134,136905506832562),(1135,74962293200719308109021391),(1136,103914385440826),(1137,123155906568222),(1138,123155503915032),(1139,4722803382616404000799),(1140,14698102931),(1141,123157785616442),(1142,123159933100122),(1143,707150362641645626),(1144,80273610948672),(1145,1008886590141939808),(1146,8855378520966094307472),(1147,127007553347786),(1148,120410416078987),(1149,120410416455834),(1150,129207314800794),(1151,10671480967),(1152,16710967353),(1153,8080610766820489085070),(1154,1117005969500332110),(1155,495439392941588497),(1156,1117015865104793657),(1157,120406859243667),(1158,16712097976),(1159,945841144033525824),(1160,981870487184056384),(1161,716152614697943104),(1162,132506722107597),(1163,136355683164224),(1164,136351656632384),(1165,1117015865104982112),(1166,136905506963634),(1167,1094504467595583658),(1168,136350046101534),(1169,1121531013564801249),(1170,136905372737720),(1171,127007553347726),(1172,16712098024),(1173,16644055153),(1174,132504909906065),(1175,16644833409),(1176,914317595439652998),(1177,7674777888648294695046),(1178,128657491705979),(1179,120410617798795),(1180,1080992564033478686),(1181,1035941174596984862),(1182,8486340029205837258813),(1183,8929061886975671803965),(1184,13825335360),(1185,1117012564959494239),(1186,1117005967889727583),(1187,98416425255046),(1188,16711622837),(1189,133605831123130),(1190,116560246309013),(1191,14295416979),(1192,132505111175335),(1193,9150670557827942449320),(1194,4722911454162711928864),(1195,8486340030308973068315),(1196,16108044399),(1197,576525630670856271),(1198,128657893744736),(1199,15772237997),(1200,1080987070167130256),(1201,1040445877024596103),(1202,87421308977176),(1203,517946946456313882),(1204,136351858475181),(1205,101716705247376),(1206,1085487920881213647),(1207,1035947773277192231),(1208,7305460157222493249634),(1209,544999333096251417),(1210,7674750867052342616200),(1211,97314161377294),(1212,4722875450107926159377),(1213,297137347494716228791800496162),(1214,495454786842574862),(1215,508967235394813966),(1216,4353683833213707083801),(1217,936862532081139847),(1218,7711315545692685828144),(1219,8265127720761850642528),(1220,4353724365610353369110),(1221,806209208243904534),(1222,851250702679736352),(1223,797207507151290400),(1224,1116976274834137143),(1225,806211410689744922),(1226,1117021362931564587),(1227,15638012054),(1228,14698143891),(1229,16175079631),(1230,120410617634975),(1231,531481384637095958),(1232,132505379938511),(1233,495452587550916622),(1234,129207784136843),(1235,1058466322848465038),(1236,72846488503903778604712080),(1237,129207784038539),(1238,4722911454162376327200),(1239,13288923274),(1240,132506923581610),(1241,8966135548799832473746),(1242,4353895507894892437526),(1243,1933429),(1244,4722659249284775673885),(1245,127007821758663),(1246,1121531013564604623),(1247,1998909),(1248,576525078096183328),(1249,16376537323),(1250,70730204160228680669446282),(1251,711635265403674654),(1252,517972787932479526),(1253,36876591447815424003498039),(1254,8744333213820420489264),(1255,508967233851219985),(1256,120410080764051),(1257,495452587550965774),(1258,4353683833214512390169),(1259,4464643520833666670617),(1260,8707921659761397202958),(1261,134152902312092),(1262,120410617634963),(1263,16309248154),(1264,1933493),(1265,127008761307302),(1266,35667554925223303646330935),(1267,71032730763035317487394954),(1268,1085481323139809415),(1269,1540205),(1270,1085497268072218825),(1271,851250702679670816),(1272,4464539943540130840593),(1273,127558852665510),(1274,116562125750422),(1275,7342335626572483805239),(1276,1080966174814453809),(1277,1058466323049865370),(1278,4169392038360845066257),(1279,16711852220),(1280,7416487435123968778406),(1281,131951059542065),(1282,123709756678351),(1283,1035951071812124711),(1284,136349642858551),(1285,1040445877025054862),(1286,680108418610380838),(1287,13893181590),(1288,123708951322774),(1289,1368199),(1290,133605361270938),(1291,127007486197902),(1292,114363102093451),(1293,986402681496617099),(1294,5030631862444568640833098671931448),(1295,132505044336841),(1296,14094131347),(1297,13959430208),(1298,833265998635532440),(1299,9150670557827942711496),(1300,123709286867094),(1301,1013430326843236502),(1302,851282596235452572),(1303,102261762555947),(1304,115462613680263),(1305,14698496147),(1306,43435071717393),(1307,1121530463741853896),(1308,8080619758623225168006),(1309,15100797079),(1310,1085491219147604166),(1311,1117012568180719711),(1312,132506252378321),(1313,981897980679020598),(1314,981897978665754648),(1315,508967233582784529),(1316,1933373),(1317,1094495119666118810),(1318,120410818969754),(1319,4169401061505165950993),(1320,932353984919879819),(1321,7637843847213575487627),(1322,16309248150),(1323,129207314784410),(1324,1121528813870399654),(1325,1058466322915647686),(1326,136905573867689),(1327,16712106153),(1328,1080979917300957243),(1329,16309248202),(1330,127007620407462),(1331,1099011915513651410),(1332,1999021),(1333,1053962723422486732),(1334,16376537293),(1335,544971293066723360),(1336,1080987619922919581),(1337,4501537040870950027329),(1338,9150670554527931408584),(1339,109413823348873),(1340,1121528813870252208),(1341,579421832443335015148236046362),(1342,3948017612972643049501),(1343,481939042305957930),(1344,120410281820299),(1345,7785453852792479875210),(1346,127007687565462),(1347,576527830432210975),(1348,900821639964467334),(1349,711654509541597217),(1350,129207784661197),(1351,129207784562893),(1352,936862535235395729),(1353,508966138500882511),(1354,33249039131134402605752334),(1355,33249039131134402605867025),(1356,1085494518957400233),(1357,123705595469969),(1358,75264634813603872468910150),(1359,8043618172537729196065),(1360,14094360755),(1361,1121530463809020113),(1362,126457931743432),(1363,86871888371745),(1364,1720455),(1365,114363102478471),(1366,508963937799643153),(1367,1085491219147604103),(1368,508966138030972993),(1369,1117024664621293736),(1370,15906644173),(1371,1094506666282901599),(1372,136904701657257),(1373,1121523315976364201),(1374,4501415414540529909791),(1375,136905574195431),(1376,16712098028),(1377,129207314825421),(1378,481935191867539487),(1379,62870046267194771252543623),(1380,4722659249834531463193),(1381,1089990970416521294),(1382,508950193568473105),(1383,1085497266528428203),(1384,4058644027621698166801),(1385,1058466323049701515),(1386,3468402267055859392541),(1387,133604958249113),(1388,8707921672962785788108),(1389,16309387477),(1390,15503868111),(1391,1121528814205984976),(1392,4722659247085215547417),(1393,4722803380417381130272),(1394,4501442453732627988506),(1395,136905506963666),(1396,133605831123122),(1397,4722915986902551871567),(1398,72846414748459278496555184),(1399,1121528264047321183),(1400,4722911454162711740441),(1401,134156526633164),(1402,120410617421983),(1403,1121529914053157077),(1404,133606166667471),(1405,132506251927697),(1406,72846488431803294284185632),(1407,981886983818403975),(1408,4722897968105995878459),(1409,133605361328333),(1410,1062916036875452448),(1411,120410617815245),(1412,127007687368839),(1413,36876591452328371157786706),(1414,4722911481653858386011),(1415,8375371313497647243346),(1416,4722915986902954401823),(1417,576496490458120209),(1418,35667554695511681882382361),(1419,7859263305294750810144),(1420,16376094877),(1421,8892389113699881304268),(1422,36876480744838482845556810),(1423,833236304170188832),(1424,927828391167115297),(1425,481935193277063238),(1426,120406859178123),(1427,75263491534315960876269600),(1428,136905573720215),(1429,1121528264315732168),(1430,16712040661),(1431,679959),(1432,16175161525),(1433,136355684122836),(1434,14094033031),(1435,7383099186952775381948749146832939),(1436,72544183289052569653198943),(1437,302092130261716851470801526863),(1438,14094164121),(1439,8375371313497579864114),(1440,15839142061),(1441,132506990543021),(1442,133055538430150),(1443,133056410894537),(1444,132506655146185),(1445,136904701657289),(1446,15503794326),(1447,133055538192507),(1448,132506990485680),(1449,13288857753),(1450,16309198998),(1451,127008761110663),(1452,15503401095),(1453,132507057684680),(1454,1094504467595583690),(1455,16309305557),(1456,1044962120432017577),(1457,13289054361),(1458,127558852616358),(1459,133605830860978),(1460,133605830877365),(1461,130305953980587),(1462,1085496717980950733),(1463,62871706699349633019265160),(1464,4501501008774590865485),(1465,103916332474506),(1466,6936696433977169420427),(1467,1094495119531548811),(1468,1269907),(1469,129207314366603),(1470,129207314636939),(1471,70124486732194071539032209),(1472,1035914782559707169),(1473,1058470171944501387),(1474,129207784661131),(1475,127008761258150),(1476,15839223963),(1477,5829828728713110102049),(1478,851282042989060128),(1479,128656484958379),(1480,130307833028779),(1481,15503376519),(1482,120410214678663),(1483,116561924006023),(1484,132506923450569),(1485,37178822911735624655888406),(1486,133605830910133),(1487,133055538405577),(1488,120410617782411),(1489,136355684163789),(1490,33249408066022474269712398),(1491,8855085744100032839712),(1492,15503450247),(1493,508960090381475872),(1494,136905372819625),(1495,9187564043226314096808),(1496,1085496718383489169),(1497,132505379938449),(1498,9187519004480322003148),(1499,15503646855),(1500,8892389116998885998797),(1501,133605360902291),(1502,14698127507),(1503,136905372786914),(1504,136904768413877),(1505,15839223981),(1506,15772115117),(1507,16376094901),(1508,16711639221),(1509,129207314784443),(1510,6752233497389591355536),(1511,136905506611381),(1512,136903493345461),(1513,15772000413),(1514,136904768413865),(1515,136904701305001),(1516,6752269527285920612497),(1517,1085496718383653076),(1518,13758857389),(1519,1121523866068074649),(1520,1094498968963309715),(1521,436899747295928345),(1522,8892393620597372199057),(1523,1085495067303846033),(1524,130306826453197),(1525,134156593365165),(1526,1121529914053001416),(1527,9187573055922657452232),(1528,15638208713),(1529,127558852821199),(1530,1058470171474780360),(1531,4280162597888548659282),(1532,136905305669845),(1533,1121528264047296712),(1534,1058459725174284427),(1535,134704336044232),(1536,136905641001160),(1537,1103511116020621519),(1538,136905037021384),(1539,1117025764267163848),(1540,132506923475155),(1541,133055538389193),(1542,133605830647955),(1543,1058470171206344843),(1544,1090003616747274442),(1545,123616834470152191827386402),(1546,132506923630673),(1547,72845455256526777952116878),(1548,9187523454194013306912),(1549,133605361311883),(1550,1058460275534078091),(1551,16308953235),(1552,127007486042265),(1553,16308682899),(1554,1085495067505270953),(1555,1085496716705276043),(1556,1099010816068944045),(1557,851282596369686674),(1558,133606435250389),(1559,132506923376816),(1560,1121528813870399695),(1561,75262421249352673333706800),(1562,1044962120432017543),(1563,15503843475),(1564,1085482420772519966),(1565,133605831172274),(1566,9039454100151123722290),(1567,136904768299161),(1568,136904701190297),(1569,130306356682952),(1570,5903674262249538740366),(1571,15101231311),(1572,16711614645),(1573,16711647413),(1574,1121528814272839868),(1575,136905372532924),(1576,136905372737745),(1577,680108418677530674),(1578,111611974123661),(1579,74962367014719950362837190),(1580,116009685147786),(1581,13892763783),(1582,1053942376617959478),(1583,299615645720186736862145552416),(1584,8080583694635390877738),(1585,1094503917571096746),(1586,4722875446807444717585),(1587,4722875425365692776465),(1588,495439392941621279),(1589,576522879072960544),(1590,14315123796898967068706),(1591,4722659249284574347289),(1592,14905419607257672720418),(1593,136902553567369),(1594,819754099772031030),(1595,927841586246377526),(1596,1062919885166084128),(1597,16308936861),(1598,16376094899),(1599,123708950970513),(1600,842261101785809043),(1601,4501537039220810170433),(1602,62871485144761566481203340),(1603,846764701413171340),(1604,1450157),(1605,1121529913046163637),(1606,1085497266528559277),(1607,481935743771074586),(1608,14698111123),(1609,14698586314),(1610,4501501008774590709819),(1611,59380809351227),(1612,581892875490488775919251619888),(1613,91816603287566),(1614,114363102011527),(1615,11031603344631304355874),(1616,8966135553747634798738),(1617,1121529913650462902),(1618,4464643520832861364249),(1619,508942495712018457),(1620,1103514961828012178),(1621,981872140075745370),(1622,1040455772025569414),(1623,15503843478),(1624,4722659249284238778385),(1625,1080983769819603056),(1626,129207784546474),(1627,8265082711149896015921),(1628,5903674262249538699403),(1629,1040445877024710791),(1630,7859141725703306944662),(1631,4169459600052776591377),(1632,113260302041103),(1633,544997684567400513),(1634,508960090113040416),(1635,716156463526002742),(1636,8855274911783164182555),(1637,1085496717980573866),(1638,113257281601585),(1639,1121530461661241528),(1640,113260301385743),(1641,1089970077414260850),(1642,837768498281513018),(1643,810742502202261534),(1644,98967590600768),(1645,1094503917571063974),(1646,1094503917638443174),(1647,129207784284330),(1648,1080977169931051089),(1649,72540013752867680422395929),(1650,9150287705671201398812),(1651,9150566928848098377817),(1652,1085495068646342832),(1653,8265123232005697019962),(1654,132506923630768),(1655,113813144912019),(1656,136905507045564),(1657,945855987910377618),(1658,123709286916241),(1659,1085496716369961130),(1660,120410080518283),(1661,129207314391179),(1662,576522881690370096),(1663,544988885588344857),(1664,8892141388778314014750),(1665,7416311777694326096017),(1666,1089990967195295774),(1667,436884901741330463),(1668,1121528814205984944),(1669,132505111339181),(1670,16174776493),(1671,136905036882101),(1672,16175079636),(1673,8080619762471717273746),(1674,134156593750204),(1675,2039989),(1676,7600770206281679372330),(1677,16712040629),(1678,15839207605),(1679,120410617634973),(1680,73148498570860252624437448),(1681,1062978719843827884),(1682,15839109291),(1683,5829855740962542395422),(1684,134704335896755),(1685,1080981022584717456),(1686,128108541395150),(1687,1089984370125455455),(1688,1058472916629209118),(1689,38689795687284129957158929),(1690,12281397278),(1691,15772262588),(1692,8855364996965891448886),(1693,1121524415823708348),(1694,129758144315435),(1695,14027432124),(1696,508963939007725616),(1697,1121508470824566965),(1698,1310815),(1699,129206643695786),(1700,4501298320399858393117),(1701,927841589400092687),(1702,1067468024075223221),(1703,58827831902222),(1704,436884901942657053),(1705,4464548966684519170080),(1706,123709018071185),(1707,62126769504288),(1708,837756402579759239),(1709,981899631557959818),(1710,132506923581613),(1711,4722875442959758254112),(1712,702614872478982169),(1713,576496490458112017),(1714,8265069165717538734161),(1715,9150675058121249792105),(1716,9150639029324163661929),(1717,1116991675178483832),(1718,614091408353126419519176818783),(1719,128103306305670),(1720,134700644655253),(1721,124806650757288),(1722,98967590600871),(1723,8929151952371149840465),(1724,36876591447820373215297586),(1725,1080992019110305960),(1726,16309248135),(1727,120410080764061),(1728,391232578466561740325857394718),(1729,136903225057464),(1730,122407429003676895716900930),(1731,824245603361079320),(1732,576522881690361873),(1733,1080950781651591198),(1734,1121521114201645228),(1735,810742502202212376),(1736,62871558931738411075223692),(1737,1053941280395296874),(1738,2596428234849489828522301130530833),(1739,98967590625448),(1740,927840490828922958),(1741,1035941176207327271),(1742,16174915772),(1743,132505379864764),(1744,15705358447),(1745,981870484633411611),(1746,495422349840211985),(1747,8265123242997524987979),(1748,481918149437243418),(1749,1089984369185931279),(1750,128655343706227),(1751,133056343490679),(1752,517946396499173398),(1753,4501550554418611232862),(1754,1008905284121591904),(1755,711654509138894875),(1756,119860593147999),(1757,1035926881885814886),(1758,569508638951706712825812934704),(1759,1117019163639873575),(1760,481917598943141905),(1761,1085494517682217105),(1762,133605361328329),(1763,4058639521273291726862),(1764,15101141191),(1765,129207784399021),(1766,4722659249834464370713),(1767,94018513068170),(1768,134705208270977),(1769,1008919572671356943),(1770,43433930833951),(1771,132506923581626),(1772,16107307057),(1773,15705161839),(1774,131953811923116),(1775,136355549028417),(1776,72543223797119520225738892),(1777,9187406391946964574286),(1778,14094327955),(1779,8744693534779314937998),(1780,2373324208112046637570627813646370),(1781,49519706133885707933737775932218081319),(1782,129207314800787),(1783,914292853273387022),(1784,1085496717980704954),(1785,1058466322915647623),(1786,116561655857247),(1787,1085496716705767594),(1788,1062978719374221482),(1789,36876296268389996135407695),(1790,1085496718316142761),(1791,544971292731113504),(1792,1121530463808987363),(1793,16712097980),(1794,129206844981436),(1795,508942495779258400),(1796,15100780697),(1797,1121528814138876080),(1798,4722875449006535335984),(1799,486447589735653435),(1800,130299309342779),(1801,132506251944081),(1802,1121529913650503862),(1803,16175161532),(1804,136905305702613),(1805,14942159955973921456143),(1806,16309199036),(1807,1085496712611577990),(1808,132506923434160),(1809,15100797081),(1810,851243555451494426),(1811,1058470171944542394),(1812,129206173704365),(1813,75264524664632913973436616),(1814,1089999762885664792),(1815,1094503917570941109),(1816,1085497268072161425),(1817,846743257983279169),(1818,1085494517279621265),(1819,9187564045973952462993),(1820,15772123309),(1821,12282028127),(1822,1121523314298642585),(1823,1085495617529675945),(1824,41376927430115370759338983654922780811),(1825,4390820543233157103630),(1826,1067411941666447419),(1827,15100747921),(1828,544971292730982417),(1829,127558851551271),(1830,833263246433067040),(1831,1010189298781407367250458460177),(1832,14228717645),(1833,136902688047273),(1834,9187559539075454533801),(1835,1121528813870096557),(1836,123159127646304),(1837,131955220668523),(1838,8486430085806564491358),(1839,15436726383),(1840,1121528812259319953),(1841,73148867037286540993888281),(1842,524943402812058140477972693132),(1843,16711590041),(1844,133056612221051),(1845,524942193886234021699280584840),(1846,8043721780623295242378),(1847,56628540211214),(1848,495429497336995854),(1849,1094506666551582924),(1850,544997681681326112),(1851,1053965466362183771),(1852,1089999766509543502),(1853,1053962173397557326),(1854,16107815023),(1855,74960116079538558556667936),(1856,113259361861647),(1857,1085496718316085393),(1858,927840490828734575),(1859,103915124400186),(1860,8855419025868774957083),(1861,247606446115904219445924741148),(1862,2028401911008532970001525452849180),(1863,1121523862443753616),(1864,3948040130970779901981),(1865,123314123386407213708361757),(1866,38690090875711259589083168),(1867,711631420401696798),(1868,596758433823993266230007300240),(1869,1116992773615968284),(1870,136905372786872),(1871,508960088569348128),(1872,779210707002671249),(1873,1053955573106425951),(1874,133606770761839),(1875,6863008500583537827867),(1876,9187559542923745362093),(1877,7563885732483294199953),(1878,16711852216),(1879,1089999768120156262),(1880,55617266144289887205113992),(1881,481920898216222737),(1882,815239504021635225),(1883,851282596570955932),(1884,4390680905253208326175),(1885,316948618515069213453802799135),(1886,463914196019839007),(1887,1085494517749383337),(1888,1117025762320244814),(1889,495439394216599566),(1890,14905784418069815631906),(1891,62870046285209169762017416),(1892,62126769537056),(1893,544992184123187250),(1894,69519064343939762495045662),(1895,1089999763288317982),(1896,73148683042801838890008711),(1897,1080992568060108912),(1898,9150512902143969075257),(1899,576496490189676561),(1900,1117019162029252638),(1901,1080962878159519856),(1902,7600761173241754034209),(1903,594245071879327059109264850984),(1904,74960116007477669004034112),(1905,134151224402075),(1906,8966198612391372660943),(1907,13893034119),(1908,102262836715584),(1909,98967926169768),(1910,128105185681579),(1911,8929043885775195013239),(1912,1089971175985963038),(1913,126456051982451),(1914,8633913994994351669371),(1915,133056611958907),(1916,72541379032618710876815390),(1917,1053955574985613390),(1918,1117012566570098778),(1919,1117021362931589240),(1920,1053944577990287390),(1921,1117021365079072888),(1922,1035947769317908582),(1923,1053944579600900150),(1924,1080992565912535083),(1925,927843788423381007),(1926,1053968764628787306),(1927,1089973375009251358),(1928,1116971880411488272),(1929,981886983952359454),(1930,1035941174596911199),(1931,1116994974384054330),(1932,1080977170870698079),(1933,8670956114573656211590),(1934,133053390217307),(1935,83569393541151),(1936,133055538217083),(1937,711652310518341665),(1938,981886983549706264),(1939,1117024661198004336),(1940,1035927980054863896),(1941,1089990966792642584),(1942,981886985562972214),(1943,8707921659766498533514),(1944,981883686357368922),(1945,72846488553444473883279498),(1946,9150422813660022513722),(1947,16711606453),(1948,1094503917571096749),(1949,71636529450430093679771784),(1950,8670987648569691291786),(1951,9187573047673702678696),(1952,1080992565912625264),(1953,1035947771666677855),(1954,1053968769125146726),(1955,1035948325114331336),(1956,1117019163908300858),(1957,1080983771161690207),(1958,136355684073591),(1959,1117025758159495184),(1960,8929151952371149709393),(1961,73148867037304135663345696),(1962,7600770207383070752863),(1963,1117024656970113136),(1964,1080990362393010288),(1965,1089997567486255182),(1966,1103514965116666063),(1967,1058470170803527819),(1969,981897980947685454),(1972,8560244127685135614088),(1973,9150625492688973152376),(1974,7600743167640612773912),(1975,8043618117555973234715),(1976,126457193234599),(1977,8670987639219748421766),(1978,1080983767940464735),(1980,133605360918667),(1981,1117021358435156071),(1982,435805674616520401644369838214),(1983,4464643554371925901368),(1984,43433930866702),(1985,16174653597),(1986,8043483056850581823504),(1987,130304208887976),(1988,9150675064174335721653),(1990,1089973374069727248),(1991,837753101829955608),(1992,1089973374606598168),(1993,1053944577587634200),(1994,981886983012835344),(1995,1053921485226065969),(1996,72544183090852946040463403),(1997,62125628506126),(1998,1094498966211584147),(1999,8486484144393913065499),(2000,8929210531053753647218),(2001,936862535571259531),(2002,8929061900173704495227),(2003,1035930177131929702),(2004,1089994267609227360),(2005,1080966173405634672),(2006,1090003063702249584),(2007,1116994970424639603),(2008,1117025760978100344),(2009,9150566911255912357917),(2010,1053965470590263392),(2011,981871590654828571),(2012,129207314825355),(2013,9187573055373639852232),(2014,1117024664419237999),(2015,1094503916765397131),(2016,14698340499),(2017,544997681681137689),(2019,86871619936289),(2020,4543774787472882811956385713053832),(2021,36574359997414816984080409),(2022,837753100084658209),(2023,8855473063568490938479),(2024,4169446099150908809286),(2025,1704031),(2026,119855022694464),(2027,1094498418536603798),(2028,986404880519848090),(2029,594274088903267746069345321100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104455b85331705 0x1c7a1a7c34f1672 0x3d0c28e845308f2 0x250c04e8db91eea) (w 0x130409b471f869e 0x36e4577871e956f 0x574251434f869e 0xd3e1cb834e8947)) (q (w 0x1c7e1a7899b0139 0x13da59cc15f1501 0xc627a1c40902ca 0x3d1c520494d929a) (w 0x3f4c241871f1b72 0xd3e1cb809d069e 0x278a38fc40d1435 0xf4c61b89af03e6))) (q (q (w 0x3d862278063186f 0x3d547b2c4a913b9 0x143c3bd4f679e86 0x2e845354f778fba) (w 0x3e2e14f85e89743 0x157a285c50b0e51 0x15cc1e68fc5862e 0x1ca4287871c9fbb)) (q (w 0x3ee67dc8a6a9fbf 0xeec24d8fc11eaa 0x11dc241847d1b72 0x3f867e98e3b013a) (w 0x126c67a8cc11a9d 0x36e404e8ea31742 0x45c47a4fe3853e 0x33d42d581dd156a)))) (q (q (q (w 0x13dc24d806502b2 0x3d547f1841109e2 0x36e47e9809d1f82 0xacc7f08f191c76) (w 0x27429083931eee 0x38ee24d816c91eb 0x3f4c0b6849b15b9 0x3f8e47a834f013a)) (q (w 0x1a0442f83750b11 0x3dd42908f5d0342 0x3f841a7868d1fc6 0x2747e988f508f2) (w 0xd3c57c816c8b13 0x162404e8fd311ea 0x143c3e3434f872e 0x29aa287c34f0ef2))) (q (q (w 0x30f433e4589960e 0x2d2c1dd8ab511eb 0xaec04e86930d2e 0x2be46bc8f1495f3) (w 0x1a4c34b82bb1ada 0x14d4751850f1a5e 0x162424d8a41092e 0x13da349cfd3013a)) (q (w 0xeec2148ab51712 0x4ea34bc09d1696 0x3408a83450082 0xe2c1c48d7103ba) (w 0x3d9c6fa8a3709ee 0x33d452083b50852 0x2f2404e8fd30a42 0x19843128bf68083))))) (q (q (q (q (w 0x3c5402083bb07e6 0x1a4c7bb8d6d0d2e 0x125c29a8ea31a5e 0x3f4c2c4849b1482) (w 0x35c7aa4041813a 0x1334349c4f51f72 0x11f4520849b1552 0x2b0c3494697813a)) (q (w 0x3182349caa9099a 0x2742148ab51a7a 0x2c1e19382b295f3 0x3f46d84bf78a1e) (w 0x25146038bf7119a 0x36c24a2cd2f0a1e 0x23346c180fd0636 0xaec4a28af90776))) (q (q (w 0x1a4c24d850f1a5e 0x274a4a2c0411fa6 0x157c78a8cc10542 0x2e541f983ed18b2) (w 0x2df45e58f550776 0x33d47ef89451eee 0x1a4c78c84a90936 0x1a647e980410d2e)) (q (w 0x3f4a020c50f013a 0x10604e8041140a 0xaca287c9ad0565 0x14343e446979106) (w 0x143a34cc34f0ef2 0x68434c868d10be 0x1a6658386988a1f 0x1436395850d0e39)))) (q (q (q (w 0x199418d8ba70565 0x36e40d0868d1eba 0x3dd423c850e928b 0x2747e9852108ee) (w 0x143e02089431b72 0x1484287894515dd 0x36e47e9847708f2 0x1472020c09d0082)) (q (w 0x104253809d0b12 0x143c44b851c8a1f 0x143e04e8041094e 0x1a4a2c4c4771dc9) (w 0x143c02084a71132 0x23dc2078c368a1f 0x1a644a14693913e 0x5b424e8add1f76))) (q (q (w 0x36e47e9847708e2 0x106287809d0082 0x2747e984790a19 0x1a5a286c50f1b72) (w 0x27434685210342 0x11dc7ba80410a1a 0x2742878db91fa6 0x254401182148083)) (q (w 0x14362b9855f07f2 0x3d2a287c1331219 0x2bd4020457393fa 0x1a6604d819e8d2f) (w 0x225e3e98ecb1091 0x1d524a1c1191845 0x162a4a2c7330382 0x2dea0f6c1ed03f2)))))) (q (q (q (q (q (w 0x9e403d458b82be 0xe8a13cc0bd0186 0x26ec42d49d3896e 0x2bbe1928872940b) (w 0x199452f8a250c3d 0x1c8455687d2944b 0x27c41594af98f8e 0x1224290850b0342)) (q (w 0xd3c5218fd3013a 0x28244fe49f1947e 0x74c522850b0566 0x290c020809d03a2) (w 0x27c47a58d45069e 0x104711809c93e3 0x18a445e8e0293fb 0x22f45518684947f))) (q (q (w 0x3f4c1a78a410c66 0xacc1928573013a 0x148452281d30a16 0x10404e89f113fa) (w 0x1c621a7c34f1486 0xe543f4450b9106 0x1a1606a80f68ae7 0x4dc09e82f101f1)) (q (w 0x1a5c51584f693e3 0x1046a281910326 0x13320c9c34f013a 0x280c51d81a1162e) (w 0x1a34159852102da 0x64c23c84770082 0x1d82020cfd3013a 0x1f4204ec743036e)))) (q (q (q (w 0x10434d41938c82 0xd3e50487c28567 0x1a3672d85d1109d 0x134234bc24b1f01) (w 0x1d82015c02b004e 0x1f7c3ee87e714fa 0x6c40d3871a93fb 0x1d0c44287228e37)) (q (w 0x6840eb81d90fb2 0x208431f8818910b 0x290e59088149457 0x291641a81b50ff5) (w 0x1ca2583c1b50fe5 0x2c5e40a87f1038e 0x1e0a28cc0410a31 0x29143c54b07960e))) (q (q (w 0x1e0c0d387669643 0x1d140d1877c96f7 0x6b439c4b958ec6 0x2b560208ad497ef) (w 0x1d4a45fc8bf0fe5 0x145a630c7fb038a 0x64c42945178082 0x34be0da8baa8327)) (q (w 0xaca69ec24b1469 0x7043964d458c8e 0x1fea30bc6170e9a 0x31a26b6c7f10bae) (w 0x2c1c4114d798496 0xaac1548f309b73 0x3a8e2bf8bd49beb 0x3c56400863f0ff1))))) (q (q (q (q (w 0x1a3672d868d1035 0x396e40c86470f8d 0x1f4a3dfc0d90f7d 0x2b1a78cc8490c8e) (w 0x69c5fb4ac78056 0x3d2e31f884897ef 0x1d4a7aac2590b55 0x116c415495b92b6)) (q (w 0x396c34d4f679026 0xdec31f87728d37 0x104274493d927a 0x396e7bd884689d3) (w 0x3dd63f886a11041 0x3dde41786a10fe5 0x24ae4958ddf0ff9 0x3b826efc3cf1169))) (q (q (w 0x318441a4ee18082 0x1da40d3878498c3 0x20d2553caa70fea 0x215a7bdc8150bae) (w 0x42c09b4f4b9e96 0x1044474fd381d6 0x24f61a8893c911f 0x1d9a7efc3bd15a1)) (q (w 0xc2a7f0c7f3037e 0x1a9c3fe430b8c52 0x70c3fa4fe38d46 0x3b743f841c38c2e) (w 0x22be45787fc9dbb 0x2fdc39d81b70eb5 0x37641464b95972a 0x268c3e14bf79982)))) (q (q (q (w 0x33ca7f2ccd10ff2 0x10454b4de59bca 0xaa41558cd4952f 0x1a6e020869a9fcf) (w 0x355a7f4c15303e5 0x55c7f44feb8636 0x39760208e5c9fd3 0x3fb642482090fa5)) (q (w 0x3fbe14f8f0b0519 0x29f63b18a7d0ff5 0x1fea6d9c0411b65 0x241a7f8c76d037e) (w 0x1c72483c7251bb2 0x20727f9c75b0376 0x3b7440a4ff59aae 0x1dbc0df88369fef))) (q (q (w 0x20ec0da87909ff3 0x1f2c0da87789ff7 0x3ffe10489809ffb 0x40063c588470ea6) (w 0x400e3a986730e95 0x3cfa62ecc5d0f91 0x3d2450e4f3f9ae6 0x1c6e38d8ff2943b)) (q (w 0x3fce320864510b1 0x3fcc3ea863d0fad 0x146e020851aa00b 0x194a276c04109d9) (w 0x10421d46538082 0x10f6020843c8877 0x10fa21cc0410871 0x104527443f8082))))))) (q (q (q (q (q (q (w 0x2c360208b0c949f 0x2c026a9c0411aa5 0x1042754b018082 0x2bae0208aea89d7) (w 0x29ca641c0411905 0x1045d24a738082 0x2a560208a94974b 0x29ea0aac04102a9)) (q (w 0x1040844a7b8082 0x178e02085e28213 0x334a020c04118bd 0x297c332868105de) (w 0x170c2e283bb0c66 0x19f262fc6330cfa 0x314428e50079546 0x40261fe843e98a3))) (q (q (w 0x1f0262fc3b718bd 0x38a42fc4dbd9b7a 0x6ac3924e298b7a 0x40361fd843aa017) (w 0x3d7433e500f89e2 0xb42b085350b3a 0xbec6d783d318b6 0x14d44d789e2a023)) (q (w 0x2480883d30816 0x1cd2808c2fb1b5e 0x302c59550139106 0x103c7f98f5d157e) (w 0x2d141dc9011186e 0x103417d8daf07a6 0x404417d8daf186e 0x3b5c18d8664a023)))) (q (q (q (w 0x3bc439a87ff1eba 0x285c344809b0126 0x3fcc17d8daf2022 0x405e0158c36a02b) (w 0x40540cb88fd0a69 0x285c015901700be 0x404617d8daf2022 0x355a80ac3bd0879)) (q (w 0xbf275cc29f1d72 0x24fc0a1868f0d12 0x10f217ec7eb0ee2 0x36ac41c83bd08ba) (w 0x73c0e884d10e6a 0x404440f86950222 0x16f44c78d08a033 0xbcc18d85351dde))) (q (q (w 0x215455f8e9d175e 0x310480c8ef11d72 0x207c17d8daf0d12 0x6843ff8ff32022) (w 0x406603681828b7b 0xeec2e48e570d05 0x2afc31a86331dde 0x406e17d8daf1fe6)) (q (w 0x3bbc1c7838905f9 0xbec341867d05ee 0x36bc62087ff05ef 0x3aa217ecff305f6) (w 0x406c17e8ea98b92 0x36bc6208e671dde 0xbda17ecff305f6 0xbf45a585350b82))))) (q (q (q (q (w 0x31047338eef0ffe 0xbde7f982fb1b5e 0x1a0c17ec37518d5 0x406c42a8ea9203b) (w 0x1e3c08884d1079a 0x31047338eef05ee 0x3fcc17d8daf0d12 0x2f7459542f78ffe)) (q (w 0x3bbc80d8bd3071e 0x310426883cd1cce 0x148441c81bf0ee2 0xbec6d785bd0222) (w 0x16f63ff82f71fe6 0x20e439a8a9b0ee1 0x3bc40da81b1034e 0xbec3ff82f70b7a))) (q (q (w 0x16f63198abe85ef 0x17ec2178ea98776 0x15c41498e351a12 0x3b5c42a83a30e6a) (w 0x36bc7f986891d72 0xc94808881f05f6 0x406e17b8757035a 0x407e26b84db0dc5)) (q (w 0x3bc2810c2f3068d 0x3bc63ff82fb2036 0x3df280dcca70ffd 0x1d5a811c29300b2) (w 0x20e280dc2f72036 0x1ffc0d081c50a42 0x406e17b87572036 0x1a24812c98f19d9)))) (q (q (q (w 0x40a62e18d08a04f 0x15c481385351571 0xbdc3ab81c5064a 0x36bc80d88550ffe) (w 0x14d2813cff305f6 0x7148138baf204a 0x1d5c34487ff064a 0x406c42a857105ee)) (q (w 0x409617d8daf1fe6 0x18cc1a3823519d1 0x20e455f8e9d05e6 0x406c42a8571204a) (w 0xbec7f98daf05ee 0x33a62e28ade85ef 0x317e28e8c5f1481 0x39aa6d7c3970f1d))) (q (q (w 0x161c25f8201047e 0x283c26686650cd2 0x27c08b8341001e 0x1472507c02b03ba) (w 0xbdc3ea8a0f08f2 0x24c5e64a0f98be 0x283c1e9901709a2 0x772507c2f70faa)) (q (w 0x32bc227811708f2 0x283c17b87d507a6 0x12fc5e684cc941f 0x1f54238816d146e) (w 0x11e45078c5f05ee 0x2fe40b644718a3a 0x2c9c56e4a0f98be 0xa9c28e816d141e)))))) (q (q (q (q (q (w 0x11c40ec87ff0e6a 0x317c42a86890342 0x68429044718a42 0xe0419986b2941f) (w 0x1a241d083a305be 0x155c4a6813a964f 0x19a4268804d1a56 0x38f408b834103b6)) (q (w 0x210c3b88b270eae 0x215414f84710f72 0x14fc32586df18be 0xbdc3ea8bd7176e) (w 0x253628e8521141e 0x1cd455685631831 0x283c290894d03b2 0x317c42a8689053e))) (q (q (w 0x25363ff8471103e 0x12fc6c48cf50e69 0x19a428e85631a5a 0x317c42a86890cca) (w 0x2c9e238881f129a 0x2f3634484852025 0x28dc25f8cf52025 0x6b428e8bcd154a)) (q (w 0x2c9c18d83410eae 0x1e3c238894d0ffe 0x215417b87d50d12 0xe5c3ea447198be) (w 0x11c6238894d85ee 0x2c9e3418ab5091d 0x6c442c84b90ead 0x1ffc7a7894d0f1e)))) (q (q (q (w 0x1dc25e6c68908e2 0xa745e681d71962 0x1ffc7a783930fd6 0xbdc3ea868908e2) (w 0x24c2274bcd8a42 0x24fe49f839e9833 0x6b419b852103b2 0x2f341c98e470eae)) (q (w 0x21643ff894d0f1e 0xbdc3ea868908e2 0x1ffc344893e88e3 0x24fe17b87d50726) (w 0x1f40478927103d 0x1a244e0865c924f 0x24fc0ea875709ba 0x1ffc0d084711072))) (q (q (w 0x325c71088508cbb 0xcc463686ef040a 0x3d3442c853f0cba 0xe4c3f587b91086) (w 0x17ec2b185f90b5e 0x1f543ff829f10aa 0x350c669420585ee 0x92c4288ccb0b76)) (q (w 0xc6c1cd80cb0486 0xe4c3f5868f1086 0xa7c42a82950532 0x32e17b87d50ffe) (w 0x32c1cf83751899 0x1ffc14f88550d12 0x15f42bf85330197 0x17e42fd82050ae2))))) (q (q (q (q (w 0x6843ff829f10aa 0x29dc79d8cd2840b 0x12fc332833b0682 0xbdc3ea84cd09a2) (w 0x24fe14f87fe8cbb 0x270605f807503bd 0x118428c84270bd5 0x137c37583b3084f)) (q (w 0x1a544078843024a 0x1e3c34487ff036a 0x29de32584711072 0x30ca5e6c1df0175) (w 0xcbc19981f704da 0x355c63586e10636 0x1ee44078843084e 0x20e434487ff0d2a))) (q (q (w 0x6d453b875708e2 0x11c441c878f0ffe 0x1d5c610881e884f 0x216402084dd08b6) (w 0x6d434a84271e9a 0x1e3c17b87d50ffe 0x2162213c4711072 0x1a243ff81b51d2a)) (q (w 0x11c441c8a778f1e 0x12fc72883b29843 0x1994266857d0dd6 0xd0408b866909be) (w 0x2ffa26fc64b024a 0x1bae33486650afa 0x1ffc0da841d163e 0x133423888390d12)))) (q (q (q (w 0x30ce047843c97ff 0x1acc31a825f19a5 0xc6c19783330cca 0x1a243dc88430746) (w 0xc641c98d28989b 0x31343714c5f8cca 0x1e3c3ff81b517fe 0x137c3ab8ea31072)) (q (w 0x11c421388551842 0x210c40782f70faa 0x1ffc0da8b1e97ff 0x2c7e23888390d12) (w 0xaa41dd863719a5 0x11ec2268fc9080a 0x1e3c03e808f103e 0x334c1548fc89997))) (q (q (w 0x34b431b847b0126 0x1b8c20e86eb0776 0x6d44078843189a 0x11c441c878f0ffe) (w 0x1d5c17b87d51d46 0x19a42be86651d3a 0x2a46268e4e8c6f 0x1cd40408ed7024e)) (q (w 0x2c7c3348d6f0c6e 0x2ffc090811b0e12 0x1e3c34487ff036a 0x137c3ab8ea31072) (w 0x11c421388551842 0x210c40782f70faa 0x115427e8518824f 0x48408d8708884f)))))))) (q (q (q (q (q (q (q (w 0x18de4cb858689bf 0xe8a07fc0ff000d 0x1a2408f81171f8e 0x11c441c82f70faa) (w 0xcdc0964bff8ffe 0x49a610c01909ba 0x24fc258851b09b6 0x11be23788550776)) (q (w 0x313626f8069142d 0x18d431983751cc9 0x52c332877106be 0x114c7a6882d0a0a) (w 0x1a242a18c4d09ee 0x90c23888390d1e 0x1e3c1c987eb0622 0x18408b811b072e))) (q (q (w 0x137c034806500b6 0x812626c2f70faa 0x3a8c6198f7d08a6 0x1a544258f4d0a92) (w 0xbdc3ea83970f1e 0x1ffc14e87350526 0x82a102c93f10aa 0x81429f86491842)) (q (w 0x31bc14c8c6d0d92 0x207c0478291051a 0x18402d8757189a 0x1e3c26f8121022e) (w 0x210c1c983970fd6 0x1f5434a86890f72 0x1ffc238883905ee 0x1d5a102c24301fa)))) (q (q (q (w 0x6d40e2878f021e 0x11c441c82f70faa 0x816102810f8ffe 0xa2a2a4c94d0f1d) (w 0x11d423746498442 0x1a24237c45308f6 0x63408784711072 0xbdc3ea81170eae)) (q (w 0x11d62a4808f103e 0x20e426d84d7024d 0x1a2428d494d88e2 0x16cc2a085969843) (w 0x1a3c34a8689048a 0xec07381288a83 0x7dc35a8e1b0dc2 0x15041d1832f0666))) (q (q (w 0x2534610846508c2 0x1ee44078843127e 0x1ffc23888390d12 0x2940c6810f01fa) (w 0x214404581170eae 0x1f5426f8475183a 0x1524047881f05ee 0xa4c58f86648077)) (q (w 0x302c0278fc91996 0xec42a82ed1cc2 0x634238884b1e9a 0x1f5408b812109be) (w 0x23c40f807d05ee 0x11d449384750a92 0x11bc227403b8a92 0x20e4344809307a6))))) (q (q (q (q (w 0x1d5c26f818d08e2 0x43c17b87d5022e 0x135c362408b8a92 0x107c26e84db014b) (w 0x1a2421d851b0a32 0x137405240e78d2a 0x4ac1728c70814b 0xcdc67f8bff0253)) (q (w 0x2943ff87b90db6 0x3f4073845908aa 0x22c40f810f0076 0x1f5408b87570a7e) (w 0x203c17b84711072 0x3a7442c446f9086 0x12ec095831b066e 0x29428b846f0dc2))) (q (q (w 0x116c22c845510aa 0x14fc045881f01ce 0x20e4344880f1086 0x45c3ab87ff08e2) (w 0x3f401d82f70faa 0x1bac42a408b821e 0x13dc40f84091abe 0x56427a831b0d8e)) (q (w 0x12ec41687710256 0x1d5c26f84fb0a02 0x3d3417b87d5022e 0x3f434485170116) (w 0x29608784711072 0x31c40fb8e710741 0xe7a073c32f0666 0x210c0738bff0252)))) (q (q (q (w 0x1ffc34a86890f72 0xbdc3ea81170eae 0x4a608780fd0076 0x1014237cead0775) (w 0x4b4049831b089a 0xf7422c83e7103e 0x108405281290dc2 0x210c28d851708a6)) (q (w 0x11c441c8689101e 0x1f5408b875709be 0x3d3408780fd05ee 0x107460040a58116) (w 0x19a433286e10afa 0x203c421831b01ce 0xec34a86890f72 0x20e426b84db021e))) (q (q (w 0x24fc42a87ff08e2 0x45c3ab80a5129a 0x15240c682f70faa 0x3f22073c08b1e9a) (w 0x207c04985fb1ade 0x11c441c845308aa 0x10ec176881e8253 0x146427e841f105a)) (q (w 0x20e434a86890252 0xec09084df08e2 0x24fc42a8293021e 0x45c3ab80a5129a) (w 0x15240c682f70faa 0x171403782828077 0x407c35982d719a6 0x39c1cf83750076)))))) (q (q (q (q (q (w 0xa6414a88551d46 0x2944a68293127e 0x45c3ab808b1e9a 0x1ee4407884309be) (w 0x20e417b87d50d12 0x81408787ff08e2 0x20b201dc549031a 0x286425884fb1fb2)) (q (w 0x3d4423386e31266 0x253428d851708a6 0x137c09081170eae 0x20e417b87d5101e) (w 0xb7c359818d08e2 0x1ee476b828f0442 0x1a5414e887104c6 0x210c34487ff1ac6))) (q (q (w 0x43c01d87350102 0x49c28d408b8a92 0x22c1d683b108c6 0x63401d8735053a) (w 0x20e4344810f0a92 0x1f5201dc7ff08e2 0x19741dd408b8726 0x113c2fc83c70856)) (q (w 0x32bc7a68e61089a 0x1cd423d82930076 0x2a12052c7ff053a 0x308441c40e78952) (w 0x3dc462f410f88e2 0x32e06585f8824f 0x15f41498a790a66 0x1b8476241298afe)))) (q (q (q (w 0xeec2ba84b119a6 0x38d42fd85c50b86 0x1ee440788430bf2 0x8167a682930ffe) (w 0xeea141c27f030d 0x17142e18cd317a2 0x15fc2be82f70faa 0x17ec14985f9075b)) (q (w 0x3d442298293040a 0x43c40f845508b2 0xe0a102c4711072 0x20e43598e931a9e) (w 0xe8c1d082df08e2 0x203c3dc87ff0d12 0x399c42c43b19086 0xccc19a8cd30eae))) (q (q (w 0xec220ec7ff043a 0xe8c1d0841d1ce2 0x23c3ff86950d12 0x11642dc85c510a2) (w 0x11c441c810f103e 0x1a2463c43b1840a 0x145c10283b10ffe 0x81623888390d12)) (q (w 0x1e3c102803b195d 0x1a0c1d686688763 0xc6c1ba83b11e9a 0x1ffc34483a30742) (w 0xec62e28cd2875b 0x2f0429a8abb19a5 0x2b7c2b885b90b8a 0x39c7108aec883b))))) (q (q (q (q (w 0x17ea210c7090076 0x25c2108f4d0252 0xa7405287350126 0x114c10283ad0526) (w 0x43e3c787ff021e 0xa4c05284450195 0x317c1a08757129a 0x14cc7a68ea30432)) (q (w 0x134426683c707a6 0xec17b87d51dce 0x270406140a5821e 0xf6c2be85fa8197) (w 0x334c63980cb0056 0x3dc462f833b0682 0xec23884d1099a 0xbdc3ea8f4d1d46))) (q (q (w 0x1ffc14e87350526 0x49c2664129814a 0x25343ab834109a2 0x1f547a68ea30252) (w 0x49e087803b05ee 0x29dc17b841d0fa9 0x2dfa094c4711072 0x8161078575067a)) (q (w 0x1fac24d82c11059 0x170c1c988510776 0x207c3c78e210bf2 0xf34266853f014a) (w 0x4a4149803b09a2 0xbdc3ea8127021e 0x13441de8c32821f 0x49e3c7803b0d2a)))) (q (q (q (w 0x43c052881f08a6 0x29617b87d5072e 0x102087c24b10b9 0xe5c09341298d2a) (w 0x8ae115897a824f 0x207a00dc6490035 0x116c093433d995e 0x11c441c82f70faa)) (q (w 0xec19e80a510aa 0x317c1198636824f 0x3fac19ec4cd0cd2 0xec3ff82f70faa) (w 0x49c7a680a510aa 0x2961a0833c8077 0x1ffc01d81b51b5d 0xbdc3ea84711072))) (q (q (w 0x1c5461788548077 0x60c1fd83bb015a 0x3bdc0ca84a314ae 0xe5401d82b31e42) (w 0x207c2ef807d029a 0x3ac0a6819f0132 0x1dc40e387350d4e 0x6840e28757037e)) (q (w 0x1c22093c1b50f1e 0x2f217bc0950122 0x3c40bd833d9766 0x174c15943ad826e) (w 0xf479083ad10aa 0x67c0a781510e12 0xec1ca812705ee 0x1dc40e387350d4e))))))) (q (q (q (q (q (q (w 0x1e3c0e28757037e 0xaca093c1a1036a 0x174c35383ad8076 0x10440ca441d90aa) (w 0xcf2210cf211dee 0xcf60c1813101e2 0x53c1ca8421083a 0x43417b870900da)) (q (w 0x1dc439a8127020e 0x6fc0e3878f0eae 0x1ffc0d081b5038a 0x49c5078838824f) (w 0xbde2ef82b2824f 0xaca20ec1a10a45 0x24c76344218ba2 0x119e19387d488c7))) (q (q (w 0x11c6036814f0305 0x6240c281cb00f1 0xe8c74583a088eb 0xa7c047828d051e) (w 0x1a02258c6910d0e 0x95c1b983931952 0x33ec79081570716 0x147441c44bb801e)) (q (w 0x15063ce84f089bf 0x137a2a4c08f1b8d 0x21422cbc45308b6 0x16bc1fd858f13b2) (w 0x10ec2f5803b150e 0x10a4736458f8ba2 0x334c6fe85328b67 0x11ec1c2838915b2)))) (q (q (q (w 0x16e471084810d06 0xa7414f873510aa 0x19267908e690526 0x1a0c27f838b0ee1) (w 0x1ad622985190cbb 0x273a362c5d314e5 0x1f421f46db8ba6 0x21760b084f68f3b)) (q (w 0x23c2438c9c508a1 0x1e7a493c11d0232 0xaca4a6c801069e 0x121c71b497b8cde) (w 0x2ee42ba88949383 0x27161da83b908fa 0x32fa4e7ce3f17b5 0x1a1c3064a778d16))) (q (q (w 0x183c3c84a798d12 0x16de37d85b695db 0x1bee66c86a71b69 0x19942bf8dd11912) (w 0x24ba492c9250cd2 0x374437d4b1f9336 0x11cc2be85c50cc2 0x170c68e86fa88e7)) (q (w 0x266c11a84730776 0x197c6148b1f124a 0x11cc1dd85c30bea 0x24944d0899b046a) (w 0x15f45ad4473963e 0x268423985fb0bf2 0x1a943fa4473963e 0x311c492cfe3106e))))) (q (q (q (q (w 0x22f4340447388e6 0x32bc33281330622 0x24945fc86330a42 0x171433e48bd9256) (w 0x297c4cd82ef0df6 0x22f458f86330cca 0x27fc58f4b7f88e6 0x11ce2398b7f117a)) (q (w 0x22f63f686a10fb1 0x2c7e3ff86a110b1 0x1fe25bfc6330cc1 0x1ffa5dcc8330d4e) (w 0x365a5e8c8550d4a 0x1fea5edc3450686 0x30925ffc8350d4e 0x1a9c3e14c018afe))) (q (q (w 0x342c37d4c218f96 0x3362612c68313c2 0xbbc614cedb0d4a 0x31e64af8681189b) (w 0x32fe6e883430cd5 0x332e41c86a70ffd 0x34a642986a10ff5 0x1d8a53cc52914f1)) (q (w 0x24840e687730d42 0x1f626a1c1470296 0x1d8a6afc7e90d4a 0x20aa6d7c76f0d4a) (w 0x1df271bc7f30d4a 0x205271ec78d0d4a 0x38fe23987f10d4e 0x1a1c24c82bf0c25)))) (q (q (q (w 0x91c2db46138d12 0xcfc46a4247849a 0x187417380e10df6 0x37ea126c92f123a) (w 0x16de294868b0d0e 0x2ffc24b86251615 0x1a1c5b684f10cfa 0x123421787ab0d12)) (q (w 0x11cc2498bed1996 0x10ea46ac92f124a 0x166445e4bed9d02 0xd3e25b834e8b33) (w 0x148a6fdc37b12cd 0xe5c3e94e4f99ea 0x1fc4352881c9ca3 0x7642904e6188e6))) (q (q (w 0x199452f8c789ccb 0x18cc3fd83fb18f3 0x1c9467a8b230872 0x1a2c26483bd14ee) (w 0x1474229892b0ffa 0x31e44954e6b924a 0x33d462081dc98f3 0x31e431a863319b2)) (q (w 0x148428e892b12be 0x143c2684c79924a 0x29dc287c3bd168a 0x1ff467a872503ba) (w 0x147449584e1031a 0x29de0b989250a42 0x29ec27683fb18f1 0x2fe427084730d0e)))))) (q (q (q (q (q (w 0x514735849714ee 0x29de495818d02e6 0x24a4185823d1af5 0xef43fd8b45121a) (w 0x1a2c5668ad107fa 0x114c49584e10ffa 0x1c942398a710a3a 0x148453b8daf03b2)) (q (w 0x20c21d430b924a 0x1a2c67a872514ef 0x249428e83fb08a6 0x199452f8c4c94f7) (w 0x29ec3198a4d14d2 0xc2c71b84f71256 0x3136047843a94f7 0x4840ee815911e1))) (q (q (w 0xaec61e4c79822e 0x35fc0bc8d5f0d02 0x249429086890d0e 0x357a61ec4f1092e) (w 0xeec7a186110576 0x19946c188f10c4a 0x30f40ee8133022a 0xef42688c790f86)) (q (w 0x2f4467a872515a2 0x28cc53184970936 0x1a2c344868709e2 0x114c71b818d1256) (w 0x249418585210a3a 0x243c2664c7994f6 0x29ec63c806709de 0x2fb2185c30b1c6e)))) (q (q (q (w 0x114c239868b07f6 0x249429081d30a3a 0x1342487c30b1c7a 0x1474229868b202a) (w 0x3a0448784f7031e 0x249429081d308e6 0x10f2487c30b1c7a 0xef4239868b1d02)) (q (w 0x74c51f8d2b168a 0x1474290845303a2 0xc2c71e892508e6 0x38f41cb892b121e) (w 0xe5c71e430b8616 0x74e0e98520921f 0x1ccc695850f15a1 0x1a2c0e88e471c7a))) (q (q (w 0xc2c352892b08e6 0x2494290851d08a6 0x1a2c042843c8a1f 0xc2c352873308a6) (w 0x30a253dc9250a3a 0x24ac5e486810712 0xbbc2e08c2897db 0x24ac340867d1656)) (q (w 0x33d4319866514be 0x1474495848508fe 0x9fc614447f924a 0x380c51f8bcf067e) (w 0xef45a2890d1582 0x143c23f8d2b14f6 0x249428e892b08e6 0x29a432f8e4088ff))))) (q (q (q (q (w 0xcec0908c290e16 0x147467a892b023e 0x143e49285210266 0x13441de8ad1121d) (w 0x114c3458fc10a1e 0x1a9428e8cf50e66 0x143e23f89250616 0x4cc71e8fdf09a1)) (q (w 0x1a2c287834703a2 0x33d4399852108a6 0x252418586a50a3a 0x1c2a287c92b124a) (w 0x1f4a487cb391752 0x13409d811712ce 0x357c48781dd1ab2 0xe3c1c481411ae2))) (q (q (w 0x1a0c27b8a3306ea 0x161c6148ab50852 0x360c5e88635091e 0x143c48686650cd2) (w 0x11fc290892b08e6 0x1a94492851d19ea 0x4540fc450f8616 0xe446b88f430276)) (q (w 0x10a434184f71466 0x360c11f848f156a 0x11cc0eb83450cd2 0x80449285210a3a) (w 0x243e4958a5f03fe 0x63c1c888cd164d 0x147423984f710ba 0x28a20c7c9250a42)))) (q (q (q (w 0x14840ee818f1476 0x33d448781ff0402 0x40320c7c9250a3a 0x30f43e9485d8106) (w 0x7e41de84d10242 0x13dc519815915a2 0x63c0e68e3d10ba 0x11fc29084530d16)) (q (w 0x249428e8cf50e66 0x18a45e8830b0d4a 0x63e495850f14be 0x199452f8bed1d6d) (w 0x29c4319868114d2 0x24944958473031e 0xc2e050819e831f 0x1d3461083251b61))) (q (q (w 0x3f408f8a3b11d6 0x11fe3538b3d099a 0x1d3461089b51771 0x11fa287c6a70d12) (w 0x148223fc497072a 0x27943fc485d839a 0x1a243fd8535177e 0x13241de85ff0d16)) (q (w 0x3a7431a8346921f 0x2e645d68aa5157e 0x1f0c51d892f121e 0x11fc59e84cd023e) (w 0xd1e24b818f08e6 0x2afc23fcd2d0cc1 0x350c1ca88bc924b 0x3442495c92f0a42))))))))) (q (q (q (q (q (q (q (q (w 0x143c48749498c66 0x3f42ff8b99168e 0x24944a48c21099a 0x2ecc4b5450f88e6) (w 0x2b7c74e8d091cae 0x2cf4341850f154a 0x47c23989250c66 0x380430e450f899a)) (q (w 0x314466589290c52 0x249656d8d10921f 0x188406982e901e9 0x744688862f098a) (w 0x24bc58f885d0a42 0x63c24b8347121e 0x3ddc57a852081eb 0x171c74c4347925e))) (q (q (w 0x18cc1c88d0b04ee 0x11cc33e89e10d06 0x170c2dc8a6a9293 0x26740a88949136b) (w 0x252623984f109ea 0x26766e88d1d0cd5 0x25264978949031d 0x19845dc862514f1)) (q (w 0x14d46658bff1692 0x27962dc892f1252 0x170c4f28b7f0775 0x126c1dd4a79925e) (w 0x170c53c857d14f7 0x252449780f5031e 0x2bd65858bfe94f3 0x29b45b68ccb0c4a)))) (q (q (q (w 0x30145f785331772 0x1a24343857d0ae2 0x23542fe4b0b925e 0x395c13b85331772) (w 0x24a41da8be70d06 0x9dc2fb4b27925e 0xaec47a4b398d06 0x2ce437d8ea31842)) (q (w 0x2674344868711d6 0x29e458589291996 0x24bc0c780f51292 0x2ecc74748f5872a) (w 0x19f4341863304ee 0x24bc0c785f50bee 0x19f43198d209293 0x23d42398ac1133b))) (q (q (w 0x63c4a485710afa 0x9344864949925e 0x2c74665424d925e 0x14c43198bc9049a) (w 0x15c41dd86fb1772 0x1a2c343857d0afe 0x2ffc1fe892f031e 0x24a42db8cca94f3)) (q (w 0x26ec2ac45b7925e 0x14d42db8bb90b7a 0x16e45ff8a791252 0x25242d785c50b86) (w 0x23d4476892f031e 0x16e429a8bbe8b6f 0x8d45a086fa9293 0x18d433489491a12))))) (q (q (q (q (w 0x243c2ff8abf0ae2 0x29e60c7892f0b6e 0x24bc2db850f121d 0x2ffa287c18f11ea) (w 0x143c2d785b91676 0x16dc4878a791772 0x1a1c49788f511da 0x1472287c18f0d16)) (q (w 0x34440c745b78bde 0x16dc47acb7f0a1e 0x2b7a2dbc18f0a1e 0x248c33e490f9482) (w 0x63c28785b711ea 0x16dc1ca85988b6f 0x19f469485af07fa 0x16dc7bb818f1386))) (q (q (w 0x13b42db892a8b33 0x34a41fe80f50d0e 0x2c6a47ac5b71eee 0x1a2434388f5161e) (w 0x17fc5d180f508e6 0x1664312818f0b6e 0xd1c24d8d1081eb 0x63c2db80f509c2)) (q (w 0x383c7bb40f58a1e 0x14840c884831496 0x2c7c1ca88bd0a1e 0x170c2d785b701ea) (w 0x14742874191831e 0x29040c88ada868f 0x2c7c287818f068e 0x375a0c8c5b701ea)))) (q (q (q (w 0x64469443478a5e 0x2c7c0c78395068e 0x34420c8c5b701ea 0x2c7c287818f16be) (w 0x64429885b701ea 0x6442dc89248323 0x63c2db80f5163e 0x12fc26440f58a1e)) (q (w 0xd1e69489c30323 0x2b441de843b07fa 0x2484041868b1eee 0x14742298d1101ea) (w 0x403a287c92f031e 0x114c28785998936 0x20c287c51d1a22 0x3d4490868b0e4a))) (q (q (w 0x24bc0c7852103b6 0x20c345850e8b6f 0x76c2db86a10e6e 0x2484497818f0a42) (w 0xef41a3450f81ea 0x1a2c21d843d07fa 0x24bc28e84531a22 0x1a843924347831e)) (q (w 0x5e434145b78e6e 0x3ddc24d84f5136a 0x7742db8083068e 0x143c28e8d110912) (w 0x148407a892108e6 0x238a1a3c18f125e 0x63c62880f5011e 0x14a44b8450f868e)))))) (q (q (q (q (q (w 0x30bc6848bff1772 0x24a466586890d0e 0x15f4330862507da 0xeea2dbc347031e) (w 0x1bec31985c5164e 0xd1c7518bc10cc2 0x16e471548bd831e 0x24b446a8c2491eb)) (q (w 0x1a0c4f086fb04ee 0x2fbc1dd85330b86 0x15c46968bb90936 0x63c7518473117a) (w 0x16dc2fe48bd868e 0x1bec2e2868304ee 0x3a8c45e857d1782 0x1bea2dbc347031e))) (q (q (w 0x19941778a6914be 0x14a45ff45fd8d02 0x2efc37d8bb9175a 0x149c1a3818f0712) (w 0xc145978610917b 0x125c4ee8cf28c23 0x22f437d860d068a 0x184415d88eb0712)) (q (w 0x308434486870636 0x18d431280f50b6e 0xd1c2fe86291996 0x23d424b8af48b6f) (w 0x15f46968bb90a66 0x1a2434386691d3a 0x332c312818f08e6 0x18361a385fd0c52)))) (q (q (q (w 0x26d41dd849713c9 0x197c2db86830b86 0x11cc2fe86330c1a 0x30fa2dbc347031e) (w 0x31442db45fd8afe 0x14d22dbc347031e 0x15fc4948ab9175a 0x23b48048bfe8c1b)) (q (w 0x18cc5a28d11077a 0x143c3458bad14be 0x63c2bf89290b6e 0x21941234611868e) (w 0x184c2ca859b16e2 0x323c6e385290782 0x9340a58ccb1d86 0x2ffc29888eb07fa))) (q (q (w 0x80c6e88b311792 0x178434586890d0e 0x23b407a88e30a1e 0x15c45dc85630b6e) (w 0x2a92123c347031e 0x1bec2e28ac1133a 0x11cc2be8571048e 0x16dc3088347031e)) (q (w 0x371c1de8b44848f 0xd1c12389290d16 0x3d4471850f0b6e 0xff44af8bfe849b) (w 0x1984319824d07f6 0x91c2db88ed068e 0x23ac18d8b14849b 0x2f2433588e51842))))) (q (q (q (q (w 0x1bec6e88cbf1782 0x91c4948ccb049a 0x238c30883470d12 0x114c21d40f581ea) (w 0x2cb468842478a3a 0xf060a584ec849b 0x3d2287c5bd121d 0x3d60c7834718a2)) (q (w 0x38fa0c7c3fd048d 0x39842398f75049a 0x34443198aa301ea 0x38fc2398f750a3a) (w 0x21ca07ac0f51cc2 0x171c2878729162e 0x3d43f88d990b8a 0x2afc31a860d0b7a))) (q (q (w 0x2ed2123ce9d0636 0x33a456f8d730b86 0x183431a82471342 0x3f9a123cabf0b7a) (w 0xe8c64b8b8b072a 0xc6c14980f512d6 0x36ec6da852919b2 0x346c98cd31336)) (q (w 0x300431a80130022 0x19a433085af0b8a 0x24a42fd88d90bea 0x152c3db8594849b) (w 0x334c33686430a52 0x364c6dd8567123a 0x4c008800d10da 0x16bc2e285b91ae6)))) (q (q (q (w 0xd1e126857f0ac6 0x19b4239c0f50565 0x21b448e8cd30c86 0x26c42b387111ae6) (w 0x440068d971b76 0x9342bf8d730026 0x93668b83471686 0x9321a3c4a30775)) (q (w 0x26f4803424d848e 0x10a456c424d849a 0x26345f544a38b4a 0x1eec3a48765036e) (w 0x1714332831b0682 0x152e7518f371b32 0x1f722dbc6710565 0x207c72f85b70726))) (q (q (w 0x152e2a586291eb6 0x39e433788f51025 0x152c3f845b7903e 0x152e12680f5048e) (w 0x3d412682470d36 0x2fac1c482d08b8f 0x187c7338de301c2 0x24343148a250c3a)) (q (w 0x14ca308c24d0a96 0x397c2e346139582 0xa2a2e3c247049a 0x90c61782931b36) (w 0x1a4465189b10b6e 0x9342a585b90c26 0x39e2145c5c7048e 0x171c14585310c22))))))) (q (q (q (q (q (q (w 0x3662123c247049a 0x322c2a5c23d14d2 0x3bec48689290c52 0x152a2dbc5311cf2) (w 0x24a43148ca30676 0x366c465433b921a 0x2f542d386910486 0x20743f88d990b06)) (q (w 0x2a346028d0f048e 0x19bc40986710fba 0x152e2db833b103e 0x1f742a582530b4d) (w 0x16dc19d881f0ce2 0x171e0d68ae08a97 0x399c6f18e531b31 0xeec14f85c70e92))) (q (q (w 0x1e041c98bf90f8e 0x1f74546881d072a 0x207c33788130ce2 0x91c07a85c10676) (w 0x152e2db854b0fe2 0x17046b982ef1c05 0x24a4560823d0a66 0x16dc2a58533121a)) (q (w 0xcee297833a8a97 0x15e45348bc91b31 0x39e477d89290c52 0x19c45e287dc8b6f) (w 0x152c2db833b103e 0xf345e583ba8c23 0x19a4319822f0abe 0x18446cc857914be)))) (q (q (q (w 0x19c440987dd1792 0x16dc19d881f0cde 0x3b543f8433b8a96 0x16de23d85f88a97) (w 0x4fa308c1bf0a31 0x9c09b46139bba 0xf406280c302f6 0x1a2e05781828cbf)) (q (w 0xe0a34dc0eb0305 0x27f237dc267043e 0x1a2475d47b799d6 0x80410182ae8f77) (w 0x22f6234851890cb 0x232e33090210cd1 0xb4a46ac29f0b8d 0x8a42b548e381c2))) (q (q (w 0x239670b85348ad7 0x1992475c32714dd 0x23b63198681171a 0x13d2487c5d90565) (w 0x13da490c61906de 0x229a491c373171e 0x249612188a78bba 0x27e2495caf90f85)) (q (w 0x24be14782911f32 0x22c607a88b10fe5 0x25c63ff866f0fe5 0x263625484a705a5) (w 0x10ea4cec4ff15a9 0x29da4dec3fd0bae 0x2074670868d07fa 0x26e24f2c733109e))))) (q (q (q (q (w 0xe2476d49b9834e 0x55c38549fd870a 0x4843854a2582a6 0x2dec3f94a4b8236) (w 0x1fb419387d894f3 0x3d41d1877c9547 0x7ec0fc82ae9573 0x1f7c53c88b095ab)) (q (w 0x20ac0a587e89163 0x1ffc73a885894f3 0x3c7c3fa4af58faa 0x2c2e03e8e6e95f3) (w 0x2c3e0ff85c512a5 0x202a58ac6450565 0x16561d383ab0b2a 0x212a58ec6430075))) (q (q (w 0x173c58fc8510d26 0x359c00e45cd8b9a 0x21440f586931096 0x1b4c37286ef0076) (w 0xf8c421880f09aa 0x116c40f85cd08c2 0x304a00ec45310b2 0xd3477b45cd86ee)) (q (w 0xec17b46ef9e42 0x49c57a8854964f 0x2c12596c64b072e 0xe5c3ea8327024e) (w 0x2c1659685b90ffe 0x2c144288ef7121d 0x2c1607a83950076 0xeb2596c5df048d)))) (q (q (q (w 0xe542998dd71dee 0x2c1442c8b2d01ea 0x252472685f6965f 0x49c59785711d3a) (w 0x2c1442c87ff01ea 0x3d44e6901c9293 0x252442a829f0ba6 0x21542cb87ff024e)) (q (w 0x9c42d345979292 0x1b1442a4b058d06 0x1ffc01d8949165f 0x66c76887089673) (w 0x102c47c84f71466 0x207c1ca8b391e42 0x3bdc53945978b2e 0x252442a85d30b2e))) (q (q (w 0x165e3ff803b072a 0x174c1d6c0f50759 0x52c47e882c91f3 0x25262cb878f0282) (w 0x385a539c0f5121d 0x154c46c4b3986ea 0x11ec79e8a5b0a66 0x29cc4284a5b85da)) (q (w 0x2ce41424b3b8076 0x49c01d89490566 0x23e442a8b3b01ea 0x2ce41d048f98fd6) (w 0x128a59dc29d1293 0x16e4684853311ea 0x2c9a47ace21185e 0x23e440f8b2781ea)))))) (q (q (q (q (q (w 0x300c4e148f98ffe 0x2aac43f4b439342 0x16ac52d8b430dde 0x16e479085970816) (w 0xa32377c8f91dee 0xd541d04a5b8d22 0x2db6343808f14b6 0x1fac2cb878f024e)) (q (w 0x388414986ef103e 0x2dc63ff88f91dee 0x2dfe047845b0b1d 0x2ccc25f808f201d) (w 0x207c2dc88f51386 0xa4c5b648f588a6 0x165c78787eb024e 0x1bbc40f87ff11f2))) (q (q (w 0x165c787869111ea 0x1bbc47c8ef71e42 0x49c1d146ef96e2 0x3c3c5b687fe91eb) (w 0x1fac093859711f2 0x2e364e685a496e3 0x26225b8cb71103d 0xa7c5b84b8f8202)) (q (w 0x2dc637788550ffe 0x2db25dac2fb0731 0x2f3e40f8bb9853e 0x2dc25c1c40b1705) (w 0x23e477b8f211c4e 0x296c1aa8c6a96e3 0x1dda1aac29f0d0e 0xd340f98453139a)))) (q (q (q (w 0x28cc1aa807d1da2 0x49c205829f09ee 0x3c843f586910d0e 0x21543ff88f91dee) (w 0x21545e78b710dde 0x165c78787ff0dde 0xd563f588f9024e 0x242a377c42916dd)) (q (w 0x36ac21d48f981ae 0x2dbe1ca878e9217 0xdca2cbc5970f1d 0x35fc34080691952) (w 0x2dc60ab838b001e 0xe4c5b884bb1cd1 0x3c8467d8ef696e3 0x7546814b7196e2))) (q (q (w 0x2f46538848a979f 0x2f9e710823911b1 0x2fae7c88f351f95 0x23ba5f6c29f0bd5) (w 0x3c7425f84f51552 0x3bdc70286811e42 0x13d25f7c3550ce2 0x30067908bff8936)) (q (w 0x3c8460084ef0989 0x19ec600817d1926 0x1ebc5544c019e42 0x30866008f1d11de) (w 0x300461087af09e9 0xd543388bef1e42 0x16fc2038f548f5f 0x2fbc1c787af0776))))) (q (q (q (q (w 0x16aa3d7cf211dee 0x484269825909de 0xf3c7c88dcd0f82 0x3bdc79086871bbe) (w 0x10ec60a87e897df 0x1f8c3488f0b0962 0x3c3a600c7dd0f2e 0x3c74477815117de)) (q (w 0x3c8477b87af17a6 0xd5433888e106ea 0x2ccc2c18c0097df 0x3a1c1db81731803) (w 0x2fbc27b840b07f6 0x3ea40da818d1dee 0x238479087af0a42 0x300260ac3550ce2))) (q (q (w 0xedc0b98c150342 0xfec74388e10f5e 0x3bdc5f784f70816 0x6341aa86711e42) (w 0x30562c18c3e9803 0xca610cddf0f31 0xf3c4d7802b023a 0x3c3c2548799008a)) (q (w 0x3a1c5f784f51802 0x3c841aa86710f5e 0x11d60a88474808b 0x61403c81d517d5) (w 0x1e67d8868f0312 0x2fae7d8868f17d5 0x4ea022c0450d05 0x23bc021c043022a)))) (q (q (q (w 0x1f641da8f1d00f2 0x3bdc5e98e091f52 0x19ec31283550ce2 0x18ec17c82f3008a) (w 0x1f6203cc7af076e 0x18941aa867117d6 0xa9c4444beb80f2 0x7640d08f8d0fb2)) (q (w 0x3e445f58fa90a42 0x1fa43438fb100f2 0xd543388ef70b72 0x22143e04079808a) (w 0x160c343852117aa 0xe0c15b83049113 0x19c434786871b9a 0x1f641d182a30202))) (q (q (w 0x5cc34386690636 0x6bc10e87970fc6 0x3e943388bd50f82 0x3bdc2dc87e917a6) (w 0x3ea42c18f910ce2 0x2f4c31a8fa51112 0x16e43f487af00f2 0xd543388ef7008a)) (q (w 0x11d434284f4843b 0xed410e8f0f02a2 0x3bdc3d783b717a6 0x18d4022867b1e42) (w 0x18d47d28c1500f2 0x3bdc3d78bd300f2 0x23ba10ec68100f3 0x30821c1cf1d1bbe)))))))) (q (q (q (q (q (q (w 0x3c841c184f50952 0xe0e1aa86710f5e 0x1a1c52e8af11f61 0xe8223acf91035a) (w 0x11d474346858d0e 0x19c43d7837511c2 0x1a041c1807906aa 0x34cc7c6407980f2)) (q (w 0x21745588fa88707 0x102c3ee821d11c2 0x1fa403c8f0f032a 0x19c402285af0b72) (w 0x1167908ef706aa 0x1e6669866f1e61 0x146410ec4e30875 0x3d4423ac6910d0e))) (q (q (w 0x2bf2271c66f1596 0x343c42c839308ce 0x2f9c71082a919a6 0x3c8434384e30d6a) (w 0x16e4565808f0cde 0x19bc7a989711cd2 0x329c04544679596 0x1ad61ba8d3689c7)) (q (w 0xfec6bb86911215 0x27345658e690b56 0x22260eb85228f5f 0x1ebe52d82430f5d) (w 0x1eba271c12709c5 0x36ac32486910d0e 0x40723d7c453090a 0x39a4343848f0b7e)))) (q (q (q (w 0x23c2c748e190aa 0x74c3c7458f8d0e 0x2b2c3d788e10b1e 0x114c42a8649024e) (w 0x138e2718f2a8f5f 0x23862908f2103a2 0x16bc34183751ac5 0x1cd44708d050bd6)) (q (w 0x147422987af08f2 0x1924348868710aa 0x1a1c4a447af92e2 0x25c43d78e690c92) (w 0xe5479047af824e 0x1842485c78f11c3 0x2f9c3b8845309fe 0x2f143418cd30716))) (q (q (w 0x39a479086870b72 0x18463d78839105a 0x16bc2dc85eb10a9 0x20b434385049293) (w 0x2bc63d788391216 0xe8c57a831b0cd1 0x1a1c2f485630d0e 0x20e40da86490d22)) (q (w 0x16bc79083930f5e 0x2f5673485b910aa 0x2f542d386930a65 0x20b40da84ff08ce) (w 0x39a43d788391216 0x2522233caf108a6 0x252673486910d0e 0x1dc41c586490d06))))) (q (q (q (q (w 0xfe2578cf2108ce 0x1c242c180490796 0x3ac31d83bb19a6 0x184a5eac0f101de) (w 0x62c384865f0172 0x7545ea8c81030a 0x1cd427180b98716 0x2dfc2348b711596)) (q (w 0x1a042df85b910aa 0x39a43438bc50d06 0x1ebc41c890b0c92 0x138e2298f210716) (w 0x119e233877115e2 0x33c10d80b51401 0x2aac22684490776 0x16fc2d080b90c66))) (q (q (w 0x2f6c02386830d02 0x23541d0875706ea 0xe4c66987d50d26 0x94c12b86491792) (w 0x39a442a8f2108ce 0x20e448581b50d0e 0x114c2c6801d0f5e 0x2b2c73484690e6a)) (q (w 0x1ebc41c885508b6 0x6d43438516803b 0x13fc27187708173 0x242c416801d0172) (w 0x184200ec7af1072 0x7600e8e691662 0x1a1c28c89490cb9 0x6d4324882d1e42)))) (q (q (q (w 0x743d788391216 0x1a1c4f7401d92e2 0xe141c480788173 0xc9418140cf9e42) (w 0x119e03e8a5a84a7 0x39a40678e3900f1 0x2c1c290882289c7 0x25c46ab86118342)) (q (w 0x20ac1ca801d0cde 0x138c11a823d19da 0x743378e691e42 0x20aa11ec2e70636) (w 0x355c41542e799da 0x184e19289d489c7 0x2d3c324c2e905a5 0x4ec05881388cbb))) (q (q (w 0x364069809f0163 0x3cac32e800b001e 0x25c43478d050c26 0x2d3c3e4823d056a) (w 0x3c841ca801d0cde 0x1cac723882281a7 0x6c45838f2b047b 0x743378613835a)) (q (w 0xe8232ecd0512e2 0x20940b983a31d1a 0x17c0b487c90f4a 0xe4c233824306e6) (w 0x19bc79083510d0e 0x25c414f80d3003a 0x1a1c32e82fd0cba 0x18c2d942fd92e2)))))) (q (q (q (w 0x16ce1498dfc88cf 0x16941218533051a 0x33c5f384670b56 0x39a42dc807d0d22) (w 0xbf441585b90d06 0xbf6734801d0cde 0x1f220c0c1530301 0x2dec57e8393064e)) (q (w 0x345441782f90302 0x37d405a80cf1a1e 0x16dc23d82ab015a 0x19bc79086870b72) (w 0x28c04f8971003a 0x39a417e800b001e 0x2d4455882a816b 0x1a1c4b8801d0cde))) (q (q (w 0x34406b80b088cf 0xdd4146824306e6 0x2b8418d8f2b0d0a 0x1a1c1c987c908ce) (w 0x34c03e8f210d22 0xbf4005800f013e 0x19bc05a882b053e 0x19bc3088971003a)) (w 0x2c67908395003a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943730269941452245670600161051754510),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,18278953995427402765298726676537360418),(14,133055537700978),(15,70427603630808318149271692),(20,127008760782983),(21,1171591),(29,16241320050),(32,36574175502952481587470368),(33,905324690440093831),(34,1089973374942265467),(37,596751179678757247349001887889),(41,90069032322399539177029670),(60,8929206015361780351099),(63,24181431194046605044023303),(69,133053457252406),(78,6862891440529069260833),(82,9187559539074044993686),(88,133055537864827),(92,851247953900601376),(101,4543774787473436241304043255873672),(103,1089990969276039291),(115,1040451924338589843),(118,64383048328715367900954771),(122,129),(127,1012654900665982928595003195398),(130,117570471175457090184601610),(132,74962256289190918019350625),(135,13429720619805338599467),(147,16241279009),(148,36574396877392164984201248),(170,74961887142613322904313953),(181,981886983952629915),(182,123709286916303),(186,9135411188751258165245873797788206449078548275226),(187,6715331001493094449206),(192,56826413324833400558870668),(199,8301530287958288621582),(200,16443416774),(201,1117021362663121002),(202,120410080534685),(203,1040455772629549190),(204,1058470171944542378),(212,73148498570856949995421830),(217,6715335448459684864017),(222,85771571437601),(225,123155504037921),(233,15100797073),(245,194621209395299),(246,74962256293718157952106630),(247,94018043199622),(248,98416089710726),(249,124804368777350),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(258,72846303851798961763590289),(261,10847144912192706764806),(266,100066833784966),(267,126456052383911),(268,126455112851590),(269,126456052375686),(270,37178527655730861717446670),(273,13282196230454150496295),(277,297137347494716231541116469282),(278,1044962120431968425),(280,2596448046726633469427593897181216),(286,981868837849481232),(291,16712081486),(294,136905372590158),(295,10994736881380184383498),(297,4353724365611158781977),(300,102266125508746),(301,128655344107691),(302,128654404575370),(308,94015626543118),(313,1040418382992457758),(316,515044717463179285298995609736),(318,61661120465599488792330378),(320,130302598029450),(321,8744535901645330137228),(322,4095469951328608059418),(324,4243251068951186563121),(325,136905372819534),(344,16107577488),(345,70376932425838),(352,282282671486287056044932120607),(353,11289920815357093109778),(354,1121524415823773900),(360,837769598330101906),(361,1089971177462849682),(362,1089973376486105234),(368,8043618165941666365563),(369,55616380669045303061651592),(371,8671014669615618719834),(372,1482931),(373,39216647955993635042601702099306913932),(374,1085487920612253835),(379,70376932425807),(389,510079659085119510680716787846),(391,136904768807138),(393,1121530459916132503),(395,13289054375),(400,123617129618052973334986786),(405,9039999101135031689382),(413,136903023091790),(414,4888456902748644600041918776328332),(419,986400482003247251),(421,136351858475160),(422,1058466322915647630),(423,136351656902713),(426,16241868914),(436,1044936279223894046),(437,6973675491067398676618),(449,40212919757245405844864214437588500545),(470,133049095176302),(472,8929309629489828135026),(473,14794739153262386675778),(480,4501415426636164587551),(481,1058460275534569670),(482,1468229558448218118),(504,109412682498185),(507,1049431081818857606),(511,12175328519691929477130),(526,15101198369),(528,576527830432489551),(530,7342335626572483805222),(531,4722803382066581446688),(540,495439944778072134),(541,495439944778072078),(542,495439944778039310),(543,495439394686681102),(561,62871780292669494613074056),(567,136902889504952),(568,5903674262249404506251),(569,8188248174),(570,37178048031371698632917006),(575,1121530463070601422),(584,1080987069898670224),(585,1008923428546789520),(593,8707921672962785812686),(598,128658296397888),(600,20439172595090180725005340551705518108),(603,1116992773347090489),(604,4722911454160832634897),(605,1090000312977154171),(623,133054866538592),(625,8855418989581737328672),(628,549489738181656602),(629,414381198463688730),(630,549489187821797402),(633,48362825755862776908226697),(642,4722803382066648178717),(643,544988886527975456),(644,123155973406774),(645,376377297995137155585047527448),(646,8892371089404626256054),(647,1121528814205984993),(649,16309199026),(650,56825306493165181198278796),(651,576514084792107040),(652,576514084792041504),(653,576514084523606048),(661,136355885244595),(662,14295441555),(664,15705358563),(665,16242229475),(666,16242262243),(667,128658297176175),(672,66196436751851299744768014),(673,114363102224523),(676,495439394686681119),(677,1117005969499996217),(679,495453140528185399),(691,8634112134683976319087),(692,9150593952648576835612),(693,2271889873848535090615370587144226),(694,13282196222757367775272),(695,7301964598591474088643648282755110),(697,131952066560058),(701,1040442028130115750),(704,1053968767246000158),(708,1094503367412687055),(709,129207314407563),(711,599200157689443802447736078367),(714,1053909390396850243),(715,16241279006),(716,8080633231483922407438),(729,1085496718316085297),(730,32947139713123221101887532),(731,1085497266461343889),(734,136905372786901),(739,4722659247085215539225),(742,1012669107979486760398422941730),(753,2596450522304480526742089292513312),(755,927803652893900897),(766,136905372278937),(774,136905372786857),(775,1121528809910419486),(776,119857371365409),(777,599228871301018169869968089119),(779,1008889889078911009),(787,1675403390463148084),(790,136905506594969),(795,1080992019109970070),(796,134703866249397),(804,133053122240658),(809,299615645720186729164557385760),(810,576527280676577368),(817,136905507012792),(828,14905523216990761336890),(837,63172277740117775260721295),(838,131957100494959),(843,481928594797756430),(844,7637672709877644050571),(845,5903665253401217884300),(846,544997684567400496),(852,14351864145614343323654),(853,38689795687284131097870353),(854,2312442300355490579888528234397714),(855,14942159955973048975366),(856,14315123789751604543522),(857,15089887040847405711394),(858,15772262461),(861,3318037),(862,133056611442752),(863,14647165183078376472610),(864,14794739135668052885538),(865,14499591248083033849922),(866,67078129066049),(867,120410416038027),(868,3186983),(869,1035947773545898086),(870,3186987),(872,3186995),(873,14315123807345938333762),(874,495431695957483537),(875,80273610948675),(876,1116992773750186014),(877,62125225795601),(878,14647165200672710262850),(879,15053083661530871676982),(880,14942313105852063088706),(881,15052993570294320398402),(882,3187015),(883,3318091),(884,297135835857880420980431011864),(885,1121528812528042168),(886,711649014735487006),(887,7564079388915934544008),(888,3252579),(891,3252585),(892,13318999609771288756258),(893,247606446115881704746322771996),(895,1035908187906162790),(898,1819521877275213875),(900,1089951383434608754),(901,1080944184179867760),(902,47153494035810483368894497),(903,1116972981198831736),(904,1053922586415644778),(905,544971292731129894),(906,508960089509019662),(907,414381198463688735),(909,711654512695713825),(911,120410483581067),(927,684627416971264024),(931,119859250683968),(942,62126769389606),(955,1090000867430719627),(970,819735405792378934),(972,837749804301860922),(974,644075225155715142),(975,4464621029226963206169),(977,927821796849270862),(979,981864992377716826),(981,8265082710607321956496),(985,15101173963),(987,579423646275164647812227350559),(989,35968458011863079626997791),(991,102266997989527),(1069,16309248198),(1070,15100797085),(1071,9664602161),(1072,508960089509019718),(1073,131956832059503),(1074,16107610289),(1075,113813011112078),(1076,1720391),(1077,936862535436583047),(1078,98968060395688),(1079,16108011631),(1080,8634058125027579117706),(1081,576496490189684753),(1082,4353927053985891008567),(1083,1058470170803519626),(1084,9150621011629736509529),(1085,70730646936120298371702907),(1086,9150666047626010296409),(1087,770202407363797126),(1088,1058459725644046478),(1089,4722875425365424341009),(1090,557129238669591931213530480695),(1091,1094503917638443206),(1092,123709018054809),(1093,4722803380417380745247),(1094,436897547735801887),(1095,576525630872182843),(1096,927843786075037774),(1097,8855148803293056737310),(1098,9150670554528199868616),(1099,72544035498873317027749938),(1100,129207314825423),(1101,9150675063626660593871),(1102,4722911482203211235383),(1103,13960339591),(1104,8596714223584733085734),(1105,116562259992721),(1106,954876934080757899),(1107,56628540211242),(1108,269902968788123804504984715298),(1109,576522879072927776),(1110,8855419025868775497821),(1111,1080949679992578107),(1112,8043618172539943731256),(1113,954876934013632657),(1114,13288808583),(1115,119859250684011),(1116,131957100691567),(1117,136354878374007),(1118,4722875442960026304529),(1119,981868288160776225),(1120,8375353294700218466342),(1121,495454786842656782),(1122,8264857500385557954656),(1123,123155906691105),(1124,1094477525801844870),(1125,1121523862779265176),(1126,14027399318),(1127,36574359983911165934223398),(1128,1085484072322023622),(1129,8892366588004559020166),(1130,4722875425365357223961),(1131,16375980203),(1132,132506923630800),(1133,132506923385002),(1134,136905506832562),(1135,74962293200719308109021391),(1136,133055537995899),(1137,1089987120515678387),(1138,133057082056892),(1139,4722803382616404000799),(1140,14698102931),(1141,544971293066715168),(1142,1121513413794078752),(1143,707150362641645626),(1144,80273610948672),(1145,1008886590141939808),(1146,8928800655104251723824),(1147,127007553347786),(1148,14698078355),(1149,120410416455834),(1150,129207314800794),(1151,10671480967),(1152,16710967353),(1153,8080610766820489085070),(1154,1117005969500332110),(1155,8855085734205367779366),(1156,1117015865104793657),(1158,16712097976),(1159,70376932425835),(1160,981870487184056384),(1161,716152614697943104),(1162,132506722107597),(1163,136355683164224),(1164,136351656632384),(1165,1117015865104982112),(1166,136905506963634),(1167,1094504467595583658),(1168,1103515514066919603),(1169,70730240968139637733556378),(1170,94015156838448),(1171,87421308977216),(1172,16712098024),(1173,8855364996969045753910),(1174,132504909906065),(1175,72544183090852949462925326),(1176,914317595439652998),(1177,7674777888648294695046),(1178,128657491705979),(1179,120410617798795),(1180,1080992564033478686),(1181,1035941174596984862),(1182,74961887021007882399752251),(1183,133048558297137),(1184,13825335360),(1185,16308756627),(1186,8855121781696299016225),(1187,98416425255046),(1189,133605831123130),(1190,614073271218660243774370218009),(1191,14295416979),(1192,132505111175335),(1193,9150670557827942449320),(1194,4722911454162711928864),(1195,8486340030308973068315),(1196,16108044399),(1197,70727768834179844021018648),(1198,128657893744736),(1199,15772237997),(1200,1080987070167130256),(1201,1040445877024596103),(1202,87421308977176),(1203,517946946456313882),(1204,136351858475181),(1205,101716705247376),(1206,1085487920881213647),(1207,1035947773277192231),(1208,133055537700928),(1209,544999333096251417),(1210,7674750867052342616200),(1211,97314161377294),(1212,4722875450107926159377),(1213,576525631207882843),(1214,495454786842574862),(1215,508967235394813966),(1216,4353683833213707083801),(1217,936862532081139847),(1218,7711315545692685828144),(1219,8265127720761850642528),(1220,4353724365610353369110),(1221,806209208243904534),(1222,986404329086156979),(1223,797207507151290400),(1224,1116976274834137143),(1225,806211410689744922),(1226,1117021362931564587),(1227,15638012054),(1228,14698143891),(1229,16175079631),(1230,436899196600541213),(1231,531481384637095958),(1232,132505379938511),(1233,495452587550916622),(1234,129207784136843),(1235,1058466322848465038),(1236,72846488503903778604712080),(1237,129207784038539),(1238,4722911454162376327200),(1239,13288923274),(1240,132506923581610),(1241,8966135548799832473746),(1242,1085497817022742734),(1243,1933429),(1244,4722659249284775665693),(1245,127007821758663),(1246,481935193277063182),(1247,1998909),(1248,1121528814205804689),(1249,16376537323),(1250,9150670557277851328681),(1251,711635265403674654),(1252,517972787932479526),(1253,36876591447815424003498039),(1254,8744333213820420489264),(1255,8892389113149722820777),(1256,120410080764051),(1257,74960116115567355575533600),(1258,4353683833214512390169),(1259,4464643520833666670617),(1260,8707921659761397202958),(1261,134152902312092),(1262,120410617634963),(1263,16309248154),(1264,1933493),(1265,127008761307302),(1266,594281948618137126052138016799),(1267,71032730763035317487394954),(1268,1085481323139809415),(1269,1540205),(1270,1085497268072218825),(1272,64078972100324597892792456),(1273,127558852665510),(1274,116562125750422),(1275,7342335626572483805239),(1276,1080966174814453809),(1277,1058466323049865370),(1278,1080967826968477808),(1279,16711852220),(1281,131951059542065),(1282,1094501717742616780),(1283,1035951071812124711),(1284,136349642858551),(1285,1040445877025054862),(1286,680108418610380838),(1287,1843233),(1288,123708951322774),(1289,1368199),(1290,133605361270938),(1291,127007486197902),(1292,114363102093451),(1293,986402681496617099),(1294,614090803521065507914061922360),(1295,132505044336841),(1296,14094131347),(1297,13959430208),(1298,8855279414832968810608),(1299,9150670557827942711496),(1300,123709286867094),(1301,1117019165250478158),(1302,851282596235452572),(1303,102261762555947),(1304,115462613680263),(1305,14698496147),(1306,43435071717393),(1307,1121530463741853896),(1308,8080619758623225168006),(1309,15100797079),(1310,1085491219147604166),(1311,136905506603160),(1312,132506252378321),(1313,1008919576832491553),(1314,1053965465220816927),(1315,508967233582784529),(1316,1933373),(1317,1080964526017429616),(1318,120410818969754),(1319,508960090112655377),(1320,932353984919879819),(1321,7637843847213575487627),(1322,16309248150),(1323,129207314784410),(1324,1121528813870399654),(1326,136905573867689),(1327,16712106153),(1328,1080979917300957243),(1329,16309248202),(1330,127007620407462),(1331,1099011915513651410),(1332,1999021),(1333,1053962723422486732),(1334,16376537293),(1335,544971293066723360),(1336,1080987619922919581),(1337,8188248171),(1338,9150670554527931408584),(1339,4058644027621966602257),(1340,8855419042361449373723),(1341,120410684883144),(1342,70727916245988002899689503),(1343,481939042305957930),(1344,120410281820299),(1345,7785453852792479875210),(1346,127007687565462),(1347,576527830432210975),(1348,900821639964467334),(1349,711654509541597217),(1350,129207784661197),(1351,129207784562893),(1352,936862535235395729),(1353,508966138500882511),(1354,4058720588815631785998),(1355,4058720588815631900689),(1356,1085494518957400233),(1357,123705595469969),(1358,75264634813603872468910150),(1359,8043618172537729196065),(1360,14094360755),(1361,1116994966062047287),(1362,126457931743432),(1363,123155906789409),(1364,1720455),(1365,114363102478471),(1366,508963937799643153),(1367,1085491219147604103),(1368,508966138030972993),(1369,1117024664621293736),(1370,15906644173),(1371,7859263322892843270280),(1372,711599530671603742),(1373,1121523315976364201),(1374,4501415414540529909791),(1375,136905574195431),(1376,16712098028),(1377,129207314825421),(1378,481935191867539487),(1379,7674566194725924208775),(1380,4722659249834531463193),(1381,1089990970416521294),(1382,508950193568473105),(1383,1085497266528428203),(1384,4058644027621698166801),(1385,1058466323049701515),(1386,1080961227147001990),(1387,133604958249113),(1388,8707921672962785788108),(1389,16309387477),(1390,15503868111),(1391,1121528814205984976),(1392,4722659247085215547417),(1393,4722803380417381130272),(1394,4501442453732627988506),(1395,136905506963666),(1396,133605831123122),(1397,576527830432440399),(1398,1085462078800461854),(1399,4722659247084141748241),(1401,134156526633164),(1402,9150675031732970725408),(1403,1121529914053157077),(1404,1008889883709939743),(1405,132506251927697),(1407,981886983818403975),(1408,576525630872313915),(1409,133605361328333),(1410,129758144512173),(1411,981871586695659553),(1412,127007687368839),(1413,78621994049584),(1414,576527280475324507),(1415,1117025214175510701),(1416,4722915986902954401823),(1417,576496490458120209),(1418,576527830231138359),(1419,1008919575892967457),(1420,16376094877),(1421,8892389113699881304268),(1422,16241320039),(1423,8929160994205020799078),(1424,1053965468711075873),(1425,481935193277063238),(1426,120406859178123),(1427,133049095176271),(1428,136905573720215),(1429,1121528264315732168),(1430,16712081519),(1431,8929305062664120975425),(1432,16175161525),(1433,136355684122836),(1434,14094033031),(1435,7383099186952775381948749146832939),(1436,16175161405),(1437,8892389059813542461457),(1438,14094164121),(1439,8375371313497579864114),(1440,15839142061),(1441,1085496717511106767),(1442,133055538430150),(1443,133056410894537),(1444,132506655146185),(1445,136904701657289),(1446,15503794326),(1448,132506990485680),(1449,13288857753),(1450,16309198998),(1451,127008761110663),(1452,15503401095),(1453,132507057684680),(1454,1094504467595583690),(1455,16309305557),(1456,1044962120432017577),(1457,13289054361),(1458,127558852616358),(1459,133605830860978),(1460,133605830877365),(1461,130305953980587),(1462,37177383831479907824959519),(1463,133053457252382),(1465,103916332474506),(1466,6936696433977169420427),(1467,1094495119531548811),(1468,1269907),(1469,8043492070646436339745),(1470,129207314636939),(1472,1035914782559707169),(1473,1058470171944542347),(1474,129207784661131),(1475,127008761258150),(1476,15839223963),(1477,5829828728713110102049),(1478,581900130225998084411711160368),(1479,4353724365610353418265),(1480,130307833028779),(1481,15503376519),(1482,86871888822305),(1483,116561924006023),(1484,132506923450569),(1485,37178822911735624655888406),(1486,133605830910133),(1487,133055538405577),(1488,1053962723422486667),(1489,136355684163789),(1490,4058765631409378418702),(1491,8855085744100032839712),(1492,15503450247),(1493,508960090381475872),(1494,136905372819625),(1495,9187564043226314096808),(1496,1085496718383489169),(1497,132505379938449),(1498,12483543095),(1499,15503646855),(1500,37178638273130614130737183),(1501,133605360902291),(1502,14698127507),(1503,136905372786914),(1504,136904768413877),(1505,15839223981),(1506,15772115117),(1507,16376094901),(1508,16711639221),(1509,129207314784443),(1510,4543695553870128572376666044727432),(1511,7416298266895443984529),(1512,72543408431218736261300381),(1513,15772000413),(1515,136904701305001),(1516,6752269527285920612497),(1518,13758857389),(1519,1121523866068074649),(1520,1094498968963309715),(1521,436899747295928345),(1522,8892393620597372199057),(1523,132506923434153),(1524,130306826453197),(1526,4722875450107926020161),(1528,15638208713),(1529,127558852821199),(1530,1058470171474780360),(1531,8855364983774906269738),(1532,136905305669845),(1533,1121528264047296712),(1534,1058459725174284427),(1535,14698586266),(1537,1103511116020621519),(1538,136905037021384),(1539,1117025764267163848),(1540,132506923475155),(1541,133055538389193),(1542,133605830647955),(1543,1058470171206344843),(1544,1090003616747274442),(1545,123616834470152191827386402),(1546,136902687924377),(1547,72845455256526777952116878),(1548,936862535235281035),(1549,133605361311883),(1550,1058460275534078091),(1551,16308953235),(1553,16308682899),(1555,1085496716705276043),(1557,851282596369686674),(1558,133606435250389),(1559,132506923376816),(1560,1121528813870399695),(1561,495439944778039327),(1562,1044962120432017543),(1563,127007485673606),(1564,1085482420772519966),(1565,133605831172274),(1567,136904768299161),(1568,136904701190297),(1569,130306356682952),(1570,5903674262249538740366),(1571,15101231311),(1572,16711614645),(1573,16711647413),(1574,495439944778072095),(1575,136905372532924),(1576,16712081633),(1577,680108418677530674),(1578,111611974123661),(1579,74962367014719950362837190),(1580,116009685147786),(1581,13892763783),(1582,1053962171786944566),(1583,9187428909396083916950),(1584,1053965468308422689),(1585,1094503917571096746),(1586,4722875446807444717585),(1587,4722875425365692776465),(1588,495439392941621279),(1589,576522879072960544),(1590,14315123796898967068706),(1591,4722659249284574347289),(1592,14905419607257672720418),(1593,136902553567369),(1594,819754099772031030),(1595,927841586246377526),(1597,16308936861),(1598,16376094899),(1599,123708950970513),(1601,549504033108009025),(1602,62871485144761566481203340),(1603,846764701413171340),(1604,1450157),(1606,1085497266528559277),(1608,14698111123),(1609,14698586314),(1610,4501501008774590709819),(1612,581892875490488775919251619888),(1613,91816603287566),(1614,114363102011527),(1615,11031603344631304355874),(1616,8966135553747634798738),(1617,1121529913650462902),(1618,4464643520832861364249),(1619,508942495712018457),(1621,981872140075745370),(1622,1040455772025569414),(1623,15503843478),(1624,4722659249284238778385),(1625,1080983769819603056),(1626,129207784546474),(1627,8265082711149896015921),(1628,5903674262249538699403),(1629,1040445877024710791),(1630,7859141725703306944662),(1632,113260302041103),(1633,544997684567400513),(1634,508960090113040416),(1635,716156463526002742),(1636,8855274911783164182555),(1638,113257281601585),(1639,1121530461661241528),(1640,113260301385743),(1641,1089970077414260850),(1642,837768498281513018),(1643,810742502202261534),(1644,98967590600768),(1645,1094503917571063974),(1646,1094503917638443174),(1647,129207784284330),(1648,1080977169931051089),(1649,72540013752867680422395929),(1650,9150287705671201398812),(1651,9150566928848098377817),(1652,1121528813870252205),(1654,132506923630768),(1655,113813144912019),(1656,136905507045564),(1657,945855987910377618),(1658,123709286916241),(1659,1085496716369961130),(1660,120410080518283),(1661,129207314391179),(1662,576522881690370096),(1663,544988885588344857),(1664,8892141388778314014750),(1666,1089990967195295774),(1667,436884901741330463),(1668,1121528814205984944),(1669,132505111339181),(1670,16174776493),(1671,136905036882101),(1672,16175079636),(1673,8080619762471717273746),(1674,134156593750204),(1675,2039989),(1676,7600770206281679372330),(1677,16712040629),(1679,120410617634973),(1680,73148498570860252624437448),(1681,1062978719843827884),(1682,15839109291),(1683,5829855740962542395422),(1686,128108541395150),(1687,4169401060405050613791),(1688,1058472916629209118),(1689,38689795687284129957158929),(1690,12281397278),(1691,15772262588),(1692,8855364996965891448886),(1693,1121524415823708348),(1694,481928595200499729),(1695,14027432124),(1696,508963939007725616),(1698,576527829895536695),(1699,129206643695786),(1700,4501298320399858393117),(1701,927841589400092687),(1702,1067468024075223221),(1703,58827831902222),(1704,436884901942657053),(1705,544988887132012576),(1706,123709018071185),(1707,62126769504288),(1708,837756402579759239),(1709,981899631557959818),(1710,132506923581613),(1712,702614872478982169),(1713,576496490458112017),(1714,8265069165717538734161),(1716,9150639029324163661929),(1717,1116991675178483832),(1718,128656685785152),(1719,128103306305670),(1720,134700644655253),(1721,124806650757288),(1722,98967590600871),(1724,4058765624810899111967),(1726,16309248135),(1727,120410080764061),(1728,391232578466561740325857394718),(1729,136903225057464),(1730,122407429003676895716900930),(1731,824245603361079320),(1732,576522881690361873),(1733,1080950781651591198),(1734,1121521114201645228),(1735,810742502202212376),(1736,62871558931738411075223692),(1737,1053941280395296874),(1738,2596428234849489828522301130530833),(1739,98967590625448),(1740,927840490828922958),(1741,1035941176207327271),(1742,16174915772),(1743,132505379864764),(1744,15705358447),(1745,981870484633411611),(1746,495422349840211985),(1747,8265123242997524987979),(1748,481918149437243418),(1750,128655343706227),(1753,549505682912428129),(1754,1008905284121591904),(1755,711654509138894875),(1756,1008926173902356513),(1757,1035926881885814886),(1758,569508639837213497453841956912),(1759,1117019163639873575),(1760,481917598943141905),(1761,1085494517682217105),(1762,133605361328329),(1763,4058639521273291726862),(1764,15101141191),(1765,129207784399021),(1766,4722659249834464370713),(1767,94018513068170),(1769,1008919572671356943),(1770,43433930833951),(1771,132506923581626),(1772,16107307057),(1773,15705161839),(1774,131953811923116),(1775,13490135175),(1776,72543223797119520225738892),(1778,945855989319712920),(1779,8744693534779314937998),(1780,2373324208112046637570627813646370),(1781,49519706133885707933737775932218081319),(1782,129207314800787),(1783,914292853273387022),(1784,1085496717980704954),(1785,1058466322915647623),(1787,1085496716705767594),(1788,1062978719374221482),(1789,4243043903368260198426),(1790,1085496718316142761),(1791,544971292731113504),(1793,16712097980),(1795,508942495779258400),(1796,15100780697),(1797,1121528814138876080),(1798,4722875449006535335984),(1800,130299309342779),(1801,132506251944081),(1802,1121529913650503862),(1803,16175161532),(1804,136905305702613),(1805,14942159955973921456143),(1806,16309199036),(1807,1085496712611577990),(1808,132506923434160),(1809,15100797081),(1810,851243555451494426),(1811,1058470171944542394),(1812,1085496716772851885),(1814,1089999762885664792),(1815,1094503917570941109),(1816,1085497268072161425),(1817,846743257983279169),(1818,1085494517279621265),(1821,1013430326843285711),(1825,4390820543233157103630),(1826,1067411941666447419),(1827,15100747921),(1828,544971292730982417),(1829,127558851551271),(1831,123709286514833),(1832,131952066560054),(1834,9187559539075454533801),(1835,1121528813870096557),(1836,123159127646304),(1837,1117021365884346474),(1838,1035941172583809142),(1839,15436726383),(1841,73148867037286540993888281),(1842,15100780689),(1843,16711590041),(1844,133056612221051),(1847,56628540211214),(1849,1094506666551582924),(1850,544997681681326112),(1851,1053965466362183771),(1852,1089999766509543502),(1853,1053962173397557326),(1854,16107815023),(1855,74960116079538558556667936),(1856,113259361861647),(1857,1085496718316085393),(1858,927840490828734575),(1860,8855419025868774957083),(1864,3948040130970779901981),(1865,123314123386407213708361757),(1867,711631420401696798),(1869,1116992773615968284),(1870,136905372786872),(1871,508960088569348128),(1872,779210707002671249),(1873,136905372393641),(1874,133606770761839),(1875,6863008500583537827867),(1876,1121528813870219464),(1877,7563885732483294199953),(1878,16711852216),(1879,1089999768120156262),(1880,55617266144289887205113992),(1881,481920898216222737),(1882,815239504021635225),(1883,851282596570955932),(1884,35969712453515984687595551),(1886,463914196019839007),(1887,1085494517749383337),(1888,1117025762320244814),(1892,62126769537056),(1893,544992184123187250),(1894,69519064343939762495045662),(1895,1089999763288317982),(1897,1080992568060108912),(1899,576496490189676561),(1900,1117019162029252638),(1901,1080962878159519856),(1902,927827291655487521),(1903,594245071879327059109264850984),(1904,9150404786069051392064),(1905,134151224402075),(1906,8966198612391372660943),(1907,13893034119),(1908,102262836715584),(1909,98967926169768),(1910,128105185681579),(1911,8929043885775195013239),(1912,1089957979229143095),(1913,126456051982451),(1914,8633913994994351669371),(1915,133056611958907),(1916,72541379032618710876815390),(1917,1053955574985613390),(1918,1117012566570098778),(1919,1117021362931589240),(1920,1053944577990287390),(1921,1117021365079072888),(1922,1035947769317908582),(1923,1053944579600900150),(1924,1080992565912535083),(1925,927843788423381007),(1926,1053968764628787306),(1927,1089973375009251358),(1928,1116971880411488272),(1929,981886983952359454),(1930,136354877857856),(1931,1116994974384054330),(1932,1080990366620901488),(1933,8670956114573656211590),(1936,133055538217083),(1937,711652310518341665),(1938,981886983549706264),(1939,1117024661198004336),(1940,1035927980054863896),(1941,1089990966792642584),(1942,981886985562972214),(1943,8707921659766498533514),(1944,981883686357368922),(1945,72846488553444473883279498),(1947,16711606453),(1948,1094503917571096749),(1951,1121529909959033000),(1952,1080992565912625264),(1953,120410282090635),(1954,1053968769125146726),(1955,1035948325114331336),(1956,1117019163908300858),(1957,1117024664419229808),(1958,136355684073591),(1962,8707921659766498492554),(1963,1117024656970113136),(1964,1080990362393010288),(1965,1089997567486255182),(1966,1103514965116666063),(1967,1058470170803527819),(1968,8523332624589384106118),(1969,981897980947685454),(1970,14698373267),(1971,8855419053355559501905),(1972,8560244127685135614088),(1973,9150625492688973152376),(1974,7600743167640612773912),(1975,8043618117555973234715),(1977,8670987639219748421766),(1980,133605360918667),(1981,1053965471932342368),(1982,435805674616520401644369838214),(1983,4464643554371925901368),(1984,43433930866702),(1985,16174653597),(1986,8043483056850581823504),(1987,130304208887976),(1988,9150675064174335721653),(1989,4722875450107926216769),(1991,837753101829955608),(1992,1089973374606598168),(1993,1053944577587634200),(1994,981886983012835344),(1995,1053921485226065969),(1996,72544183090852946040463403),(1997,62125628506126),(1998,1094498966211584147),(1999,8486484144393913065499),(2000,8929210531053753647218),(2001,936862535571259531),(2002,8929061900173704495227),(2003,1035930177131929702),(2004,1089994267609227360),(2005,1080966173405634672),(2006,1090003063702249584),(2007,1116994970424639603),(2009,9150566911255912357917),(2010,1053965470590263392),(2011,981871590654828571),(2012,986403780941152395),(2013,9187573055373639852232),(2014,1117024664419237999),(2015,1094503916765397131),(2016,14698340499),(2017,544997681681137689),(2018,127558852591799),(2019,86871619936289),(2022,837753100084658209),(2023,8855473063568490938479),(2024,4169446099150908809286),(2025,720662262310920328),(2026,119855022694464),(2027,1094498418536603798),(2029,594274088903267746069345321100),(2030,132506654941367),(2032,981870487184031777),(2034,69520835506141546863394858),(2036,1022419930287661190),(2037,101712409403424),(2038,1080990366620844071),(2039,510087517065868848042676273194),(2040,1053928081825996833),(2042,8855364939789139116064),(2043,1008919576698273825),(2044,8855446047466539458593),(2045,9150593953745940783137),(2046,8264961087019841667105),(2047,4353895502947090161689),(2048,579425457450041549144214405175),(2049,1053962169773678616),(2050,136355683680375),(2053,648553532928286745),(2055,8080619720685040295950),(2056,1089984917264023607),(2059,127007485714570),(2060,5903665253400882323595),(2062,1062919888387448864),(2063,123314123386405014953541657),(2065,3407841001077535926276414782881841),(2068,1121528813870227632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153a05ac6871155 0x19a441740d18aca 0x25c434383a3064e 0x7433788e10c22) (w 0xa4c15782391bba 0xbf64518a0a81a7 0x19bc3e48c8901a5 0x34e7348e17003a)) (q (w 0xdd41c58b7b0741 0x3c84343829301a6 0x74337897111c2 0x11c6d2872a81a7) (w 0x19a2233c3450482 0x19bc79883438686 0x3cac29f85331b96 0x34c676882b11aa))) (q (q (w 0x25c434388e11a0a 0x39a400e866f0f92 0x23547958c3f1e42 0x39a43438ced1056) (w 0x34c4b888e11a0a 0x153e00e866f0f92 0x153232ec68f171d 0x1a3c34883090c12)) (q (w 0x3f426846098412 0x1f242a785630c12 0xc1a2a7c01d0cde 0x25c419382090d1e) (w 0x182600e866f0f92 0x197e0d88b070479 0xb9a342c68710e5 0x2b62173c5630aca)))) (q (q (q (w 0x16e471084810b6e 0xc9c342872b09c6 0x18240808f2b0cbe 0x14fc299854f105e) (w 0x25c44708d051cd2 0x34c00e866f0f92 0x31045e480788903 0xc941938f2b105e)) (q (w 0x39a47908bc51aae 0x19bc4708b0712e2 0x743378827003a 0x138e2278aca80f3) (w 0x19bc3e4848100f1 0x2e43414079803a 0x1a4434385eb0b5e 0x138a2a7c971053e))) (q (q (w 0x391c79540b18162 0x117c57084e38e56 0x1a1c2a784530162 0x208c3e48971053e) (w 0x2c600e866f00f2 0x34140d681b109c5 0x1e4411897111c2 0x1e6058801d0cde)) (q (w 0x16e46fe80cf0d05 0x120441380791056 0x34c00e866f1cd2 0x128c22085a480f3) (w 0x1a0c0678dfd0a66 0x34c73485b91c42 0x2dec63540b180f2 0x238479083750716))))) (q (q (q (q (w 0x25c434380b11056 0x20ba067c01d0cde 0x2fe45fa44819c66 0x209c299882b0902) (w 0x1204450846689c7 0x1a4427183db0062 0x1e41de80d31cd2 0x82446a8f2b053e)) (q (w 0x20ac4708d050d1e 0x1f244b886870162 0x743378827019e 0x33e6e58f308063) (w 0x1e41de8691119d 0x2c4415868f0412 0x120600e866f0f92 0xd0c10d8467019d))) (q (q (w 0x3c8434883ef0796 0x14cc03c80d31cd2 0x20bc34388d51e56 0x8246ea8acb0902) (w 0x20ac14f87c9104e 0x25c400e866f0162 0x33a069c8e11a0a 0x3c8401885870686)) (q (w 0x235479585331cd2 0x2c441588e11a0a 0x20bc3e489710d0e 0x7433788270902) (w 0x2d4415403181a6 0x25c400e866f0162 0x23843098d04816b 0x33e00e866f12e2)))) (q (q (q (w 0x30cc22d845f0479 0xef44708d050d22 0x3cac058882b00f2 0x25c406780b5064a) (w 0x7600e866f0f92 0xc400e83d31595 0x76790839300f2 0xc635281b118cd)) (q (w 0x1e61598b1d1065 0x2be2058cd810f19 0x3f1c3a68785035a 0x33e1c48bdc816b) (w 0x34e3c6829f0ef9 0x12ba11ec1c51ed9 0x333440e4467897e 0x138e23386648903))) (q (q (w 0x2a9c46381572031 0x23c3c4454f8342 0x33846b288368b0f 0x184e73e8bf68c13) (w 0x14d232fc5d3106d 0x19be4f18a17081e 0x1be004806f1ef9 0x20d2349c87b1269)) (q (w 0x19dc41147af974a 0x21ee1c987d8905b 0x3e2a1f2c3e50455 0x10a422748a18ac6) (w 0x3f0c41048cf88a2 0x242e1c98ef691c3 0x1c2232ec65d0ffd 0x277453589371552)))))) (q (q (q (q (q (w 0x252677b8e691746 0x3abc71682090cb9 0x5940fe8b491bbe 0x248c1dd863b02c6) (w 0x34344a4852b097e 0x2e8c3ea85350d02 0x3bdc48583951d9e 0x255435e452b9cd2)) (q (w 0x1f54343852b06ea 0x14ae42c81271216 0x305414e8ae11c59 0x15fc2fd8bb30e6a) (w 0x1af409387d50d0e 0x170c34086330776 0xec4485852b0d06 0x3bdc2958bc90d06))) (q (q (w 0x297447683ba8763 0x17ec2fb842f0cf6 0xec41c48cd30afe 0x49c29586bd1792) (w 0x3aba1d8cef70d0e 0x14d41238bbf1d7a 0x14ae3ea83b10526 0xa4c09386871359)) (q (w 0x14ac42c87d50762 0x2dbc77b83930ffe 0x59438443b19dee 0x1a4449f828e8a57) (w 0x15742bb8af48aff 0x49c1d888550a6a 0x82475783d105f6 0xec442a857f040e)))) (q (q (q (w 0xf2c451844e87a3 0x23c0408e790e6a 0x22c1db83d100fa 0x22e77b8b6f1dee) (w 0x1cd445183d51205 0x1f404780811cf2 0x137a1e5c3b91cd2 0x2aac2c98e790e2a)) (q (w 0xf2c215842f051a 0xe5476788510d22 0x3bdc35e829f1712 0x2aa21e5c3b110aa) (w 0x22c1e583bb0936 0x116c41c43cb9cd2 0x1af414f858f0f66 0x126c1dd88fb1cf2))) (q (q (w 0x3b3c1e584f509ee 0xec442a8ef7072a 0x14aa045ce690116 0x38427a43cb82c6) (w 0x1c2473483cb07a3 0x9a226fcef70116 0xe240fb83731c36 0xc74191869104be)) (q (w 0x97405c83728a57 0x210c40787b90a56 0x39a477b83cb024e 0x1f541d88855053e) (w 0x22c38480c71216 0xec442a81271aae 0x3bdc1ca8ecf09be 0x31e7a18b2a8173))))) (q (q (q (q (w 0x137e1c4825106e5 0x1d5c7338c150021 0x1a1c1ca8ecf11aa 0xec405c80c710aa) (w 0x242c3ea8e691dee 0x80c16984de818f 0xf2c05c800f018e 0x242c7348ef70116)) (q (w 0xec442a890b15ea 0x2b22045c7ff024e 0x1af41ba8687064a 0x1f4477b838b0eda) (w 0x2e6045866d1216 0x6840df85211069 0xdd4429832714de 0x3bdc1c5876d0d7a))) (q (q (w 0x22c336890b0fa2 0xe242fe8d92818f 0x2e43a98ef7070a 0x31e063808b0cda) (w 0x6fc0638c6b109d 0x1db435e83750d0e 0x22c3368ef70716 0xec63438b12818f)) (q (w 0x391c29087310342 0x1af41ba80c7106a 0x22c33680b90ea6 0x31e4d688528173) (w 0x1cc226fc68712a9 0xdd426f452b9c8e 0x11e424d8a6a8abb 0xf54535457f99ea)))) (q (q (q (w 0x126c5cb45938996 0x15fc0ee81150b26 0x56c0b08ab50a3a 0x1a0c0b181650e22) (w 0x19b405c85211dee 0x9322bfce690116 0x25b42654593886e 0x1d4c2b181150bf6)) (q (w 0x1a3c34389730cae 0x19b448587d11cd2 0x1a1c4c783d50116 0x3b3c0ad876d034e) (w 0x2e4340862502c2 0x594388857f106a 0xc9c7348ef702c6 0x22c336890b0fa2))) (q (q (w 0x22c336859310a6 0xbcc02187528997 0x1894429863b12e6 0x1bac18d90008087) (w 0x242c3e8868f1bbe 0x39a424d83bb1692 0x10c29a808b0cda 0x132c4da849b0776)) (q (w 0x594388890b0fa2 0x35c4341816102c6 0x39a40ad80b90d02 0x19b42bf88351dee) (w 0xfc5e640438116 0x2aa424d83bb1bbe 0xa7c35587310056 0x10c42785cb1912))))))) (q (q (q (q (q (q (w 0x58c38886910d0e 0x1a0c14085af02c2 0x39a40ad81650172 0x19b42bf88351dee) (w 0x2ac473c403f8116 0x58c0b287111556 0x15fc41a85af1cd2 0x170c427842b085e)) (q (w 0x2e477b8683007e 0x77a01fc08b0cda 0x10e06080bf007a 0x2fe34886871a65) (w 0x1922140cb9106e5 0x13d427b828101c2 0x3bdc734803f0d06 0x19b43fd890b0172))) (q (q (w 0x355c3c6403f8116 0x1f6433a87fa8117 0x7cc1e98ba08173 0x307c6be885b0a62) (w 0x24d401f8c3b094e 0x128431040e18726 0x3064499442b8c5e 0x6d433a87e08997)) (q (w 0x1cc22bfc0b9148a 0xfa2e5c7230cea 0x2e22fec9350856 0xeea324c5cb038e) (w 0x2c0c49a803f1b8a 0x17f62fe8935007e 0x19763b086750ed9 0x21aa355c1bf0171)))) (q (q (q (w 0xeec20b81f90132 0x2b5220bc07700da 0x2f415580950122 0x3bd40238417018a) (w 0x13d475084a11d6a 0x15fc7808151032a 0xfc5dd85110342 0x192449a86ab0cba)) (q (w 0x3e4c0e280b8882f 0x148c7da4417882e 0x105e0d085fd082e 0x56c341828109ed) (w 0xe5455342818716 0x1df40d287248aff 0x391c0d2c71b0ec6 0x14842bf45fd972a))) (q (q (w 0xa0620b81a10502 0x15fe7f086731fe1 0x2c82324ce771045 0x14441ca8b070ce6) (w 0x1d4a32ec281082e 0x1e2c0d681b10a56 0x19243fd8417072a 0x1842295c2810cba)) (q (w 0x105c2958673072a 0x191480842818502 0x14ae3228ef0882f 0x30ca308c3b91ce5) (w 0xaac102465d8bbe 0x11c60e58470840b 0x1522355c6a31179 0x1a7c0aa46bd8bbe))))) (q (q (q (q (w 0x1a7e49b8ba082ab 0x3e6238dc9371f71 0x19dc1e047b386a2 0x1a160d886848f73) (w 0x3eea037c1ff00dd 0x17744d1485b876e 0x220e352888290d7 0x23522b5c5390ad5)) (q (w 0xedc17e46a58d4a 0xec60d883b085fb 0x12a265c0090995 0xedc5e8404b876e) (w 0x2fe22f80be917b 0x3fba2f1c6a70bc5 0x3d477048d58ba6 0x43e132810e91db))) (q (q (w 0x63a258cbb90961 0x1a84159418f8bae 0x23ee07a83a08d43 0x220a0aac64b02a9) (w 0x121c02548838362 0x22f61dc88bc8097 0x292481c5df120d 0x1a5411840a5822e)) (q (w 0x1a8e35189788463 0x23ea001c14b0005 0x3f543fd49078526 0x172a491c39f1217) (w 0x19d43ed45cb9c92 0xe146b9493f9016 0x15e434089498712 0x2e2427a49558c52)))) (q (q (q (w 0x271c3bc496d8cf6 0x25e614a856a92e3 0x14724d1c2ab0019 0x1e0a4d6c99b1dca) (w 0x1bea4e3c78b0ce6 0x15aa16dc3a305b6 0x14fc1d7856b9aae 0x187c38385310c4e)) (q (w 0x196411486250d66 0xfc2ff868f0cb6 0xebe34382810746 0x14c44238c3b1e09) (w 0xe041d746fb807e 0xa04343839f06fe 0xebe34786870caa 0x7ca32ac3d903e5))) (q (q (w 0x13d4278840901ae 0x35f42668531140a 0xfc28984a71876 0xdfc1c0856a8e0f) (w 0x195c1cf83a307d2 0x1c4c08182c28ad7 0x1b44360821f060e 0x12d431387010e06)) (q (w 0xdfc1c0856b0a7a 0x1a1c29f839f0746 0xa0401f85ff0d1e 0x24d41a880e118ba) (w 0x3b2a10fc3af0e0e 0xe0429c82290d5a 0xe7c1d1865706fe 0xa042ff868f0d0e)))))) (q (q (q (q (q (w 0x1c1c49a835118ba 0x14c430f86250df6 0x40c01f80e1043e 0x267c070870718ba) (w 0x1c1c62e821f0df6 0x1e4a081c0e10d1e 0x40c0f481e50e26 0x1c1c62e410381c2)) (q (w 0x195210fc0e1064e 0x3de44ef84d302ba 0xe544e34229894e 0x87c0818707126a) (w 0x1db433987668207 0x14f61ca8934875f 0x4640f9815f09e9 0x30ec2988229023a))) (q (q (w 0x14f601f853d094e 0x62407b812f0999 0x15ae0f9805b030e 0x3c12e82750d05) (w 0x18c47f483730ad6 0xe2c28986210c46 0x1a0213ac935007e 0x1b54398456b8c2a)) (q (w 0x61c0c480f703aa 0x90c02d856b16ce 0x12ac388815706e6 0xfc289869104ea) (w 0x1cc2313c9350716 0xeec43983cf0096 0x3b4c7c185c3001a 0x20fc3d886870962)))) (q (q (q (w 0xe2c34086310d06 0x12e01f8935075e 0x1cc232ac8a31939 0x12c73d86551c92) (w 0x87c01f85130502 0x19cc31380e118ba 0x40c29e89c7075e 0xb6c182404b8e0e)) (q (w 0xb6e0808dcd060e 0xb6c801811518b5 0xd4402587a5104a 0x317429e89c7126a) (w 0x1a3c140821f0206 0x189e07087070d0e 0x3b4c395892d172d 0xe8c14984b110e6))) (q (q (w 0xfc28986271cf6 0x1e9441282db2006 0x271c49a83510096 0x40c0708c5d0a7a) (w 0x1a1c3478281043e 0x1b5439544b18e0e 0x1e9c02d818703aa 0x9d41b984ab0486)) (q (w 0xb6c80184b111de 0xe2c02587a5104a 0x31744e38351075e 0x40c29e8707126a) (w 0x1a3c3488687043e 0x242c01f80e10502 0xdd4491404b8e0e 0x198c701831b0d0e))))) (q (q (q (q (w 0x3c0c48e853112aa 0xa040258707126a 0x244d7404b807e 0x16e0cb89e307a6) (w 0x40e4338c430899 0x87e2ba89510abd 0x9d6276860b14fd 0x24d2140c20f0655)) (q (w 0x3dba070c0e10596 0x369c53b42db9b46 0x10a4209432b886e 0x1e14195872c875f) (w 0x2c92195c835102a 0x1efc310441380be 0x14f67e687e08963 0x182e090811b03f5))) (q (q (w 0x1fd43f8891114f9 0x3bb42fa46278fe6 0x32d42dd84a30bf2 0x5ac02c818a8cc7) (w 0xcdc3f646ad82e2 0x52c3ee46c18e86 0x20aa37dc7811026 0xb3c311470193ca)) (q (w 0x17c0b847038956 0x1c1e14f8d7882e3 0x380c560827f10d9 0x61c5534713923a) (w 0x3fec40047b18342 0x211e4b887908f7f 0x215a433caa30f81 0x23be3e987fd064e)))) (q (q (q (w 0x2c6a491c7470565 0x338c3a246638cc6 0x25463fa87f91002 0x1ebe41187af1029) (w 0x1f924aacef90f21 0x2b024b8c7c10c8e 0x11ca4cfce0304fe 0xa9c38e49dd8c82)) (q (w 0x42c17149e58f1a 0x1df44238e0685c7 0x248e07a892293df 0x374c3c24a019e2a) (w 0x207447087489417 0x27be14f89ee91c3 0x16bc5584a458f1a 0x1f1c653874894b7))) (q (q (w 0x1e34047881c94bb 0x29de08580e294df 0x61253ec4dd0e89 0x176c42646ad8d5a) (w 0x2ad433e4aa39042 0x12c30c8d1115e6 0x15747814aab803a 0x317456086831216)) (q (w 0x12c29081a10596 0x31f22aec01d126a 0x13241f683bb0c5e 0x12745554ab58a3a) (w 0x14742ae842f156a 0x157600e89350096 0xe2c485857f09bd 0x12c1658c5d06ea)))))))) (q (q (q (q (q (q (q (w 0x242a26fc935003a 0x137c781457f864e 0x192400e8ac109bf 0x297c26f4aab8aba) (w 0xe244368aab0cf6 0x24d400e804b0592 0xc1226fc55d0c92 0x186426680fd0afe)) (q (w 0x137c70186811e06 0xb2c62e82b50d1e 0x137e49a801d0096 0x15fe7698e751e05) (w 0x1841508ea51931 0x228c47887251356 0x1144224802b08a6 0x12ac24e87fd01ea))) (q (q (w 0x16b2324c7f10992 0x150a555c5a51f0e 0xe5c4634ac988ee 0x1ff42e787f89597) (w 0x1f0433887d495ab 0x9c4022839095b3 0x16ac34189e100ca 0x7420385bf14ae)) (q (w 0x12ec0224065807e 0x2dcc2d54045807e 0x2bc62df86830977 0x27fc2e08eb70cc9) (w 0xfc1dd8c050c66 0x3e9257ac04500ca 0x3494299803f19be 0x15dc2c18fa50b82)))) (q (q (q (w 0x160e68b803f15ea 0x345c7d285c11a49 0x6fc80e4af5807e 0x1a1c28e8fa90fb2) (w 0x19c43b0803f0b82 0x3eb41f6804506aa 0x3e942e08065180a 0x157a57cc03f1a2e)) (q (w 0x10442c18af9135e 0x3e942e08af50b56 0x2be601f801d1a2e 0x2be457a85330b4d) (w 0xfc68b8fa50b82 0x1f6433887fe95eb 0x1214229838295f3 0x1a1c74f8fa90a3a))) (q (q (w 0x19c404e43838d22 0xe0a242c045024e 0xc6c7d686830b5e 0x7fc75b89ff0776) (w 0x2be42428065008a 0x160c3348af5068a 0x2d4451686828707 0x345c1c185b9180a)) (q (w 0x19601f8065008a 0x1da43fa81bb0e59 0x116c3f841bd837a 0x10445bb43838ffa) (w 0x35c0f98622890b 0x104426684f5128e 0x160e53184a71552 0x1a1e01e81cf026d))))) (q (q (q (q (w 0x3c940e2882d0a79 0x18a452f4af58e8e 0x2432581c06515fb 0x380c5818f3f05de) (w 0x20ba032c065133e 0x2c0e03287ed0cee 0x44006801305c1 0x1cec19b8790960f)) (q (w 0x2d3e08f8d86964b 0x287a0bac3e302e9 0xf8e1e389a11f46 0xaca0c0c0eb0301) (w 0x22f250fc03f0c7a 0x31fc2928cf50912 0x2c4e07a8b1296df 0x1344266855718bd))) (q (q (w 0x1f422abc1170682 0x23d2063c7fb018e 0x4da47ac7ff01ea 0x1d82178c13d05e2) (w 0x368c3ef81451b6e 0x23b648588ec828b 0x2dc63b2837b0fe1 0x19725b9c37b1d91)) (q (w 0x273a5bbc55f077a 0xaca4e7c5b915b6 0x3a9c3e44b7b80ca 0x2e2657e8f3e96ff) (w 0x2e463c681a70edd 0x2e5e44f8f6111ed 0xe7c28c81750a2d 0x20ea1d0c37b0742)))) (q (q (q (w 0x6fc3ac87371c8e 0x12a5d0c1b70376 0x2c12164c03f0592 0x19341114b058b82) (w 0x19361f485ec8447 0x1da43fa8cb10fc1 0x15162a2822a979b 0x243457e82ef1e7d)) (q (w 0x14bc6064bd19c06 0x2f6e3448d6297ab 0x14bc1e689af170d 0x2d242b584c897bb) (w 0xdd470e8d9f079a 0x2f8e5f18d608ad7 0x1ce43a681bf0e89 0x2f8c0e2891097d7))) (q (q (w 0x2fbe0db876897c7 0x2f8e5f58be30fea 0x23c2600c8d90ff9 0x21d2610c10b022a) (w 0x1f44354c258bba 0x11dc47b87f9089a 0x2b3a435c8db0486 0x46c67782590b76)) (q (w 0x7bc43587c30726 0x11dc55788db1592 0x38845f382ac90d7 0x2abe1c58d3691b7) (w 0x3002564c39316f5 0xd3c44e85630aca 0x18bc31488a31002 0xac07a809f0146)))))) (q (q (q (q (q (w 0x46c31086250f86 0x1fe408c8c21128e 0x133401588f10956 0x28e01588f10956) (w 0x21ac32484450a39 0x1a8c3fe4649886e 0x16e439287f90bba 0x16ac2d786490fea)) (q (w 0xac04f887f00c6 0x192404980a28c93 0x19264cf8bd08147 0x21ae23c84771bb1) (w 0x1e3211fc23f07ed 0xfde3fe87330362 0x371425387ab09e1 0x13ae1fe84ea913b))) (q (q (w 0x4443a284dd1aa5 0x4340cf4acf9002 0xbd40c34b7b812a 0x3de007806d01ee) (w 0x2bca5e8c0b90565 0x2f42579c47b097e 0x2043c64bd181ea 0x38400e4c018e66)) (q (w 0x30a6437847281c3 0x260a619c31b1c0d 0x2c745644983804e 0xce47584ac981ea) (w 0x100c20080e08673 0x30f614f8d408803 0x1f82518c1211461 0x28cc0f7482d905a)))) (q (q (q (w 0x3b9c01f801d0816 0xb346f6804a987f 0x1d7262fcc3f18bb 0x30bc5c38cb3040e) (w 0x3ce429784010776 0xe4c3a382cd0096 0xc6c5078d568803 0x2c3c41683191966)) (q (w 0x18bc20081550432 0x9640ff826f11ae 0xb3462f8b030e8e 0x90c1c980651dce) (w 0x86677381ef187e 0x1e6433a81990e21 0x3174200c2e103e6 0x235e77383930432))) (q (q (w 0x188261fc6150999 0x10041668c3f0956 0x30fe1c98ee70432 0x311c416828102a9) (w 0x169c5b485c10026 0x2c0c61f861f15d2 0x1004166804b11ae 0xa0677383930432)) (q (w 0xa0401f8ded0039 0xe4c77382190802 0x16bc5f68fac8433 0x1c7c3bb84531686) (w 0x2be45c1828189ee 0xe4c34880f5007e 0x86238fc219081a 0x303a38fc71f1836))))) (q (q (q (q (w 0x16e4659829f130a 0x1a4407a85a50b5e 0x38420783930e8e 0x32ca2d2c2190e3e) (w 0x266c5818a030d3a 0x30742a185ab0b5e 0x3b9c0aa882d1fae 0x86420787471606)) (q (w 0x742d2852f0d96 0x8661c9871f01c2 0x2c1c10788a119b9 0x1d1c34880f51c5e) (w 0x32cc2e085af003a 0x83e1c980e10b72 0x32cc1078cc30d95 0x1d1c58185af0b72))) (q (q (w 0x16aa107c0e10726 0xb822d2c40f0a86 0x2b6c0b685a50236 0x8647738155105a) (w 0x83c00e83931606 0x251c7ce471f81c2 0x14bc5ae840f05c2 0x74070820f0e3e)) (q (w 0x38610c83931dce 0x83e06d80d713f5 0xe4c77381f310ed 0x864070820f0816) (w 0x83c60d80e0841f 0x285c02f88fc8e3f 0xa0457c48a18816 0x102c1078b830e3e)))) (q (q (q (w 0x3841c9869101ea 0x12c18a821881c3 0x101446840e181c2 0x83e26486eb097e) (w 0x1aa10cc5fd154d 0x286420280710a86 0x177c23942818126 0x17f62e78d448a87)) (q (w 0x1c3a38fc6770ecd 0x328246bc11d0232 0x277c114815d02c2 0x129c1ca89b282c3) (w 0x329c2b58f268453 0x191401d8689073e 0x190440082fb1176 0xe544ca859a8ad7))) (q (q (w 0x104442982290a4e 0x235c0af84f907f6 0x1a5425381610232 0x22ec322803b0d1e) (w 0x1cda0b0c64105f6 0x70448d877316de 0x190417d81c5036e 0x2440cf42298342)) (q (w 0x250c38744f9829e 0x44427c8b7b0b37 0x5345d4870e8d13 0x1cdc27c868911af) (w 0x246c0df8773038e 0x1d6408888bb0a42 0x68432088010452 0x8a6322803b05f6))))))) (q (q (q (q (q (q (w 0x190404a80910b35 0x214a2cdc6450076 0x1c3a275c7ed09d6 0x13ac5ea852f134a) (w 0xec74d8aff09fe 0xbec77e88bb0c8a 0x235a275c1410c82 0x166c0cf84eb09f2)) (q (w 0x19041ca8caf1042 0x58408885211236 0x235a2cdc2fb1176 0x32bc41084eb029e) (w 0xe5417d81611176 0x353c42941618c82 0x13ae14e86410fda 0x26ac02d80290141))) (q (q (w 0x67c03e84eb0a5e 0x246c2cd873702c2 0x20041ca88bb0a42 0x444322803b0c82) (w 0xa746a8402985f6 0x72448d87371d36 0xbec01481d1039e 0x190440083950fda)) (q (w 0x32b426389b28053 0x1d641a7856a8143 0x190417d82290052 0x58632087910053) (w 0x726229851d0c11 0xa4114c5711251 0x2962275c6450076 0x2ed22b5cd751ae6)))) (q (q (q (w 0xeea275c4eb06a2 0x12c4332459b919e 0x12c624e862b099a 0x38a412c462b8776) (w 0x100e2368df70806 0x22ec32286490075 0x13ae275868985f6 0x2904241849d1549)) (q (w 0x235e44c85308907 0x261601d86491175 0x2b9c30f84ab1855 0x72c27c461f8c52) (w 0x187e30f8e0289f3 0x12742cdc3d30b35 0xd403f4af995ba 0xfc4fd801c806b))) (q (q (w 0x27ee1fd8a9680ff 0xfc487c90f10a1 0x24c3844aff8076 0x42c08a8535134e) (w 0x2dbe44d83d3195e 0x1ffc19b81c51aad 0x102c6f98fa0976b 0x243a60dc03f17ab)) (q (w 0x11ec1768c1b17aa 0x2ed442a80f50076 0x18941ba8d1485db 0xeb401f8f7f19fe) (w 0x2154176881f0bbe 0xec19b84dd176a 0x2bfa176c7ff0eae 0xe24686490f81ea))))) (q (q (q (q (w 0x207c23d8bd4976b 0x243c1aa8b7d05ee 0xd525eac0f50076 0x2f545974c1b8726) (w 0x212a597c7ff0076 0x165a5eac2091c16 0x2f5261fc03b1302 0x71407a8c3f131e)) (q (w 0xfc42c87ff064a 0xbb45978c1b0faa 0x306c3ea8e630eae 0xbb63ff8757038a) (w 0x2cbe176801d0759 0x2cbc2ec85dd163d 0x2154593881f08f6 0x71407a83251156))) (q (q (w 0xbb400e87ff0eae 0x1f5660d87d485db 0x71425c42ed85da 0x1ffc0e28aee8973) (w 0xbb439a87d501ea 0xc943ea42ed8eae 0x3d443987ff0fab 0x1ffc3ab87350382)) (q (w 0x23d41498e209157 0x22ac17688390912 0xbb46ab885485db 0x1d5c3ea87ff024e) (w 0xbb607a8aff0ffe 0x177c42a899b103d 0x114c2cc47578ba6 0x266c28e8d11103e)))) (q (q (q (w 0x1cd40e8878f0102 0x74176852103b6 0x19f23eac757075a 0x207c2d7816d1806) (w 0x1e3c229858f17da 0x215414f8e230a3a 0xfc3ff80f50faa 0xbb43ab83ad003a)) (q (w 0x20e422d858e8eaf 0x163e3ff829f0eae 0x14ca03fc4a900fd 0xbb40328e2716de) (w 0x207c00e803f0bc2 0xf541e5478f8b1e 0xfc00e89a711fa 0x1f563c7858f103e))) (q (q (w 0x24c1e5807f0e11 0x207c3c787d5012e 0x174c159801d0b1e 0x32ba03fc0f50076) (w 0x11ec4b187090216 0x177c40f8097984e 0x176442885dd1096 0x25c17643cb85da)) (q (w 0x1fc1e58854812f 0x1fc04b88548797 0x30441e583ad007e 0xeb401f801d0816) (w 0x25e03f88550796 0x38844d8829304d1 0xf2c1d6803f0a66 0x207c047807f10aa)))))) (q (q (q (q (q (w 0xe147c44097812e 0xaa466989ed06aa 0x25c7108be70b72 0x21541e583ad007e) (w 0x403a04bc64b00fe 0x2ecc40f808f1812 0x215404b845308f6 0xeb400e803f00fe)) (q (w 0x2f2466940978796 0x27047108be70552 0x25c42c80650b72 0x21541e583ad007e) (w 0x12cc6c2407f80fe 0x146c28c867907be 0x177c1598a95087a 0x210c4078b43103e))) (q (q (w 0x49c41c80f50076 0x1fc39a80810eae 0xd442c6845309c2 0x177c5a1881e812f) (w 0x32c43b880450566 0x3d401d80970fd6 0x1fc39a87ff053a 0xd5608a8cae812f)) (q (w 0x13dc51987770e12 0x2e342998bed0b5e 0x215424885d30816 0x1d5c07a8453012e) (w 0x1cd43ff829d05da 0x1b6a04bc90f00fe 0x193425985b504ca 0x11a452786ab17da)))) (q (q (q (w 0x2d0446d42ed853a 0x25c1d6c5b91c42 0x243c2c682ed10aa 0x20e4093807f0e6a) (w 0x203c07a87ff0eae 0x37cc50d809e85db 0x177c40f834d0816 0x1fc0c6809705da)) (q (w 0x2cec42a4097921e 0x25c00e82b30ba6 0xec03f8735121e 0x165c3ff812701ea) (w 0x1fe26e85e28077 0x407a04bc4231151 0x8e411640ff81fe 0x8b607a8dcc824f))) (q (q (w 0x1fca176c3b514e9 0x51c3b1434d974a 0xf2e2ff8c06828f 0x1c62211ca1f0075) (w 0x120c28e44699cca 0xedc1f144839336 0x163e1e98b9687c7 0xc54168459788ee)) (q (w 0xba42668ab501b2 0x344423e8513093a 0xedc7a340d98a3a 0x256a18acd111336) (w 0x3d418a874b1636 0x34441dc899b0e92 0x3643a88533163a 0x165c17b8748862b))))) (q (q (q (q (w 0x1cfa17bc0f5062a 0x1c6c2668aa901ae 0x344423e849b17fe 0x18f417b447d8a3a) (w 0xc5468885bd0eb2 0x36423e801d0076 0x3c9447e874885ef 0x2c042398a350ea6)) (q (w 0x1d542e981d30e32 0x1d0c3a280f505ee 0x3efc7924315872a 0x92c3a984731f22) (w 0xbdc3aa85d3062a 0xea18ac3950e86 0x19140b0847d8c92 0xc563a0818d062a))) (q (q (w 0xec2398a3f02c1 0x3c9439c837b12ce 0xc540a0815f029e 0x1d0c0c687450e82) (w 0xbdc3aa85d3072a 0x250c39f4315872e 0x1914344803b1752 0x3e4452a8f248bc7)) (q (w 0x1d042f186c48cf3 0x1d1417b8755072e 0xe5418a89650cf2 0x178e2e98472862b) (w 0x1cea33cc2f70eaa 0x1d5415383151b82 0x2f4c3a9874505ee 0x3cdc6c78e650e32)))) (q (q (q (w 0x2dcc39c470997ae 0x1d443ac8a0f0e12 0x1914321863d0e82 0x1d1417b87550cf2) (w 0x19e63a18f910076 0x1d145ca81b108d1 0x19e2234c3150e76 0x30b430847098c92)) (q (w 0x33d444187188c23 0x2ee411882b28e6b 0x147462384530e92 0x174c32486110eb2) (w 0x1cec3a1867908d2 0x1d1414f80f5062a 0x3c92234c2f70eaa 0x174c2398f930b06))) (q (q (w 0x18fc17b87550cf2 0x1c2423487510eb2 0x3794289873488d3 0x1cec3a282f70eaa) (w 0x19241a7851d062a 0x127467a850a8c23 0x1d1407a834f0c22 0xbdc3aa851d141e)) (q (w 0x142e23483930c92 0x1d2a308c39308d1 0x1744047897b0b32 0x1d5423c8cf50e92) (w 0x114c39d80f505ee 0x1d04295803b0a3a 0x142e28583150c22 0x114c699838b13d5))))))))) (q (q (q (q (q (q (q (q (w 0x1474290871903ba 0xc543a280f50a16 0xbdc3aa84690ba6 0x17d42ce855a85ef) (w 0x154c2f885a6862b 0xe540618259062a 0xe5c6e183f1042a 0x258c04c844d182e)) (q (w 0xc5623d8a91184e 0x1d543a887490ea6 0x174c2ee85df0bb2 0x142e66d803a88d3) (w 0x14ae27d84fd0da5 0x2bd207bc0f708e1 0x156e3a68f23072a 0x2b022ccce030075))) (q (q (w 0xec11e829f139a 0xa427586450eaa 0x320c3a08f230d4e 0x14f421b8f23072e) (w 0x13842ad8469072a 0x185c3a68f2317d6 0xbf457c423d8342 0xe5c3a084171e52)) (q (w 0xf1c54842fd8132 0xea20bc8a30776 0xbf415945f19946 0x13842ad823d0e92) (w 0x3c8c5f584690d4e 0x8f60d086170e9a 0x67c25480950e7d 0x3da159c96509ea)))) (q (q (q (w 0x1d2c0a882b317fe 0x185c7918beb047a 0xea159c74d0342 0x20c3e342fd9876) (w 0x3741e844698e42 0x24d402582e905a2 0x156e311803a87a3 0x17e206cc0d90075)) (q (w 0x27e46de45f59482 0xdf415c835c8c23 0xdf61de8dc68573 0xfa30bc8dd0075) (w 0x3c005804b1192 0x192607a8aea8c47 0x1d1233ccc230075 0x17442f642b38566))) (q (q (w 0x3d421046a781ea 0x1c740d687188843 0x7040d8873a8e13 0x79418441b18e12) (w 0x3d454341c183d2 0x1c266b4884e83d3 0xea38cc0f51629 0x1c643e34735923e)) (q (w 0x1d2e07a8e5c8e73 0xea3abcd270f21 0x17fc16a44a7894e 0x18c6318803a85ab) (w 0xea30ec61d0075 0x14bc01d46218c42 0x18ee2ff863a8a5f 0x14d23b8c8c90075))))) (q (q (q (q (w 0x186c01d45358bfe 0x185630a803a8c37 0xe721d1c0f50745 0x17fc169439d81ea) (w 0x12be2ff84ae85a7 0x145a28dc0f50a35 0x18a401d451781ea 0x18be317803a8c53)) (q (w 0x196a32cc0f50cb1 0x3d432b465b81ea 0x127624e803a8caf 0xea250c4a10075) (w 0x12ac01d44a5894a 0x186630c803a8957 0x17a22f5c0f50bd5 0x3d428c45e981ea))) (q (q (w 0xb2e165803a8a33 0xea167c2cf0075 0x3d41cf42cd859a 0x17b607a85ec873f) (w 0x245a3c7c0f511cd 0x17fc3bb47d58bfe 0x1fae50a803a8eef 0x2b8a299c5ff0a65)) (q (w 0x2b0401d47ff81ea 0x207e07a888a901f 0x2cca41ccadb0075 0x17fc5a248438bfe) (w 0x214657b803a9097 0xea42acb5f0075 0x2b5c01d4859910e 0x221e574803a9107)))) (q (q (q (w 0xea445c0f51619 0x17fc5a348a996ba 0x23262ff8b9e9157 0x302a46dcc1f0075) (w 0x17fc5d148dd8bfe 0x23d662b803a91cf 0xea487c0f518dd 0x328401d49179776)) (q (w 0x256e07a8ae0923f 0x223a4b1c0f51961 0x3d467e488f81ea 0x273607a8c6492f7) (w 0xea48ec91d0075 0x33c401d49eb9afa 0x252e4a5803a93db 0xea4fccb670075))) (q (q (w 0x277c01d49b39366 0x28565ce803a93bf 0xea50dc0f51b29 0x2da401d490d921a) (w 0x28fe70a803a943f 0x2c4253acc630075 0x3d44394a8781ea 0x2a56752803a90e7)) (q (w 0x3b5a55ac0f51ac5 0x17fc7774ac181ea 0x287607a8a1c95af 0x3d32282c0f50a09) (w 0x17fc44d4adb8bfe 0x2b862ff8f5a9137 0x3622571c5ff1d81 0x299c01d4ae981ea)))))) (q (q (q (q (q (w 0x2bae2ff8f5c94cf 0x3ea2577cf790075 0x216c01d4af78bfe 0x42607a810890b7) (w 0xea57fcbe10075 0x17fc7d245138a26 0x8c607a82309603 0x6a2586cfd70075)) (q (w 0x17fc78741a98bfe 0x2c56606803a9623 0x274a58dc5ff2009 0x298c01d49d381ea) (w 0x2816502803a94c7 0x22124a1c9430075 0x3d4213488581ea 0x171e07a85c6884f))) (q (q (w 0xea58ec5ff1a41 0x24a401d4ae795ce 0x26e607a89b89253 0x383258fc0f51cfd) (w 0x248401d4b2781ea 0x23962ff88e49243 0x1e62ff80f500f1 0x138a4d6c9ad0075)) (q (w 0x3d405844e38bfe 0x762ff801c8163 0xea01fc5ff007d 0x17fc337442b8856) (w 0x119e2ff84668cdf 0xea4cfc99f0075 0x2e2401d4b2f9e7e 0x160e2c1803a9667)))) (q (q (q (w 0xea4e7c9cf0075 0x1c4c01d4b3b98f6 0x2b662ff8ad88e27 0x11257ecafd0075) (w 0x3d45e640458bfe 0x1216242803a968b 0x1932381c7030075 0x3d41d0464d81ea)) (q (w 0x31e07a80c68743 0xea4c7c0f5131d 0x387401d461f8c3e 0x2d765ee803a968f) (w 0x17f225cc0f50971 0x3d45d345fd81ea 0x286050803a96bf 0xea57ccaf90075))) (q (q (w 0x295401d44b18962 0x2d565aa803a94ab 0xea5b3c0f51719 0x17fc471489d913a) (w 0x8a6114803a91c7 0x2b222c4c5890075 0x28c01d4ac98bfe 0x17fc07a84228147)) (q (w 0x108e241803a81eb 0xea241c62b0075 0xc9c581403b8c5a 0x22bc3f445ff9e5a) (w 0x155e2ab86688c57 0x11ca052c341014a 0x3ecc41d462d9176 0x9d61fe827496d3))))) (q (q (q (q (w 0x11ca5b7cef308e5 0x2e3637f8b898c8e 0x1a0c34085c30c71 0x2e7658d84728c73) (w 0x11ca5cfcddb08e5 0x27243f24ba389d6 0xf942f449c98fce 0x190c23943e58bd6)) (q (w 0x2e9e45c8472974b 0x2c8a11ec1c50479 0x2eee11e87f10706 0x1f1a5e4c7190fa5) (w 0x2f363e887d31fa2 0x11ca5eac95908e5 0x2f2c01f4bdd95b2 0xfc2394be1803a))) (q (q (w 0x2fb6723872097d7 0x29aa0e8c1d1069d 0x298c25384290b06 0x6ec5f687ca980f) (w 0x331a5f6c7c3037e 0x302e0cf80bd00da 0x30367238ffd0f85 0x2540bb869b0f29)) (q (w 0x67a057c0af0122 0x4f2608c0af0222 0x53c6638c891bba 0x30460788bb31822) (w 0x331c63a82350269 0x62c238838d071e 0x304605780bb1822 0x67c0bb817b0d0d)))) (q (q (q (w 0x2bc608806d198e 0x5ec6638686815f 0x2f4605806d02ee 0x3ac09b40af815e) (w 0x24404a8cc70f2a 0x3ad463a40af815e 0xf402381771d42 0x2be0d08c0d015e)) (q (w 0x2be0578bed0ebd 0x6e43bc81d30f95 0x2bc3a0875f0346 0x71473287ca82ef) (w 0x5dc05787410f86 0x6840d98778815f 0x11ca0bbc0af0e42 0x21743e541a39e5a))) (q (q (w 0x1c840bb87c3038e 0x6ec3e14177815e 0x2bc39081770ebe 0x2f45d98ddc815f) (w 0xbbc1a441778176 0x2b642c183d08367 0x1f4c15389d28373 0x1c84057899b0f86)) (q (w 0x2c9c3e341bb9cca 0x1a0c6bf85af0816 0x2b6400e803f0716 0x1f0c22982a708e6) (w 0x173c732851d0e42 0xbbe77987cf0fa6 0xfc6888c091a3d 0x11ca1e8cad9003a))))))) (q (q (q (q (q (q (w 0x1f3c4cd87c70bb6 0xbbe17783d11de6 0x1a0c2d7885f0bd5 0xf443e98e650716) (w 0x1474229847315b2 0x19941538c3287a3 0x165c62384bf0fa6 0x24aa2cbc0af15ba)) (q (w 0x1f4a42fc5630ae2 0xc6c1d182a70c1a 0x165c42f86691196 0x1c8429087c303ae) (w 0x2bc1e88b1b1cca 0x2ce41cf43d185de 0x1f0c05785bd069e 0x175c3e882ef1a22))) (q (q (w 0xf442e887d31c12 0xf464cd82ef8f8e 0xa9c1d1831b1d59 0x5b40eb87c30376) (w 0x399428e85210e42 0x2bc17783d10fa6 0x16641ba803085df 0x1c84177885d0ef2)) (q (w 0xf463e987c31cca 0x165e68888510845 0x6ea1e8c3d105de 0x1f4a0ddc3d11c12) (w 0xdd415388519c2e 0x63c3e8839f13a6 0xd3c28e8c070f92 0x11a439087c7015e)))) (q (q (q (w 0x21743bc81bb1cca 0x38241e882ef0f86 0xf462c788ba8377 0xba4340836305a1) (w 0x217e2758f1688d3 0x19144cf82fb176a 0x1a0c13b8b0e964f 0x2c9c2394bed8b8a)) (q (w 0x29043d58a629813 0x2d4468589a11766 0x171441c868304ee 0x121e2438be49817) (w 0xe545f2c06508e5 0x30462c98536981b 0x11ca60dc14112cd 0x19429989b11822))) (q (q (w 0x1a0c5da8e5704e2 0x307e6058b270b8a 0x306c27a4bed97da 0xdd45348843097e) (w 0x302c60f8d0d0b8a 0x306c53987e69837 0x34341c48b27007e 0x6441dd4c1b9816)) (q (w 0x306c2d385531386 0x9c45f68b510bee 0x307c4738d0d04ee 0x11ca0c8c5c51816) (w 0x2e843b94b519b42 0x71c7ca4ba19002 0x2eca5f6c747105a 0x6dc3fa4c0b9072))))) (q (q (q (q (w 0xacc5f1856909ba 0x4440d08cbc836f 0x32345d081b71766 0xe3c2e281bd154e) (w 0x14840ff82030692 0x6de0d0819105f6 0x34322b4c5dd08e5 0x6fc3f041b7836e)) (q (w 0x3fda5d0c7d90ec2 0x17140de85b70a86 0x19413b838f164e 0x2f8e50781b70712) (w 0x342429b8c0d154d 0x6f41548e170b6e 0x171459381b717c6 0x2eba0dbca0f1f06))) (q (q (w 0x8fc09d4be383fe 0x8fe00e8c088277 0x372c6d04c098322 0x14cc60485dd0fca) (w 0x1dac6fd87f8981b 0x6447c185dd1f3e 0x8fe0c8823f181a 0x23920a3c1470fe5)) (q (w 0x2f8e5f18c0d9cae 0x306e433839f0fb1 0x307e2a586571041 0x51a604c5df1811) (w 0x307c2db8967163e 0x306c53486251812 0xdd413b85f70ac6 0x8fc5f18d0d1786)))) (q (q (q (w 0x64459385c505f6 0x195a0a3cf83036e 0x2da428c423f864e 0x1462534c4530ee6) (w 0x2c9c534823f1222 0x158c7c181b70322 0x17142fc84530bee 0x20ec11f87f48323)) (q (w 0x17142fb85630322 0x2d040a3899f164e 0xc6c48641918b8a 0x17144db8190836f) (w 0x1a0c13b85f48323 0x51c0c885c51072 0x8245c38788828f 0x26ec6564191840e))) (q (q (w 0xe5c057423f8012 0x244664284c88beb 0x2fba462c1191189 0x35843fa499f838a) (w 0x1c624cfc2b3133e 0x39f423949b7807e 0x2c9e32285e294d3 0x20cc3fc81bf0ed5)) (q (w 0x247c58a89de9683 0x1e5406b8a54923f 0x298c27a806713d6 0x16c7794b15894e) (w 0x2da62e887d280b7 0x23c2386c70d11e1 0x2f0e00a88f3038e 0x1e625f1c60d1195)))))) (q (q (q (q (q (w 0x11ca0aec15d02be 0x173c2394bef8baa 0x306e132824e9813 0x23ca60fc63d08e5) (w 0x2e942534b8b9716 0x11f42ee8ba49847 0x5543c8878901c2 0x2bac3324c2d804e)) (q (w 0x12e43c888a10622 0x1df4376871d169e 0x228606d8c2d004e 0x30c41038f9b0f19) (w 0x228429a4aeb93c6 0x2d3c25c879115d6 0x1c743be829d185a 0xc4448648a180fa))) (q (q (w 0x2d3c25c87911142 0x17a2188c71d0efa 0x199459244b9853e 0x6c46c58ab90636) (w 0x12fc4cd851d08f2 0x228608b877d188e 0x24c189c3130cdd 0x1e442c78abf092a)) (q (w 0x2ae6321863d0f12 0x24c189c313146d 0x1e44592807e946f 0x28dc188831280ff) (w 0x1df4070878d00fe 0x45c05a8785169e 0xee424e84bf1572 0x3b9c37688a1076e)))) (q (q (q (w 0x13fc28c407f81b6 0x19c22981830eb6 0x78c228844f00ba 0x3b9c37684c70622) (w 0x228405a878501b6 0x126c3c184c1022e 0xc4c23d8c188627 0x36c77386ed098e)) (q (w 0x228c60c407f80fe 0xf8c45288d08627 0x2434186891c914b 0x1e42186c1090a62) (w 0x163c1f989290082 0x24e41898893061a 0x103420783bb095e 0x2d43c2877d080a))) (q (q (w 0x22943c681171142 0x36c77386ed00fe 0xc442284893898e 0x131c44988a10f0a) (w 0x24c451844a8623 0x1fc44983110897 0x36c77384c70dda 0x18fc597870e80ff)) (q (w 0x1bfc2ee84730c86 0x7e43058c3703fa 0x38406d84510126 0x114c2f543119dce) (w 0x396c2d584490b5e 0xc6c4868f491a9e 0x174c6ab887f08e6 0xc32305c07d1406))))) (q (q (q (q (w 0x2d430587f50146 0x45c77380e102da 0xc36224839311a2 0x11cc1d181b71e95) (w 0x21bc18687fd128a 0x23446ec811701c2 0xc362b185ec836f 0x81c784860b93e6)) (q (w 0x114c4ac828f051a 0xe4c0db858f14ea 0x3764773887f00fa 0x212a0dbc8d10622) (w 0x27c0db805f09ee 0x25720dbc3111dce 0x1764414876d0a0a 0x78c24a81831386))) (q (q (w 0x199442b489388a6 0x1ff41d1831b066e 0x112444982f7147a 0x1482449c1170ba6) (w 0x23ec1ba818903ba 0x182c3fc48a1822e 0x81c51e88a10ffa 0x224c2398643051e)) (q (w 0x130425f805f00ae 0xc441db83b90936 0x127403e807f01c2 0x14143b1460b836e) (w 0x2b6a3b1c7f30fea 0xc6c29a86eb13c6 0x60c3b183a31386 0x114c30581e3092a)))) (q (q (q (w 0x384239849d022e 0x15c449828f040e 0x126c26084bf00be 0xc440db83b70772) (w 0x1256224807d00fe 0x182e0d081830349 0x32dc14e8f850a31 0x78c22981830ec6)) (q (w 0x12546ec8a3d0892 0x45c02f80570c16 0x130424d807f0622 0xc44773809f036e) (w 0xf0439141b788a2 0x5420683930e56 0x1f920f1c3fb01c2 0xc4678686431a9e))) (q (q (w 0x3c242f682310a89 0x12741dd89a107ba 0xc460f384530622 0x102c3cc87b90f4d) (w 0x11cc1c98311081e 0x38424b86d51b4a 0x9ac56082df07f6 0xa742298081014e)) (q (w 0x103c37f40a7956a 0x78a135c5dd1b42 0x29e1358497014e 0x10343f987b910f5) (w 0xfec24b80a711e2 0x6c480582f6814f 0x299457c41e3918e 0x30dc18b83118cde)))))))) (q (q (q (q (q (q (q (w 0x233c22781e3014e 0x1fc7738117036e 0x6dc773893101b6 0x113c57988a2814f) (w 0x103c20280a70126 0x308c3d340a7836e 0xe4c13587990782 0xfec0538c370dfe)) (q (w 0x36c24b8ee7036e 0x15a203fc07f01c2 0x19c0c140a781c2 0x104c4d341b780ba) (w 0x12560ea901883c7 0x1fa2a2c1b50ff9 0x3bfc239407f898e 0x9f61dc827c8c17))) (q (q (w 0xfe44d88b2f0b09 0x7ec0fe83bb0092 0x48c0f781f903e6 0x19542c78c190786) (w 0x131c03f80db1146 0x110c7b443c3893a 0x387c2d68cb50b0a 0x19be0f781f903e6)) (q (w 0x1cac415896f148d 0x17ac7f646d58f06 0x16bc6ec807d051e 0x11242d58a9508a6) (w 0x103c4d588a500c2 0x32b2337c49d0cde 0x310c2d546eb8a5e 0x24cc43f840f07ea)))) (q (q (q (w 0x127406d866f013e 0x131c08a86eb0786 0xe8c051466f80fe 0x333c18d88c71bb2) (w 0x16ac30a842f0776 0x21fc20789ab114a 0x1bac24e809f1266 0xf0c263807f0cde)) (q (w 0x16bc351466f822a 0x543858fcf0b4e 0x26840f781f311e6 0x19bc228844f081e) (w 0x1fc06d81150dd6 0x19be1e1849d098e 0x22ec308888f0da9 0x9046e5800c8c23))) (q (q (w 0x184450a82b10696 0x19fa351c86f0be2 0xac41a582411292 0x1a8c30886150b3a) (w 0x841e1886f1252 0x2684228802d0a16 0x9c46783bb07e6 0x48c44f849d098e)) (q (w 0x90606d807f0cde 0x48c44f89c312c1 0x212c06d846700fe 0x11ca158c4c70482) (w 0x3bcc207834b9f9e 0x270c4b0858f0892 0x119c03f82b1022a 0x904425801d01b6))))) (q (q (q (q (w 0x270c1a542b1898e 0x7f461b8ad7003a 0x1fc08a81f903f6 0xd2e12080db08ce) (w 0xf0e4f1859d0cf9 0xf0c43c444997f2 0x21f423984510b9e 0x740138b1b0a36)) (q (w 0xcb46ab87f48b3b 0x1f2c41b874d1076 0x11ec22884490b3a 0x48c64e802708a6) (w 0x36c233807f0696 0xac426382411096 0x4545c5424198b2 0x2ff412080db016a))) (q (q (w 0x16b2120c4c70562 0x78c158c1ef03e6 0x9044d3840b004e 0x2e9a0f1c4c701b6) (w 0x16c23942419de6 0x131c03f88d112b2 0x129c29a803f0936 0xfc5d3405b83c6)) (q (w 0x278c1a5cef3065b 0x14d402d840d18b2 0x1126253807f03c6 0x26844c1856708e5) (w 0xfc24d80db0892 0x103462c89e31de6 0x1fc0f1853500b6 0x2e243c4405b894e)))) (q (q (q (w 0x137c2c0807f0ef2 0x166a224c1e300b6 0x2e5c62c901714ca 0x19840b04581898e) (w 0xfcc5f9861508e6 0xdca2cdc49d0b36 0xc342af459d86ea 0x166c03e8d8b1936)) (q (w 0x268445189390f1a 0x1de402d84df093a 0x2e5c22981e300fe 0x65a186c449098e) (w 0xc3429a89e3005a 0xc360f1807f0892 0x1fc01681970435 0x2a9a224c1e30a6a))) (q (q (w 0x2d422cdc1a1036e 0x3bcc02d861189be 0x78c29a844913c6 0x199c788444980fe) (w 0x8546d2822f0e42 0xdca2aac2070aaa 0x155418880610716 0x65c30d86151bb2)) (q (w 0x22944ac8473172e 0x48c0ab8495093a 0xc3422480db0012 0x131c02d81e309be) (w 0x2564239898500fe 0x22940f1805b09be 0x112403f84c7093a 0x22e44c28472892b)))))) (q (q (q (q (q (w 0x4fc11782148aab 0x2457c831107ea 0x186c2ce413f972e 0x1d8c0cb8a0311f6) (w 0x240f0813f00c2 0x2e5c229849d114a 0x4fc02f8a50827f 0x137c24a83130aaa)) (q (w 0x229418681e300b6 0x48c2638449093a 0x4fe06d807f0012 0xec10a8ab30abd) (w 0x3e41008555172e 0x1274452800909be 0x315402b845081f3 0x55c1c5818700e6))) (q (q (w 0x1cc451846280e7 0x4fc097813101f2 0x127402d81e3098e 0x1fc00481230892) (w 0x11f477e407381b6 0x3e603f805b0892 0xa841b083010e41 0x4be34a85ed0f66)) (q (w 0x1f4c42783011589 0x81c4f98563025e 0x1a5450b807d125e 0xf041fd89850296) (w 0x4fe23e8f16825f 0xf0409783fb0895 0x137c24b80f9027e 0x1124039849d114a)))) (q (q (q (w 0x131c0f1805b061a 0x11f41e8407380fe 0x1fc224807308a6 0x78c02d84df17aa) (w 0x131c224849d114a 0x1746c883ba80e7 0x228c049844b080a 0x48c03981a1118e)) (q (w 0x131c03f80db0012 0x2e32039c449093a 0x21c2049c7950ace 0x1fc06d8093004e) (w 0x78c02d84df098e 0x112424e80730b02 0x1bfc0258b8880b7 0x38ec22740738ace))) (q (q (w 0x106450b82408127 0x5b423b846b093a 0x24e049855d089e 0x405c4a380730f29) (w 0x1fc06d8093004e 0x27a039c05b098e 0x1fc091852503b6 0x24e06d805b004e)) (q (w 0x7cc04984430b59 0x1cc06d802703de 0x24e56087fc804f 0xf0c04fcef31851) (w 0x11dc24e84bf003a 0x269c227845102da 0x1fc62c8073004e 0x1df2013c05b098e))))) (q (q (q (q (w 0x3e63c6807393de 0x174c39988ef0125 0x14840d080f908e6 0x126c24e801d1636) (w 0x132c23c816d08ee 0x16c03f8027098e 0x9c26384ca8127 0x138c099852081f3)) (q (w 0x3e40b6849b093a 0x24091805b0126 0x9e06d807f004e 0xe5c013405b9476) (w 0x20d45f7883280ff 0x14d465687cb0c8a 0x355c41b88a5093a 0x2314206840f09be))) (q (q (w 0x1d34192811d098e 0x16c01387cb0fea 0x624672409380fe 0x14641ba8ce709fe) (w 0x19c02e839f0a36 0x11b4260849b0832 0x5202ec4531342 0x113c548806310e6)) (q (w 0x47406d805d01f3 0x11ca02ec027098e 0x127455f864504d6 0x131c07c89a1097e) (w 0x17401380db023a 0x262c025405d8126 0x17607e805d0d1e 0x113c23d88730e41)))) (q (q (q (w 0x47426387950136 0x17403f802701b6 0x1e54192873e80bb 0x4742638665041e) (w 0x36c02e831b069e 0x2b3a02ec07f004e 0x131c2278453048e 0x36c21b89130126)) (q (w 0x387a02ec05d004e 0x36c02e840f023a 0x329c3ca405d804e 0x36c385892712ca) (w 0x3e6013811d00fe 0xd3c06d84e31219 0x3f4183812f8636 0x1d4465387f88267))) (q (q (w 0x4ce09982091fda 0x1f0c3e9812f1aad 0x2b3a097c07f0266 0x37641178ccf13a6) (w 0x127457c8417042a 0x114c0cb85350c2a 0x1fc097858f0622 0x9c07c809b023a)) (q (w 0x246409487d6825f 0x333c0b08f270267 0x2be42298215045e 0xc440cb85350c2a) (w 0x4fe04d818d0b1e 0x3bcc45d83f31251 0x3bcc24e83bb089e 0x103c202812f027e))))))) (w 0x131c07c809b081a 0x24c03f8027023a 0x176013811100ba 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312467073967462432332836933722126),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,18278953995427402765298726676537360418),(14,14630740083),(15,70427603630808318149271692),(19,116012369559703),(20,136350113128503),(21,1171591),(24,508942496047554577),(26,24181431194046605580967943),(29,136901345615986),(31,15704481907),(32,36574175502952481587470368),(33,4543774787472882829970784222544007),(34,102265118482547),(37,15704932475),(41,90069032322399539177029670),(45,123709219790999),(46,950373334452985888),(50,16711630971),(55,53199119357152700186869899),(57,9150404802561121189918),(60,8486511147300852449376),(63,116012369764503),(69,8855148759859595575326),(75,269902968788146322503121567778),(78,6862891440529069260833),(79,1080990366620926067),(80,571996609321662447126827810930),(81,71032878336965364289519680),(82,136905305284761),(83,113811735363687),(87,12214255649),(88,72541378996580568948670494),(90,123155906756641),(92,128655343706176),(95,4538408008269372596241),(99,9150639002935414358048),(101,4543774787473436241304043255873672),(103,13758849197),(104,4464621033075656671287),(105,131951998935070),(108,16175079538),(112,13893034107),(115,1040451924338589843),(118,64383048328715367900954771),(122,128650981564526),(123,524934939556557586977948573835),(127,136129065463146919049809389030130734678022),(129,1067469673812541582),(130,117570471175457090184601610),(132,9150666050926625734753),(135,1639370192847331371),(147,127006882013353),(148,36574396877392164984201248),(153,614073270001175131609863995424),(157,70426718083504490834690182),(162,8043618172539943247899),(163,16174653495),(170,1035928528602734689),(174,8080511661237051899962),(176,136347428249630),(181,981886983952629915),(182,123709286916303),(184,8043618172539877081231),(186,1115162498626862554142646482961081441754259482),(187,524942495822559030177147486344),(192,56826413324833400894414988),(199,1013368746138001422),(200,8338833631706928701470),(201,1117021362663121002),(202,120410080534685),(203,1040455772629549190),(204,1058470171944542378),(209,8043618185731533291574),(210,86871888756769),(212,69521278336081311319507059),(216,711652313672458273),(217,1116996623853338792),(219,914318695823736971),(220,986390585190342710),(221,123707273224246),(222,123155772473377),(224,64874877313046),(225,123155504037921),(228,131955220938833),(232,9150598470542459920441),(233,15100797073),(244,67078128787487),(245,194621209395299),(246,74962256293718157952106630),(247,94018043199622),(248,98416089710726),(249,124804368777350),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(258,8892371075658583056529),(261,10847144912192706764806),(266,100066833784966),(267,126456052383911),(268,10604478497),(269,126456052375686),(270,37178527655730861717446670),(271,1085494517749563561),(273,13282191719156867989543),(276,136905372786802),(277,297137347494716231541116469282),(278,292766964819157017),(280,36574396877382818128592928),(286,8264825945497660825633),(287,8523413692131522822283),(291,16712081486),(294,136905372590158),(295,10994736881380184383498),(297,4353724365611158781977),(300,102266125508746),(301,128655344107691),(302,128654404575370),(308,94015626543118),(313,1040418382992457758),(314,302092130150959810438226067482),(316,515044717463179285298995609736),(318,64381203559732404435419274),(320,936862535705043083),(321,8744535901645330137228),(322,4095469951328608059418),(324,4243251068951186563121),(325,136905372819534),(344,1058456972905496710),(345,123155503128600),(348,4501523500381428228122),(352,282282671486287056044932120607),(353,11289920815357093109778),(354,1121524415823773900),(356,128655411290235),(357,102816619585650),(358,100617327632498),(359,102816350888050),(360,837769598330101906),(361,819754100241612915),(362,837768498751094899),(365,8043618171432042995739),(368,8043618165941666365563),(369,6789108968389117878408),(371,71032435475475663296454746),(372,1482931),(373,39216647955993635042601702099306913932),(374,1117025214175772877),(375,1013409982253522998),(376,815239503753166984),(379,15100739608),(382,124259512238194),(389,510079659085119510680716787846),(391,136904768807138),(394,4888642616121620456355202832990353),(395,13289054375),(400,123617129618052973334986786),(405,4746638510286148668770383309832272),(406,1080992568865374323),(412,55315034689386229911437448),(413,136903023091790),(414,4888456902748644600041918776328332),(417,136904768397465),(419,986400482003247251),(421,1080992568865898611),(422,65890515934622652018720782),(423,136351656902713),(426,127007485796487),(436,1044936279223894046),(437,6973675491067398676618),(446,7342299580731087904782),(449,1080977166776803392),(462,35738154893360),(463,35738154893344),(464,16617317568843919526204783753802522650),(465,35737886392352),(470,132506923434128),(471,1053962173599563979),(472,553978492321259537),(473,14794739153262386675778),(480,4501415426636164587551),(482,1468229558448218118),(485,1117021914432864371),(497,132505044328587),(498,19940712121438404135620792215157440546),(504,109412682498185),(507,1080950781652107297),(511,12175328519691929477130),(512,62568774119544690008178811),(513,8892389103253648261258),(521,14698012811),(523,954876934147530897),(526,15101198369),(528,67078129066063),(529,132506588029042),(530,7342335626572483805222),(531,436899196936232992),(533,120410818887794),(540,495439944778072134),(541,495439944778072078),(542,495439944778039310),(543,495439394686681102),(561,62871780292669494613074056),(563,1103501769634365555),(564,134152633868434),(567,136902889504952),(568,716158662347989131),(569,8188248174),(570,37178048031371698632917006),(574,2039922),(575,1121530463070601422),(576,131955220398129),(577,1121508470824583282),(578,1058466319492538482),(579,8892393620596902437009),(584,1080987069898670224),(585,1008923428546789520),(590,14295916658),(592,120410819158130),(593,8707921672962785812686),(594,117112149532786),(595,14698569842),(597,14161174642),(598,128658296397888),(599,981901281160478835),(600,136903493369970),(603,1116992773347090489),(604,508967238281003073),(605,8707921659766699933834),(623,15705260155),(628,549489738181656602),(629,132499137585207),(630,549489187821797402),(633,48362825755862776908226697),(636,716158662482206859),(642,436899197002965021),(643,544988886527975456),(644,123155973406774),(645,1058472919313989746),(646,8892371089404626256054),(647,1121528814205984993),(649,14295646322),(650,56825306493165181198278796),(651,53332488683552),(652,53332488618016),(653,53332220182560),(661,117269494288334069109948482),(662,14295441555),(663,129208120270962),(664,15705358563),(665,15436898419),(666,15705333875),(667,128658297176175),(670,1008908581313396769),(672,66196436751851299744768014),(673,8188248143),(674,1080925489729904671),(676,495439394686681119),(677,1117005969499996217),(679,8264983605023549251617),(683,1121523313157791897),(685,124258908258418),(686,128657961730171),(692,8188248167),(693,9187564043223227007144),(694,13282196222757367775272),(695,7301964598591474088643648282755110),(697,131952066560058),(701,1040442028130115750),(703,614090803668783572939612545056),(705,15772377202),(707,1035914782559559695),(708,1053966021890269298),(709,129207314407563),(713,16712081615),(714,1053909390396850243),(715,136905372737650),(716,16711647346),(717,8265055662617587179553),(722,1062978718636040331),(729,1085496718316085297),(730,32947139713123221101887532),(731,1085497266461343889),(734,136905372786901),(739,292764215570325529),(741,579412158749386351416747417632),(742,1012669107979486760398422941730),(753,8188248177),(755,927803652893900897),(756,508967238281003056),(757,508967238280806448),(758,508967238012370992),(760,1121525514999611506),(762,10670751777),(766,67077793439799),(767,8043618185731868467257),(772,1080987069696835665),(773,9150639005135377711214),(774,136905372786857),(775,1121528809910419486),(776,128658297274486),(777,1080977170870960170),(778,134705409843314),(779,136903291977842),(780,134704335839346),(781,124808731189362),(782,134155586912370),(783,1121520564512931954),(784,134154512908402),(785,128655411011707),(787,70730425570698807533371423),(788,16712114290),(789,1080966175620202557),(790,1117019163639890030),(791,16443416690),(792,16443154546),(795,1080992019109970070),(796,132504574460085),(797,1117027411990839411),(804,67078129016911),(806,4169459605551006162992),(809,299615645720186729164557385760),(810,116562125267079),(811,545000433883349048),(812,545000433883217976),(813,545000433077911608),(814,43985767284767),(815,131956428628064),(817,8892389113699881304244),(828,10067533938),(834,553978492052824081),(835,5866753748655930482823),(836,15436013623),(837,63172277740117775260721295),(838,131957100494959),(841,8634112156677228879995),(843,481928594797756430),(844,7637672709877644050571),(845,5903665253401217884300),(846,544997684567400496),(847,128657559011467),(848,549505682912428097),(850,508942495712010265),(851,508963937866866736),(852,14351864145614343323654),(853,508960090381090833),(854,539798683504857145659517730962),(855,14942159955973048975366),(856,14315123789751604543522),(857,15089887040847405711394),(858,15772262461),(861,3318037),(862,43435675926559),(863,14647165183078376472610),(864,9150422813657874776121),(865,14499591248083033849922),(866,67078129066049),(867,120410416038027),(868,3186983),(869,1035947773545898086),(870,3186987),(872,3186995),(873,14315123807345938333762),(875,80273610948675),(876,1116992773750186014),(877,62125225795601),(878,14647165200672710262850),(879,15053083661530871676982),(880,14942313105852063088706),(881,15052993570294320398402),(882,3187015),(883,3318091),(884,297135835857880420980431011864),(885,8671010155021277905010),(886,711649014735487006),(887,7564079388915934544008),(888,3252579),(891,3252585),(892,13318999609771288756258),(893,8043708259925788049435),(895,1035908187906162790),(896,594281949061138224591256952863),(897,124257364500594),(898,1819521877275213875),(899,34156213169738085487304735),(900,9150666053128802877545),(901,1080944184179867760),(902,5756041752418271895585),(903,1116972981198831736),(904,1053922586415644778),(905,1121520564110164082),(906,508960089509019662),(907,414381198463688735),(908,67077927714871),(909,120410617774219),(911,981870488928608284),(922,1062978720179241074),(924,7600878280578444410958),(931,119859250683968),(933,126457662619766),(939,9150296712870456139806),(942,62126769389606),(945,8265123215507922092063),(952,842271545871089778),(955,1062974317032202355),(967,436899746758787103),(970,819735405792378934),(972,837749804301860922),(974,644075225155715142),(975,4464621029226963206169),(977,927821796849270862),(979,981864992377716826),(981,8265082710607321956496),(983,579423646275164606026759143438),(984,8264988108623579283489),(987,579423646275164647812227350559),(988,409872651033993247),(989,35968458011863079626997791),(991,1117015863494377505),(1002,136347428741184),(1013,120410080493682),(1023,436897547735916576),(1031,16712040562),(1039,436897547735531551),(1046,1008926175781675104),(1052,15839436914),(1057,136355281272947),(1059,1116992773749678110),(1061,119860996128883),(1064,1058449278739808310),(1066,15168348274),(1068,1058473471284658290),(1069,1121528264047370354),(1070,15100797085),(1071,9150670530336930062391),(1072,508960089509019718),(1073,131956832059503),(1074,16107610289),(1075,1116994974383554617),(1076,1720391),(1077,123709085573169),(1078,98968060395688),(1079,16108011631),(1081,35737886261265),(1082,4353927053985891008567),(1083,1058470170803519626),(1088,1058459725644046478),(1089,117108525703282),(1090,68008940267284170283630647),(1091,124259109585010),(1092,123709018054809),(1093,66528171901019),(1094,436897547735801887),(1095,64878568759355),(1096,927843786075037774),(1098,9150670554528199868616),(1099,72544035498873317027749938),(1100,129207314825423),(1101,9150666051479267827827),(1102,8265127748253063970930),(1105,116562259992721),(1107,56628540211242),(1108,1062978720179503218),(1109,127008224387187),(1110,8855419025868775497821),(1111,1080949679992578107),(1112,8043618172539943731256),(1113,954876934013632657),(1114,13288808583),(1115,119859250684011),(1116,131957100691567),(1117,136354878374007),(1118,1080981022584717469),(1119,981868288160776225),(1120,8375353294700218466342),(1121,495454786842656782),(1122,1008893737839968352),(1123,123155906691105),(1124,119860794826867),(1125,1121523862779265176),(1126,14027399318),(1127,113813212414094),(1129,8892366588004559020166),(1130,62266542610579690344628266),(1131,1035952723563528399),(1132,132506923630800),(1133,12282126450),(1134,119860660609139),(1135,74962293200719308109021391),(1136,74962256181087480773615648),(1137,950359589014364275),(1138,132506386399347),(1139,136355616759923),(1140,14698102931),(1141,544971293066715168),(1142,9150639022731724439616),(1143,1117024661197946937),(1144,80273610948672),(1145,1008886590141939808),(1146,74962256311735308865028210),(1147,127007553347786),(1148,14698078355),(1149,35738154827808),(1150,129207314800794),(1151,10671480967),(1152,16710967353),(1153,1080943080708243494),(1154,1117005969500332110),(1155,97311141625888),(1156,1117015865104793657),(1157,128657491189824),(1159,292766414929133593),(1160,63476280095962207840485516),(1161,716152614697943104),(1162,132506722107597),(1163,120407060537458),(1164,136351656632384),(1165,1117015865104982112),(1167,1017933924792713330),(1168,1103502317779837042),(1169,981886981267898432),(1170,94015156838448),(1171,87421308977216),(1172,16712007794),(1173,8855364996969045753910),(1174,132504909906065),(1178,128657491705979),(1179,120410617798795),(1181,1035941174596984862),(1182,74961887021007882399752251),(1183,128655343706179),(1184,13825335360),(1185,10671513714),(1186,8855121781696299016225),(1188,124807254859944),(1189,124259109650546),(1190,614073271218660243774370218009),(1191,14295416979),(1192,74962256289213459215155256),(1193,9150670557827942449320),(1194,74962255964914697787146270),(1195,8486340030308973068315),(1196,16108044399),(1197,292764215570333721),(1198,128657893744736),(1199,15772237997),(1201,292766414593564689),(1202,87421308977176),(1203,517946946456313882),(1204,136351858475181),(1205,101716705247376),(1206,1103502319323422907),(1208,1035930181091385402),(1209,544999333096251417),(1210,7674750867052342616200),(1211,97314161377294),(1212,277330306866150151540777033762),(1213,62129386946608),(1214,495454786842574862),(1215,508967235394813966),(1216,4353683833213707083801),(1218,126456051982450),(1219,8265127720761850642528),(1220,4353724365610353369110),(1222,986404329086156979),(1223,97311141593120),(1224,1116976274834137143),(1225,806211410689744922),(1226,1117021362931564587),(1227,15638012054),(1228,14698143891),(1229,16175079631),(1230,436899196600541213),(1231,123155772538913),(1232,132505379938511),(1233,8892141388779253538951),(1234,129207784136843),(1235,1058466322848465038),(1236,72846488503903778604712080),(1238,128657961640050),(1239,13288923274),(1240,132506923581610),(1241,8338874179505261527154),(1242,1085497817022742734),(1243,128650578870327),(1244,292766415130451997),(1245,127007821758663),(1246,481935193277063182),(1247,1998909),(1248,1121528814205804689),(1249,16376537323),(1250,9150670557277851328681),(1251,1053962170176331806),(1252,70730646787462470421659686),(1253,36876591447815424003498039),(1254,508963937799503889),(1255,8892389113149185663090),(1256,120410080764051),(1257,9150404799259365212192),(1258,4353683833214512390169),(1259,4464643520833666670617),(1260,8707921659761397202958),(1261,134152902312092),(1262,67078330368055),(1263,14698102898),(1264,1933493),(1266,8855148803290908991518),(1267,71032730763035317487394954),(1268,1085481323139809415),(1269,14697947250),(1270,136905036890226),(1271,74960116142580707002417182),(1272,64078972100324597892792456),(1274,116562125750422),(1275,7342335626572483805239),(1276,124256962101362),(1277,7489873543216704512017),(1278,1080967826968477808),(1279,16711852220),(1280,9150621008333483393088),(1281,131951059542065),(1282,1040451924674576498),(1283,1035951071812124711),(1284,136349642858551),(1285,1008919576832638991),(1286,680108418610380838),(1287,1843233),(1288,123708951322774),(1289,1368199),(1290,124257364779122),(1291,127007486197902),(1292,114363102093451),(1293,279805582076014257052965920785),(1294,74962256289192566078259256),(1295,124257096343666),(1296,14094131347),(1297,13959430208),(1298,8855279414832968810608),(1299,9150670557827942711496),(1300,123709286867094),(1301,1117019165250478158),(1302,851282596235452572),(1303,102261762555947),(1304,115462613950599),(1305,14698496147),(1306,43435071717393),(1308,8080619758623225168006),(1311,1121525515335155826),(1312,132506252378321),(1313,1008919576832491553),(1314,74962256073004387378921502),(1316,1933373),(1317,1080964526017429616),(1318,120410818969754),(1319,508960090112655377),(1321,7637843847213575487627),(1322,14698070130),(1323,129207314784410),(1324,1121528813870399654),(1325,1067415240603983937),(1326,62266395009605503776464928),(1327,16712106153),(1328,1080979917300957243),(1329,14698496114),(1330,127007620407462),(1331,1099007517198532722),(1332,131955220758646),(1333,1053962723422486732),(1334,16376537293),(1335,1080977170870697999),(1336,1080987619922919581),(1337,8188248171),(1338,1058472919582457970),(1339,7748434236364347834515),(1340,8855419042361449373723),(1341,120410684883144),(1342,684613670324084800),(1343,481939042305957930),(1344,120410281820299),(1345,7785453852792479875210),(1346,127007687565462),(1347,549504033309188127),(1348,900821639964467334),(1349,711654509541597217),(1350,129207784661197),(1351,129207784562893),(1352,936862535235395729),(1353,508966138500882511),(1354,131956629979247),(1355,4058720588815631900689),(1356,1085494518957400233),(1357,123705595469969),(1358,75264634813603872468910150),(1359,8043618172537729196065),(1360,14094360755),(1361,1117019165250486383),(1362,126457931743432),(1363,123155906789409),(1364,1720455),(1365,1058470170803470504),(1366,508963937799643153),(1367,129206375112861),(1368,508966138030972993),(1371,7859263322892843270280),(1373,1121523315976364201),(1374,4501415414540529909791),(1375,136905574195431),(1377,129207314825421),(1378,481935191867539487),(1379,7674566194725924208775),(1380,1121496920247615591),(1381,123157584412705),(1382,508950193568473105),(1384,4058644027621698166801),(1385,1058466323049701515),(1386,131956831281216),(1387,6715425585332478730355),(1388,837769594504372278),(1389,136354877857907),(1390,15503868111),(1391,1121528814205984976),(1392,1035941171979771982),(1393,1117005965272440910),(1394,4501442453732627988506),(1395,136904365981810),(1396,62129386938385),(1398,1085462078800461854),(1399,120407194689650),(1400,1058458625931427978),(1402,8265123232005428830241),(1403,1008908579367706720),(1405,132506251927697),(1406,16711491698),(1407,1017933924591100018),(1408,6862999537922155176051),(1409,119859250684024),(1410,15772434605),(1411,8043618184635646017659),(1412,127007687368839),(1413,78621994049584),(1414,1013424829016227954),(1415,1117025214175510701),(1416,837756400364838942),(1417,35738154696721),(1418,120408737988662),(1419,1008919575892967457),(1420,16376094877),(1421,136351656632435),(1422,69521278363136448215449715),(1423,9150404794861318799392),(1424,1053965468711075873),(1425,481935193277063238),(1426,9150296712868308394014),(1427,67077927739447),(1428,136905573720215),(1429,1121528264315732168),(1430,16712081519),(1431,1121495274805854322),(1432,16175161525),(1433,136901278662770),(1434,14094033031),(1435,7383099186952775381948749146832939),(1436,16175161405),(1437,12147990642),(1438,14094164121),(1439,8375371313497579864114),(1440,1035951070067343393),(1441,1085496717511106767),(1442,8264979100320919846929),(1443,14295728242),(1444,132506655146185),(1445,136904701657289),(1446,15503794326),(1448,128658296488054),(1449,13288857753),(1450,14295416946),(1451,127008761110663),(1452,15503401095),(1453,132507057684680),(1454,1058472919515086962),(1455,1080943079768653856),(1456,1044962120432017577),(1457,13289054361),(1458,127558852616358),(1459,71032730740470035249758256),(1460,1080963973576777782),(1461,130305953980587),(1462,37177383831479907824959519),(1463,1035927978041565294),(1464,927827290380279867),(1465,508942495980453917),(1466,6936696433977169420427),(1467,8560329672979988996127),(1468,1269907),(1469,5903674260600472608903),(1470,129207314636939),(1471,8043618185727237677083),(1472,1035914782559707169),(1473,1058470171944542347),(1474,129207784661131),(1475,127008761258150),(1477,8264852994036614610977),(1479,4353724365610353418265),(1480,8855148809891133005857),(1481,15503376519),(1482,86871888822305),(1484,132506923450569),(1485,37178822911735624655888406),(1486,1116992771334234222),(1487,128656685875318),(1488,1008908581581832225),(1489,1085434587788042295),(1490,67077927714919),(1491,1080992568865407094),(1492,15503450247),(1493,508960090381475872),(1494,136905372819625),(1495,9187564043226314096808),(1496,1085496718383489169),(1497,132505379938449),(1498,16174768301),(1499,15503646855),(1500,37178638273130614130737183),(1501,4868332964279288754400797867425825),(1502,14698127507),(1503,136905372786914),(1504,136904768413877),(1505,8264798949741574537249),(1506,15772115117),(1507,16376094901),(1508,8855256877590693937262),(1509,129207314784443),(1510,594281948618308254591238062134),(1511,7416298266895443984529),(1512,1053944575305826368),(1513,15772000413),(1514,131957099806838),(1515,136904701305001),(1516,6752269527285920612497),(1517,535964093811777553),(1518,6863008515431039090742),(1519,1121523866068074649),(1520,112712492212339),(1521,9187564043776405455000),(1522,136901680873582),(1523,132506923434153),(1524,130306826453197),(1525,128650780237934),(1526,8265123232004891959329),(1528,15638208713),(1530,1058470171474780360),(1531,8855364983774906269738),(1532,136905305669845),(1533,1121528264047296712),(1535,14698586266),(1536,1080950781652107279),(1537,1103511116020621519),(1538,136905037021384),(1539,120410550681714),(1540,67078129066087),(1541,1085497266595307634),(1542,9187564043226381131891),(1543,1058470171206344843),(1544,1121528814071758959),(1545,123616834470152191827386402),(1546,136902687924377),(1547,72845455256526777952116878),(1549,10994750418568285085706),(1550,1058460275534078091),(1551,67078330409070),(1552,84122774093888),(1554,531481387455791159),(1555,1085496716705276043),(1556,131956831371382),(1557,851282596369686674),(1559,132506923376816),(1562,1044962120432017543),(1564,1085482420772519966),(1566,508963939007725633),(1568,136904701190297),(1570,5903674262249538740366),(1571,15101231311),(1572,16711614645),(1573,16711647413),(1574,495439944778072095),(1575,136905372532924),(1576,16712081633),(1577,680108418677530674),(1580,116009685147786),(1581,13892763783),(1584,1053965468308422689),(1588,495439392941621279),(1590,14315123796898967068706),(1592,14905419607257672720418),(1593,136902553567369),(1594,819754099772031030),(1595,927841586246377526),(1599,123708950970513),(1603,846764701413171340),(1604,1450157),(1608,14698111123),(1609,14698586314),(1610,4501501008774590709819),(1614,114363102011527),(1615,11031603344631304355874),(1618,4464643520832861364249),(1621,981872140075745370),(1622,1040455772025569414),(1623,15503843478),(1625,1080983769819603056),(1626,129207784546474),(1628,5903674262249538699403),(1629,1040445877024710791),(1632,113260302041103),(1634,508960090113040416),(1636,8855274911783164182555),(1640,113260301385743),(1642,837768498281513018),(1643,810742502202261534),(1644,98967590600768),(1652,1121528813870252205),(1654,132506923630768),(1657,945855987910377618),(1658,123709286916241),(1659,1085496716369961130),(1660,120410080518283),(1661,129207314391179),(1664,8892141388778314014750),(1667,436884901741330463),(1668,1121528814205984944),(1671,136905036882101),(1672,16175079636),(1673,8080619762471717273746),(1674,134156593750204),(1675,2039989),(1676,7600770206281679372330),(1677,16712040629),(1681,1062978719843827884),(1686,128108541395150),(1687,4169401060405050613791),(1688,1058472916629209118),(1690,12281397278),(1692,8855364996965891448886),(1693,1121524415823708348),(1694,481928595200499729),(1695,14027432124),(1696,508963939007725616),(1699,129206643695786),(1700,4501298320399858393117),(1701,927841589400092687),(1702,1067468024075223221),(1703,58827831902222),(1706,123709018071185),(1707,62126769504288),(1708,837756402579759239),(1709,981899631557959818),(1710,132506923581613),(1717,1116991675178483832),(1718,128656685785152),(1719,128103306305670),(1721,124806650757288),(1722,98967590600871),(1729,136903225057464),(1734,1121521114201645228),(1737,1053941280395296874),(1739,98967590625448),(1740,927840490828922958),(1741,1035941176207327271),(1742,16174915772),(1743,132505379864764),(1744,15705358447),(1746,495422349840211985),(1748,481918149437243418),(1750,128655343706227),(1753,549505682912428129),(1754,1008905284121591904),(1756,1008926173902356513),(1757,1035926881885814886),(1759,1117019163639873575),(1763,4058639521273291726862),(1764,15101141191),(1767,94018513068170),(1770,43433930833951),(1771,132506923581626),(1772,16107307057),(1773,15705161839),(1774,131953811923116),(1775,13490135175),(1776,72543223797119520225738892),(1779,8744693534779314937998),(1780,2373324208112046637570627813646370),(1781,49519706133885707933737775932218081319),(1782,129207314800787),(1783,914292853273387022),(1784,1085496717980704954),(1785,1058466322915647623),(1787,1085496716705767594),(1788,1062978719374221482),(1790,1085496718316142761),(1791,544971292731113504),(1795,508942495779258400),(1796,15100780697),(1800,130299309342779),(1801,132506251944081),(1803,16175161532),(1804,136905305702613),(1807,1085496712611577990),(1808,132506923434160),(1809,15100797081),(1810,851243555451494426),(1811,1058470171944542394),(1812,1085496716772851885),(1816,1085497268072161425),(1818,1085494517279621265),(1825,4390820543233157103630),(1826,1067411941666447419),(1827,15100747921),(1829,127558851551271),(1831,123709286514833),(1832,131952066560054),(1834,9187559539075454533801),(1836,123159127646304),(1837,1117021365884346474),(1839,15436726383),(1842,15100780689),(1843,16711590041),(1847,56628540211214),(1850,544997681681326112),(1854,16107815023),(1856,113259361861647),(1857,1085496718316085393),(1858,927840490828734575),(1860,8855419025868774957083),(1864,3948040130970779901981),(1865,123314123386407213708361757),(1867,711631420401696798),(1869,1116992773615968284),(1870,136905372786872),(1872,779210707002671249),(1873,136905372393641),(1876,1121528813870219464),(1877,7563885732483294199953),(1878,16711852216),(1881,481920898216222737),(1882,815239504021635225),(1883,851282596570955932),(1884,35969712453515984687595551),(1887,1085494517749383337),(1892,62126769537056),(1893,544992184123187250),(1894,69519064343939762495045662),(1897,1080992568060108912),(1900,1117019162029252638),(1901,1080962878159519856),(1902,927827291655487521),(1903,594245071879327059109264850984),(1905,134151224402075),(1907,13893034119),(1908,102262836715584),(1909,98967926169768),(1913,126456051982451),(1917,1053955574985613390),(1918,1117012566570098778),(1919,1117021362931589240),(1920,1053944577990287390),(1923,1053944579600900150),(1924,1080992565912535083),(1925,927843788423381007),(1926,1053968764628787306),(1929,981886983952359454),(1930,136354877857856),(1931,1116994974384054330),(1932,1080990366620901488),(1933,8670956114573656211590),(1939,1117024661198004336),(1942,981886985562972214),(1943,8707921659766498533514),(1944,981883686357368922),(1945,72846488553444473883279498),(1947,16711606453),(1952,1080992565912625264),(1953,120410282090635),(1954,1053968769125146726),(1956,1117019163908300858),(1957,1117024664419229808),(1962,8707921659766498492554),(1963,1117024656970113136),(1964,1080990362393010288),(1967,1058470170803527819),(1969,981897980947685454),(1970,14698373267),(1971,8855419053355559501905),(1973,9150625492688973152376),(1977,8670987639219748421766),(1981,1053965471932342368),(1982,435805674616520401644369838214),(1984,43433930866702),(1985,16174653597),(1991,837753101829955608),(1994,981886983012835344),(1995,1053921485226065969),(2003,1035930177131929702),(2005,1080966173405634672),(2007,1116994970424639603),(2010,1053965470590263392),(2011,981871590654828571),(2014,1117024664419237999),(2016,14698340499),(2018,127558852591799),(2025,720662262310920328),(2029,594274088903267746069345321100),(2030,132506654941367),(2034,69520835506141546863394858),(2037,101712409403424),(2038,1080990366620844071),(2042,8855364939789139116064),(2043,1008919576698273825),(2044,8855446047466539458593),(2047,4353895502947090161689),(2055,8080619720685040295950),(2063,123314123386405014953541657),(2065,3407841001077535926276414782881841),(2068,1121528813870227632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb42049c40108e5 0x353207cc04b05d2 0x303c7af82d11856 0x14bc45481ef110e) (w 0x1142097c3b714ea 0x9c02e84c7033a 0x7bc1ca809280bb 0x24e01380db0bba)) (q (w 0x24c09fc1970dfd 0x24e06d81f300fe 0x7cc0498647027d 0x1fc02e80af01b6) (w 0x6da049c027023a 0x70c4cf84170982 0x16c2638451119e 0x24c04d805d0342))) (q (q (w 0x9e0138111004e 0x1914534405b8992 0x24e022847280bb 0x36e2ec85dd1d2d) (w 0x1b6c111859108e5 0x16c436186f5051e 0x12cc2f5897b0a76 0x293c28c82a10c9a)) (q (w 0x6261c987c4827f 0x1fbc23983a305fe 0x1f1432289ea833b 0x58c0b286d70726) (w 0xe9c23984ed100a 0x12a0dbc1410752 0x1f6c0db858d06de 0x13d20dbc5d91a9e)))) (q (q (q (w 0xb241658805131a 0x674025803f0ce6 0x1f6c147858d036e 0x1fba0cec5d91a9e) (w 0x200a0cec19d053e 0x1c9c2db81b78d7a 0xe9c1d28293053a 0x15aa0edc80d0b5e)) (q (w 0x20444048d0f0c1a 0x1fbc0ed8dff1cde 0x67440685af028e 0x32520cec58d0b2a) (w 0x24fc1d583a70bb2 0x32ba0edc7db0b1a 0x201a0f0cadd004e 0x23c0ce81b50b2e))) (q (q (w 0x1f6c40883950efe 0x192427586450c82 0x67640185d70fde 0xe9c1d286bd0efd) (w 0x200c0ce893f072a 0x23aa0cec1e10b1a 0x19c44e541e39672 0xf02107c3a90756)) (q (w 0x1af2111c3a9074e 0x90640183a7074a 0xe543bf426b83c2 0x51c691430184d6) (w 0x67440583010a5e 0x6760ce880b0b72 0x6760ce8645041d 0x1dfc0ce83950fb5))))) (q (q (q (q (w 0x129c44c419d84d6 0x9ae33b8222841f 0x2012111c2230efd 0x9ac3bf430184d6) (w 0xe94612426b8fb6 0x2024323830d8756 0x784404419d833a 0x1524401430d861a)) (q (w 0xc4e2b185e88623 0x1c9a1b0c2110a15 0x21440384531aaa 0x10fc43084390efe) (w 0x174c1d383a50d7a 0x10dc0ce880d1006 0x200c0f08688833b 0x674401830d033a))) (q (q (w 0x1f6c1078300833b 0x2e1c31783ba8603 0x2b0c38d86d70426 0x1f142978aff14ce) (w 0x101c43b430d833a 0x84c5c383930776 0x1f142978aff0dae 0xc342508b85033a)) (q (w 0xdec47d430d8a5e 0x1f141c981da8753 0xc340edc80b033a 0x6260ce8188861b) (w 0xe5c3bf83010621 0x1f141d383a50726 0xc3440485dd033a 0x129c49b430183b6)))) (q (q (q (w 0x6741cb87c4861b 0xe4c1cb826a8623 0x6743e28301100a 0xc062ee880884d7) (w 0x9ac33881890fb5 0x2024321830108e6 0xc44111426b84d6 0x39c20986d68447)) (q (w 0x6743e28ee7142e 0x88c402840b04d6 0x39c03f889881cf 0x88c402819d0f8a) (w 0xc443bf82410fb6 0x6da03fc1db0312 0xc443bf807f01c2 0x6743e283a7074a))) (q (q (w 0x23d45988d7480ff 0x84c51f8b5d160a 0x2164119852f0012 0x142a073c6eb0a16) (w 0xeea073c0e7062e 0x14bc65a81899b92 0x29c41c8419d81ce 0xba428e83630882)) (q (w 0x26c42e0862f0d02 0x1cd453a819d110e 0x276a0cec0e70a5e 0x123c1dd8e650c5e) (w 0x6de28e82e907da 0x21ac1ad88fb0fb1 0x12941ba812f01c2 0x18bc28e8a670d02)))))) (q (q (q (q (q (w 0xf2429083bb0342 0xad41b681b707ae 0x16e40ce85a10486 0x622097c0e70b7e) (w 0x14bc2df812f110e 0x5b425140e781ce 0x14bc07388390a3a 0x4be67a851c81cf)) (q (w 0x33620c4cbb30bf1 0x6762e08f3717ae 0x1ac436486cd1bd5 0xa3c1318331066a) (w 0xa7c46a8d571d92 0x6de78587e30f2e 0x33da0edca4911f5 0x10ec58083fb04e2))) (q (q (w 0x37f42fc84531662 0x16e40ed82930d06 0x3ebc78581b70fd2 0x6340328ee91122) (w 0xbec338866d0d22 0x6de01f853f01c2 0x84e3478b9b0cad 0x88e5548ddf1505)) (q (w 0x3eaa120c1af0a2d 0x3ba446c826b9aae 0x68443388cd132e 0x295c0cf83970776) (w 0x19c4032803f17fe 0x9c600e807d072a 0x375c180cb930a65 0x2e846ab4311807e)))) (q (q (q (w 0x74c7748671062f 0x21439183111f56 0x34d462d88671122 0x5740228065031a) (w 0x74338839504e2 0x13dc519816682bb 0x389c50b853284e3 0xfc00e8f0b0816)) (q (w 0x574188c07d0ce2 0x1e8c04786ec86b7 0x2a0c26883cf06db 0xd6c0ae8f65099a) (w 0xfc00e840b080e 0x9e60ef827882bb 0x366a1d2c07d1982 0x23c4aa43a78b0e))) (q (q (w 0xdc427b43ab91c2 0xfc00e815d0b5a 0x2744158830106b6 0xfc00e835b02ba) (w 0xac64e882b082bb 0xac42058f6506d9 0xac61ca803f003a 0x1e62120c4dd0481)) (q (w 0xac4338801d11f2 0x19a41d542b182ba 0x122c05d83f31bba 0x330403e83a503be) (w 0xc065ca8cd100f6 0x33ca1adc49b19e9 0x2c28e8cf50936 0xe9617482d286db))))) (q (q (q (q (w 0xbc4d380210601 0x56c08e803f00fa 0x5741588115003a 0xeac59889a28757) (w 0x33041b681df0176 0x45403e802f134e 0x574090811d0042 0x56c03d803f0562)) (q (w 0x1ee01f8bc5003a 0xfc00e85bf1bf1 0x1ee1b8807b06db 0x8413c8bb30601) (w 0x269c08e8cc1022a 0x2ffc03e815d005e 0x7401f807b14ae 0x4bc1c4838b0562))) (q (q (w 0xbc4d3811d1982 0xac45ff807d007e 0x860ae801d00f6 0x1a0c5b583a506e5) (w 0x48400584f70042 0xfc0ae802f134e 0xac400e807b00fa 0x1c15e89d68043)) (q (w 0x902003c07f0d1e 0x1f8203dc07f1d26 0xf74003807b025e 0x20c04483bb0e46) (w 0x22443b08bff14ae 0x356456c877b1f1e 0x3ebc3cb87e3008a 0x4544d3802100ca)))) (q (q (q (w 0x5c090811d005e 0xfc00e815d0562 0x344a003c07d0ce2 0x3c00bc51d06b6) (w 0x742c583108043 0x1c5be8007007e 0xeea003c03f003a 0xbe2df859f10aa)) (q (w 0x1a4403dca6f0521 0x9067f6815d8486 0x376412083c71165 0x9061db801d1152) (w 0x133413cc4ab03dd 0x171a158cdcf1bbe 0x19e408c878d0482 0x168c2cf87d30ffa))) (q (q (w 0xac43aa87030726 0x33ca120c257003a 0x4747f6815d004e 0x741588b5d0242) (w 0xac612b824103de 0x7bc1588c5b02b9 0x745ae8fed0482 0x5761c9839504ae)) (q (w 0x7401783650d05 0x127c076402f82ba 0x1c940d5877c81db 0x1aaa0aec1b10e8a) (w 0xf6451c41ab838e 0x129c4ef84d301ba 0xeea06ec4df0096 0x2e4c13c41b1969a))))))) (q (q (q (q (q (q (w 0x22a465a8069099a 0x14bc42a81b10b7e 0x30a206ec0dd00d3 0x72c62241b19176) (w 0x9e64e687228483 0x198a158c3fb0f39 0x265c5b242bd9662 0xcdc315839e8603)) (q (w 0x1946598857090a 0xc463fe878d035a 0xc421adc31b073d 0x1d5408f8a4b0726) (w 0xe4c7d5411f822e 0x3d0208fc11f0623 0xb2e01f804b0596 0x47c1c98a551965))) (q (q (w 0x156a08fc3110596 0x1a42978859098e 0x3d945be870a8623 0x8cc18883a5803a) (w 0x47c509821b042a 0x8ce4518c1c8437 0x23ec1cf81750a2d 0x391c41b88ad0a0a)) (q (w 0x8b458987550e66 0xe2c10c876f1d12 0x21043da837306ea 0x1ff41ca878d1056) (w 0xdfc475417580fe 0x1bdc35f81eb0ade 0xa5412786cf0de2 0x1a4414782910532)))) (q (q (q (w 0x8cc60041eb8d1e 0x21247f681eb14de 0x19c3b7821914ea 0xe543fe8175144a) (w 0x129c385802f00a2 0x21043da84ab093a 0xd442c6811f0fa6 0x1ccc1198a6e8623)) (q (w 0x8647f6868503d6 0x23bc3fe8a250ede 0x1e34289861702ea 0x1441ca825715a6) (w 0x47c3e988410f6a 0x212418883510b1a 0x3fb44c487fc82eb 0x19e407e810b0eaa))) (q (q (w 0x156c29781750e16 0x1f4c34783a50622 0x168c3f54175823e 0x10a0f5c02f05fa) (w 0x356c21688fb0526 0xec43998e470b56 0x1ff411687550012 0x2cd42df878d0fa6)) (q (w 0xe2c33e82190c2a 0x2d541dd85bf196a 0x1d5408a8ddf13be 0xdd43c687fd045a) (w 0x1f4c0f58373072a 0x142a021c175023e 0x2e3c3aa41eb87b2 0x1a3c3c688b51fda))))) (q (q (q (q (w 0x1ff40ba811f0fa6 0x86c0ba81eb072a 0xe545578168845b 0x144c11683cf0776) (w 0x10c0ba800b0012 0x1a3c34884248087 0x98437c41699092 0xa4418f83290ade)) (q (w 0x1d544c08ca51baa 0x29bc0b484d3022a 0xe54293878d1fda 0x21043da84a705fa) (w 0x47c3e9868f0d22 0x86c0ba81eb1092 0x256a021c043103a 0x280c45a8755128a))) (q (q (w 0x5d428983d50caa 0x5a63fe811f0fa6 0x3fb445a82530ea9 0x1ff43e983d503c2) (w 0x10942644175856a 0x2124293861b1fda 0x7c42078a751ebe 0x1a440b482cf02ea)) (q (w 0xbc08f801d0d1e 0x215411f41699da6 0x5d639a852f0b7e 0x1ff42f8889710ad) (w 0x133210dc11f02ea 0x86c30d822d941a 0xad43e9868f1fda 0x10c16781f102ea)))) (q (q (q (w 0x740178169023e 0x47c44b402f9da6 0x166442b8043056a 0x3b4c00e81690ffa) (w 0x740b4804306c6 0xb40f540439da6 0xbc02181699726 0x4e2017ced3003a)) (q (w 0x3ac0eb8fd30476 0x58c0b2870a8087 0x5d65bc88e882c7 0x73e0e78099033d) (w 0x1a20f5c6451285 0x21bc4ac821b8232 0x65c24b8b3e847f 0x1a54348886f150a))) (q (q (w 0x39f41ca87e90576 0x8fc08c83970fa6 0x7ac3e9423f8016 0x19dc11f8473072e) (w 0x8fe2b981751056 0x1a32129c10b0cf1 0x1492130c86301ce 0x3f4c021804d07ea)) (q (w 0xff459b8a7e8087 0xbe0178cb2809b 0x29da167c10b0999 0x1fc35743118956) (w 0xca603f86dc863f 0x1b821b1c07f0765 0x1fc36943a580fe 0xec603f86e28757)))))) (q (q (q (q (q (w 0x1aa21d9c07f0d85 0x1fc08243c380fe 0xf4603f85b4820b 0x407a1eac07f1d25) (w 0x1fc37443dd80fe 0xe8603f83a087e7 0x3fa1fac07f0a55 0x1fc09f40ff80fe)) (q (w 0x4fe78c8c2880ff 0x58e4f5816313bd 0x58c0178393027d 0xbc239413f83c2) (w 0x4fc40e85df02c6 0xbe1c9847d1e4e 0x51209fc17305b5 0xbec42f4145831a))) (q (q (w 0x5ce288823c82c7 0x10f2068c5cf01a1 0x24111423d8ba2 0xb6e7bd87ae8447) (w 0x1fa200c18d17ed 0x1fec3be87f50102 0x23ea03fc5d30e4a 0x258c39944059bb2)) (q (w 0x101e3fe87e90ede 0xdd4202807f0ff9 0x2684451816d0d06 0x86450c810308a6) (w 0x14cc71384f10936 0xe5c186840d142e 0x1b1c02f81590726 0x40e56d847280ff)))) (q (q (q (w 0x130455b8a890271 0xc366d08bea82db 0x10345c1853314c5 0x247c6d684728827) (w 0x14c4363816500fe 0x247a20cc4131b42 0x104c29884191de6 0x285c03f86c702ca)) (q (w 0x1fe20686c700be 0x3dca206ce271b41 0x1fc0f9807f1bda 0x26940cf44139466) (w 0x10961ec8c348833 0x100a21cc4530ffd 0x100e23685bb0b4a 0x11ca21fce4312f5))) (q (q (w 0x3ba423944418c7e 0x20dc54d87548887 0x2e441fb81b5035a 0x2b920d6c7fd0f1a) (w 0xb0c0a484fd0c06 0x1b441e183630e0a 0x3a435b86b90d76 0xfac00c80c9097a)) (q (w 0xb740d7812d0256 0x27544b9865b060e 0x3b7a00cc4dd0202 0x99c11384fd09f6) (w 0xf9c17283a30a2e 0x4b4095881f073e 0x1ff426e878d035e 0x24a457e86368193))))) (q (q (q (q (w 0x4ae51787fa81d3 0x4b66f9840b0825 0x1fe20a4c1250169 0x267c3fe8c61062a) (w 0x71409281a11282 0x5242ee85d30bb2 0x144409281c30a22 0x1e8c2e8870a8293)) (q (w 0x89e2e987fc835f 0x89c0e385d30e65 0xe5c4f38cac84cf 0x25ac2fd42c3872a) (w 0x111422385531c52 0x15c40d9818485bb 0x85409c82dd0abe 0xeec1e4850c830b))) (q (q (w 0x9646fb827d1342 0x67c161818503fe 0x54083814d01d6 0x285a0ffc395072e) (w 0x1764398809b081e 0x177c39485dd0e5e 0x348a12cc511118e 0x15c42f7813512d2)) (q (w 0x8e2b085590046 0x1cbc12c835503fd 0x177c2ee87310e52 0x52415981a10bb2) (w 0x99c28881bd118e 0x3afc13e89a083ff 0x3ac0cf8185024e 0x294c62d81f3029a)))) (q (q (q (w 0x2b2c0de88c70342 0x8dc75f41279282 0x61416e8445026a 0x6f40a680eb033e) (w 0x4d61eb81a1118e 0x4d447889131971 0x10dc565812707ae 0x6f446381a11282)) (q (w 0x26e04d8418824f 0x23c40a682c3033d 0x26e0d083d70136 0xe544d080f10045) (w 0x2b2c04d8cad1976 0x231c0d081271282 0x17743fc4023837a 0x49e2ec87fa8137))) (q (q (w 0x26c09381110045 0x231c13381ff038e 0x8e0a485110566 0x17e40d980b305c5) (w 0x1dc2dd85710a2a 0x14b45d983bb1762 0x26e10a80eb0602 0x26c155868b1d7d)) (q (w 0x53407583970482 0x26e08385df0eca 0x13e2059c5df0f45 0x1d940a7806d067a) (w 0x2cc04881a10bbe 0x26e15981a10136 0xaac15482f10019 0x5fc70b4107807a)))))))) (q (q (q (q (q (q (q (w 0x177c3b281070176 0x254086803d16f6 0xacc4a081bf0136 0x68401185110292) (w 0x41e29789b28137 0x11c204dc09b1cf9 0x2d4a086c23301e2 0x8fc086870b07ae)) (q (w 0x174c7fc410d8ba6 0x5241598227021a 0x43604d80230a22 0x43423d83d31521) (w 0x1e32011c09b0046 0x6d43bd409b8a8a 0x35cc555410d8fb2 0x4d62a187a2824f))) (q (q (w 0xda20bfc45b201d 0x1a9c329831b0ac6 0xfa411541858746 0x23ec1d18cc505be) (w 0x204c2e8882a8367 0x7fe19b83a2836b 0x18e210ac2bb13ad 0x2b842394227871a)) (q (w 0x99e1558ebe84b3 0xa8c2b683d11525 0x9b40d9427d854a 0x9f447d85ed0bd6) (w 0x1b9437a83c5000a 0x109c28c83ab0766 0x136c26b843d137a 0xf442f5400588b6)))) (q (q (q (w 0x15b42f6427d9646 0x1bd41e2827d03ea 0x13f41fa83b30dca 0x23422d84db09ae) (w 0x39406641f5800a 0x45401e82f0819b 0x9f60a4847281cb 0x24a151c68908e5)) (q (w 0x1d32161c3510c8a 0x19c423942dd85ee 0xb960b0847285c7 0x11ca180c04b08e5) (w 0x2adc2664315835e 0x3d24239433d93e2 0x2bc1ec82a286ab 0xd8e5f68b170bbe))) (q (q (w 0x1fe439781c71065 0x5441b184d086d3 0x67c1ca8397037a 0x68408e88ff18b6) (w 0x5dc64480ba86c7 0x4f419e8ab702f6 0x67c0058b3d0d0e 0x23fc7118363007a)) (q (w 0x2ea0bbc1a1023a 0x3e2061c0c30862 0x2c004842f1e5e 0x5ee29081c28017) (w 0x267c0a88af508e5 0x1a240cf852102ee 0x397c1ca8397015e 0x68408e809518b6))))) (q (q (q (q (w 0x5dc0bd433d9752 0x25d20bbc33d0342 0x1d41dd800d079e 0x684563417b80ee) (w 0xcf429288c6867b 0x2d219ec1770342 0x68419e83638a4a 0x6841b1433d82ee)) (q (w 0x3c40bd436382ee 0xf4072813d026e 0xd8c08a851f118e 0x5ee0bb81a1067a) (w 0x6840bd8525154d 0x2e04419417b82ee 0x43608687e0867b 0xd8e5ca8e6502b9))) (q (q (w 0x148446343ab816a 0x2e521d9c1770342 0xecc01e80b51cca 0x9dc69f43b382ee) (w 0x39409e8235001a 0xac6ef83bb0186 0xecc08a813701e2 0x231c0bd8aa7016a)) (q (w 0x360bb8a0f0342 0x20b2015c93508e5 0x2ef455340e5953e 0x5dc67c8b8a82ef) (w 0xc220bdcaa7001a 0x23c32282bb0322 0x3f408b8f81015e 0xa4c11a813d0496)))) (q (q (q (w 0xeec00880490176 0x290c7508b210a6a 0x10244ef80ef01e2 0x1fc0ac841100c6) (w 0x5dc5c5806d0b36 0x2a9c05a800d0342 0x283c0bd810d118e 0x19140e7813482f7)) (q (w 0x2bc00a82b312ca 0xe5c0e381c5123e 0x3447988f103e6 0x560bd8a0f1332) (w 0x2c5c09ac6450a85 0xe5c4ef84f9015e 0x39620c8c07f0222 0x1fc15982c30292))) (q (q (w 0x14f41cb80af13be 0x5ec50780150322 0x24438688f2802b 0x267c0de8111033e) (w 0x6844cc800d002a 0x261a00ac17b141e 0x57c0c8c1510e1a 0x5ec4cc8a0f002a)) (q (w 0x7ac2394015801a 0x37c59e899e82bf 0x23ca0b7c01502de 0x3fdc2ef800d02be) (w 0x5ec0af870c82f7 0x73c0578ff70bbe 0x6f4006816f072e 0x2d020b7c99f0222)))))) (q (q (q (q (q (w 0x177c2ee8edd195e 0x11320bdc99f0222 0x2e8c6f041c59146 0x1241dd84351bce) (w 0xa423941c7817a 0xeec217880f039f 0x2d540e3c1c7119a 0x2bc5d0817b0e32)) (q (w 0x67c02c8067072e 0x4440de816f0122 0x71a0bdc1a1133e 0x7147fb85df12ce) (w 0x19c0a08397015e 0x5bc048819f00b2 0x6844cf8111037a 0x5ec3fa876906f6))) (q (q (w 0x259c5aa40679742 0x1fd43b4837b00ce 0x67c057814102f6 0x4440b78091072e) (w 0x6844cf8ba1037a 0x32bc61388c480cf 0x174c40a8833106e 0x23ca0b7c5df0bba)) (q (w 0xa8a0bdc8c50482 0x2640bd840f142e 0x5bc1cb80af001a 0x14bc552417b80ce) (w 0x2bc161894b093a 0x5bc3f083b7072e 0x73a0b7c06702f6 0xe5c05782c30962)))) (q (q (q (w 0x19c0b7895d0fc2 0x96c137806e82df 0x244036811100d6 0x120a035c14f09f2) (w 0xee41db80290c8a 0xe5c0578b9f00df 0x32ac0b9892682f7 0x179c38541bd8222)) (q (w 0x6a43308baf0ac6 0x7f42d483490b5e 0x127c25f81f303de 0x4dc09c8b3d008e) (w 0x340d08b5501e2 0x6f41dc8415072e 0x5cc4a788f0826f 0x6f40bd8137117e))) (q (q (w 0x5bc0338015001a 0x1bc13e82b2826f 0x4dc27c806f8222 0x5bc0338397015e) (w 0xe5c03780ae826f 0x1a242b4406f82de 0x32bc12081398dfe 0x264037816f89f2)) (q (w 0xe5c057800d026e 0x340b7406f80ce 0x4de04c8397015e 0x6f44518281082d) (w 0x13a0b7c015026e 0x13e05e80c1046e 0x6f407bc14f01ed 0x31820bdc1a10222))))) (q (q (q (q (w 0x10d42df85c31776 0x35426983bd0562 0x23c43f8819b0306 0xacc0b9804f0292) (w 0x13e400681a1117e 0x54037816f02f6 0x13e0338077076a 0x73a0a4c14d0d35)) (q (w 0x5041ba8967165e 0x2bc0d081830316 0x62e0068799072e 0x106c3888e450869) (w 0x7bc3cc87a3196a 0x6840a487a703e6 0x13e40b78015001a 0x19145cf419b80ee))) (q (q (w 0x5ec0cd804e837b 0x13e033801500de 0x6843cc81490a79 0x321c25d81bc8337) (w 0x3432283150342 0x13e40b78397015e 0x67c0be8682838b 0x364c14f869700fa)) (q (w 0x1c2c0d785a90316 0x1e8c0fe81fb03f2 0x68447881f303de 0x7144a184f9001a) (w 0x10a45d9842f0336 0x13e40068077009e 0x54037816f02f6 0x2cfc43b404f80ce)))) (q (q (q (w 0x12ac32282bb037a 0xe5c05784cd092e 0x62e27c8015082a 0x2d4c1dd83cd0545) (w 0x23c43d181730bbe 0x54006818b0f4e 0x13e40b78397015e 0x9040558fd282df)) (q (w 0x5bc3cc853d0336 0x5ec27c800d0342 0x13c033801500de 0x20542ef815e809f) (w 0x3427c813711e6 0x19c0278397015e 0x44407b88c48157 0x684037804f0156))) (q (q (w 0x53c34c404f80ce 0x6840a6830a80df 0x4440068bc3001a 0x2bf417240ab8386) (w 0x63413f8011026a 0xe5c0578b170bbe 0x15c0c1818705ea 0x53c0e18111033e)) (q (w 0x19c0d0804f0156 0x63423e82e4826b 0xe5c0578b170bbe 0x119c59e4137809e) (w 0x10d42488a6d026e 0x15c031800f026a 0x540e18111033e 0x68402780ab029e))))))) (q (q (q (q (q (q (w 0x17ec6ec413580ce 0xf341b48e6f0526 0xeec5a988cd132e 0x15c0c180f1026a) (w 0xe5c0cf80af00fa 0x4440d080ab029e 0x15e033804f0386 0x13341e3816d0775)) (q (w 0x44400681a116a6 0xa4c2fc8dd88157 0x4d4585844c826b 0x10cc21888f706d2) (w 0x2ac5e18149085a 0x15c0378397015e 0x19c02781c30222 0x13e507800d0342))) (q (q (w 0x15e3b081a70ef5 0x119c1dc89c30915 0x37c2794067895e 0x19c034406f9fa6) (w 0xe3c1c6801080cf 0x19c5918b208157 0x2a9c22981a100de 0x290c00a8db9118e)) (q (w 0xfb400683db077a 0x13c50780b5022e 0x1be2e8888a80cf 0x2d408b80670999) (w 0x1efa033c04f141e 0x4d6320864508fa 0x19e033804f0731 0x13c50785df1485)))) (q (q (q (w 0x52624e84c8826f 0x2bc09a813708e5 0x13c50780b516c6 0x45c5aa406780ce) (w 0x4d63238643015e 0xcf409a8c090135 0x20da04dc0b503c2 0xcf409a809b1812)) (q (w 0x231c23d88a303c2 0x26e033804f016a 0x11e40ae8e090349 0x19e02780670136) (w 0x18fc2b4409b883a 0x13c04d833d0f7e 0x45c16180ae826b 0x2c7209bc00d0352))) (q (q (w 0x3ac29684cd179e 0x290c2ed81370216 0x2d419e88c7154e 0xeec06f8eaa826f) (w 0x42c075852d099a 0x119c1de8a9c81bf 0x57632184cd09a2 0x4c40afc0ab0d59)) (q (w 0x11c2ea852902ba 0x2e2c60e84631642 0x3409b88dd01be 0x2d419e88c7154e) (w 0x4d40d08525021a 0x11f400a804f00ce 0x2f3c06f4135826a 0x37e075810b0342))))) (q (q (q (q (w 0x68406f8043118d 0x864085804f001a 0xd042ab4043809e 0x26c2108a4281bf) (w 0x1914027813503c2 0x4d40d680df015e 0x222c6dc4137809e 0x26c52185d1002a)) (q (w 0x576027813503c2 0x133425780f102bd 0x540d0811717b2 0x26c5c588c7154e) (w 0x57e006804f0086 0x6b409b815d0f7d 0xa0a09bc09b009e 0xaa460b85f902e2))) (q (q (w 0x1ab40a08e2482bb 0x99c008416d8306 0x4dc0ae816d01de 0x1b408680670342) (w 0x2a9c00680431716 0x54027809b118e 0x2be0af80af026a 0x5c405e80470155)) (q (w 0x19c0d081830d5a 0x10c5c5806d002a 0x26c4638aa7001a 0x1a5c5904137809e) (w 0x1f4031806114ea 0x4c406280bd0526 0x290c08680670342 0x2e2c036813503c2)))) (q (q (q (w 0x2bc463800d0086 0x13c04d8aa7026e 0x31411a813c80c3 0x68403080ab008e) (w 0x10c5c5806d00ce 0x26c55388c7001a 0x9ec1754061809e 0x11c02480110776)) (q (w 0x1ec40b880bd0182 0x4dc07780f100c2 0x2a9c4638b8b00da 0x5400681a10136) (w 0xeac0218067009e 0x1144ef4015809e 0x283c57a899f02a2 0x642021c0150756))) (q (q (w 0x344cc89df15de 0x13e438f8ba0809f 0x6fc5f6825305c2 0x340278747105a) (w 0x13e0218111002a 0x13c02286711741 0x10e0218e23002a 0x11433880571dd1)) (q (w 0x2c842428b8a809f 0x434072867502ee 0x10c0278219141e 0x2dd200ac00d002a) (w 0x10e00a81a102ae 0x1dc40a980eb0621 0x2d400a800d1716 0xe2c021404f954e)))))) (q (q (q (q (q (w 0x540278aa7118e 0x55c1c587b08087 0x15e1698372809f 0x2e2c0ab82510726) (w 0x80c03a83870302 0x2d400a800d0342 0x10e02188c7154e 0x13e553804f0029)) (q (w 0x13c5c581530d35 0x2d400a800d0342 0xb1c076404f954e 0x2f3c02383bb0026) (w 0x3f4c0a9810b01d6 0x13c03680771716 0x2d455388c70086 0x148400a800d0342))) (q (q (w 0x3600a83950342 0x7cc022891f05c1 0x7f40fc87128027 0x7cc3ca80290c8a) (w 0xe5c00980b308e6 0x540cb8138802b 0xe5c3ca81f30026 0xd4c1cf4013872a)) (q (w 0x82400683030ad2 0x542ff8472802b 0x67c0a88395072e 0x4c04a81cb023a) (w 0xe541cb81a30bba 0x72c08e819f02a2 0x562ee8013012a 0xe5400a87470ad1)))) (q (q (q (w 0x72c08e819f02a2 0x397a00ac013012a 0x11cc021c11d1726 0x13e009811d18b6) (w 0x13c02280dd0d95 0x67c0a88395002a 0x4c04a81cb023a 0x13e7798984802b)) (q (w 0x4c00a8ba9072e 0x1865d48970802b 0x30c05e800b0ad1 0x12741dd80770dde) (w 0x1f9404a81cb00c2 0x2e1e78025072e 0xef400588c11365 0x2ea43f2820909a2))) (q (q (w 0x47462d804300c2 0x1052005c3970f82 0x944e488770dde 0x2c2688533077a) (w 0x1f045d487e50412 0x316c0cf8151002a 0x72c0098095023a 0x1052005c395072e)) (q (w 0x3aac1dd40139d56 0x565d985fb132e 0x464120809914d1 0x961ca84ab008a) (w 0x9400a80ad0305 0x5340e5849f01aa 0x133400581190482 0x1f4200ac00b0232))))) (q (q (q (q (w 0xa7c34b83bb15e2 0x1f0c3e087c7169a 0x3543228ef30026 0xe5c26684ab093e) (w 0x5340e58999072a 0x464120809900fa 0x2b7a009c0150016 0x2c6c5d98b4d16b6)) (q (w 0x1334255849f1de6 0x46400a8013047e 0x144a005c3970016 0x31cc1008b1b05a2) (w 0x11c2009c4c907e2 0xaac154801101e6 0x3c1cb80130176 0x13e408889111766))) (q (q (w 0x4e0e5809100da 0x120c63986ef00d5 0x2f2478c8f27020e 0x1a3c34a800f072e) (w 0x44448884c907da 0x72c048806d09f2 0x19a458d8512802b 0x2ac6ee823901ee)) (q (w 0x2194168818704ee 0x53c00783970396 0x9627c811100da 0x31cc48d80290265) (w 0x4c00a80250176 0x3448884530992 0x2441ca83970396 0x2c27c811100da)))) (q (q (q (w 0x241422d81288027 0xa479389190fae 0x8ec46540159236 0x2ea014cd6f0cd2) (w 0x3400a8029004a 0x241ca83970396 0x9c088806d0122 0x5600584f90026)) (q (w 0x2f415585f31195 0x3da012c0290176 0x540128b1b093a 0x241cb81cb0026) (w 0x13e4088806d0122 0x130407b40138016 0x13e408881cb08e2 0xebc03540158016))) (q (q (w 0x11c427a84c31386 0x544888bb308f6 0x53c04883950396 0x2c27c811100da) (w 0x7840228c28802b 0xb4407b88bd0a26 0x2440a7806d1fb6 0x13e408881cb001e)) (q (w 0x21947be400f872e 0x4c00a800f0402 0x24427c806d0222 0x72c1ca800b0012) (w 0x3e50582da8017 0x23ea009c03f1749 0x2c0c239401586f2 0xa629782bc804b))))))))) (q (q (q (q (q (q (q (q (w 0x3b22021cd5710ad 0x31dc3e7406186ea 0x19e588847280c7 0x1ae0f381e50521) (w 0x1b6318838d1a29 0x1dcc03ac4ff0741 0x1ef4417883b0fda 0x2a9c31e87d5108a)) (q (w 0x742398145031a 0x1db403a883480ef 0x1edc3138003107e 0x634553806b028a) (w 0x23ea001c53f0052 0xb6428183a518e2 0x141c280837b1a92 0x20bc3b388b10742))) (q (q (w 0x209441187df0fe6 0x58c047806b0006 0x63455384370d1e 0xaa001c077028a) (w 0x1dc015c4370052 0x16cc6b540038006 0xdd41c6838f11f6 0x9d456240759c2e)) (q (w 0x1fb40a58853132a 0x20bc3df807500ef 0xc0c6863d0faa 0x27846b94091803a) (w 0x24423940959f06 0xef435e4091803a 0x33541de821e8133 0x2cec7c18dc708a6)))) (q (q (q (w 0xa43f383fd137a 0xaac398409b886e 0x1974229845d1d7e 0x364c2ba8b61077a) (w 0xb0441a8b3b1f06 0x63401483990136 0x24400184370a7e 0xaa04dc08f02c6)) (q (w 0x17da04dc09b0122 0x23c2938e1112ee 0x3cc412585751532 0xa459d8f831052) (w 0xac3ef8efd086e 0xe00180910136 0x33b2015c88b0fd9 0x28b425f84c90aa6))) (q (q (w 0x1a0c4f088430cfa 0x1dc03a85b9057a 0x7421b863d0faa 0x364006802b111e) (w 0x7460f402b8006 0xac001882f01b2 0xae5988d6a8007 0x1dca001c5df0005)) (q (w 0x222c410407580ea 0xdd448340778006 0x1de0f080768123 0x1fc441081e30f8d) (w 0x2460488e168137 0x1fc4055ca490509 0x1bec3ee80770b72 0x1dc6ed8003031a))))) (q (q (q (q (w 0x2ae0a580aa80ef 0x1f0203bc1e100ed 0x2be3f680ad83c6 0x2ce24e8aa10a25) (w 0x132430a89bf1579 0x154c48a83ba8177 0x24b205dc0bb079a 0x2d246cc83bb0552)) (q (w 0x2ecc05d8a1f1532 0x2cec6b940bb8166 0x3d8c05d40bd9f06 0x1fc475987290496) (w 0x1dc014881b0fba 0x241423940bb8006 0x376c0018f630176 0x335203bc0770052))) (q (q (w 0x1da05dcf831676 0x784409407783c2 0xe006800300ee 0x1f743f6806f0fd1) (w 0x1de73e804080df 0x25ec14682650365 0x1ef422d829f1562 0x23c2a1863d1eae)) (q (w 0x178a060c53f0bbe 0x306060881d15c6 0x20dc061c63d0841 0x304062c8151076) (w 0x35622d80768183 0x30600e80030181 0x1ba072c42110ad 0xf84115406f8006)))) (q (q (q (w 0xe8c1bc8377155a 0xa9c22f8ad10062 0xc62e887bd0e6e 0x3994075cb730ee5) (w 0x3b629f88570062 0x3b4077c63d0a85 0x174c44540ed803a 0x1bc076881d1042)) (q (w 0x20ba037c0c10006 0xc03781b5183e 0x13ec1e8406f803a 0x146c232851707ca) (w 0x78403740c1853e 0x3b62e9888e80df 0x1ba078c9630ebd 0x10843f8406f801a))) (q (q (w 0x1f543fe81e1003a 0x213a037c00300de 0x3f4079c0690582 0x6343aa83370192) (w 0x20ac3f4806f0a7e 0xc42b8641106e 0x32408b80f28193 0x207429f8f270c82)) (q (w 0xc42b882b0fd2 0x32cc40e854300de 0x190416040c98006 0x213c23988570a7e) (w 0x20ac06480e704c2 0xc40e87e91966 0x3543f040c980de 0x17b2079c7dd0fda)))))) (q (q (q (q (q (w 0x1b7a07bc45b0366 0xde41bb80f71826 0xbec34a853f1d92 0x21143de88211076) (w 0x1a408b82dc820f 0xb046ab8835066e 0x41c17d853f01aa 0x13ec1d240d581e6)) (q (w 0x194419a851703ee 0x1dc6ab846108ca 0x205c764837906ee 0x41c06a88150f42) (w 0x3ae43eb40d581e6 0x17341d840f3920a 0x194426c8653073e 0x1e3c40f84fb09fa))) (q (q (w 0x19043e687930d2a 0x241478b845b01e6 0x1da06ac0d51236 0x3ce41788231ece) (w 0x87469740d581aa 0x1f8422d85431e16 0x223c2e880d5031a 0x1f72083c0d50ba2)) (q (w 0x3cc06a810701da 0x356001806f0192 0xe8c1de8b630d81 0x984064829f0a92) (w 0x39c3f383fd0006 0x1db2076c06f01aa 0xdec22987531112 0x3b244298231066e)))) (q (q (q (w 0x14fc160829f1aae 0x1bc06a80e70192 0x1ca2076c0ed05f6 0x3b245b88e651d66) (w 0x32407687dd1036 0x11cc03780d501ce 0x39c49a800304c2 0x20a2076c06f01aa)) (q (w 0x3b440987df0e0e 0x39c00182610192 0x1dca076c06f01aa 0x391c732834f1372) (w 0x12da018c9050062 0x1d7c1bd839f1c8e 0xc432081bb0e42 0x241478b83fd159a))) (q (q (w 0x3b423981931dfa 0x3540738261126a 0x1bc001853f0192 0x6c6ab403183c2) (w 0x331408b8a7c8037 0x1fec07380690fea 0x1fcc29f82fb0582 0x246449140c98fb2)) (q (w 0x1bc3f885d10192 0xc01887fd1002 0x1d2001c00d03c2 0x371a018c63d0286) (w 0xc7c1d283ff077e 0x140428182490dce 0xd7c47d8c71057e 0xdec15c8d490742))))) (q (q (q (q (w 0x1634270803100ea 0x18f43de884515c6 0x2b8c3f6883b011e 0x13d2018c0030c7a) (w 0x30bc1dd89c3097e 0xc4239406f91ce 0xeb424988428063 0x23e426640758b72)) (q (w 0x3a147c180c99a26 0xeec4e18b31097e 0x1d447385b91c62 0xc0c681b70062) (w 0x26a203ac0af0063 0x24647385b90122 0x5044b385430f8d 0x1a0c25f837509ea))) (q (q (w 0x16e471883bb1386 0x1d43388b1b11ce 0xc600180310122 0x1f7403ac0c30fd9) (w 0xf52048c1b70fd2 0x304c3c7881f09b2 0x1d8447583a306fe 0x1f044338075008a)) (q (w 0x1fb43cb87e30122 0x1fa43ee87e108b6 0x174407b40758062 0x1ef429f83790123) (w 0xa7c42b8ec910ae 0x19c42a140af90ae 0xc4057863d00ea 0x19c407240af80ea)))) (q (q (q (w 0x2d6438540c39636 0x2b8c33885e281ab 0x1d401880af103a 0xc403a8671018a) (w 0xa7c6f78b668063 0x174422d818d1e16 0x2a3442a8a0480eb 0xc4057c0030a5e)) (q (w 0x5600a80908063 0x102c2dc8b431e65 0x784018409180fe 0x3162f187e88063) (w 0x1fc2072cb430259 0x16e442140ed8a86 0x3ba43ea80ec81e7 0xc60f080af0062))) (q (q (w 0x3daa083cc931a21 0x3aa085c4111f82 0x3f045db870f19f6 0x41c42b80030fda) (w 0x3ae00180310216 0x1e643d1867103d1 0x41c2088fc1176e 0x17440db8472820f)) (q (w 0x42e31e87dd0fd2 0x41c085867114d1 0xc01880eb0c7a 0x25a406b813a81d7) (w 0xe446898d590bee 0x13d40bc8a2d03ba 0x147425f84c30912 0x3cc4e18b310d06))))))) (q (q (q (q (q (q (w 0xc01885210b72 0x1fb206bc0eb031a 0x2992061c8210186 0x28a41e5841118b2) (w 0x14745ff84f709ea 0x1c8c05f8a8681e7 0x26943bb80210b5e 0x13bc5104021831a)) (q (w 0x3cc010827102ce 0x1f040c68521110a 0xc01887dd0fd2 0x8607580d71636) (w 0x1f4a05fcb690f8d 0x2a1c45741078842 0x19c458d810712ce 0x75c10a82f6820f))) (q (q (w 0x2dc44b3410b85de 0x50408581070f8e 0x8458d80f30a42 0x35c06180030062) (w 0x3b8a010c0af01d6 0x311c27b82711806 0xc603f840b0a42 0x1fc2010c1e10041)) (q (w 0x843ea8ee903d2 0x8600681e1015e 0x2084429808f12f9 0x126c00140af9bb6) (w 0x30c5a483ba8187 0x14d400188e714d6 0x2a0453d40c38042 0x29aa06bc15909ea)))) (q (q (q (w 0x14d45a488e714f6 0x5614f801481d7 0x20843f6883b10ae 0x8429f80f50f7a) (w 0x14ec54940c38186 0x3ac34640f38a72 0x3401080030186 0x1f546b684728187)) (q (w 0x8401f80c301eb 0x63406440c383c2 0x7c40f982fc8193 0x41e25389170d3e) (w 0xc2538b090192 0xe62061c0c30042 0x30e06180c9831a 0x2c52085c1631629))) (q (q (w 0x23c4bf41118c82 0x215c08cc995022f 0x3ae31e8ae301d6 0x11ca096c5e310ad) (w 0x8401f800301d6 0xfc07a80211bb6 0x301c28e40eb8042 0xc07580c301eb)) (q (w 0x280c72387548007 0x2bc3f640eb853e 0x30c4cd8002815f 0x8400185351136) (w 0xc0618021135a 0x30e2998dd68007 0x78c3f641318006 0xc56d8b508267))))) (q (q (q (q (w 0x40a09ac131007e 0x21bc00e81378006 0x11ca09cc1350006 0x14cc03a413b9f5e) (w 0xc09a87e90fba 0xc09c85331c4e 0x1d60018adb05c6 0x2b6c03a8af708e5)) (q (w 0x4d4001886f0006 0xc56d8135065a 0x4d67de847280eb 0x2b6c239899b1545) (w 0x4d40018faf00ea 0x4d60018adb1f5e 0xc09b899b0a6d 0x25a098c13100ea))) (q (q (w 0xe6c34e85ed04da 0x25e2b28331066a 0x1d543a7873d0ea2 0x21bc09b4139866e) (w 0xe42098c0030262 0x2cc470b8a2d161e 0x19c43608a1c826f 0x1c8a09ec6810c4a)) (q (w 0xdd409e8e47155a 0x7401f80310fba 0x3eac2b28671031a 0x3ac13c413d9f4e) (w 0xe7c36083371c8e 0x4dc7d58565027a 0x1147d380310fba 0x4c400e803f0ce2)))) (q (q (q (w 0x1d4001818d026a 0xc77481028063 0x375c25640758062 0xc4001853300ea) (w 0x1d456a847280eb 0xc0188ee915b6 0x1d64e289ce8063 0x3ae34086251439)) (q (w 0x209a081c00306a9 0x4c60a5882f0882 0x40a09ac1d91c9d 0x277a098c0030262) (w 0xc4098813d8282 0x2f9c3178bb28263 0x2f40a1c9c31f2a 0x24d43ee82bd152e))) (q (q (w 0x52c07083988297 0x2ea0a5c031031a 0xc40a587e100ea 0x34bc3ee40bb926a) (w 0x3f4c3cc414b81c2 0x2eac3ee86550466 0x3ad47508b07008e 0x1d0c7ca888303aa)) (q (w 0x1f0443380190356 0x1a3c0a080310296 0x1e5c3f1813f126a 0x139427380bb14f2) (w 0x4c458181450fbe 0x38455687dc8033 0x11c43383a2808f 0x15947328723054e)))))) (q (q (q (q (q (w 0x1f8400186cb1606 0x139c05d8a790032 0x6609881450fbe 0x1bec05e8a350285) (w 0xe6449a80e1057a 0x1bea023c145031a 0x20ac0c680e11772 0x19dc0188359008e)) (q (w 0x11c4758b7e808f 0x4c400c83571606 0x11e09081548033 0x6600c80310279) (w 0x270c34186151be1 0xaa47aa40bb8b72 0xbb42fc8f95082a 0x11d4004845308ba))) (q (q (w 0x24d42dc80e102aa 0x1f8441c8d108263 0x6342dc8f0b0262 0x1f7449a87df0fda) (w 0x25c47d413181c2 0x1fa409ec29f0746 0x1fb43cb87e30262 0x3aa098c8b70fca)) (q (w 0x4c43e088eb06ea 0x1fb449a80ad0fda 0x40c018813110ce 0x2ecc39b40ad8006) (w 0x18bc1ba8a271626 0x2ec4e186831732 0x151c53f40eb8b72 0x3ac72d8995015e)))) (q (q (q (w 0x20bc42688210a86 0x14c442a88de815f 0x2be05780eb0263 0x4b414f808f087d) (w 0x213422d882110ae 0x3b22075c82110ae 0x286c39b8e65127a 0x215c426812d053e)) (q (w 0x3ae075883b1042 0x311a096cee70211 0x30a45ed8375168e 0x188431880fa827f) (w 0x12ac08d851301c6 0x30740b5870f059a 0x391c23c8e65193a 0x20ec0c6813f0e6e))) (q (q (w 0x2bc41780eb025a 0xdec0ec877281c7 0x3acc47d85230e6e 0xa7c07188530b12) (w 0x20bc075812d1076 0xc31680af10ae 0x234a057c0ad0062 0x10a426484bb0012)) (q (w 0x2e643178a270776 0x16e405d89c30d06 0x396c16088268013 0x38e239863f1456) (w 0xeea075c2fb0012 0x3b9c0598e1f07c6 0x2ce098840311b6 0x20cc3a88e470e5d))))) (q (q (q (q (w 0x18b405980ea81f7 0x20ca059c0310006 0x4e4229845b1112 0x3b246ab8231127a) (w 0x28ac7a5863f053e 0x38a075c58d08e6 0x2cc00180eb05f6 0x18b401880ad015e)) (q (w 0x11c62d40e38006 0x7fc07d40eb82aa 0xa7c31f8833027e 0xc23980eb1e96) (w 0x2b405780b30062 0x2be001862d01c6 0x24d40048bb9023d 0x32ca004c0e11ec6))) (q (q (w 0x195c25a83771bd2 0xb9c32d88eb03c6 0x24d434783a30526 0x19dc41287a51606) (w 0x1b2c0048f2d0bfe 0xc405680af0006 0x16e45cc8a268013 0x2b4229900e815b)) (q (w 0x396c4c982fc815f 0x129c04780af0a62 0xbf2059c4731456 0x1fc2538a3103e2) (w 0x27a444a40e395fe 0x156c30e81f10c5e 0x24429880e281d7 0xdf426940918166)))) (q (q (q (w 0x41c531812107f6 0xad42538d490ed6 0x18fc047853105fa 0x3d2c51585830232) (w 0x235c07140918122 0x7c2048c4a70122 0x11ca059c55b0d3e 0xc400181030122)) (q (w 0xc31680090032 0x129c09080b28033 0xef42a040918a62 0x2bc04880b389a6) (w 0x344a048c4a7011e 0x5fc3f080e39cca 0x3c2c0c68aad0e46 0x3f0404887e90aca))) (q (q (w 0x1f943f6818d094e 0x2082048c0e10fba 0x2b2057ceff015e 0x40e25380fb980e) (w 0x11e25380470165 0x11c7da8afb1a25 0x3bec5b6829d0e62 0x19d40c680af0206)) (q (w 0x2be0708fc1094e 0x2bc04780fb1df5 0x13c2057c0e1094e 0x62452087ab0176) (w 0x16e441c8c2f1c42 0x6405780908167 0x2be00180310012 0x2154023812f1f69)))))))) (q (q (q (q (q (q (w 0x1cc40708efb0a62 0x11e0708efb155a 0x3ed205dc9eb0211 0x1a4c25380bb01c6) (w 0x1c2402380830e62 0x160c77f82cb1df6 0xc0488675015e 0x24018801901c2)) (q (w 0x22740564019831a 0xc42c18008808f 0x20c298891e8107 0xc400180090032) (w 0xc2ee87e48013 0x18bc4e140198012 0x209a048c9a10107 0x36842ee85b90156))) (q (q (w 0xc004801910de 0x11e25380468033 0x2ae0018e5f0011 0x2ac07285310819) (w 0x2ae00c80030012 0x2ac431820f1171 0xc400c80030012 0x17740018a010013)) (q (w 0x6600480030ff2 0x2ae5868a110899 0x6600c80310b05 0x3c5400c84ad17a1) (w 0xe00680030012 0x262dc8c0b17cd 0xa4c6a382431a31 0x236467688c9091a)))) (q (q (q (w 0x660018571031a 0xc62dc89c111b1 0x6600c80030ae2 0x40a41498cc1051d) (w 0x81c0c68b4b1d52 0x6429a800314b2 0x15ac5e08bae815f 0x2ee2b88ce904ce)) (q (w 0x2ee05d85bd1765 0xc00c8535015e 0x6411480028033 0x199418d8b5e8033) (w 0x365a057c0030032 0x16fc2a985a7160a 0x18d431983bb1096 0xc2bc8577015e))) (q (q (w 0xc6c35a839e815f 0x18cc33488ab0776 0x2be00180af0cc2 0x3e5c3958b230e51) (w 0x212c1de85ed054e 0xc33286330ac6 0xc6c5018e0681c7 0x19a2071c70101c6)) (q (w 0x1c0407180fb9fd6 0x18240c680af0656 0x13a2057c0030032 0x8943038edf09f6) (w 0x29241cf88fb06ba 0x116412f85c1121e 0x1fa476d875508aa 0xc0328a79103a))))) (q (q (q (q (w 0xf7406040e39ece 0xe8c199832f0d66 0x36643a4825f053e 0x116c23088170f42) (w 0x3d9c2bc853f0c96 0x306001858d0032 0x19406080e308e5 0x30600185790032)) (q (w 0xff43dc86071589 0x40e40e87e9109e 0xa3403e8c890195 0x1f746cc881b0496) (w 0x114c0c6845b053e 0x15e45db8d6f0182 0x1c6469c8f3701be 0xc00c8065015e))) (q (q (w 0x2bc0818472815f 0x34e479b80df0182 0x640328f670e32 0x1bf408740af8006) (w 0xccc19785e90d7e 0x282c14f828d0746 0x37c6da82dd04be 0x15e42b1818d1e6e)) (q (w 0x20dc41887a90fc2 0x1f2c32284208183 0x20dc22b80c10197 0xc03280af102a) (w 0x1c6469c40af8032 0x3d9c07181028183 0x37c0328d5708e6 0x20da071c00317ae)))) (q (q (q (w 0xc6c00c80e31aae 0x2bc33086350cd2 0x32c41b40af8006 0x19405780c1102a) (w 0x2ca2057c0190006 0xef442584d10c66 0x2072060c08f087a 0x3fd2060c0c1187a)) (q (w 0x18cc42583bd0cba 0x158c33486610636 0xfec4ec40c18182 0x3c21d829f0b82) (w 0x282c40a88371b6a 0x6345eb8f370182 0xc0328bc8801f 0x38e38c87c08183))) (q (q (w 0x332081c71916fd 0xf0c6098499057e 0x13f41fa83b101fe 0x224046851903ea) (w 0x1626d800509ae 0x1d7c1ef8bd31799 0x13ec27e84ff07e6 0x399c56b80898f1e)) (q (w 0x19143c980050e82 0x11cc2bc853f0c96 0x1f22046c0f30a36 0x38c081808d0e32) (w 0x38a046c00f00ca 0x207a066c00f00ca 0x232c56b81250112 0x1f2433086350c96)))))) (q (w 0x1444640898c8a 0x1e4c04483450e82 0x14fc32586450f92 0x40c23980f30cd2) (w 0x304032808d019a 0x6400180af001e 0x2bc00780650e72 0x2c0030032)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16644522015),(2,314458129840904498996143031624900404314143),(3,8255332367),(4,1085496714155139186),(5,123155973906577),(6,33),(7,22747295634844130180226327584788539201358842298399),(8,98967590600843),(9,128650578870375),(10,2434168957718266371159249614290976),(11,68010157864983578440515729),(12,596756922666759280339043860511),(13,1260141844908110768587262038139651017530425376),(14,14630740083),(15,70427603630808318149271692),(16,1117021915707818015),(17,8671010133576036130849),(18,981886981402181742),(19,14161666199),(20,8892389116448660373618),(21,9150670557274294255736),(23,131953945624688),(24,1121528814138884241),(26,24181431194046605580967943),(29,136901345615986),(31,15704481907),(32,36574175502952481587470368),(33,9150665990445566722080),(34,102265118482547),(35,5030634339837428231991516984377458),(37,15704932475),(38,7383099186952775381948750153506892),(39,15436529783),(41,90069032322399539177029670),(43,465521978768795551508016021619),(45,13893157015),(46,1080977168454803511),(48,103911432658976),(49,1035941176207597622),(50,16711630971),(51,6862900429039982198814),(52,129208119640178),(53,7382261774),(54,1085496714960543858),(55,74962293205216857603391603),(57,9150404802561121189918),(58,9150670557277851033714),(59,594273483001313711281364541472),(60,8486511147300852449376),(61,72543149947066439975649318),(63,14698537099),(65,132506923475058),(69,8855148759859595575326),(72,1085496716840001650),(73,837755850273480814),(74,1085497267803455645),(75,20106865620910914193911110862199267362),(76,109406709170207),(77,74962293205209711179841568),(78,6862891440529069260833),(79,1080990366620926067),(80,571996609321662447126827810930),(81,71032878336965364289519680),(82,136905305284761),(83,113811735363687),(85,1013423725679329394),(86,9150670557278186914000),(87,314458129840904498996143031616104311291935),(88,72541378996580568948670494),(89,72846451587897631840796786),(90,123155906756641),(92,128655343706176),(93,1121528813870399633),(94,1085492316041617522),(95,1080977172481302582),(96,72542412185391532052693023),(97,1085496718249115763),(98,1080966173338550330),(99,9150639002935414358048),(100,12483739679),(101,67706561062764448102219855),(103,13758849197),(104,544997684231585847),(105,131951998935070),(106,8855477571016945909872),(107,120409946300555),(108,16175079538),(109,86869069914142),(110,127003660345458),(111,136904701304985),(112,13893034107),(114,132506923524303),(115,1058472921126355058),(116,1121528264046854258),(117,337600155644457797560260334780218801733746),(118,113257885909056),(119,67078330409039),(120,55011880469383039825608721),(122,123709756653682),(123,163354313698808549888188546031022871167008),(124,1053944579601088635),(125,1121523858147909664),(130,14351814606019314769930),(133,74962293133141122025971826),(134,1008908581716049953),(136,986388382073413746),(139,4169459600052441137183),(147,1058456975187476648),(148,36574396877392164984201248),(149,128655343222827),(151,15101231249),(152,74962293200719308108980338),(153,614091105936987817669942501408),(154,123709286490257),(155,9150670557278186717340),(157,9150422796069245968494),(158,2454451369740101830311414899949600),(163,16174653495),(164,14295810162),(170,1035928528602734689),(176,136347428249630),(177,1117025211222253623),(180,129208119517298),(186,1794195),(191,66196436765379142869442574),(194,26254545101413429174352282616665997342),(196,1085497266796888209),(199,1013368746138001422),(201,1117021362663121002),(202,120410080534685),(204,1058470171944542378),(206,9187546031027163422784),(209,8043618185731533291574),(216,1117024664419745914),(220,986390585190342710),(221,123707273224246),(224,64874877313046),(228,131955220938833),(232,9150598470542459920441),(233,15100797073),(237,129746734546976),(240,1892559),(241,8892389055965251952672),(244,67078128787487),(246,74962256293718157952106630),(249,124804368777350),(252,92918531571846),(258,8892371075658583056529),(261,10847144912192706764806),(263,129207314800754),(265,37178933583186820344504342),(267,126456052383911),(269,1058472916696588402),(273,927853687048708231),(275,132504574402717),(276,136905372786802),(278,945820796625240102),(286,508950743660150798),(287,131952066846832),(291,16712081486),(294,136905372590158),(295,10994736881380184383498),(300,8486430082507559780430),(302,128654404575370),(307,1085494517749325969),(308,94015626543118),(309,72542411919679150883274784),(313,1040418382992457758),(324,4243251068951186563121),(325,136905372819534),(337,126452025376823),(350,1085496717980942542),(354,1121524415823773900),(356,128655411290235),(359,14094114963),(361,819754100241612915),(362,837768498751094899),(369,64878904459323),(370,1116959785179602974),(372,1482931),(376,815239503753166984),(379,15100739608),(382,124259512238194),(384,128654806794350),(390,128658296455283),(391,136904768807138),(393,1049400842967154736),(395,67706708789838322376065080),(400,123617129618052973334986786),(404,1787984033285242952),(412,55315034689386229911437448),(413,136903023091790),(417,136904768397465),(419,986400482003247251),(421,1080992568865898611),(422,65890515934622652018720782),(423,136351656902713),(429,101709188136992),(432,8671010155020405497970),(433,123705662570529),(437,6973675491067398676618),(438,112711351361651),(449,1080977166776803392),(462,35738154893360),(463,35738154893344),(465,35737886392352),(467,69520835506141546326319119),(468,292766414593589277),(469,10604445729),(470,132506923434128),(472,1837523629186318408),(480,4501415426636164587551),(482,1468229558448218118),(485,1117021914432864371),(498,19940712121438404135620792215157440546),(512,8855364976076042616863),(514,1080943079768686624),(515,8855274910682847248432),(529,132506588029042),(530,127558852468871),(533,120410818887794),(540,941305654340608032),(541,495439944778072078),(542,495439944778039310),(545,837734409595371584),(564,134152633868434),(567,136902889504952),(569,8188248174),(570,37178048031371698632917006),(574,2039922),(575,1121530463070601422),(576,131955220398129),(579,8892393620596902437009),(595,14698569842),(604,508967238281003073),(623,15705260155),(642,436899197002965021),(643,544988886527975456),(644,123155973406774),(647,1121528814205984993),(663,129208120270962),(664,15705358563),(665,15436898419),(666,15705333875),(673,8188248143),(677,1117005969499996217),(679,8264983605023549251617),(686,128657961730171),(692,8188248167),(693,9187564043223227007144),(694,13282196222757367775272),(701,1040442028130115750),(703,614090803668783572939612545056),(705,15772377202),(709,129207314407563),(713,16712081615),(739,292764215570325529),(741,579412158749386351416747417632),(753,8188248177),(756,508967238281003056),(760,1121525514999611506),(762,10670751777),(766,67077793439799),(772,1080987069696835665),(773,9150639005135377711214),(774,136905372786857),(775,1121528809910419486),(776,128658297274486),(777,1080977170870960170),(778,134705409843314),(780,134704335839346),(783,1121520564512931954),(784,134154512908402),(785,128655411011707),(788,16712114290),(789,1080966175620202557),(790,1117019163639890030),(791,16443416690),(797,1117027411990839411),(811,545000433883349048),(812,545000433883217976),(814,43985767284767),(815,131956428628064),(836,15436013623),(838,131957100494959),(843,481928594797756430),(848,549505682912428097),(850,508942495712010265),(856,14315123789751604543522),(862,43435675926559),(863,14647165183078376472610),(866,67078129066049),(868,3186983),(870,3186987),(876,1116992773750186014),(882,3187015),(895,1035908187906162790),(897,124257364500594),(901,1080944184179867760),(906,508960089509019662),(907,414381198463688735),(908,67077927714871),(931,119859250683968),(933,126457662619766),(939,9150296712870456139806),(942,62126769389606),(945,8265123215507922092063),(952,842271545871089778),(975,4464621029226963206169),(977,927821796849270862),(981,8265082710607321956496),(989,35968458011863079626997791),(1031,16712040562),(1052,15839436914),(1059,1116992773749678110),(1061,119860996128883),(1064,1058449278739808310),(1066,15168348274),(1069,1121528264047370354),(1070,15100797085),(1073,131956832059503),(1075,1116994974383554617),(1076,1720391),(1077,123709085573169),(1078,98968060395688),(1079,16108011631),(1081,35737886261265),(1082,4353927053985891008567),(1088,1058459725644046478),(1089,117108525703282),(1091,124259109585010),(1095,64878568759355),(1107,56628540211242),(1109,127008224387187),(1114,13288808583),(1117,136354878374007),(1121,495454786842656782),(1123,123155906691105),(1132,132506923630800),(1134,119860660609139),(1137,950359589014364275),(1138,132506386399347),(1141,544971293066715168),(1142,9150639022731724439616),(1143,1117024661197946937),(1144,80273610948672),(1149,35738154827808),(1150,129207314800794),(1152,16710967353),(1153,1080943080708243494),(1154,1117005969500332110),(1156,1117015865104793657),(1157,128657491189824),(1164,136351656632384),(1165,1117015865104982112),(1167,1017933924792713330),(1168,1103502317779837042),(1169,981886981267898432),(1170,94015156838448),(1172,16712007794),(1173,8855364996969045753910),(1178,128657491705979),(1181,1035941174596984862),(1184,13825335360),(1186,8855121781696299016225),(1188,124807254859944),(1190,614073271218660243774370218009),(1192,74962256289213459215155256),(1193,9150670557827942449320),(1195,8486340030308973068315),(1196,16108044399),(1199,15772237997),(1205,101716705247376),(1206,1103502319323422907),(1212,277330306866150151540777033762),(1213,62129386946608),(1216,4353683833213707083801),(1220,4353724365610353369110),(1222,986404329086156979),(1223,97311141593120),(1224,1116976274834137143),(1227,15638012054),(1230,436899196600541213),(1232,132505379938511),(1239,13288923274),(1240,132506923581610),(1242,1085497817022742734),(1243,128650578870327),(1245,127007821758663),(1249,16376537323),(1251,1053962170176331806),(1254,508963937799503889),(1257,9150404799259365212192),(1261,134152902312092),(1262,67078330368055),(1263,14698102898),(1264,1933493),(1266,8855148803290908991518),(1269,14697947250),(1270,136905036890226),(1271,74960116142580707002417182),(1274,116562125750422),(1275,7342335626572483805239),(1276,124256962101362),(1277,7489873543216704512017),(1278,1080967826968477808),(1279,16711852220),(1282,1040451924674576498),(1283,1035951071812124711),(1284,136349642858551),(1285,1008919576832638991),(1287,1843233),(1290,124257364779122),(1297,13959430208),(1299,9150670557827942711496),(1306,43435071717393),(1311,1121525515335155826),(1314,74962256073004387378921502),(1316,1933373),(1318,120410818969754),(1323,129207314784410),(1325,1067415240603983937),(1326,62266395009605503776464928),(1327,16712106153),(1328,1080979917300957243),(1330,127007620407462),(1332,131955220758646),(1333,1053962723422486732),(1335,1080977170870697999),(1336,1080987619922919581),(1337,8188248171),(1345,7785453852792479875210),(1349,711654509541597217),(1350,129207784661197),(1351,129207784562893),(1354,131956629979247),(1365,1058470170803470504),(1373,1121523315976364201),(1375,136905574195431),(1380,1121496920247615591),(1384,4058644027621698166801),(1386,131956831281216),(1387,6715425585332478730355),(1388,837769594504372278),(1389,136354877857907),(1391,1121528814205984976),(1392,1035941171979771982),(1395,136904365981810),(1396,62129386938385),(1398,1085462078800461854),(1406,16711491698),(1409,119859250684024),(1410,15772434605),(1416,837756400364838942),(1417,35738154696721),(1418,120408737988662),(1420,16376094877),(1421,136351656632435),(1422,69521278363136448215449715),(1423,9150404794861318799392),(1426,9150296712868308394014),(1427,67077927739447),(1429,1121528264315732168),(1430,16712081519),(1432,16175161525),(1433,136901278662770),(1434,14094033031),(1437,12147990642),(1442,8264979100320919846929),(1443,14295728242),(1444,132506655146185),(1445,136904701657289),(1448,128658296488054),(1451,127008761110663),(1452,15503401095),(1463,1035927978041565294),(1465,508942495980453917),(1467,8560329672979988996127),(1470,129207314636939),(1475,127008761258150),(1479,4353724365610353418265),(1484,132506923450569),(1486,1116992771334234222),(1487,128656685875318),(1488,1008908581581832225),(1490,67077927714919),(1491,1080992568865407094),(1493,508960090381475872),(1494,136905372819625),(1495,9187564043226314096808),(1497,132505379938449),(1498,16174768301),(1499,15503646855),(1503,136905372786914),(1504,136904768413877),(1506,15772115117),(1507,16376094901),(1509,129207314784443),(1513,15772000413),(1514,131957099806838),(1515,136904701305001),(1518,6863008515431039090742),(1519,1121523866068074649),(1520,112712492212339),(1521,9187564043776405455000),(1522,136901680873582),(1523,132506923434153),(1524,130306826453197),(1525,128650780237934),(1528,15638208713),(1530,1058470171474780360),(1532,136905305669845),(1533,1121528264047296712),(1535,14698586266),(1538,136905037021384),(1542,9187564043226381131891),(1544,1121528814071758959),(1546,136902687924377),(1549,10994750418568285085706),(1552,84122774093888),(1556,131956831371382),(1564,1085482420772519966),(1566,508963939007725633),(1568,136904701190297),(1572,16711614645),(1573,16711647413),(1574,495439944778072095),(1575,136905372532924),(1576,16712081633),(1577,680108418677530674),(1588,495439392941621279),(1590,14315123796898967068706),(1594,819754099772031030),(1599,123708950970513),(1604,1450157),(1608,14698111123),(1615,11031603344631304355874),(1622,1040455772025569414),(1625,1080983769819603056),(1626,129207784546474),(1632,113260302041103),(1634,508960090113040416),(1636,8855274911783164182555),(1640,113260301385743),(1643,810742502202261534),(1644,98967590600768),(1652,1121528813870252205),(1654,132506923630768),(1657,945855987910377618),(1658,123709286916241),(1661,129207314391179),(1664,8892141388778314014750),(1667,436884901741330463),(1668,1121528814205984944),(1675,2039989),(1677,16712040629),(1686,128108541395150),(1688,1058472916629209118),(1692,8855364996965891448886),(1693,1121524415823708348),(1694,481928595200499729),(1696,508963939007725616),(1699,129206643695786),(1701,927841589400092687),(1707,62126769504288),(1710,132506923581613),(1721,124806650757288),(1722,98967590600871),(1729,136903225057464),(1734,1121521114201645228),(1739,98967590625448),(1740,927840490828922958),(1741,1035941176207327271),(1742,16174915772),(1743,132505379864764),(1744,15705358447),(1746,495422349840211985),(1748,481918149437243418),(1750,128655343706227),(1753,549505682912428129),(1757,1035926881885814886),(1759,1117019163639873575),(1770,43433930833951),(1771,132506923581626),(1772,16107307057),(1773,15705161839),(1790,1085496718316142761),(1791,544971292731113504),(1795,508942495779258400),(1796,15100780697),(1801,132506251944081),(1803,16175161532),(1804,136905305702613),(1808,132506923434160),(1809,15100797081),(1811,1058470171944542394),(1818,1085494517279621265),(1825,4390820543233157103630),(1827,15100747921),(1829,127558851551271),(1832,131952066560054),(1834,9187559539075454533801),(1839,15436726383),(1842,15100780689),(1843,16711590041),(1847,56628540211214),(1850,544997681681326112),(1854,16107815023),(1856,113259361861647),(1857,1085496718316085393),(1864,3948040130970779901981),(1869,1116992773615968284),(1870,136905372786872),(1873,136905372393641),(1876,1121528813870219464),(1878,16711852216),(1883,851282596570955932),(1884,35969712453515984687595551),(1892,62126769537056),(1893,544992184123187250),(1894,69519064343939762495045662),(1900,1117019162029252638),(1901,1080962878159519856),(1908,102262836715584),(1909,98967926169768),(1913,126456051982451),(1918,1117012566570098778),(1920,1053944577990287390),(1923,1053944579600900150),(1924,1080992565912535083),(1926,1053968764628787306),(1929,981886983952359454),(1933,8670956114573656211590),(1939,1117024661198004336),(1942,981886985562972214),(1947,16711606453),(1953,120410282090635),(1954,1053968769125146726),(1964,1080990362393010288),(1967,1058470170803527819),(1982,435805674616520401644369838214),(1985,16174653597),(2007,1116994970424639603),(2011,981871590654828571),(2014,1117024664419237999),(2016,14698340499),(2018,127558852591799),(2030,132506654941367),(2034,69520835506141546863394858),(2037,101712409403424),(2038,1080990366620844071),(2047,4353895502947090161689),(2055,8080619720685040295950),(2065,3407841001077535926276414782881841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30400280cb1029 0x64057800f00ca 0xa941d140058006 0x1423e400f8646) (w 0x4c3f240058006 0xca437e804c8027 0x1c5c1e084fb0c0a 0x190c786883d07fa)) (q (w 0x116423985e100ca 0x96200cc06508aa 0x3132026c00300ca 0x644478f0d07fa) (w 0xc15e8013009a 0x2e943f240138a66 0x4c23e401980ca 0x2e92009c003000a))) (q (q (w 0x14413800300ca 0x4e001847d0026 0x1943f286430189 0x3d643d680148113) (w 0x192c2a180158c86 0x223a046c08900ca 0x14044808d15c2 0x209a009c0130006)) (q (w 0x140328013174a 0x11f400140138006 0x11f2009c0130113 0x194239808d8c86) (w 0x4c00288330006 0x4e0328b6e800b 0x2be32e83bd1f89 0x2efa060c8d908a6)))) (q (q (q (w 0x15c406080c58a6a 0x30600182470006 0x257a065cc89055d 0x1c2c76d80cd8822) (w 0x5d45db8f3701c7 0x7cc0668d7281e7 0x15e45db8fc11e6e 0x116c5eb80f2819b)) (q (w 0x2be0018005015e 0x2aac0088a8302fd 0x3cdc5468b0501e6 0x2bc2bb8579019a) (w 0x460018005011e 0x35c03881df003d 0x5d45ab80cb0e16 0x294229860908b6))) (q (q (w 0x15dc59585351576 0x100200fc003031a 0x77c02f80591efa 0x1c2c20480d709ee) (w 0x32c61e818d1e12 0xc5958abb16ae 0x7c80780050952 0x23c05285630aee)) (q (w 0x3040088535000a 0x4429a830f0006 0x3662008c0c10006 0x15e40668b051e6e) (w 0x257c6c68668803f 0x2aec55540598822 0x3f043d1841100b2 0x7e00f84251782))))) (q (q (q (q (w 0x312c34185c91b31 0x2aec40e8b2b00c2 0x7c29a8b4b0a6a 0x1400180c10022) (w 0x6400140118112 0x7e1ba8c4e8033 0xcfc090820d0631 0x35c16a8dbb0dfe)) (q (w 0x36a202cc2271f06 0x63400f805912ae 0x375c786824b0c86 0x28d4397401f8a66) (w 0x3cdc6dd85c5090e 0x92c00f857d1d46 0x14cc6eb86431e1a 0x640328fc108e6))) (q (q (w 0x7e00280110006 0x64001864b0029 0x1942398011003e 0x56008804d0006) (w 0x66253862908fd 0x1400880150006 0x3f0467d81f88023 0xa4c3968b45012a)) (q (w 0x33b401885b9084a 0xc06285711bae 0x301200ac011000a 0x3342f48a8d0b5e) (w 0xa7c07d85630aee 0x7c4618834803f 0x20dc0c68a0b053e 0x1f840028003002a)))) (q (q (q (w 0xc03280790022 0x46001847d0022 0x15c401885350175 0x7e00880c8802b) (w 0x1704332817d1d6d 0x27fc5ff849b098a 0x2d2c1dd8c050c66 0x126c4dd404d951a)) (q (w 0x35d202cc4cd09a2 0x27743f640618422 0xf1c02d89f480e3 0x2a3c42a805b8776) (w 0x2562a6852700f3 0x3c4a057c4a9059d 0x21472140bb8b06 0xa8a042cae90542))) (q (q (w 0x24ec23940c180ca 0x32e0f981ec8193 0x19a079c57708dd 0x173c6d940678b9e) (w 0x1e3403380bb01f7 0x1e243c887850d12 0x2ee06180678006 0x231c0368d010311)) (q (w 0x16e43be87851516 0x19c05d81e30106 0x19e001877d0f22 0x30a2036c5331c4d) (w 0x1b400e80838d12 0x218c344844280db 0x3ec02283168177 0x1a243f087e50fd2)))))) (q (q (q (q (q (w 0x1a2417180bb064e 0x218c09d806d10c6 0x1b6061868900da 0xbec4338d570fb1) (w 0x1d1a05dc7e9001a 0x1a2456a8473041e 0x83c65940c380da 0x30c03680831cea)) (q (w 0xea43b94083801a 0x11cc581840b032a 0x3ef40068857053e 0x1a2405d80c30106) (w 0x160c3a3408380ce 0x218c34487f51b66 0x134c29389f68177 0xbec530891f023a))) (q (q (w 0x8fc3858cb30fd2 0x162c42488630d12 0xc9c0338d571966 0x20c03680bb0362) (w 0x2c0a033c00d05f6 0xbec0d880838b06 0x248a033c06d00ce 0x1fe42ee868901ca)) (q (w 0x3a040a48bb28177 0x33b446c82931cde 0x21d42a683bd0ac6 0x30e3fc82090bba) (w 0x11c2538bb30159 0x1a2405d80c2808f 0x19c6eb852700da 0x16e441c80468177)))) (q (q (q (w 0x2ec0f18066808f 0x9607280248177 0x942b480471605 0x1a2405d884d0bba) (w 0x96006806700da 0x1e240f185fd0f19 0x279470340678efa 0x1a043ad862f026a)) (q (w 0x1e341cf837506f6 0x1d405e813680db 0x19c588806d1bae 0x211c3be877b004a) (w 0x19e006800305f6 0x397c70984770759 0x19c01282a310de 0x1d1c77485828177))) (q (q (w 0xa7c2c18cb28187 0x30c193826b1bfe 0x217409b40bb8176 0x19c01280bb0187) (w 0x114711809c80cf 0x3403340458ce2 0x19c7de82a280cf 0x2747d78082813b)) (q (w 0x19c3c880c300ce 0x3362012c003004a 0x23745fd40679caa 0x2760328c288107) (w 0x941458689004a 0x194344874b086e 0x2c442f14025804a 0x30e0b080bb8f1a))))) (q (q (q (q (w 0x1fb43ec8e750fd1 0x3fe2f187fc81f7 0x9401081610ce2 0xa2438c410381f6) (w 0x3ec19386710746 0x1b1442b41078206 0x840b08103020e 0x3ee07d8671004a)) (q (w 0x840b08ee901fd 0x174c04940ff804a 0x840b087e91742 0x197a049c0fb004a) (w 0x58404982e30046 0x3ec01280210186 0x1fa42e980708047 0x388c63f894480e3))) (q (q (w 0xb8c2e98e7d0342 0x584011804500e2 0x3ec01280210186 0x2cc466c402381fe) (w 0x1c60a38be7008b 0x940108ee905c9 0x24c0f089408127 0xb8c0994093804a)) (q (w 0x8c012802102c2 0x78441040c38126 0x30c2ef809303c6 0x8e00680250046) (w 0x5a4034821b0141 0x940108d310a5e 0x19a2010c02305f6 0x784534402381e6)))) (q (q (q (w 0x84012864500ca 0xc44b58e9c8127 0x24c2b8814719da 0xeea018c0250042) (w 0x1474117863314ca 0x24e2bc866914be 0x4343ec801f0ef5 0xf92050c7dd0bbe)) (q (w 0x28fc01040c38b5e 0x8601882fb004a 0x960108dad0e31 0x846d68645174d) (w 0x940f0868c8063 0x31a012c0210062 0x27b2018c84f053e 0x31e764837514b6))) (q (q (w 0x9473a847d0fd9 0x3ce00687e90fb2 0x2f5207dc00305c9 0x3fe00181610042) (w 0x2e433a800d0061 0x3cc01082fb01fe 0xc4012847c8063 0x1e340638780804b)) (q (w 0x2462018c77d0f0a 0x2e453940c788fa 0x940b180210ff6 0x1e2c7808a728173) (w 0x940b180030042 0x2e47658f4481e7 0x3fe010804b056a 0x3e2081c8eb0171))))))) (q (q (q (q (q (q (w 0x24d46ce8e35068e 0x263c17d8021004a 0xc9c2e580f30172 0x3fc08183750172) (w 0x8430580fb0042 0x376a05cc02502c6 0x2e46d080f383c2 0x30405cc00d0042)) (q (w 0x3e63068bae8183 0x15c407c85351251 0x9401082fb0182 0x8460840c18172) (w 0x30606080b9004a 0x8417d853501f1 0x30423e80250172 0x965ee80218172))) (q (q (w 0x94239820f1e59 0x9643780211176 0x1e343be8ed90d89 0x2e607083970006) (w 0x3c1c2394025804a 0x9443780211176 0x29c3c440258172 0xc01087791db2)) (q (w 0x1f3c2ee862c814f 0x39478340b98042 0x9405c80211e5a 0x960f080a7072e) (w 0x843e985d30026 0x945478082814f 0x9423e85331c4e 0x1fe205cc1e10107)))) (q (q (q (w 0x21bc01283991592 0x1f9432186c48183 0x2e44ac8be481c3 0x3843f440fb804a) (w 0x6a070c02500ca 0x20f447d837706f2 0x190c14f824b0f5a 0x8407d8f591e1a)) (q (w 0x30407080b912b2 0x2b9c01380e88037 0x6c01285310183 0x93400681e10172) (w 0x9200dc437004a 0xe5c05340b98b26 0x187c01240a78036 0xe5c0418531014e))) (q (q (w 0x6e05c81e10036 0x960dd8b730ebd 0x843e187c10fa6 0x29e4f58f128107) (w 0x1f0c3bc80bf003d 0x1205cc01b0042 0x1f0c3bc80bf162a 0x150a002c01b0042)) (q (w 0x365a05fc6710c86 0x10442d5825517ae 0x3342128bc111e2 0x1fe40ce84a9009a) (w 0x6c3f8900f017e 0x2f4c09340bf8006 0xfec3fc8bd71e6e 0x1d8c2a1843b0c86))))) (q (q (q (q (w 0x6c3f88671017e 0x6c07640bf8006 0xe0c66880be819b 0x2e473e877d0fea) (w 0x10f2050c01b0142 0x61205fc28f1c96 0x1e143c0845b053e 0x284070c0110f1a)) (q (w 0x28605c801b1cfa 0x1df2074c4a702fd 0x3502044c0a10112 0x1e0422d87910aca) (w 0xc43c4878d0036 0x1e343c28d31053e 0x28400280890022 0x408a044c01b1cfa))) (q (q (w 0x13dc146840100be 0x23c406b840903be 0x1a340bf84a90256 0x1fc43fa8cd10ffa) (w 0x22470c83bb0036 0x2aec5ab877d0006 0x190c3fc8b4b014a 0xc05c8dad019a)) (q (w 0x17e04485350efa 0x28600d834d0fe1 0x1fec1c18cd100be 0x6c044868d0fea) (w 0x22434680b901c2 0x3a4050405f8036 0x1fd43fd838319a2 0x1a3400887fd0fe2)))) (q (q (q (w 0x17c002801b0112 0x1dc0188790800b 0x1e043c6878508b6 0x6c02f80050efa) (w 0x355c480897a800b 0x1dc3eb829f0063 0x1f4c3e1801b1a72 0x17e00283970042)) (q (w 0x17c00280210a11 0x17e0108b14800b 0x1203bc85b025d 0x2b6c05d40838106) (w 0x27604e80898006 0x147414f84530061 0x2743218f590ff2 0x2c2044c0050112))) (q (q (w 0xa7c0368b251c8e 0x1df43c0878d0aca 0xc3c887890ef6 0x2f94044801b000a) (w 0x3b62036c01b10c6 0x6c00c409d8006 0x66044806d013a 0x190c03b80850e49)) (q (w 0x143fe87f10ff2 0x1b404e801b10c6 0x34b41f78b1c80ef 0xc6c5fc86691096) (w 0x6c7ac829f0746 0x1b404e807708fa 0x6604183970032 0x1f4c36281b91e59)))))) (q (q (q (q (q (w 0x3c02036c0210f86 0x11cc03bcb111a62 0x6c73e83970006 0x39f45f2801900da) (w 0xdec1ce406d8036 0x391c7328b250eb6 0x20c66086968107 0x1e0431e829f04e6)) (q (w 0x1e443c6877b0efa 0x1b400c80050036 0x943e040838006 0xe5c012c0210f86) (w 0x20c72880050106 0x18cc4ed40838042 0x399479b851d19ea 0x39947e08016810b))) (q (q (w 0x2260618682802f 0x1404180850049 0x1b941e28ad0810b 0xe401b856d0de6) (w 0x117c0548035139a 0x6c3be87f10e4a 0x20c0f9804c806b 0x2edc7e08cfb0032)) (q (w 0x72401840378032 0x2146ec8cc1006a 0x14fc00d80df05ee 0x192c03686950032) (w 0x9600280250106 0x5c01b8dd9080d 0x9401087d3000a 0x3324315835e802f)))) (q (q (q (w 0x1fa434780051cca 0x9400b8f0900da 0x9400b8f090c26 0x3ab409740178036) (w 0x3994315839f0636 0x1401280830ffa 0xeec2178a488063 0x101c2028a710a3a)) (q (w 0x39c45580311bb2 0x5c415818f109e 0x943fe881d14de 0x5e00280190036) (w 0x1f0c3e080f10e41 0x14840e683970042 0x74c00b40199bb2 0x5c0028019000a))) (q (q (w 0x2740644005801a 0x3c0200bc01b0006 0x5c5888f130166 0x44c01e83391a02) (w 0x1de43c8801b02aa 0x1470487850042 0x3bc3c840178006 0x66001801b0f02)) (q (w 0x6459d8f8319ad 0xc3bc8017040a 0x5c03b80050042 0x2405e40178006) (w 0x11cc5888f011bae 0x6c002893b013a 0x10e413340098006 0x18f459d8f8319ae))))) (q (q (q (q (w 0x1e143ab87910033 0x1e042ef84730a42 0x1400480770036 0x11ca00bc0170006) (w 0x6c3c085df0032 0x243c8800500ee 0x7540ec87850eae 0x29a004c003002e)) (q (w 0x1e140aa84731622 0x27401087790f22 0x5e001801b1276 0x5c7048b2510e5) (w 0xc004871d0efa 0x18f469e8272802f 0x1dc3bd879108e6 0x6c3c085df002e))) (q (q (w 0xc004871d0efa 0xc2a187808013 0x4dc78040178036 0x11cc0018009000a) (w 0xc3c085df013a 0x277c7db40198036 0x9cc125835f0282 0xdec3c880170c7a)) (q (w 0x1dc3bd877d0eb6 0x3400480190006 0x2600d801e8007 0x5e00d802100c5) (w 0x194046801b0e95 0x6c72f80090ff2 0xc0028c510006 0x6c49d8be48013)))) (q (q (q (w 0x1e2404680090006 0x351a004c0030012 0xa4c7ee8ea904d2 0x1f0c2b888d919da) (w 0x1400d89410042 0x6c6688005018a 0xe6200cc0030012 0x14596801b0022)) (q (w 0x12008c0190006 0x2400180110452 0xdec1ad8e9c8023 0x1f0c3e081bb0ebe) (w 0x15aa00cc0050042 0x2f04751850f0b8a 0x2400180190ae2 0x33a2008c011000a))) (q (q (w 0x24002860f1872 0xe00680110006 0x1f1c58d8ad90a85 0xc1cb801b0042) (w 0x1f1c2ef80130013 0x15aa008c0210036 0x15c46208bdf181a 0x1474e8abf05e6)) (q (w 0x24008857117c6 0x260018397000a 0x17a008c0210345 0x5c008c0110012) (w 0x4e00183971176 0x8400d85df0f8d 0x34f439040118022 0xff44ce875f0016)))))))) (q (q (q (q (q (q (q (w 0x42c3e480290fa2 0x1f043e387cb0022 0xc00d80210f86 0xe5c00280130012) (w 0x7441cf40058006 0x6ec3af837b0a42 0xc01087c30f82 0x17d40018397000a)) (q (w 0x11f2001c0030042 0xd44001c0030012 0x261c28002800b 0xa005c2570005) (w 0x59400140118ee2 0x5e0ad80028027 0xa00cc3730005 0x14127401b8716))) (q (q (w 0x861c98002803f 0xa012c3950005 0xdc4001403186de 0xde1b28002806b) (w 0xa01cc3670005 0x2df4001403d8712 0x17e5e58002809b 0x14a031cbc50005)) (q (w 0x28540014053800a 0x1b67a1800280cb 0xa03bcf5f0005 0x25b400140839242) (w 0x2360678002810b 0xa04ec54f0005 0xb2400140a19292 0x29e3818002814b)))) (q (q (q (w 0xa054cb190005 0x188c00140b1976a 0x160028c1a8167 0xa05ccbe10005) (w 0xbc00140bb93fa 0x2f65e38002805f 0x1df2001c0570005 0x15e3c887791bfe)) (q (w 0x1a0c30c8be914d5 0x4c00b836b0d02 0x3bcc00e8c28818b 0x293431d86808193) (w 0xe9a064c0c9006e 0xa7c3ae828d114e 0xef422d823c819b 0x3f472384d10fea))) (q (q (w 0x8244c083070e8a 0x15421d40cf8f86 0x16b478d8cd880ab 0xef401e88b5015e) (w 0x116c471823d0032 0xd3c72387f502fe 0x1fc41048903019e 0x1df43fc87c319a2)) (q (w 0x740cc886f1de6 0x35e29980c9013e 0x39d46df8dd51041 0xa7c299819901bf) (w 0x35c064809f003a 0x34e428e87ca81c3 0x1f5c2b2897b08a6 0x740cc80e10f9e))))) (q (q (q (q (w 0xa7c29980c9013e 0x35e06b89ef01ae 0x2ec2d682231e35 0x1ff45c780030eaa) (w 0x1e343e98fed02ea 0x741b6819901ae 0x3247798533013e 0x14a064c00d0696)) (q (w 0x72029c263193e 0x38601f80d791fa 0x90c0708cd10521 0x1f0c3fc820910de) (w 0xf460a8cd881d3 0x2bc5ff80030776 0x7452b81010e8a 0x19a001c7c3007e))) (q (q (w 0xc2415a8019007a 0x3a400183070636 0x1df43fc87c30412 0x7452b80c91de6) (w 0x3840664003807e 0x27c001886f0486 0xa3c047833a807b 0x2fc45034067853e)) (q (w 0x293407b86690776 0xe8c1ba82630636 0x366c104811711f6 0xf40cc806703ca) (w 0x324325886f0a66 0xa7c01f801d14ae 0x31d201ec09f0006 0x3fac72a4067960a)))) (q (q (q (w 0x14cc01e806701c3 0xfc00e8a570192 0x249201ec09f0006 0x1e2404f8003053e) (w 0x13d201ec03d0ef2 0x23ec1ba801911c6 0x327c0024067853e 0xf4033400584ca)) (q (w 0xe04f801d0006 0x3fb412180d700f5 0xf6001886f013e 0x2ec2d3867b14bd) (w 0x5d4169803d0032 0x324299809f003a 0x29cc427403d8006 0x3bcc001803d007e))) (q (q (w 0xadc18e83028007 0xe0068002807b 0x1dac41385051065 0x177407284770f12) (w 0x6c2298b6f1cbe 0x16e46cb868317ce 0xc2998d5d1362 0xc1a033cef316a2)) (q (w 0xf46ff8c6d020a 0x33442a588170f42 0x1a0a03dc087011e 0xfc4d885b9006e) (w 0xe299800300ce 0x12e43a885630685 0x16bc189866a80cf 0x25c3eb8d1b0c6a)))))) (q (q (q (q (q (w 0x21e18d87cd0f26 0x2d4404f8b310005 0x31a440c409f9de6 0x1e244d880e50486) (w 0x16bc2e380668177 0x19e4248d1b0ff2 0x19c4268e750ff1 0x19e3c480bb1092)) (q (w 0x385c424829f0ff1 0x26c2033c00900ce 0xa3a05dc03f124a 0x152a064c2090d22) (w 0x391c40a8d070676 0x20743f886a50e92 0x23c04088fd0e52 0x32601f801d0192))) (q (q (w 0x1df46ab8d17108d 0x19c05d80c90f1a 0x27c348801d007e 0xfa05dc5330006) (w 0xe0c3fa40c99662 0x7c50480551c8e 0x23f43f88fe5019e 0xa5c35f86cf1a2e)) (q (w 0x1ff43cd87f70536 0x1d5202acdd905ae 0x35e1048b8f1cce 0xf3c01980b707f1) (w 0x12417880510e16 0xc1c3aa80fd020a 0x23bc5ff83bb171e 0x5d435880d70b0a)))) (q (q (q (w 0xa6414a87b51082 0x85c16b8055053e 0x295c03382090402 0x23f424040339bb2) (w 0x3bcc0648033011e 0x1a4400e803f0cda 0x2ec2998003013e 0x2470b80d28067)) (q (w 0xfc00180bb0066 0x21c6ab4033813e 0x1f0c024c7d311f6 0x1f0a02ac66d0d22) (w 0x2cc43e98055053e 0x27c01f80330f9e 0x27412e40338006 0x2f400c82f90a42))) (q (q (w 0x80c0048b3105d2 0xce01981a10006 0xba44f085a10031 0x27c00e84f70012) (w 0x21bc7798beb0006 0xd44d840038066 0x30a4019c5330033 0x66202ac0031de6)) (q (w 0xd6299801d006a 0xc741c080c30b4d 0x3b2414f82431cea 0x1fe43b580cd1aae) (w 0x26426440679092 0x3f426740878676 0x282204cc8ef060e 0xa7c47880cf116a))))) (q (q (q (q (w 0x120435e83bd0132 0x16b41fd84ef010e 0xa3c1488dd90486 0x1c03580670412) (w 0x324400b86911de6 0x7400c80350026 0x4e299800300aa 0x3c3ae80531d91)) (q (w 0x78c576400f853e 0x3c3c68d5d002f 0x1e1c3ba858d007a 0x3e18e800e8033) (w 0x177410480190ef9 0x3bcc29980130f12 0x1f5c0708c748027 0xdb47648097160a))) (q (q (w 0xa3402483a30486 0x1f343c9858d0a66 0x1f4c14f87cf0bba 0xcc02a87c3000e) (w 0x3bcc18680030026 0x1ec1438dfe8007 0x23c32287f11042 0xc07989b68027)) (q (w 0xc07c8b9c8033 0x1f442ec803f0a6a 0xb7c04440338032 0xe8c47d824506ea) (w 0x1e4c29f829f051a 0x1f4c539863d0bb2 0xcc3e1803f0fa2 0x352a019c0190006)))) (q (q (q (w 0x64001803303c2 0x1df40a380168033 0x1df452280178032 0x355c18d80228067) (w 0x74019805f0047 0x1df400b878d164e 0x26a00bc0030032 0xaa019c64503d2)) (q (w 0xa4c0ed402b9bfa 0x16e40a381e30056 0xd66fe80448057 0xfec21d845300e1) (w 0xa4c14682430b56 0x1a4401587f1006a 0x51c00b80030066 0x3662015c0190b72))) (q (q (w 0x330470b80091d06 0x5c001802b011e 0x351a004c019028e 0x23946c183bb006e) (w 0x5433e896b0c66 0x2407c8d0915be 0xc00c81470b72 0x16403680d48013)) (q (w 0x355c00e875502ea 0x25e2015c0fd0202 0xadc109865907d2 0xe8c182829f0c02) (w 0x191429f802b0382 0x141f2402b8086 0xa3447d805104c6 0x21145ac80af0196))))))) (q (q (q (q (q (q (w 0xc744c8829f0f7a 0xac47783270646 0x7473e858d0a7e 0x5c004864514d2) (w 0xf2a002c0030032 0x3f402c83b50772 0x158c2f28b768057 0x19141838213040e)) (q (w 0x135420f83b08067 0x2eac66287150a0e 0x28241908e470fea 0x1e6c6ec82970066) (w 0xce40087fd0fee 0x2fc229845b1445 0xc38c82130ac6 0x1640268c20806b))) (q (q (w 0x90c1b680351412 0x740158033051a 0x1fc473e80170e32 0x1440080090ffa) (w 0x5c00980030032 0x31045ac80e2800b 0x157a009c1751cce 0xf64016849b058a)) (q (w 0x5d4009812319e6 0x7405c802300b2 0x2473e80190e32 0x3362009c0050006) (w 0x1fd468b809300c6 0xeec4d7857a802f 0x345c0268063024e 0x5fc1fd849b098e)))) (q (q (q (w 0x2e402c80170e2a 0x1fc43fe8719003a 0x39f400180190026 0x172002c0050012) (w 0x160048005000e 0x1600281e10005 0xc6c1ba8d3b0cd1 0x1e02f83a311f6)) (q (w 0x15e41dd808d15ad 0x199462486690c66 0x178c14f83a30636 0xa7c003801d1156) (w 0x27ec2d540078f86 0x346c77587210f96 0x342400a850f175a 0x177c00387d30b72))) (q (q (w 0x143bc80190f8e 0x1e00181e10006 0x1b341058001003d 0xcc413186b10d92) (w 0xe8c47d828d0442 0xa7c000c5df1baa 0x1e4c2c6853f0fa6 0x1f1c3eb87c30f9a)) (q (w 0x1bc01c8e168013 0x7a4000801d0526 0x352c004853f0b1a 0x1f343c987790f8e) (w 0x2c6c00180190f86 0x78400280070fae 0x1da000c0210006 0x340004003881e))))) (q (q (q (q (w 0x1614f89d28003 0x2003c9091aad 0x2623e8001804a 0x429783cd1959) (w 0x1a405381228027 0x355c4a840158a5e 0x40178015002f 0x6605a8009069e)) (q (w 0xd3c00c8169002d 0x401780b50012 0x16ac5d987aa802f 0x185401b8be71732) (w 0x270c3418d730c5e 0x11c15e8b310162 0x5200cc0010b72 0x5c000801902d2))) (q (q (w 0x160c07340158012 0x3ffc3fc40178002 0xbdc6ab877d0f86 0x5400b88bb001a) (w 0x1a0a00ec009069e 0x16e403a82bd0142 0x42c1801d005e 0x77200ac0150012)) (q (w 0x148428e80a919ea 0x5200ec6570c4a 0xc943e340158042 0x355c017401f8e92) (w 0x2cc4c68cf28047 0x7a402580a509be 0x4016c0c70057 0xce3f8877d002a)))) (q (q (q (w 0x2c5201ac08308d1 0x137c06e82b518a6 0x241a784730096 0xde00a80011bb6) (w 0x246c3eb8d390251 0x401780091d72 0xe6000802f14ba 0x114c14989b50bf1)) (q (w 0x129c3ac900f0b8e 0x24140478b150222 0x132201ec00108fa 0x367c1e68b490c2a) (w 0x6c5a3803f8152 0xf477e8e911d36 0x11f448d8193120a 0xdc0008ddb0072))) (q (q (w 0xde01980b5002a 0x260201cc0150055 0x1d243e38d9b003e 0x13c01b80330072) (w 0xc44ef4037806e 0x1a8402584df0063 0x376c00082290f22 0x2d400a80010046)) (q (w 0x1cec0198779064a 0x262439d4023806e 0x137c4c684cc8073 0x429880650096) (w 0x82401c80fd08e6 0x546ed80230f12 0x8e01b80330ef2 0xdc01180090db1)))))) (q (q (q (q (q (w 0x401687f08047 0x406c402d802a 0x7c6ab8033805e 0x8c00a80010056) (w 0x3ae4019401f805a 0x63c3e4402b8002 0x23c01587d1162a 0x11f4482402b8002)) (q (w 0x4016801f0056 0x8c1b18023002a 0x157406289de803f 0x376c00084730096) (w 0xac23e86d88057 0x54011801f0002 0x200200ac0250042 0x244a6401f8f3e))) (q (q (w 0x7843a287f90fea 0xbc00280150042 0x1600080210012 0x2ac068802710d1) (w 0x28c3e187f91002 0x355c000802103c2 0xbc004834f000a 0x1600080150042)) (q (w 0xf245c380611959 0x27e44438b0517ea 0x8e00080210a5e 0x4443683d706c1) (w 0x8c0328003160a 0x265a001c0010a5e 0x289c46c80ad004e 0x42c980910b72)))) (q (q (q (w 0x5400280238006 0x9e0f08014800b 0x9c29880c10029 0x1fe2015c001000a) (w 0xd3c3a287f5003e 0x841a78d570042 0x20042b2801c803f 0x8445d834f0ff2)) (q (w 0xac1a7801f1aae 0xbc013853110aa 0x7600080050042 0xbf40758b350021) (w 0x24098807f094e 0x14c442a80a71342 0x54000801d004e 0x1601283ab000a))) (q (q (w 0x27b200ac08f02fd 0x2bf459980a10b82 0x17c400280010076 0x42c1401d8002) (w 0x9e22d8474803f 0xae14782ff0745 0x32c1dd800b1969 0x5a405388550026)) (q (w 0x2e00e80010a5e 0x25466880270fe1 0x1fe410484730aca 0x20043f9886f0002) (w 0x22ec00f87c30fea 0x37a009c01d0016 0x52402d4027853e 0x1f42a88881077a))))) (q (q (q (q (w 0x36fc6d2828f0e6e 0x39d400088bb109a 0xa7c01380790a4e 0x3c683402d8002) (w 0x21143de8dbf1076 0x21bc2c68e75053e 0x3e009801d0016 0x1f343c9858d0279)) (q (w 0x4c00787cf0fae 0x1cc00e800b10de 0x4017400b803a 0x203a005c0210016) (w 0xa2007c5b90002 0x62001c0010006 0x7c0058003001e 0x254a001c00b0046))) (q (q (w 0x42dc8075055a 0x51c00b80051c8e 0x143f88e471206 0x39c3fc8209003a) (w 0x1f0c0018001003e 0x37644358e208017 0x1c94040828f0526 0x82400580051c8e)) (q (w 0x39c3e187f90bba 0x2e0018001003e 0x39c2118027005d 0x74001801f0002) (w 0x25c428400f8016 0x1c841ba88730027 0x1f5c3e78e47163e 0x397c00787930f9a)))) (q (q (q (w 0x7c073858d000a 0x2c00e80030002 0x2a54016802e801f 0x5e00080790046) (w 0x5a00cc3271b7d 0x7c00e800101ce 0x3e007800b0006 0x2c4c1d183750025)) (q (w 0x147238721053a 0x1f5c3e687930b1a 0x2c00787cf0bba 0x400e801f01ce) (w 0x7402b400b8006 0x14723871d053a 0x84005877d0006 0x1fc3f84003801a))) (q (q (w 0x3742538c21002a 0x1ff44ac80050002 0x25643fa891908e6 0x4403f854a8017) (w 0xa7c08a80150746 0x401780dd094e 0x3e0258959000a 0x2c0078007106d)) (q (w 0x78475c8904800f 0x1c007c4731e4e 0x23b2003c9590016 0x2e00189590012) (w 0x1c005857f001d 0x1e00189590012 0x34e2005c0011629 0x1f5c3e9804103c2))))))))) (q (q (q (q (w 0x2400387c30f96 0xc2003c00312b2 0x1764180800f8002 0x3b2008c0030ff6) (w 0xc008890b03c2 0x2812008c0091232 0x10ac31080851b3a 0x3e00084a7001e)) (q (w 0x137c5cf4013800e 0x367a00ac0130006 0x1cdc00d88831c6a 0x3a44149829d0ee6) (w 0x3bf432089050f76 0x78400a891b0326 0x2400180050002 0x460098011000e))) (q (q (w 0x1d7c00d8883007d 0x140f087c71d22 0x1f2400187d10002 0x1c00887cb0026) (w 0x4607e84cc800f 0xad400084a70459 0xc12009c7f90412 0xad445d83090032)) (q (w 0xc298800105fa 0x4c00084a70022 0x22ec298800105fa 0x2c00380030012) (w 0x22ec00186108017 0x1e0058009000e 0xad4766800f0115 0xc35087790096)))) (q (q (q (w 0x5843be800101b6 0x2e3c888470ef2 0x1e4400589c70d41 0x36c3be877902c2) (w 0xc0008009000e 0x3d2003c00d0042 0xd2005c00103c2 0xc059804b0002)) (q (w 0x1a006c00309be 0x63c3f8400b8016 0x1c943f9808103c2 0x1472380030ff6) (w 0xaa005c00b000e 0x376c6608b9f1bb2 0xc00081e101b2 0x1c0028e47001a))) (q (q (w 0x784495400f8016 0x11cc1d1864f01b2 0x1c843eb85d9053a 0x24005800f0fa2) (w 0x391c00680030002 0x18b2000c007000a 0xc0008da10012 0x2402b4001801a)) (q (w 0x43be871d053a 0x283c00380051c8e 0x128021000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h95 h96 h97 h107 h108 h110 h114 h126 h143
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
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
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4077 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z907 82),Z1880,Z2919⟩,⟨(R u23 Z308 23),(R u82 Z1121 82),Z2053,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z518,Z1356,Z2342,Z3842⟩,⟨Z718,Z1514,Z2692,Z3969⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z972 18),(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z349 u87 87),(R u23 Z1192 23),Z2096,(R u63 Z3271 63)⟩,⟨(R u107 Z558 107),Z1398,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3901⟩,⟨Z777,(R (R Z1630 u31 31) u160 160),Z2736,Z3993⟩⟩,⟨⟨⟨Z175,Z4145,Z175,Z175⟩,Z1021,Z1985,(R u63 Z3025 63)⟩,⟨Z403,Z1259,(R u98 Z2152 98),Z3491⟩,⟨Z618,Z1430,Z2596,Z3923⟩,⟨Z794,Z1765,(R u126 Z2788 126),Z4034⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),Z2025,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z452 65),(R u18 Z1302 18),Z2276,Z3639⟩,⟨Z660,(R (R Z1473 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),Z3945⟩,⟨(R Z827 u96 96),(R u34 Z1802 34),Z2859,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4091,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z935 23),Z1887,Z2930⟩,⟨Z315,(R u23 Z1136 23),Z2057,(R u63 Z3233 63)⟩,⟨Z541,(R (R Z1367 u31 31) u155 155),(R u63 Z2392 63),Z3850⟩,⟨(R Z722 u110 110),(R u126 Z1535 126),(R Z2697 u114 114),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),(R u126 Z2992 126)⟩,⟨(R Z378 u136 136),Z1224,(R u107 Z2103 107),Z3317⟩,⟨(R Z587 u140 140),Z1402,Z2499,Z3906⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R Z2749 u119 119),Z3999⟩⟩,⟨⟨⟨Z185,Z4154,Z185,Z185⟩,(R u23 Z1037 23),(R (R Z2005 u111 111) u119 119),(R Z3042 u43 43)⟩,⟨(R u1 Z414 1),Z1268,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3498⟩,⟨Z633,(R Z1442 u96 96),Z2614,Z3928⟩,⟨Z804,Z1778,(R u126 Z2799 126),Z4040⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1088 18),Z2031,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z484 u2 2),(R u82 Z1319 82),(R Z2299 u173 173),Z3726⟩,⟨Z666,Z1478,Z2654,Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R Z2881 u184 184),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4099,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,Z1898,(R Z2935 u185 185)⟩,⟨Z328,(R (R (R u23 Z1155 23) u31 31) u151 151),Z2061,(R u63 Z3238 63)⟩,⟨(R u107 Z545 107),(R u95 Z1373 95),Z2435,Z3857⟩,⟨(R u95 Z753 95),(R Z1547 u96 96),Z2709,Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),(R u98 Z1944 98),(R u126 Z2998 126)⟩,⟨Z384,(R (R Z1232 u87 87) u96 96),Z2117,Z3327⟩,⟨Z593,Z1407,(R (R Z2537 u97 97) u114 114),Z3913⟩,⟨Z785,(R u34 Z1723 34),Z2756,Z4007⟩⟩,⟨⟨⟨Z194,Z4159,Z194,Z194⟩,Z1057,(R (R Z2010 u111 111) u119 119),Z3081⟩,⟨(R u65 Z437 65),Z1282,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3553⟩,⟨Z648,Z1447,(R Z2620 u179 179),Z3934⟩,⟨Z810,Z1782,(R u63 Z2814 63),Z4045⟩⟩,⟨⟨Z277,(R u82 Z1107 82),Z2042,(R u63 Z3137 63)⟩,⟨Z498,(R u82 Z1328 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3769⟩,⟨Z670,(R u95 Z1487 95),Z2678,Z3958⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z2898,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z966 u87 87),(R Z1903 u97 97),Z2948⟩,⟨Z335,(R u23 Z1187 23),Z2083,(R u63 Z3244 63)⟩,⟨(R u107 Z551 107),(R Z1391 u123 123),(R Z2459 u176 176),Z3895⟩,⟨(R u95 Z762 95),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2724 u181 181),Z3986⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,(R u82 Z1009 82),(R Z1979 u167 167),(R u126 Z3010 126)⟩,⟨Z391,Z1242,(R u34 Z2134 34),Z3417⟩,⟨(R Z614 u108 108),Z1423,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z790,(R u98 Z1739 98),(R u126 Z2781 126),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4165,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1070 u87 87),Z2016,(R Z3094 u188 188)⟩,⟨(R u65 Z446 65),(R u18 Z1290 18),Z2240,Z3632⟩,⟨Z653,Z1467,(R (R Z2641 u119 119) u123 123),Z3938⟩,⟨Z818,(R u107 Z1792 107),(R u63 (R u23 Z2821 23) 63),(R Z4050 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1114 82),Z2046,(R Z3149 u62 62)⟩,⟨(R Z510 u66 66),(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z700,Z1502,Z2682,Z3964⟩,⟨(R u82 Z901 82),(R Z1850 u108 108),(R (R Z2909 u119 119) u128 128),(R Z4073 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4079,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z910 82),Z1881,Z2922⟩,⟨Z309,Z1126,Z2054,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z524,(R (R Z1363 u31 31) u155 155),Z2344,Z3847⟩,⟨(R Z719 u110 110),(R Z1525 u62 62),Z2693,Z3971⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z352 u87 87),Z1197,Z2097,(R u63 Z3272 63)⟩,⟨Z559,Z1399,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3902⟩,⟨Z778,(R (R Z1631 u31 31) u160 160),Z2745,Z3994⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,Z1023,Z1988,(R u63 Z3029 63)⟩,⟨Z404,Z1260,(R u98 Z2163 98),Z3493⟩,⟨Z621,Z1436,Z2602,Z3924⟩,⟨Z795,(R Z1768 u43 43),(R u126 Z2793 126),(R Z4035 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),Z2026,(R (R Z3119 u123 123) u128 128)⟩,⟨Z455,(R u18 Z1303 18),Z2284,Z3641⟩,⟨Z663,(R u95 Z1474 95),Z2647,(R Z3946 u96 96)⟩,⟨(R Z828 u96 96),(R u34 Z1810 34),Z2869,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,Z1892,Z2932⟩,⟨(R u23 Z317 23),(R (R (R u23 Z1151 23) u31 31) u151 151),Z2058,(R u63 Z3234 63)⟩,⟨(R u107 Z542 107),(R u95 Z1368 95),(R u63 Z2396 63),Z3854⟩,⟨(R Z723 u110 110),(R u126 Z1536 126),(R Z2699 u114 114),Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),(R u98 Z1937 98),Z2994⟩,⟨Z380,Z1227,(R u107 Z2106 107),Z3318⟩,⟨(R Z588 u140 140),Z1403,Z2512,Z3908⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z4000⟩⟩,⟨⟨⟨Z186,Z4155,Z186,Z186⟩,(R u23 Z1038 23),(R Z2006 u111 111),Z3071⟩,⟨(R u1 Z423 1),Z1274,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3500⟩,⟨Z634,(R Z1443 u96 96),(R Z2615 u179 179),Z3930⟩,⟨Z805,Z1779,(R Z2802 u114 114),Z4041⟩⟩,⟨⟨Z244,(R u18 Z1093 18),Z2039,(R (R Z3123 u108 108) u128 128)⟩,⟨Z486,(R u82 Z1322 82),(R Z2300 u173 173),Z3729⟩,⟨Z667,Z1479,Z2670,Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R Z2883 u184 184),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,(R Z1899 u97 97),(R Z2938 u185 185)⟩,⟨Z330,Z1182,Z2062,(R u63 Z3239 63)⟩,⟨Z546,Z1375,Z2446,Z3866⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1592 95) 127),Z2720,Z3983⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R u126 Z3003 126)⟩,⟨Z385,(R (R Z1233 u87 87) u96 96),(R u34 Z2128 34),Z3328⟩,⟨Z597,Z1411,(R (R Z2538 u97 97) u114 114),Z3914⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),Z2757,Z4008⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,Z2011,Z3091⟩,⟨(R u65 Z440 65),Z1285,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3559⟩,⟨Z650,Z1454,Z2623,Z3935⟩,⟨Z812,(R u107 Z1789 107),(R u63 (R u23 Z2815 23) 63),Z4046⟩⟩,⟨⟨Z281,(R u82 Z1108 82),Z2043,(R u63 Z3138 63)⟩,⟨Z504,(R u82 Z1329 82),(R (R Z2324 u110 110) u111 111),Z3793⟩,⟨Z671,(R Z1498 u125 125),Z2679,Z3959⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2904,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z969 u87 87),(R Z1904 u97 97),Z2958⟩,⟨Z341,(R u23 Z1189 23),(R u107 Z2091 107),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u107 Z554 107),Z1394,(R Z2460 u176 176),Z3896⟩,⟨(R u95 Z764 95),Z1617,(R Z2726 u181 181),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4139,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1010 82),(R Z1982 u167 167),(R Z3015 u114 114)⟩,⟨Z400,Z1248,(R u34 Z2135 34),Z3418⟩,⟨(R Z615 u108 108),Z1424,(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z4012⟩⟩,⟨⟨(R u65 Z226 65),(R Z1071 u87 87),Z2019,(R Z3096 u188 188)⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),Z2241,Z3633⟩,⟨Z654,(R (R Z1469 u31 31) u157 157),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨Z821,(R Z1795 u97 97),(R u63 Z2823 63),Z4051⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1115 82),Z2047,(R u126 Z3221 126)⟩,⟨(R Z511 u66 66),Z1341,Z2330,Z3810⟩,⟨Z702,Z1503,Z2683,Z3965⟩,⟨(R u82 Z902 82),Z1852,(R (R Z2910 u119 119) u128 128),(R Z4074 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1882,Z2926⟩,⟨(R u23 Z310 23),(R u23 Z1133 23),Z2055,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z529,(R (R Z1364 u31 31) u155 155),(R u63 Z2385 63),Z3848⟩,⟨(R Z720 u110 110),(R u126 Z1533 126),(R Z2695 u114 114),Z3972⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),(R u34 Z1918 34),Z2965⟩,⟨Z353,Z1200,Z2100,(R u63 Z3273 63)⟩,⟨Z565,Z1400,(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3903 u96 96)⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3997⟩⟩,⟨⟨⟨Z177,Z4149,Z177,Z177⟩,(R u23 Z1027 23),Z1991,(R u63 Z3031 63)⟩,⟨Z405,Z1265,(R (R Z2166 u108 108) u110 110),Z3495⟩,⟨Z622,Z1440,Z2603,(R Z3925 u96 96)⟩,⟨Z796,(R Z1770 u43 43),(R u126 Z2794 126),Z4036⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1083 18),Z2028,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z462,(R u18 Z1305 18),Z2286,Z3642⟩,⟨Z664,(R u95 Z1475 95),Z2652,Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2878,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,Z1893,(R Z2933 u185 185)⟩,⟨Z318,(R (R (R u23 Z1153 23) u31 31) u151 151),Z2059,(R u63 Z3235 63)⟩,⟨Z543,Z1370,(R u63 Z2398 63),Z3855⟩,⟨Z724,(R u126 Z1545 126),Z2700,Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),(R u98 Z1938 98),Z2995⟩,⟨Z382,(R (R Z1229 u87 87) u96 96),Z2109,Z3324⟩,⟨(R Z590 u140 140),Z1404,Z2513,Z3909⟩,⟨Z783,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z4005⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,(R (R Z2008 u111 111) u119 119),Z3079⟩,⟨(R Z429 u137 137),Z1277,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3517⟩,⟨Z645,(R Z1445 u96 96),(R Z2616 u179 179),Z3931⟩,⟨Z807,(R u107 Z1780 107),(R u63 Z2808 63),Z4042⟩⟩,⟨⟨Z275,(R u18 Z1094 18),Z2040,(R u63 Z3135 63)⟩,⟨Z489,(R u82 Z1323 82),(R Z2302 u173 173),Z3756⟩,⟨Z668,(R u95 Z1484 95),Z2671,Z3956⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R Z2884 u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4105,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z964 u87 87),(R Z1900 u97 97),Z2946⟩,⟨Z331,(R u23 Z1184 23),Z2063,(R u63 Z3241 63)⟩,⟨(R u107 Z547 107),(R u95 Z1379 95),Z2453,Z3868⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1595 95) 127),(R Z2721 u181 181),Z3984⟩⟩,⟨⟨⟨Z146,Z4136,Z146,Z146⟩,(R u82 Z1007 82),(R Z1955 u110 110),(R u126 Z3004 126)⟩,⟨Z387,Z1235,(R u34 Z2131 34),Z3357⟩,⟨Z612,Z1412,(R (R Z2539 u97 97) u114 114),Z3915⟩,⟨Z787,(R u98 Z1735 98),(R Z2778 u62 62),Z4009⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4162,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1059,Z2013,(R Z3092 u188 188)⟩,⟨(R u65 Z441 65),Z1286,Z2235,Z3602⟩,⟨Z651,Z1456,Z2624,Z3936⟩,⟨Z814,(R u107 Z1790 107),(R u63 Z2817 63),Z4047⟩⟩,⟨⟨Z287,(R u82 Z1109 82),Z2044,(R u63 Z3139 63)⟩,⟨(R Z506 u66 66),(R u82 Z1331 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3794⟩,⟨(R Z694 u142 142),Z1500,Z2680,Z3961⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z1905,(R (R Z2959 u123 123) u125 125)⟩,⟨Z344,(R u23 Z1190 23),(R u107 Z2093 107),(R u63 Z3269 63)⟩,⟨(R u107 Z556 107),Z1395,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3897⟩,⟨(R u95 Z767 95),(R (R Z1628 u31 31) u160 160),Z2732,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z172,Z4141,Z172,Z172⟩,(R u82 Z1011 82),(R Z1983 u167 167),(R u63 Z3019 63)⟩,⟨Z401,Z1251,(R u34 Z2137 34),Z3488⟩,⟨(R Z616 u108 108),Z1428,(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨Z792,Z1746,Z2783,Z4013⟩⟩,⟨⟨(R u65 Z227 65),(R Z1072 u87 87),Z2020,(R Z3097 u188 188)⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),Z2242,Z3635⟩,⟨Z657,(R (R Z1470 u31 31) u157 157),(R Z2644 u123 123),Z3942⟩,⟨(R Z824 u96 96),Z1799,(R u63 (R u23 Z2824 23) 63),Z4053⟩⟩,⟨⟨Z300,(R u82 Z1119 82),Z2051,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z512,Z1345,Z2331,Z3813⟩,⟨Z703,Z1506,Z2690,(R Z3966 u96 96)⟩,⟨(R u82 Z903 82),Z1866,(R Z2911 u128 128),(R Z4075 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4085,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,Z1886,Z2928⟩,⟨(R u23 Z314 23),(R u23 Z1135 23),Z2056,(R u63 Z3232 63)⟩,⟨Z539,(R (R Z1366 u31 31) u155 155),(R u63 Z2390 63),Z3849⟩,⟨(R Z721 u110 110),Z1534,(R Z2696 u114 114),Z3973⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),(R u34 Z1922 34),(R Z2990 u62 62)⟩,⟨(R Z377 u136 136),Z1202,(R u107 Z2102 107),(R u63 Z3274 63)⟩,⟨Z585,Z1401,Z2488,Z3904⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3998⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,Z1032,Z1997,(R u63 Z3036 63)⟩,⟨Z406,Z1267,(R u107 Z2211 107),Z3496⟩,⟨Z628,(R Z1441 u96 96),Z2609,Z3926⟩,⟨Z797,(R u107 Z1777 107),Z2795,Z4038⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1087 18),Z2029,(R (R Z3121 u108 108) u123 123)⟩,⟨Z463,(R u82 Z1316 82),Z2296,Z3668⟩,⟨Z665,(R u95 Z1476 95),Z2653,Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),(R Z2880 u184 184),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4097,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,Z1894,(R Z2934 u185 185)⟩,⟨(R u23 Z320 23),(R (R (R u23 Z1154 23) u31 31) u151 151),Z2060,(R u63 Z3237 63)⟩,⟨Z544,(R u95 Z1372 95),(R u63 Z2402 63),Z3856⟩,⟨Z751,(R u126 Z1546 126),Z2708,Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),(R u98 Z1943 98),(R u126 Z2997 126)⟩,⟨Z383,(R (R Z1230 u87 87) u96 96),(R Z2115 u97 97),Z3325⟩,⟨Z592,Z1406,Z2525,Z3912⟩,⟨Z784,(R u34 Z1720 34),Z2753,Z4006⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1048,(R (R Z2009 u111 111) u119 119),Z3080⟩,⟨(R u65 Z434 65),Z1280,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3521⟩,⟨Z646,(R Z1446 u96 96),(R Z2619 u179 179),Z3932⟩,⟨Z808,(R u107 Z1781 107),(R u63 Z2811 63),Z4044⟩⟩,⟨⟨Z276,(R u82 Z1103 82),Z2041,(R u63 Z3136 63)⟩,⟨Z497,(R u82 Z1325 82),Z2320,Z3765⟩,⟨Z669,(R u95 Z1485 95),Z2673,Z3957⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2897,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R Z965 u87 87),(R Z1901 u97 97),Z2947⟩,⟨Z333,(R u23 Z1186 23),Z2064,(R u63 Z3242 63)⟩,⟨(R u107 Z548 107),(R u95 Z1384 95),(R Z2458 u176 176),Z3871⟩,⟨Z761,(R u127 (R u95 Z1598 95) 127),(R Z2722 u181 181),Z3985⟩⟩,⟨⟨⟨Z158,Z4137,Z158,Z158⟩,(R u82 Z1008 82),Z1958,Z3007⟩,⟨Z388,Z1239,(R u34 Z2132 34),Z3412⟩,⟨(R Z613 u108 108),Z1413,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨Z789,(R u98 Z1736 98),(R Z2779 u62 62),Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4163,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z2014,(R Z3093 u188 188)⟩,⟨(R u65 Z443 65),Z1288,Z2236,Z3613⟩,⟨Z652,Z1457,Z2630,Z3937⟩,⟨Z816,Z1791,(R u63 Z2820 63),Z4048⟩⟩,⟨⟨Z288,(R u82 Z1113 82),Z2045,(R u63 Z3140 63)⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3795⟩,⟨(R Z695 u142 142),Z1501,Z2681,Z3962⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z971 18),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z347 u87 87),(R u23 Z1191 23),(R u107 Z2094 107),(R u63 Z3270 63)⟩,⟨(R u107 Z557 107),Z1397,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3899⟩,⟨(R Z772 u111 111),(R (R Z1629 u31 31) u160 160),Z2733,Z3991⟩⟩,⟨⟨⟨Z174,Z4143,Z174,Z174⟩,(R u82 Z1012 82),(R Z1984 u167 167),(R u63 Z3023 63)⟩,⟨Z402,Z1254,(R u98 Z2151 98),Z3489⟩,⟨(R Z617 u108 108),Z1429,Z2594,Z3921⟩,⟨Z793,Z1753,(R u126 Z2787 126),Z4014⟩⟩,⟨⟨(R u65 Z231 65),Z1076,Z2021,Z3112⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),(R Z2247 u43 43),Z3637⟩,⟨Z659,(R (R Z1471 u31 31) u157 157),(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R Z826 u96 96),(R u34 Z1801 34),(R u63 (R u23 Z2826 23) 63),Z4055⟩⟩,⟨⟨Z307,(R u82 Z1120 82),Z2052,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z513,Z1350,Z2333,Z3823⟩,⟨Z705,Z1512,Z2691,Z3967⟩,⟨(R u82 Z906 82),Z1877,Z2912,(R Z4076 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
