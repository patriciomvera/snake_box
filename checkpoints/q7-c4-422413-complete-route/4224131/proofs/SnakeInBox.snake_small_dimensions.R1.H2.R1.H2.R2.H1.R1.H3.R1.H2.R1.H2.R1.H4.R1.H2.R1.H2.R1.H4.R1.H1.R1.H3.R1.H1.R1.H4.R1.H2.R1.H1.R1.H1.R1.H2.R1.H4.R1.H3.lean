import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2569751 : Store4 := (node (node (node (node (node (lf 548875) (lf 106114751783085) (lf 66526963769417) (lf 3375425)) (node (lf 3422740499) (lf 66524816023593) (lf 57731273482279) (lf 3482023)) (node (lf 1288047087694594062) (lf 811075) (lf 64329148424243) (lf 133051376877596)) (node (lf 3825541159) (lf 1504245711217672206) (lf 1139544861982818492) (lf 136352327729216))) (node (node (lf 11342651529) (lf 16308936883) (lf 14832722075) (lf 3293511)) (node (lf 47830836371475) (lf 9150449853405433594024) (lf 7047274537) (lf 3219847)) (node (lf 35736342732817) (lf 12027664488512367419458) (lf 66528306159701) (lf 16643981342)) (node (lf 10994736873683535806474) (lf 47834460741651) (lf 3547567) (lf 15704342606))) (node (node (lf 112161729937549) (lf 12416622741) (lf 16980353229) (lf 3424599)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 58830516477995) (lf 128652524994576)) (node (lf 811043) (lf 15638012103) (lf 66527500640313) (lf 11677491246)) (node (lf 15906218155) (lf 14295916693) (lf 3490079) (lf 16241279072))) (node (node (lf 26940249612303) (lf 101167352135830) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 88521223397525) (lf 35738222010417) (lf 139104127639725) (lf 133051108442136)) (node (lf 56628540203047) (lf 7315529805) (lf 207816020082794) (lf 12214640694)) (node (lf 96768768688270) (lf 118761685926086) (lf 3359023) (lf 138553901154406)))) (node (node (node (lf 1237129) (lf 106114751783057) (lf 119311441764505) (lf 3506497)) (node (lf 10182981059645284720658) (lf 136901614297269) (lf 1612345848116068390) (lf 3277173)) (node (lf 18144022470681) (lf 1679561) (lf 13651113095330339110962) (lf 11677319198)) (node (lf 7046897705) (lf 53331750412361) (lf 16913465536) (lf 786499))) (node (node (lf 1812062219) (lf 3825639475) (lf 14765605018) (lf 3342667)) (node (lf 14429659287) (lf 12685041819) (lf 136904835915977) (lf 3416479)) (node (lf 53328528744465) (lf 14430052551) (lf 112434676543674628493180980) (lf 12885426211)) (node (lf 15772016811) (lf 133605092925651) (lf 3293455) (lf 14362083414))) (node (node (lf 43432789811215) (lf 16443154581) (lf 139103053652125) (lf 3244381)) (node (lf 7969822190145161576584) (lf 12953559213) (lf 129207851638955) (lf 85772107743256)) (node (lf 827437) (lf 14564270217) (lf 1693419987324829752) (lf 11677769774)) (node (lf 12684992653) (lf 14832803989) (lf 3227941) (lf 15436914790))) (node (node (lf 97316510998665) (lf 35737953558581) (lf 133056343867619) (lf 3506535)) (node (lf 103914386186381) (lf 1441187618913386528) (lf 7315726385) (lf 10469269532)) (node (lf 100617059377319) (lf 14832738507) (lf 8389501021) (lf 133053121708086)) (node (lf 35737416622125) (lf 118211594469526) (lf 3506479) (lf 136355683172466)))) (node (node (node (lf 1368207) (lf 797232803100295312) (lf 136903762026649) (lf 3195205)) (node (lf 116560313417877) (lf 101717107875993) (lf 127558852821190) (lf 3375481)) (node (lf 18144022437905) (lf 1876173) (lf 133605898215603) (lf 639006)) (node (lf 12416589993) (lf 5436465169) (lf 3227907) (lf 16241279043))) (node (node (lf 5033385995) (lf 7852204085) (lf 68725987057749) (lf 3457359)) (node (lf 48930482233367) (lf 12617924762) (lf 1117020815994978472) (lf 9663922192)) (node (lf 106113677893785) (lf 1646665) (lf 139104664576213) (lf 786467)) (node (lf 4094009387) (lf 6241820755) (lf 3424537) (lf 128657222615126))) (node (node (lf 43433863536651) (lf 1396146674501828630) (lf 53332287299617) (lf 3440993)) (node (lf 17044376608779) (lf 16980091061) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 1876137) (lf 43435877294091) (lf 16712016089) (lf 133052584837166)) (node (lf 26941189316623) (lf 48934106587159) (lf 3162407) (lf 16242221170))) (node (node (lf 7674566190327676371080) (lf 35737953558553) (lf 893029) (lf 3342697)) (node (lf 6936696433977169445004) (lf 12953559201) (lf 202317388120112) (lf 10469531676)) (node (lf 127005875314855) (lf 15906513101) (lf 68726792364093) (lf 12885540928)) (node (lf 35737416622097) (lf 53332287348809) (lf 3326259) (lf 35737416622097)))) (node (node (node (lf 1630375) (lf 63225610002451) (lf 1117012018962432152) (lf 3342661)) (node (lf 30238650343447) (lf 136901614280857) (lf 127008761233574) (lf 3506553)) (node (lf 53328528793617) (lf 47834058006599) (lf 1099011914909499570) (lf 1875998)) (node (lf 15637749897) (lf 101553310987325458780586000) (lf 3350935) (lf 786510))) (node (node (lf 95118293082253) (lf 12685058227) (lf 68725987057693) (lf 3277139)) (node (lf 101715094462613) (lf 1548349) (lf 7315742795) (lf 9664225296)) (node (lf 105563922071696) (lf 7047094345) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 7315365933) (lf 7852499029) (lf 3391773) (lf 827488))) (node (node (lf 9961593105863934074890) (lf 101717107957911) (lf 1585320401054597152) (lf 3539297)) (node (lf 33537051025429) (lf 106115557138589) (lf 8389501005) (lf 10201333784)) (node (lf 125356406571176) (lf 15705145547) (lf 1121530463204868280) (lf 12214362166)) (node (lf 1360112928808026126) (lf 1540279456911376406) (lf 3162411) (lf 16913309820))) (node (node (lf 7674638256168252833928) (lf 66524279136281) (lf 1941733) (lf 3285391)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 1990771) (lf 10469810204)) (node (lf 15503581351) (lf 15906480269) (lf 16980484317) (lf 15369502784)) (node (lf 4362477613) (lf 66526426882073) (lf 3506487) (lf 4362477613))))) (node (node (node (node (lf 548883) (lf 97318524526737) (lf 53332287234073) (lf 3408193)) (node (lf 5570224147) (lf 66524816023577) (lf 57731273252903) (lf 3506545)) (node (lf 1288047087694561294) (lf 696393) (lf 7718330419) (lf 136349911810076)) (node (lf 3825606697) (lf 1712209) (lf 2072825) (lf 138551351017536))) (node (node (lf 13490135177) (lf 16308953267) (lf 14161633435) (lf 3162443)) (node (lf 47832446984211) (lf 9150418326558640242840) (lf 8121032777) (lf 3244411)) (node (lf 53328528777233) (lf 12027736546106405347394) (lf 66528306159669) (lf 16912449566)) (node (lf 11745468587) (lf 63227757748243) (lf 3383707) (lf 16241279054))) (node (node (lf 112161730035853) (lf 16443187381) (lf 14832738461) (lf 3473751)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 7181262891) (lf 133050571571216)) (node (lf 368681) (lf 14564335817) (lf 1693419988130267224) (lf 11677581358)) (node (lf 12685025453) (lf 14832836821) (lf 3522847) (lf 16643981408))) (node (node (lf 44532435656719) (lf 101167352037526) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 86322065875085) (lf 35737953509409) (lf 130307900154029) (lf 136349643374616)) (node (lf 10846928735012546469922) (lf 7315628109) (lf 2072701) (lf 15369420854)) (node (lf 96768768655502) (lf 972895731106496662) (lf 3408175) (lf 133056611369066)))) (node (node (node (lf 1368201) (lf 106114751766673) (lf 136903762043081) (lf 3522881)) (node (lf 99516339658901) (lf 106115288719529) (lf 1612345298024710182) (lf 3309941)) (node (lf 18144022470673) (lf 1745097) (lf 134706483716307) (lf 12214255646)) (node (lf 11879653543) (lf 5436465225) (lf 3162371) (lf 827459))) (node (node (lf 2885804043) (lf 4094074931) (lf 120960373571738) (lf 3391821)) (node (lf 118209782161559) (lf 12684976283) (lf 136904835915945) (lf 3383707)) (node (lf 53330676293657) (lf 15503794375) (lf 139104933028083) (lf 548899)) (node (lf 128654538801323) (lf 16309199059) (lf 3457297) (lf 14362124374))) (node (node (lf 43433863553039) (lf 1499191) (lf 1135028616360984732) (lf 3318163)) (node (lf 7969822190145161560200) (lf 12953559197) (lf 129758144512202) (lf 10200793112)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 16712114409) (lf 15369355310)) (node (lf 15906349229) (lf 16443416725) (lf 3260709) (lf 15704342629))) (node (node (lf 114910844559501) (lf 31339772813337) (lf 133056612303075) (lf 3539303)) (node (lf 103914386137229) (lf 1441187618644951072) (lf 7315529777) (lf 95667980976156)) (node (lf 11745435815) (lf 15906480331) (lf 8389500989) (lf 136351656640566)) (node (lf 3288719405) (lf 1777753) (lf 3522863) (lf 138554706460786)))) (node (node (node (lf 1630351) (lf 864788446778294416) (lf 136903761928345) (lf 3227973)) (node (lf 1237015) (lf 136901614297257) (lf 127558852821158) (lf 3424633)) (node (lf 35736342749209) (lf 1876181) (lf 134156727894226) (lf 14362001438)) (node (lf 15637815465) (lf 6510223437) (lf 3285391) (lf 16643981379))) (node (node (lf 5033517067) (lf 4094074901) (lf 53332555767837) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 12617859226) (lf 1925227) (lf 95667175669776)) (node (lf 106113677893777) (lf 5973286983) (lf 139104664576181) (lf 15435874339)) (node (lf 7315234859) (lf 7852433491) (lf 3490073) (lf 133055269191766))) (node (node (lf 43433863667727) (lf 1396146674501730326) (lf 1585320401323098192) (lf 3473761)) (node (lf 1270030489893355530) (lf 12684992669) (lf 129207784521898) (lf 10201096216)) (node (lf 1482925) (lf 58829174300683) (lf 16712016057) (lf 136351119769646)) (node (lf 1360113478899417126) (lf 48934106488855) (lf 3211559) (lf 16643981413))) (node (node (lf 7674638247921714299016) (lf 66524816023607) (lf 958565) (lf 3244397)) (node (lf 8117288054694580748428) (lf 12953526449) (lf 202317387923504) (lf 10469621788)) (node (lf 15503532199) (lf 14027432077) (lf 14020088509751603462204) (lf 117660629778496)) (node (lf 4362477615) (lf 66526963769431) (lf 3359031) (lf 4362477615)))) (node (node (node (lf 891803995751956616) (lf 11289920812058490978322) (lf 1117012018828214424) (lf 3162439)) (node (lf 47830836387863) (lf 106115288604825) (lf 1908841) (lf 3539321)) (node (lf 53330676293663) (lf 56630151028807) (lf 133605831098546) (lf 15435874334)) (node (lf 8560118009301034123400) (lf 14027423944) (lf 3449251) (lf 827470))) (node (node (lf 112710479126669) (lf 12148170901) (lf 12839492372788570325020) (lf 3293523)) (node (lf 101715094446217) (lf 35738221977629) (lf 7315742763) (lf 9664315408)) (node (lf 319523) (lf 7047159881) (lf 9298276040562678857908) (lf 16912449571)) (node (lf 11879686315) (lf 14564368595) (lf 3359007) (lf 1876064))) (node (node (lf 11745239183) (lf 101717107859607) (lf 1859683) (lf 3162467)) (node (lf 33537051025421) (lf 106115557073053) (lf 8389500973) (lf 15369175064)) (node (lf 1368103) (lf 1679437) (lf 1024115) (lf 12214452278)) (node (lf 97318524477583) (lf 1540278906820018198) (lf 3244331) (lf 128658296356966))) (node (node (lf 1812111379) (lf 35737953542169) (lf 2007269) (lf 3375473)) (node (lf 18144022421519) (lf 581699) (lf 7852679267) (lf 15369207836)) (node (lf 15503646887) (lf 1504246261309063238) (lf 16980484285) (lf 126456722931776)) (node (lf 35737416572945) (lf 66526963769429) (lf 3522871) (lf 35737416572945))))) (node (node (node (node (lf 1161964990027153418) (lf 106114751783081) (lf 66526963769369) (lf 3440961)) (node (lf 3422773267) (lf 106115288719541) (lf 1612345848116297798) (lf 3539313)) (node (lf 1288046537603203086) (lf 696397) (lf 7718199347) (lf 138548935098396)) (node (lf 3288670217) (lf 53331750412365) (lf 2072769) (lf 639043))) (node (node (lf 92919001391241) (lf 133053122248883) (lf 14765670602) (lf 3244363)) (node (lf 47832447049751) (lf 9150449853405299277976) (lf 8121032745) (lf 3342715)) (node (lf 53330676293661) (lf 12027736550504451858498) (lf 68727597867093) (lf 11677319203)) (node (lf 129204361732267) (lf 12470512450370236071954) (lf 3211535) (lf 16643981390))) (node (node (lf 1171471) (lf 12685058197) (lf 16980353181) (lf 3490135)) (node (lf 7969822190145161576596) (lf 11658900734476825231388) (lf 130307900334283) (lf 136349106503696)) (node (lf 434217) (lf 15638077641) (lf 1693419988130267192) (lf 117659421818926)) (node (lf 11879686285) (lf 16443449557) (lf 3178789) (lf 16912449632))) (node (node (lf 82209907429036952849072140) (lf 100617260679318) (lf 133606435250403) (lf 3424615)) (node (lf 103914386186389) (lf 1441187618913452080) (lf 1067481769849749676) (lf 138548666662936)) (node (lf 10847144907794660253730) (lf 100344827939109294114947084) (lf 8389566573) (lf 126456051843126)) (node (lf 96218677297294) (lf 118761685926038) (lf 3440943) (lf 136355146301546)))) (node (node (node (lf 1630345) (lf 106114751733905) (lf 119311441666201) (lf 3547567)) (node (lf 117108525703317) (lf 106115288719513) (lf 128108608643239) (lf 3342709)) (node (lf 35736342749213) (lf 1876169) (lf 134706483716275) (lf 12885426206)) (node (lf 12416524455) (lf 6510223439) (lf 3187075) (lf 15435874371))) (node (node (lf 5033287691) (lf 7852171315) (lf 14094516378) (lf 3359055)) (node (lf 14429905047) (lf 12013887643) (lf 1117020816129425608) (lf 83572547584016)) (node (lf 53330676293649) (lf 15503909063) (lf 136905641320661) (lf 639011)) (node (lf 1417261) (lf 16309215443) (lf 3490065) (lf 15369683030))) (node (node (lf 25840603750411) (lf 31339772698647) (lf 53332555800657) (lf 3375457)) (node (lf 1269787) (lf 16980123837) (lf 129758144512170) (lf 95667712540696)) (node (lf 1417385) (lf 8560262142083443769480) (lf 16712114393) (lf 126455514972206)) (node (lf 15906218125) (lf 9003002018649834406036) (lf 3309861) (lf 15705350250))) (node (node (lf 114910844690577) (lf 66524279136309) (lf 827491) (lf 3211625)) (node (lf 121508719730837) (lf 12953559225) (lf 7047094321) (lf 100066027552796)) (node (lf 127005338443943) (lf 13758980237) (lf 8389369917) (lf 138550679928886)) (node (lf 35737416622121) (lf 53332287348821) (lf 3277107) (lf 138555109113976)))) (node (node (node (lf 1368215) (lf 1466419) (lf 1117012018962530504) (lf 3260741)) (node (lf 17044108140563) (lf 136901614297241) (lf 1044962122311188646) (lf 3449251)) (node (lf 53328528793625) (lf 125358554317000) (lf 134156727894194) (lf 786462)) (node (lf 12416524425) (lf 6510223433) (lf 3293443) (lf 16912449603))) (node (node (lf 24740957888523) (lf 7852236853) (lf 68725987057741) (lf 3539279)) (node (lf 84628054252200188107210760) (lf 103366039781530) (lf 7315742819) (lf 100065222246416)) (node (lf 106113677861009) (lf 7047028807) (lf 134706483601589) (lf 15704342563)) (node (lf 4094042157) (lf 6241853525) (lf 3522841) (lf 136353804124246))) (node (node (lf 9961448981879765196810) (lf 1396146124410372118) (lf 1585320401323098144) (lf 3490145)) (node (lf 1286299) (lf 16980091053) (lf 1941613) (lf 10201186328)) (node (lf 1876141) (lf 12175328511995280900106) (lf 16711884985) (lf 138550143057966)) (node (lf 1360113478899417102) (lf 1540279456911474758) (lf 3309863) (lf 16644874360))) (node (node (lf 7674638256168252850316) (lf 31339772715033) (lf 1876195) (lf 3309933)) (node (lf 8117414157133615939732) (lf 12953526433) (lf 202317119488048) (lf 117658213859356)) (node (lf 12282355879) (lf 15906611405) (lf 16980549853) (lf 12885688384)) (node (lf 3288719377) (lf 53332287348761) (lf 3424567) (lf 3288719377)))) (node (node (node (lf 10268844169) (lf 12282405043) (lf 14832787659) (lf 3211591)) (node (lf 47832447000599) (lf 136901614182553) (lf 8121032807) (lf 3162491)) (node (lf 35736342732825) (lf 56630687899719) (lf 2007157) (lf 15704342558)) (node (lf 1400875) (lf 1728595) (lf 3482023) (lf 1876046))) (node (node (lf 112711552868493) (lf 16443154611) (lf 16980353237) (lf 3342675)) (node (lf 119307280490633) (lf 68723839311925) (lf 7181459531) (lf 117657408552976)) (node (lf 352291) (lf 14027399367) (lf 2039929) (lf 100067235512366)) (node (lf 12684992683) (lf 14832804051) (lf 3440927) (lf 15435874400))) (node (node (lf 11678122127) (lf 100617327796375) (lf 63229100089443) (lf 3228003)) (node (lf 51129237069837) (lf 9298023808193998979228) (lf 110016824868412175078228012) (lf 126454038577176)) (node (lf 30239724216359) (lf 6241755211) (lf 1024107) (lf 117659958689846)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3309867) (lf 133056342933606))) (node (node (lf 3422724115) (lf 66524816023605) (lf 1892455) (lf 3441009)) (node (lf 17044242358287) (lf 614467) (lf 7852679251) (lf 126454307012636)) (node (lf 1384489) (lf 1504246261309063182) (lf 16980353213) (lf 128655746220096)) (node (lf 4362477609) (lf 53332287332377) (lf 3277117) (lf 4362477609))))) (node (node (node (node (lf 1171593) (lf 97318524493969) (lf 136903762043093) (lf 3473729)) (node (lf 5570453523) (lf 101717107974297) (lf 1612345848116297766) (lf 3391859)) (node (lf 1318945) (lf 11953940565911115726914) (lf 63228563054643) (lf 286750)) (node (lf 7046832169) (lf 5436465229) (lf 2040001) (lf 14362001475))) (node (node (lf 110511187435657) (lf 1482805) (lf 14765670554) (lf 3293515)) (node (lf 12282175639) (lf 12685041835) (lf 108807751456828358694338600) (lf 3391869)) (node (lf 35736342700049) (lf 127008023060679) (lf 68727597867061) (lf 12214255651)) (node (lf 15772000427) (lf 14430150867) (lf 3244303) (lf 16912449614))) (node (node (lf 25840603766799) (lf 16443220149) (lf 139103053717661) (lf 3539287)) (node (lf 7969822186296669536392) (lf 12953559221) (lf 130307900137643) (lf 138548129792016)) (node (lf 434221) (lf 15638143177) (lf 1693419988130136120) (lf 11677728814)) (node (lf 15906250925) (lf 16443482325) (lf 3195173) (lf 15435874405))) (node (node (lf 114910844559503) (lf 1515577) (lf 128658297356515) (lf 3457383)) (node (lf 121506572230805) (lf 1441187618913452064) (lf 1135037413527748780) (lf 10469228572)) (node (lf 10847144912192706764834) (lf 14027432139) (lf 8389566557) (lf 128655075131446)) (node (lf 1450033) (lf 118761685827734) (lf 3457327) (lf 138554169589866)))) (node (node (node (lf 1237135) (lf 864788446912544936) (lf 136903762043033) (lf 3178821)) (node (lf 116560313385109) (lf 136902151184567) (lf 127008828350631) (lf 3252619)) (node (lf 53328528793629) (lf 1745101) (lf 134706483585203) (lf 548894)) (node (lf 15637749927) (lf 53331750412305) (lf 3195139) (lf 15704342595))) (node (node (lf 2885902347) (lf 4094107701) (lf 1810525) (lf 3440975)) (node (lf 1253401) (lf 12617924778) (lf 1049465172316979368) (lf 85771570872336)) (node (lf 88521223381137) (lf 126458200129735) (lf 136905641320629) (lf 14362001443)) (node (lf 3288703019) (lf 133055269994707) (lf 3326229) (lf 126458199326806))) (node (node (lf 43432789794827) (lf 1396146674501828646) (lf 53332555800609) (lf 3408225)) (node (lf 17044376608787) (lf 12685058205) (lf 129758144315562) (lf 100065759117336)) (node (lf 1482921) (lf 1663051) (lf 16712114361) (lf 128654538260526)) (node (lf 1433647) (lf 1761367) (lf 3326245) (lf 16241279077))) (node (node (lf 6493974569610265067656) (lf 35737953558569) (lf 860261) (lf 3309929)) (node (lf 121508719730829) (lf 12953559217) (lf 202317388120144) (lf 105563585773596)) (node (lf 12282306727) (lf 14832771277) (lf 68727329366109) (lf 12885450816)) (node (lf 3288719401) (lf 66526426882133) (lf 3309875) (lf 3288719401)))) (node (node (node (lf 1630359) (lf 63225610018867) (lf 1117012018962530456) (lf 3293509)) (node (lf 47830433718291) (lf 106115288703129) (lf 127558852591782) (lf 3473785)) (node (lf 35736342749201) (lf 1630279) (lf 134156727763122) (lf 827422)) (node (lf 15637881001) (lf 6510223377) (lf 3326211) (lf 14362001486))) (node (node (lf 42333143932939) (lf 12416622771) (lf 53332555702301) (lf 3244369)) (node (lf 84122774184073) (lf 11946770586) (lf 59930565173323) (lf 105562780467216)) (node (lf 105563922071704) (lf 5973352521) (lf 9298276040563618513076) (lf 16241279011)) (node (lf 7315267629) (lf 7852466261) (lf 3244315) (lf 138552827412566))) (node (node (lf 9961593097067841052682) (lf 101717107957927) (lf 1585320401323032608) (lf 3514795)) (node (lf 1286173) (lf 16980091037) (lf 7315742797) (lf 117657945423896)) (node (lf 1876149) (lf 15772262603) (lf 136904835801273) (lf 105565330604086)) (node (lf 1360113478899384334) (lf 1540279456911474710) (lf 3326247) (lf 16912449637))) (node (node (lf 7674638256168252850312) (lf 66524279136297) (lf 1908965) (lf 3342701)) (node (lf 8117414157133615939724) (lf 12953460897) (lf 1657384043480219696) (lf 10469769244)) (node (lf 127005875364007) (lf 14832738445) (lf 16980549821) (lf 12885729344)) (node (lf 35737416605713) (lf 66526426882121) (lf 3473719) (lf 35737416605713)))) (node (node (node (lf 13490069641) (lf 133602945179827) (lf 14832787611) (lf 3227975)) (node (lf 30238650327059) (lf 7084382990303170461848) (lf 7047274569) (lf 3187075)) (node (lf 53328528777241) (lf 56630687948871) (lf 68727597867123) (lf 16241279006)) (node (lf 58827026571307) (lf 63227757764691) (lf 3514795) (lf 15435874382))) (node (node (lf 112711552966797) (lf 12685090997) (lf 14832803997) (lf 3359063)) (node (lf 119309428007061) (lf 35738221912093) (lf 7181459499) (lf 9664462864)) (node (lf 417827) (lf 14564270279) (lf 66528306077753) (lf 105564793733166)) (node (lf 11611234445) (lf 16443416787) (lf 3473695) (lf 15704342624))) (node (node (lf 1187857) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 85835946946058649289785356) (lf 1581121) (lf 139104127639757) (lf 128653061865496)) (node (lf 56628003282983) (lf 6241787981) (lf 942187) (lf 12214599734)) (node (lf 96768768688294) (lf 118211661586583) (lf 3326251) (lf 136354877866086))) (node (node (lf 1812127763) (lf 35737953443865) (lf 57731273482311) (lf 3457393)) (node (lf 1288047087694594070) (lf 680003) (lf 7852679219) (lf 128653330300956)) (node (lf 3288670247) (lf 1504246261309030414) (lf 139104664395965) (lf 133053792796736)) (node (lf 4362477585) (lf 66526426865689) (lf 3350935) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbe35f81f50e8d 0xdea3f8c47109b9 0xd0c18a47f3871a 0x1fde02381d48feb) (w 0x18043fcc6ab0cc5 0x16ee35585ba8ff7 0x1ffe07f87fd8c02 0x1994400c6950bc9)) (q (w 0x1f0a402c1d31007 0x1802403c7bd093a 0x168430548098d56 0x16f2405c2eb0c17) (w 0x1822406c6650d2a 0x203e2e082eb0b3e 0x1a4a408c0cd0561 0x205630288138d2a))) (q (q (w 0x1a5433e48178a8a 0xd0c20d48198d26 0x207623284909037 0x178240fc40d0629) (w 0x1a5432848218d56 0x209622c88238d26 0x46c22c48278a8e 0x20ae24e85429053)) (q (w 0x40c416c5bb0c99 0x20c63558690905f 0x1a4e2cd86930a8d 0x1a42419c6ab0c99) (w 0x20ac24288358ff2 0x16743334837893a 0x202640485e09073 0x151441dc8310be5)))) (q (q (q (w 0x63c258483d849e 0x21061b387f4907f 0x170a421c6ab0cf5 0x1a3c33948458b42) (w 0x212626e85c9108f 0xc1c26e88470c25 0x16b632b85ac89bb 0x74a423c1a903c9)) (q (w 0x88c157484b82c2 0x213e0f982ea909b 0x21462f386810b7d 0xf9a429c1a90e11) (w 0x65c12f48558152 0x1afa42bc171092e 0x13d242cc11b022e 0x19ec17584590a82))) (q (q (w 0x125a2a0c6010c9a 0x9cc127485b82f2 0x217e121853a90bb 0x21860f784a509e1) (w 0x402331c8430cc5 0xae4408486390a2 0x18042df82e70202 0x17842f385a30b3a)) (q (w 0x45404c81028b47 0x204634786128bc3 0x145a432c1770925 0x1ff408148678a56) (w 0x1e0a435c2e910d3 0x1952436c2d70596 0x21c6304886f8cae 0x18ca439c6810c61))))) (q (q (q (q (w 0x21de2f488758cae 0x115a43cc59b0be9 0x166430c487b905a 0x21fe2e7830710fb) (w 0xf8240fc409103d 0x16742f34881875a 0x220e30381d70bcf 0x151a442c6ab0be5)) (q (w 0x22143004887902a 0x17e2445c2531113 0x1704129888d8b3e 0x224634a8640911f) (w 0x22561ec88938b7a 0x1a4444bc6ab0c7d 0x226e43c85bc9133 0x227627a85a10d09))) (q (q (w 0x227e2e0888d04a9 0x18ba2d0c5a10bd5 0xdfc1ec88a19122 0x1d7413987b49147) (w 0x5dc13248a58ee6 0x22a62208314914f 0x1d7c3ae83f30ed5 0x22b644b864c9157)) (q (w 0x1702353c6a90d4d 0x9cc3e1459f8b3e 0x5622e0c75f0eea 0x1f643aa88af8402) (w 0x86c2c985ec9163 0x8143aa45938b96 0x1eb40ac48b19162 0x22d630783069167)))) (q (q (q (w 0x173a45bc7d902b1 0x14522ccc14b0b32 0x22e623a85cf88f6 0x193245dc2cd0561) (w 0x21c417448bd9042 0x23060d481de917f 0x52a461c1a9099d 0x14ac28a48499092)) (q (w 0x231e23284cc918b 0x18b2464c88305d1 0x233632688cb8d56 0x199424448cf86fe) (w 0x234e43985be91a3 0x166c46848d586fe 0x235e41c864291a3 0x2422fac8010be9))) (q (q (w 0x91612283c901da 0x18ba400c8950205 0x228c38848d98d2a 0x5dc24b48a38e26) (w 0x23760bb81e491b7 0x1c8c2ad82230e3d 0x238624e848891bf 0x1e5a471c80f0205)) (q (w 0x190431883d906fe 0x16f42df859b0b3a 0x2422cdc8a30206 0x242073c3c901ce) (w 0x11ec28943c98476 0x214408148a388ea 0x87415748e583ae 0x167433f48e7858e)))))) (q (q (q (q (q (w 0x1d4a475c4f511d3 0x133a476c74507e6 0xa8a477c1bd0396 0x10b2478c14d02a6) (w 0xf8a479c34f073a 0xe9c18a48f5874e 0xd360cb834c91ef 0x23e611b823f0561)) (q (w 0x162a47dc5f503b1 0x142e288fd8d3e 0x126c2a248ff8296 0x240e29085469203) (w 0xac2482c4050a8d 0x1aa434349078572 0x1f94139877c8d0f 0x75440482e89213))) (q (q (w 0x16342c580049217 0x94c41d85488b17 0x243615c82e68b1b 0x243e13882730dc5) (w 0x244639e82730e7d 0x2412489c2790a8d 0x584245490584f2 0x11a623a8468922b)) (q (w 0x133248bc59d0bed 0x246e0ce891989aa 0x18b248ec49d0a91 0x247e27a88439086) (w 0x167633f859d0c0d 0x9cc386467f85d6 0x22a621e88a89243 0xf1429c4923884a)))) (q (q (q (w 0x249e4448250924b 0x70c0f0492985ce 0x245c333492b837a 0x245e1df83ae8ccf) (w 0x93a496c20703c5 0x14742a3492f82c2 0x188e34f86229263 0xac2499c49b0a91)) (q (w 0x9e43c0490d921a 0x24de1d6842c926b 0xfa249cc6950cc9 0x24f600a893b8032) (w 0x18b249fc3c30629 0x54c10948319062 0x250e1b583589283 0x99c13c82630ead))) (q (q (w 0x251e0a682a4928b 0x94a4a4c3f90a8d 0x15124a5c4890cce 0x22742f5494d8a3a) (w 0x1447e860e8bd7 0x91c29d489d860e 0x116c28a457f8afe 0x253e111826491fb)) (q (w 0xaca4a8c223056d 0x21fc0a549538592 0x119e23a846690ff 0x116245fc8bf08a9) (w 0x195c3414955872e 0x25661d683e492af 0x256e22083570851 0x144a4aec81f10a9))))) (q (q (q (q (w 0xeac213895f878e 0x258e1fa845492c3 0x25961f4833f07c9 0x52a4b3c88905d5) (w 0x8b427f85938b26 0x25ae44983d692d3 0x20b422a496d81fe 0x33421780ff12df)) (q (w 0x25c61d68937084a 0x25ce2168369084d 0x146a4bac09b01fd 0xcf424b49778446) (w 0xd64212433d868a 0x94444d810292f3 0x25f616182e692f7 0x25fe11e850f0a71))) (q (q (w 0x150a443c88705cd 0x1244289849b0a3a 0xdf446684529303 0x22b422c4983871a) (w 0x204431b498587b2 0x58a1ccc399060e 0x18de24584850942 0x1162408c3590859)) (q (w 0x26260808987905a 0x15224c5c049071e 0x209624e8405104a 0x26363e285830f85) (w 0x25d404d83f51129 0x264626f84ca931f 0x14524abc9570ca9 0xe5427749938446)))) (q (q (q (w 0xe343a14995893e 0x12c24cbc64d08ae 0x23341bd49998a5a 0x2234322499b88b2) (w 0x267615c82b2911b 0x3fa4cfc89b04a1 0xe3427749a1930e 0x225644a80fe9347)) (q (w 0x29438449a5814a 0x26a61c48458934f 0x1b324d5c10f0dd5 0xa4413149ad822a) (w 0xc1a4d8c16f135f 0x7406046198c32 0x3544d580fe9367 0x6424949ab819a))) (q (q (w 0x5344cc89b58922 0x1194289853109ce 0x116c2694999861e 0x26e605586cc936f) (w 0x2612419c8330be5 0x12124ddc09d0256 0xe344dec4ef0cc6 0x195c32249bf893a)) (q (w 0x270640c84ee8c8b 0x270e3a6849d1056 0x271632c860b12f9 0xf922fdc60d0bf5) (w 0x1b324e3c3e1002e 0x271422a49c99376 0x15640928267138b 0x5342c384af0e7e))))))) (q (q (q (q (q (q (w 0x1d54375874b09ce 0x1d0c18f89be9397 0x272c3a984d50e8e 0x9424e5c7470e9a) (w 0x17cc39e89cd934e 0x15643558267052a 0x53409284af132e 0x1d2c2c384e70e7e)) (q (w 0xfd436682150dd6 0x1d1422d89cb11da 0x1d1c4e385130a2e 0x10fc21e83c3078e) (w 0x17ce1878425085e 0x1d4c476838d1385 0x1d1c26a851d0a5a 0x144c3a183c5138e))) (q (q (w 0x114a262c5f3098a 0x13ba2f9c4ef12ae 0x265e1c687f31086 0x13124e1c5fb04a9) (w 0x1cfa262c74b1332 0x1d435949998b0e 0x114030810703ce 0x272e1c684f280c3)) (q (w 0x97c4e7c01504c1 0xdd41b5842493a3 0x1d2c262831513a7 0x13cc030837e898b) (w 0x193433d862f08b2 0x18fc32086ab0d2a 0x3fa030c38d07aa 0x170c31b863f814a)))) (q (q (q (w 0x196432b860d0cd2 0x10e408784570caa 0x118c06a87090dd6 0x185c325865f0baa) (w 0x1841f883ed060e 0x1d043a1838d063e 0x12cc27c87490e4a 0x1d143a6839d09aa)) (q (w 0xde41b8835b075a 0xdd41b58429019a 0xeac18a84df0eaa 0x170e3a3874b098a) (w 0xc1c32d869f0c1d 0x18de24e84848c1f 0xf5a320c19104c5 0x5624eac6511122))) (q (q (w 0xefc297831509c6 0x27660b8849293af 0xdd426982ad0851 0x11941d5831506d6) (w 0x184e309830693b7 0x277625581730925 0x1d2c4ed851513ae 0x275e2e18465098a)) (q (w 0x20fe248883f0931 0xdc41bc80610e85 0xeac3a288ed062a 0x13141ce84d5075a) (w 0x11944eb883f062e 0x1863a3874b0b86 0x1cf2262c9ad0e11 0x25c40498099129e))))) (q (q (q (q (w 0x271c1f5893d0e12 0x271c20786cd023e 0xd5c21284430dd6 0x170e3a3874b062a) (w 0x2944d5810f10f5 0x1bac3a1838d0e12 0xd5c212842f0886 0x1d143a5831512e6)) (q (w 0x25c62e187470e7a 0x12ba4d6c5830ea9 0x29c13044af831e 0x263c36689d7852a) (w 0x1d141118709021e 0x1d2c18a8973019a 0x110c3758743063e 0x1d2c18a8357084a))) (q (q (w 0x25c43a685c30e8a 0x22b422945c38e8e 0x185c183497187b2 0x1214325831b0c2f) (w 0x144c0a5845b0b9a 0x147429285270306 0x1a0c415854909ea 0x195432b86990cd2)) (q (w 0x12742f9845309b6 0xd5c212431b871a 0xfac18d842f0a4b 0x1d043a38743138e) (w 0xd6c3a687490e4a 0x170c3a9874b062a 0x147422d85128cab 0x146c11e853a931f)))) (q (q (q (w 0x21f42eb49db8a26 0x23b418d487d860e 0x109421787470e86 0x1c943a0865506ae) (w 0xc541ad874d0e92 0x170e2e187530e96 0x170c3aa83571245 0x13722e1c74b062a)) (q (w 0x208c2a14655836e 0x278608d870893bf 0x278e1be88cd08ad 0x271a467c8cf08b1) (w 0xab421649e5880e 0x10444e449e7899e 0x99c4e649c987d6 0x88c39e89c90ab2))) (q (q (w 0x17dc33484850936 0x18c431986810cae 0x1d0c18f838d0fe6 0x144c22d89e7069e) (w 0x1d142968517042a 0x161c3a3873f13ca 0x18c62e1874d00c2 0x20aa319c0a504a1)) (q (w 0x17ca418c7f31062 0x2341e649c989b2 0x279631b874c939b 0x127418d838d1391) (w 0x244414189b88637 0x15bc41b49b98e7e 0x1d0c18f831b137e 0x1d343a487250e82)))))) (q (q (q (q (q (w 0x1d1c476851308b6 0xc6e31887530e8a 0xe3437581251335 0xd3c3a180e5063e) (w 0x109421385810e7e 0x1d5421e8585079a 0x23b43a680610636 0x18c42e187450e8e)) (q (w 0x1d1c47688308637 0x10941a78743063e 0x170c18d851d078e 0x1d143a686310ea6) (w 0xf3646c86648637 0xc7c2b7c9e50fe6 0x116c3a3834f0e86 0xf141e18513084a))) (q (q (w 0x170c3a687450636 0x268218dc6310ea6 0xfa40498709022a 0xd3c066856f062e) (w 0x207c21284270d9a 0x271c1c683eb0786 0x1d4c187874b0e86 0x170c18d87470c62)) (q (w 0x271a318c51308b6 0xc6c3188665878a 0xb2c158431b8b86 0x18c618f87f28b87) (w 0x26d4476849b0a85 0x1aac34889c70ea6 0xd3c3a187f30c5a 0x14b43a5883f062e)))) (q (q (q (w 0x144c28e8747078a 0xc6c03084650996 0x1aae1ab83148c5b 0x1194265874b0c5a) (w 0xf5218dc0610636 0x124080462d9132 0x236613882ea906f 0x235602488d50201)) (q (w 0x14da29cc47b0a71 0x11ec42f453788f6 0x14ee23d853a90bf 0x12b2272c47909c9) (w 0x11dc25844ad88ee 0x139e23c84e68963 0x25fa492c47b1249 0xf1c2bf497f88f6))) (q (q (w 0x14a623985288aff 0xd52192c2fb0649 0x4f40d0435585fa 0x129e23784a68343) (w 0x58a10dc13f0435 0xbfc1d241638276 0x59e09d8166874b 0xc8a0b2c13b02c9)) (q (w 0xbec190432385f6 0x11860a084608643 0x118a22fc14108bd 0x29c4d844638282) (w 0x251614189449363 0x26ea239c47312d1 0x1654002496987ea 0x165e2cb80048b2b))))) (q (q (q (q (w 0x122c7c58f0009 0x17140a540058b22 0x17162e3814a8b23 0x52a2e3c5c90295) (w 0x17340a545c98b96 0x172e30883068297 0xd92183c615060d 0x1a8c2b043658c56)) (q (w 0x184635285608b9b 0x16e22b0c69d0ac1 0x1aa41b245b98d52 0x16c634a85b086cb) (w 0x16ca2d5c6810b55 0x18342da45b38cae 0x183634f865a8b6b 0x174230ac69f0c35))) (q (q (w 0x1a7c2ec45d18d3e 0x158634f85608bb3 0x17122c7c6a10b1d 0x1a842e545c58d42) (w 0x186e347865c8b97 0x1230fc68f0c3d 0x1a3c2e340058d1e 0x184e34786128b8f)) (q (w 0xc1a2e4c6790b91 0x192c2d443078cf2 0x188632586208b53 0x18ea313c64b0c4d) (w 0x192c2ca462b8c96 0x185e32586168b2b 0x175a2d7c5ff0b5d 0x17fc2ef45d78bfe)))) (q (q (q (w 0x17c62ff85f08bbf 0x11822cbc5ff0b2d 0xc0422f44618602 0x118e180846288bf) (w 0x117a230c46d08c1 0x11b4231445f88da 0x11ae23a846a88c7 0x15fa236c3bf12fd)) (q (w 0x4fc239457f88f6 0x17fe08c898a88e7 0x18ee1fb83ef0c2d 0x992316c62d1055) (w 0x6f40d5464b8022 0x13ca32bc2b70562 0x1976174865b8b3a 0x257a33cc5950bdd))) (q (q (w 0xefc28d4681877a 0x234c080468f8a2a 0x166234ec3810d2b 0x23a4279469f8582) (w 0x1a8e0f382e88d43 0x1a9617588150a91 0xdf2354c15b092d 0x1241c886958d2a)) (q (w 0x23f610a88fc92bf 0xe441be84b909e5 0x23a430088cb0092 0x354375497f8c0e) (w 0x26c4b6498b92fa 0x272619683e89377 0x134c4f3c1c109cd 0x27ae04983e693d3)))))))) (q (q (q (q (q (q (q (w 0x21fa337c6170cdd 0x109a43fc4db09b2 0x33421449ed819a 0xe741a7842493df) (w 0x27ce066863e93e3 0x27d6175859d09e9 0x5624fbc01307d1 0xc943f949f98e96)) (q (w 0x126c0ad849293f7 0x111c224831493fb 0x11263058634888f 0x1262315c62b0cbd) (w 0xc941bd49ff82f6 0x280e0f382ea9403 0x1cfa42ac32d10a9 0x11944ed4a0593c2))) (q (q (w 0x282623284ca940f 0x14a2505c5851409 0x144a118c5490462 0x150a506c5310752) (w 0xc9c24b42318462 0x28462998514941f 0x284e1af835d06f5 0xdfc1bd802d0b2d)) (q (w 0xf6404183a4942b 0x285431e4a1787aa 0xf541ec8083074a 0x18f641487088107) (w 0x18e418d8331060d 0x1d241ea8a17073a 0xc6a50cc7510e82 0x286e3a583150756)))) (q (q (q (w 0x1a6450ec86f0c79 0x184c324843a943f 0xd5c40f89c68877 0x28863a58649884a) (w 0xd52511c0a907d1 0x28961bf837b005a 0x1312513c36d00e1 0x2b44e444c58152)) (q (w 0x13d41b186549453 0x12cc32ac49d09de 0x28ae3a987410e92 0x271a516c31707cd) (w 0x16643384a2f875a 0x28c61ab8a1a8ce3 0x1074504832b00c1 0x28d643884549467))) (q (q (w 0xc2c18d4a3785ce 0xf82503c74b140e 0xc6c193881d068e 0x28ee05483e29473) (w 0xf8451083271151 0x13c2cb4a218e96 0xc6442286190202 0x26844cd86590142)) (q (w 0x10cc21b810f08b2 0x33406a86eb0e12 0x10bc2128427069e 0x28f639287410e92) (w 0x1cf400e817b0035 0x26ac31f86b30126 0x260c38480450092 0x1094213834f019a))))) (q (q (q (q (w 0x126c0bd84968d67 0x13244ff49838a86 0x992210c4210566 0x10b426782ad02f6) (w 0x10862bc857d0842 0x1acc06a81250dd5 0x24c1eb46b3884e 0x1d544c1842109fa)) (q (w 0x10862af874f0ab6 0x13fc24d86a910b9 0x1cf448885470a92 0x1cfc35984210d53) (w 0x21142ad87550b0a 0x193444b86590bf6 0x28f422986511026 0xcac4544421871a))) (q (q (w 0xc5c3f9834f084a 0x114c32688cb0842 0x156c3aa874b147a 0x12c424b4421871a) (w 0xebc185817b1362 0x1aa6354873e8d67 0x1d542c287530d66 0x18f2359c7510ab6)) (q (w 0xc5c1ea88910ca2 0x287c50e85f90d66 0x23b41c68421073a 0x161439f87530e8a) (w 0x10863a8855b0eaa 0x10dc1a8803706c9 0x185c04b82c50b16 0x17240a583d70bfa)))) (q (q (q (w 0x13a427e84a30b22 0x240c11a81b503fa 0xb9c17585470a92 0x194430588971026) (w 0x116432c864d0c9e 0x1084366812b0506 0x1d241c685850e7e 0x1d143a987250e82)) (q (w 0x1d442ad875511da 0xf5427e882a806f 0x193432888971026 0x13ec41c89e4812f) (w 0xe741ea862d0c86 0xe3404b8453147a 0x1d4c01b874d063e 0xde3a888ed0e8a))) (q (q (w 0x14e204bca150c51 0x26ac3844351847a 0x269c1eb839d084e 0x19643268845112e) (w 0x70418484e686cb 0x119450484d300c2 0xf5c44c85428843 0x1c2422980a50ace)) (q (w 0x126c0bd873d06ca 0x286c195881d0932 0x281c1ce842106ae 0x23b43a287530eaa) (w 0x18b601b838d08ca 0x126434d815b1385 0x1cf419580a51302 0xc6c28d8977042a)))))) (q (q (q (q (q (w 0xc5c4ff46b388ca 0x20a4326889707aa 0x119447687450e12 0x1acc3844899873a) (w 0x25de24d89b48d67 0x226450f89110a92 0x18b42c2873f0d66 0x23b43a28753071a)) (q (w 0x1082316c03708ca 0x124a359ca07083a 0x144a44cc4990682 0x17ca488c4650aea) (w 0x207426a849b071a 0x244420e8a331412 0x23b4316842f0d66 0x5ec4a7462d806e))) (q (q (w 0xadc16a81aa8d67 0x99c49984969223 0x253c12f80171267 0x18f24c0c22302f6) (w 0x287c4c0873d06ca 0x1d4c2c2873f071a 0x15743aa88ed0e8a 0xd9601b862d0e9e)) (q (w 0x1c24087896f0c7d 0x88c39e8811019a 0x23b43a285750a2e 0x1bac220842f006e) (w 0x15743aa8365088a 0xac231ec62d0e9e 0x25be11188118afa 0xf5a4c0c9d508a9)))) (q (q (q (w 0x114c3268897134e 0x107c4b7873d071a 0xd94217863d073a 0x18b43a7855d0eaa) (w 0xd9601b88ed0e8a 0xd3c2b7898f1061 0x1d3418f874d084a 0x1d14476803706ca)) (q (w 0xecc415462d8ea6 0x225c409808307aa 0x114c32686511196 0xac231ec31f071a) (w 0x112c2bf883181aa 0x88c184830b0a2e 0x1d542ae874f0636 0x18f6217863c92df))) (q (q (w 0x13e41b2874d0c5a 0x1d4c3a288ed006e 0x18c2316c7410e4a 0x190c4398429069e) (w 0xe24027889c9307 0x11640808a130866 0x26ac08780a108aa 0x33406a86eb0e12)) (q (w 0x1c943a087491306 0x190c4398647108a 0xe741ea88910ca2 0x23b4316874d063e) (w 0x1d3431e874506ca 0x1d0401b84f906ca 0x23b43a287530e4a 0x13e04983e8806f))))) (q (q (q (q (w 0x266c4d08365862e 0xd3c3758709021e 0x109c21280cd01aa 0x5ec49982628c5b) (w 0x17ec40986a9015a 0x278422c86590ca2 0x1d5419685850e7e 0x17440b1463d8ab6)) (q (w 0x148c1398591090e 0x15240fe81b709f6 0x204c27a84ef1056 0x194c32887f911d2) (w 0x282c39f84590c9a 0x18f43a6849d0b0a 0xe343a987250e92 0xdc3a8855b0eaa))) (q (q (w 0x19ec515845682c7 0xdec43988cb0ca6 0x43c05483e3062e 0xd3c3a686eb0e12) (w 0x109c2128a2101aa 0xf9a354c755071a 0x8e411248ed865a 0x260e15b82b31267)) (q (w 0xc544c7c32907cd 0x156c3aa874b09be 0x1d442af874f07d6 0x25741948314934f) (w 0x11a44d384cb06ae 0x1aa41d380a911da 0x10041fd84050d9a 0x157c3a7816307d6)))) (q (q (q (w 0x1d4c3a587510ab6 0x26843844163806e 0xfac1c6862c8d53 0x266a316c3ad145e) (w 0x18b40b149a7871a 0x21ec07f4163806e 0x26ae27f82508c5b 0xb9c05980d90d51)) (q (w 0x103404989b90d9a 0x282c1f083e90e7e 0xe342ad87550b0a 0x1d3427d882a81b3) (w 0x36418b832713ca 0x182c2da87f91026 0x114c32c864d0ca2 0xca451d40d9871a))) (q (q (w 0x3641f584050d9a 0x132c31e846881b3 0x1d3c2ad87550af2 0x18f61c687510abe) (w 0x1b34194874b12b9 0x36420e863d080a 0x22a422084450dd6 0x1d2c3a8855b0eaa)) (q (w 0x1d4c01b8163085e 0x1cf413c825081b3 0x209231ec2150446 0x103426286cd04f2) (w 0x15bc18b83e107d2 0x116c06a8937069e 0xc2c3a689db0896 0x1d3c18d8a390612))))))) (q (q (q (q (q (q (w 0x1d544b7855d0e7a 0xe341d687530e96 0x18f42ba8516898b 0x114c36686590bf6) (w 0xfa41f5840d0126 0xca41c6842f07c2 0x3641d684c51152 0xdc3a9874b02c6)) (q (w 0x3661108514806f 0x139a0b1c81d0e99 0x131626984cb034e 0x15be16481a70565) (w 0xe1c31ec4d909dd 0x1d2e1a784288d53 0x25e23a9c3590851 0x88c12f496f875e))) (q (q (w 0xde01b87469373 0x10fe221843f0629 0x132c269837513cd 0x188e31188b49387) (w 0x27961ae89d5944a 0xe3431883f1063e 0x19bc25343b5876a 0x279e42184f28cdf)) (q (w 0xc524ffc0190921 0x23b2503c40b080e 0xfb42294a0b815a 0x104418a4a138862) (w 0x27b431f4a158826 0xf0c1b787f493db 0x28761d784248feb 0x13cc19d81870cdd)))) (q (q (q (w 0xd5c4c8418789de 0x264611282ae8cdf 0x287e08a809b1309 0x1d4401b855b1359) (w 0x28862cb8628935b 0x28ae14e80250191 0xf82519c4651369 0xaba1f0c31b0682)) (q (w 0xf8251cc223034e 0x28c421043e1875a 0x26407f4a318952 0x28f60bd82629477) (w 0xdbc18a4a3f814e 0x290e21789ee9483 0x1d3a522c2230561 0x102c18d8a478aba))) (q (q (w 0x29264d68037075a 0x132a525c38d1449 0x190c41c848508b6 0x28243a6831f07aa) (w 0x18450d839d06ae 0x126c1a38a470636 0x29243a289ad07d6 0x1b3450f870880c3)) (q (w 0xc6e1f5831b0826 0x15a451289950c45 0x18c42298a1306ba 0x224443988e90ca2) (w 0xc6c1ce83d50c86 0x1d1c3a08749071a 0x1d3418f84b307d6 0x26b401b80611466))))) (q (q (q (q (w 0x145a030ca490e8a 0x104e297831b8442 0x291a311ca130105 0xdc2c1875500c2) (w 0x286e4f0845680c3 0x58a502c5871409 0x184a0b1c317063e 0x289450c862507e2)) (q (w 0x1d043a484b302c6 0x113450c4a4789f2 0x113627c8163148e 0x28941ea83a1012d) (w 0x136446588971432 0x1d0422985f30c9a 0x25e1c6874f0e4a 0x16a4096811b00a9))) (q (q (w 0x118c437865f08ae 0x136435489bd0d06 0x18c41bf802d13aa 0xfc41c687410e92) (w 0x15618f809707da 0x1aa42d4c60f08c5 0x232c49c867b090a 0x1544cc460f8c5e)) (q (w 0x25c1f883ed0c1e 0x1d24518874d063e 0x126c3aa84f90e82 0x1563a783e10e8a) (w 0x225c43783b50c45 0x13bc33d86831196 0x1543a68569063e 0xf843a28a31071a)))) (q (q (q (w 0x1c943a087490936 0x1d542ae874f09f2 0xe84510835480ab 0x20c1ea802d060a) (w 0x232c44b87f306fe 0xb61c684530c9a 0x262c0d388ef0565 0xa6414e873f13f2)) (q (w 0x1564502858704ce 0xe403740978eaa 0x10b428589c2860b 0x1cfc170898b0852) (w 0x14742b98587140a 0x23a435384f3012e 0x1964329864f0c16 0x13644f084570eaa))) (q (q (w 0x1d243f989d5069e 0x1cfc1f683f1071a 0xb41fa86cd0b0e 0x1d0439284f902c6) (w 0x15743a78a2f0e8a 0x1843a380550eaa 0x286a016c037135a 0x1cfc01688730ca6)) (q (w 0xdc3a3838d0b0e 0x2654210874c805b 0x23a43f989d5069e 0x1d3c3a0874910e6) (w 0x26e439e4097871a 0x56c2cc826704d2 0x128424581f905ce 0x13cc0c384630e7e)))))) (q (q (q (q (q (w 0x19ec32f858709de 0x232c30c86171272 0x11341f8844f0c5e 0x25c30386431432) (w 0x1c943a08749071a 0x15a42b684f90a7a 0x1d140b184350862 0x15743a7802d145e)) (q (w 0x1d1c03080550eaa 0xdc2c189ad006e 0xde11189d0805b 0x156231860d0b21) (w 0x1602030c43f0851 0x208c22a409788da 0x61e2e5861c82c7 0xb860fc81fd0b31))) (q (q (w 0x24fa1d0c0a50205 0x126c24b43b586d2 0x1086296851287c3 0x1962226c3ab0a25) (w 0xc3c20a444f9016 0xd1c20a460d8612 0x13bc4ab84588c1f 0x193e1f984588c47)) (q (w 0x1aa62488347107d 0x13d2366c9df08b1 0xe5c4aa872592ae 0xb601687428e93) (w 0x11623a1c09912f5 0x64c258474d8e4a 0xdb4020474f868e 0x78c0bc846686db)))) (q (q (q (w 0x17640d0480b8352 0x113c22c48238b22 0x46c385444f8506 0x262e21c89c492ab) (w 0x26561618439117d 0x1daa4ccc5831155 0xc5c46749ad8506 0x27161f283e907d6)) (q (w 0x1d6a4efc1a9056d 0xa0c51b49e180a6 0x20240ea49f9880a 0x7a40f6814a940b) (w 0xacc11c82b69433 0x288606a82b29437 0x28c61e283bb0a25 0x125a51bc05b03c5))) (q (q (w 0x3f44c24a4782da 0x29260d482b281fb 0x2002526c4651461 0x5b424948018136) (w 0x29461dd8426949f 0x121a529c221055d 0x23341be47fb8ff6 0x105c1858418919b)) (q (w 0x10663b18158882f 0x295638581150ebd 0x295e16d82d90831 0x1a960f9849d0d49) (w 0x20d62a488350911 0x19442b288131055 0x17ce24e84530be6 0x27a252cc38d0eb5))))) (q (q (q (q (w 0x14524f4ca0908ca 0x77a52dc2210a5e 0x440ef4a5d82da 0x1062530c1e114bf) (w 0x86a531c2970536 0x1f02532c22d0bde 0x1b62533c55b0446 0x29a613885c1081e)) (q (w 0x109a091c1230dcd 0x198c2434a6b9152 0x29b600a83e68cc7 0x126424d815b0b19) (w 0x17ac0eb4a6f8922 0x29c611c82dc8bd7 0x222c1754a738386 0x10a41de8a409117))) (q (q (w 0x204c2a24a41885a 0x29de1d6851a94eb 0xeb4289823d0a35 0x29ee0d888fe94f3) (w 0x222a53ec17704c5 0x29a43af488b84e2 0xadc163822494d3 0xd1c24b4a7f8566)) (q (w 0x2a0e19383149503 0xc82542c5d90b21 0x74a0c3c2fb030e 0x7cc46c43218b42) (w 0x2a1e40481d291b3 0x2a261a3834107cd 0x2a2e3008885049d 0xd5c214837509a1)))) (q (q (q (w 0x2a360e584e689a3 0x2a3e00880130931 0x1262548c3eb07cd 0x24441584a93802e) (w 0x2a561de83ae9223 0x134a54bc1610f79 0x1ac254cc4cd06d6 0x1aea54dc04b00a6)) (q (w 0x2a6e54d8711008e 0x1aea54ec31f06fd 0xe4427a4a9f871a 0x188e1c686229543) (w 0x116254bca970ebd 0x21aa466c38d119a 0x2941eb4aa3814a 0x1c3408c86b6954b))) (q (q (w 0x14c3894aa78eea 0x24be497802c9553 0x25ea555c43908a9 0xeb42894aad814a) (w 0x2ac61c6837c955f 0x134a559c1f30ee1 0xaca55ac2ad0846 0x2a3654c84cd151a)) (q (w 0xc7c31888d10c5d 0x1dc4029870c91a3 0x144c55a8a8c956f 0x1fca55ac5830a2a) (w 0x13341a784d513ce 0x1dfa4f3c38d09a6 0x56255cc6c30412 0x8144574abb8fa2))))))))) (q (q (q (q (q (q (q (q (w 0x8141008aba915f 0x2afe38c8158957b 0x564560c1a314c1 0x68c0ac4ac38e32) (w 0x562563c779158b 0x29c1324ac98ef2 0x1a3c42f4acb82ea 0x58c2a34acd8a2a)) (q (w 0x8dc12b82a082c7 0x119424c4acf831a 0x1dec18f877295a3 0x2b56232849295a7) (w 0x77a56bc23f055d 0x126256cc191031a 0xb544c84adb862e 0x2b7e01180c295bb))) (q (q (w 0x694570c4e10999 0x68c49582b2834b 0x2b5e11b8ad695c7 0x2b960c8818d03b9) (w 0x2b9e38184050d91 0x2ba609483971049 0x2bae216897306b1 0x1d6a576c17504c9)) (q (w 0xdcc0214aef863e 0x124a578c06f00ee 0x6a42694af38936 0x2bde23b89b495eb) (w 0x28da57cc4d51185 0x68c55f8afb82d6 0x2bf402d81e095fb 0x5ac02d81dc95fb)))) (q (q (q (w 0x2a2c1724aff840e 0x3c00a81e29603 0x2c160e08abe9607 0x71c0a681531585) (w 0x2c261c68456960f 0x7cc585c49d09e1 0xf54450837a961b 0x2c3e16b8a209143)) (q (w 0x109a588c5a10c8d 0xd1c2584b1381aa 0x155e2ab8197162b 0x2c5e1a3833f1039) (w 0xc5258cc4ab0925 0x1c6458dc35712c2 0x2c76156832b08ca 0x2c74347832b0d55))) (q (q (w 0x75a58ec4650e32 0x5342584b1f90ee 0x144c29884e7136a 0xcac18a84cd0756) (w 0x119438c8b1d1532 0x144c29884e6963b 0x184a590c30f0756 0xf5431283ef07ee)) (q (w 0x19ec4658897144a 0x1cc358839109de 0x12c44ed8193073a 0xd6c1bc837109be) (w 0x2a3c0068b21062a 0x1c6438989b50936 0xc5c25987170e1e 0x70426a87210e22))))) (q (q (q (q (w 0x119458e84d31412 0x2c121fbc32b065a 0x26d454c8a090956 0x1c6419583150d56) (w 0xfdc297852d08ca 0x28962328a5a8d57 0x289455f81a71569 0x119435589b50956)) (q (w 0xc244f443f787ee 0x12c2355c5330962 0x1aac06c4a258612 0x7042638abf14b6) (w 0x20742328499031e 0x108c15846ab87ee 0x276c12386ab1412 0x8f429987190a6a))) (q (q (w 0x3662328a5b01b2 0x63c06c81a7157d 0xfdc40e84650932 0xffc346852881b3) (w 0x15242a281eb0b32 0x23a434884f110c2 0x9e412785f7110a 0x1c1c00a80c70d96)) (q (w 0x1c2c24c815b0e2e 0x91c0bc8708848f 0x85410f82370476 0xd2c11385330a2a) (w 0x1c8425886a9157e 0x1c642b1858309c2 0x12640c7849b09f2 0x133426a83f7103a)))) (q (q (q (w 0x2a12123c46501b2 0xac0d0826d04ee 0x17ec0e981d7049e 0x7d427886850b42) (w 0x1c2c54780730d62 0x85458387090446 0xd141a5853b0a2a 0x1c1c39084b10616)) (q (w 0x56c24d84b30e2e 0xfdc40e8499031e 0x71c0d6815309aa 0x91c54c84e7039a) (w 0x73623280d9099a 0x12a418a852d0899 0xfdc40e8719039a 0x36623280d91532))) (q (q (w 0x1b620e6c3450961 0x1f0a123c3f307f2 0xfde12386e307ea 0xffe3d484050dad) (w 0x1ed2226c4050d95 0x1e5a1fbc3f707fe 0x1c5229ac6d507ea 0x1b2c2c38721080a)) (q (w 0x2a406446ab8e1a 0x36438f47098042 0x64c0c781e29413 0x28ee0848a3a956b) (w 0x11d4233816d02b1 0x2c1e2178426960b 0x19ec229856909e5 0x114a58ec8cb0c9a)))))) (q (q (q (q (q (w 0x177c3144b218ad2 0x75401983550342 0x136c59086590b42 0x682590c4f309b2) (w 0x18a430985df0292 0xcc21a83550c4a 0x21bc0ea8a1308a6 0x2c8434286830b42)) (q (w 0xdf41bf82fd0632 0x1c520a4c38d163a 0x184e42c86b1025a 0x133a312c43f01f1) (w 0x83420c468386ae 0x4643af48598416 0x2c7604580ca9427 0x12ba509ca130e15))) (q (q (w 0xa3453144af88ee 0x2a9e3098aa694c7 0x2992123c24707fd 0x2b457643ff89fe) (w 0x29a616f8a6894cb 0x287a4edc8a313b5 0x4944ca4a1f87ea 0x21fe238887e932b)) (q (w 0xdfa4fcc12b13f1 0x2bb618f838f0096 0x16600285a700b1 0x169e16682c70a75) (w 0x2c863e2810f0e09 0x1a3e347853b0a29 0x162a4fbc00f13ed 0xe3c363435386a6)))) (q (q (q (w 0xe3c379458b8f4e 0xa140ac4b238d5e 0xc7c2444b258516 0x2ca618f88a0964f) (w 0x2cae3d3831f0fc1 0x1c52596c31f0de5 0xc7c3884b2f88b2 0x124c44c84b09663)) (q (w 0x2cd61c687109667 0x2cde3f0849d0fd9 0x1e62338c671094d 0x139a59cc6bf0722) (w 0x1fa259dc4cd1532 0x1f9259ec7dd093a 0x56259fc7db093a 0x6a45304b418faa))) (q (q (w 0xefe1df83e49687 0x239e0a981ab11cd 0x2b3253ac51d14e9 0x1fd42134b458446) (w 0x2d261f98714968f 0x562592c4751649 0x8740ac4b4b88ea 0x2d3e024875a969b)) (q (w 0x28822fec5c90bf9 0x12742a24b518352 0x2d560bc846896a7 0x165a510c2cb1441) (w 0x10a25abc0d1019e 0x19141ed4b5981aa 0x16c0f24b5b863e 0x2d7e5a689d096bb))))) (q (q (q (q (w 0x26e25b0c01704c5 0x2d341304b63939e 0x18625b2c01502de 0x1a4448e4b6785c2) (w 0xfa419f893e96d3 0xcfc20d493f87ca 0x85415c82ae96d7 0x2dbe196849696db)) (q (w 0xc7c1ed4b7188ce 0x44007826296e7 0x2dde0ba81e496eb 0x13325bcc1c303bd) (w 0x1ac25bdcb3b038e 0x5dc12f4b7d83ea 0x98c0b88b4c96ff 0x2b41314b8184c2))) (q (q (w 0x2e161028a5c9707 0x1c4a041c31f0105 0xfac35583f30e12 0x1c84388838d0be6) (w 0x1c6c176858705e2 0xb241638abf05be 0xb3439187150872 0x1c72355c2cb0dce)) (q (w 0x156c2ae871f01b2 0x1c262ad871e81b3 0xb3439180d90d55 0xfe404e858c8d57) (w 0x2b645a54b8784f2 0xa4c5a54b8995ae 0x5c5c04b8b8512 0x5c42498499032e)))) (q (q (q (w 0x2e3e16882b0971b 0x5625c8c6db02b1 0x2d2c3474b938f9a 0x5625cac28f0516) (w 0x5ac0ef4b978f3a 0x1e7c0b0875a9733 0x200e40184869737 0x1f02402c805090d)) (q (w 0x1b5a5cec55f08aa 0x252a5cfc0a50132 0x10407c494b82c2 0x1b3c04d875c8083) (w 0x26436e4ba1973e 0x45435f4ba382c2 0x1eec0ac4ba58222 0x2ea643c862e974f))) (q (q (w 0x23923e4c7c902b1 0x21dc1be4bab82c2 0x5843ef487783aa 0x24fc2134bad8ed6) (w 0x22025d7c3ad12e6 0x20ba1a0c341068e 0xe025d8cb0900a6 0x2ed618f8bb380a6)) (q (w 0x29ea5dbc0a504a5 0x2ee60eb81d30056 0x2a9c133880f106d 0x16c5ba87990d7e) (w 0x1c5416f817503ca 0x9cc161898c9777 0x1ea40528aad10d6 0x2ef6086804513ee))))))) (q (q (q (q (q (q (w 0x1ea431f80a5113d 0x2ef40f2815b127a 0x1d7c06a86f7021a 0x85438a80cd1776) (w 0x2eee28d8a6103ce 0xa0c13180a70db1 0x2efe18f8798977b 0x2e9a5e0c10d0e29)) (q (w 0x7840f28ae30316 0x8e615b82b30472 0x1d7c2e081611601 0x2f0e3ba81f30eea) (w 0x1e64173859d1541 0x2bfc35f812103fe 0x8541538bc30e8e 0x158c4c6849d0eea))) (q (q (w 0xae42c185850b82 0x1bdc16882d5174e 0x108c461412185ae 0x1fec1724bc393be) (w 0x1d1c0f981610ff7 0x145c22d84671786 0x1dd423e81210a2a 0x1d7c2b1898d093a)) (q (w 0xae42c185850b82 0xb92090c57b0aee 0x2f0e0f98161150e 0x13340ce81a90e8e) (w 0x1f04234855f0f7e 0x11f415c857b0242 0x16142e0875f0eea 0x13ec24341218b06)))) (q (q (q (w 0x204c49c8545178b 0x74c48d84f0978f 0x1efc5e385e50cfa 0x11f43e084690abe) (w 0x7cc2b1898d093a 0x1efa48dc5850eea 0x135425d845b099a 0x23a441c84f1090e)) (q (w 0xabc10a824f0bee 0x158c4c6849d033a 0x7cc09085830b82 0x1d7c0b085850eea) (w 0x23f628e88fc9793 0x24e42a2885d090e 0x17945e5c81310f2 0x58448d8bc903a6))) (q (q (w 0x263424e877503e6 0x16142e0875f0ac6 0x23f43e04bc98b06 0x2f1c2a2885d090e) (w 0x1dd440988791272 0x1d7c2b1898d093a 0x23f62c185850b82 0x1c543d4810d0c7d)) (q (w 0x1f0406a8a770dee 0x3340d487bf0abe 0x1ea25e3c2b1055e 0x1f0418b8881177e) (w 0x20e4244848709f6 0x1a442a4854507d6 0x85412785f7110a 0x263424e8775178e))))) (q (q (q (q (w 0x16142e0875f0ac6 0x2f243a381210b06 0x217247ec8fd0b7a 0x19ac15785fb042a) (w 0x116c23384870352 0x16143ba847d11fa 0x1d7c2b1898d093a 0x23f65e487470242)) (q (w 0x2a9c33fc67f1541 0x79c02d87990d7e 0x1dd40d4884714c2 0x2f3e1d687a8979b) (w 0x1c545dd810d155a 0x2c3c10a80450dee 0x1dd415782b303ca 0x1f0423e84670ebe))) (q (q (w 0x56c5e687bf0abe 0x4845e4874711fa 0x263424e85830b82 0xbaa5ddc5850ac6) (w 0x2a9c38a81ff12fe 0x1dd402d87990d7e 0x18dc1e987a892ff 0xfac25a8251145e)) (q (w 0x2f1c2a484f1042a 0x22143fc881311d2 0x180430286070b76 0x11f4233875f0eea) (w 0x78c0f3855f0f82 0x4845e687bf12fe 0x17042b1898d093a 0x2f243a385850b06)))) (q (q (q (w 0x2842090c8fd02b6 0x81c55343d38442 0x78c0f3812105d6 0xf4c5d3877512fe) (w 0x119c3df855f0f82 0x170447e815b179a 0x158c4c6849d0b06 0x2eec0d1847d0b0a)) (q (w 0x2f32090cbc90e8e 0x2e9a47ec1750b0a 0xf4c01b81a30322 0x25fc3e081e503c6) (w 0x23f43df84670abe 0x2ef247ec1750b0a 0x26340ba88fd04ce 0x23f62c287750ac6))) (q (q (w 0xa0c4bfc1130d49 0x29c38a86d907ee 0x1dd42c18263015a 0x48447e87470b0a) (w 0x11f42b1898d093a 0x1b641fb897e9777 0x25fe05680a70e2a 0x271c1f3832911ed)) (q (w 0x2ef635283eb048e 0x1b645de81130e29 0x1efc234866f0f76 0x25fc4a787c10abe) (w 0x23f43a38bbb04ce 0x16143ba847d093a 0x4842c18563131a 0x2b860d38ae0977b)))))) (q (q (q (q (q (w 0x1efc5de89b1174e 0x8743e084690abe 0x99c4bf8265129e 0x16143ba85831776) (w 0x127409088fd0e8e 0x25fe23e8563131a 0x119c2f28a751325 0x21340ce81a703a6)) (q (w 0x116c4024a7585aa 0x2e9c56b8a11033a 0x246c111803714ea 0x127447e874703e6) (w 0x1dd423e8563131a 0x25fc0b7815b0b0a 0x2b843df48058242 0x2d943e084690abe))) (q (q (w 0x25fc4028267006e 0x486090847d0f76 0x20165a2854f1325 0xbb41428a391729) (w 0x299c01b858911fb 0x1f0448dc55d0f7e 0x25fe09087c50ab6 0xabc15b842311dd)) (q (w 0x153c5c58517034e 0x299c01b880512fe 0x15743df855b0f82 0x18fa477c1210f8a) (w 0x4344be897f8ffa 0x33406a86f70e2a 0x1d1c15c8bc294cf 0xadc4ef82b1033a)))) (q (q (q (w 0x1dd451787a914ce 0x156c3e085870aaa 0x4843e2855d0f7e 0x29d613388ef0ebe) (w 0x48415882ed0b11 0x145c1e2885e9717 0x121a1e2c3ad145e 0x1d1c0b08bb70cce)) (q (w 0xbb4157849d0352 0xf143d48a670eea 0x2b3422d8b8b0e2a 0x156c3e08a750f86) (w 0x4843e2855d0f7e 0xf1613388ef0ebe 0x12743a38bbf1295 0x1dd405282f314c2))) (q (q (w 0x1f141568a670e2a 0x99c477875f0242 0x1b640b08b868ccf 0x6a424e829b0e8e) (w 0xbb42b782b3174e 0x4843e2855d0f7e 0x1e6242fc8ef0ebe 0x2e2e38a8a7580a6)) (q (w 0x93c2fb85e703b2 0x6740d4874702c2 0x4843e2855d0f7e 0x85413388ef0ebe) (w 0xd3c4db4bbb878a 0x1e6418f8bb50916 0x17dc43988390e2a 0x2b643a38161049e))))) (q (q (q (q (w 0x199c42f82a11776 0x23bc3af855d0f7e 0xf14110821504ce 0x4843e2855b0f82) (w 0x22145b446678f86 0x24f41f58847125e 0x1ea41d68a2f13ee 0x156c3e087c30cce)) (q (w 0x4843e2855d0f7e 0x85413388ef0ebe 0x6740e94667878a 0x17dc15c85e70566) (w 0x5840f9824f1602 0x445bc8b8890bf 0x6a411c82b3151a 0x1ea4533885f0e8e))) (q (q (w 0x161c2aa8775145e 0x99c1e282150cce 0x15743df855b0f82 0x23bc3af81210f8a) (w 0x184c0f38aa2878b 0x16c15c81df0e2a 0x8e415980450022 0x4344bf82e88473)) (q (w 0x1bdc38a81e70586 0x8e406680d514c2 0x27dc49e88468473 0x8e43d48667875a) (w 0x29d408042398352 0x43417386010b76 0x35437b87150586 0x281c2c4485f819a)))) (q (q (q (w 0x28bc534885f12e6 0x8e43a387bb075a 0x217e3e2875f0eea 0x75c1d082e304a5) (w 0x18d42d088450bf6 0x5840528053176a 0x10b41a787990e2a 0x1d7c3ba82390e8e)) (q (w 0x1efc477885f0f52 0x1f142ad87c10aba 0x7cc174492f8242 0x299e2dd8601136f) (w 0xb0c08680a501fe 0x33406a86f70e2a 0x1e62551c7750ebe 0x16f4580c89116e6))) (q (q (w 0x294497839d0206 0x217c3d48aa314ea 0x1d7c3ba82390e8e 0x1efc2ad87c111de) (w 0x2da609087c50aba 0x2edc3cc8b5b0bf1 0x24bc1ce816105c6 0x1dd411c87471546)) (q (w 0x217c3d4875f014a 0x1f042ae87bf11de 0x2da409087c50ab6 0x75c58085e485c7) (w 0x1c540528a7505c6 0x2a8c497839d02c2 0x8e43a3885f0f52 0x15743df875f0eea)))))))) (q (q (q (q (q (q (q (w 0x1f14477855b0f82 0x18ec5e742398242 0x258432f854313b6 0x116c23183610aca) (w 0x19ec24384f509e2 0x179441088131272 0x1ee43c48a7503ae 0x1f142ae855b0f82)) (q (w 0x161c3e1849d0242 0x1d7c0b087150472 0x29dc3d442e391de 0x13342a1863b055a) (w 0xd8426a85650cbe 0x13d4278845b08c6 0x204c49c867b090e 0x1ee43c485e51042))) (q (q (w 0x15743df855b0f82 0x1f0c24e81210f8a 0x29d40eb463b8b0e 0x1c5411c82e30c76) (w 0xb8e477875f02c2 0x18ee02183790d05 0x440cd83450959 0x2e9c31d806f00f2)) (q (w 0xbe416382ab0592 0x18ee06a8135003a 0x26413c888f1475 0x35437b863b0db2) (w 0x2a3231dc7c3019a 0x764243819d08b6 0x11ca42fc5e71072 0x1514129824f013e)))) (q (q (q (w 0x1ea4049893e88e7 0x4142138973014a 0xadc546802f0a22 0x16840ec819d0342) (w 0x176423184870cd6 0x9b42cc85910cc2 0x1a5c2df85f708e6 0x7bc31d8a7510be)) (q (w 0xb8c0f381eb0fde 0x1ee43dd81cf02c2 0x156c3e0847d0e62 0x4843e2855d0f7e) (w 0x12741e288ef0ebe 0x1c5411c85870f86 0xabc1778a6085c7 0x22bc53043c58352))) (q (q (w 0x1d1c0d483c50442 0x1f043dd823905c6 0x1f142ae87bf0ab6 0x44c17341218242) (w 0x2d94131423984e2 0xf1602988e485c7 0x11ce0f8804711c5 0x77a31dc191041d)) (q (w 0x145a3f7c2af04ae 0x249c46c485f8446 0x54c4a348ef84e2 0x251e4fd8796925f) (w 0x1ea43da83f7089d 0x5ac0f1444f8dae 0x29d64d1879693f7 0x1ec2551cacd13a1))))) (q (q (q (q (w 0x116c26a84b70996 0xe343cb44b7869e 0x19ec5adc4f31603 0x56c5b4c1d31042) (w 0x88c28a854f04be 0x1dcc0f987a908b6 0x1ec25bcc4b70b0e 0x116c0ce84c109a6)) (q (w 0x5845b444c1869e 0x12dc2608b790eba 0x161c3b981f30f52 0x2da63f98796896f) (w 0x19ec58084f508fe 0x74c2f4882110ea 0x161c3d4877303e6 0x1ea223fc75d02c2))) (q (q (w 0x19ec27a8797071a 0x1d740b081d31042 0x20f25bcc7b5093a 0x1edc3478527042a) (w 0x16642c2822704da 0x7cc0f781eb0ee6 0x1cbc3d5849d16f2 0x20f63da875d02c2)) (q (w 0x1ecc551c2231545 0x1c4a5bcc7b70ab6 0x149c02a4bb58236 0x10c430b40558a3e) (w 0x1a7e15e869e9777 0x20562a4881505c9 0x29825dec5630b11 0x158c5dfc1a916f6)))) (q (q (q (w 0x23a458084f49787 0x13ec1c985a8978f 0x204c474854509ea 0xfec17286050c0e) (w 0x6a42664bc98802 0x181a5e7c4d5179b 0x1ea43da849d178e 0x2f460d48b0e978f)) (q (w 0xbaa40acbc91029 0x1ea45e38bc9976a 0x2d7e4d88b5e978f 0x2f4e3d684cd034e) (w 0x1b5c5e984e116bd 0x99c452828316f2 0x1ed422d87ad178e 0x1d125e3c2df0f62))) (q (q (w 0x2f560f381f31686 0x18f25e3c7b1178e 0x147c2d4463d8726 0x15242a283fb0802) (w 0xac4658ab08a3f 0x1e5c27781a10cf6 0x133459d84d5035a 0x2de441e819d0982)) (q (w 0x2c042ef8bbf0e8a 0x156c3d984630cc2 0x1dcc2c287a90f6e 0x12743d8845b178e) (w 0x15743db44c18f6a 0x1a3241ec4c10b53 0xfec11a852905c2 0xb8617385490a8a)))))) (q (q (q (q (q (w 0x161413380371149 0x13c42ce8bc88d1b 0x182c40982e08b3b 0x2f1e53a86850cfa) (w 0x12d4346859d176a 0x158c2c287a90ee6 0x1cbc3d5849d107a 0x130422e87b30f6a)) (q (w 0x20f62ad87b28983 0x74c5ebc02b0341 0x13cc24081d709b6 0x19842ef8b0109ea) (w 0x1d1441e84f908c6 0x181c41088e9177e 0x1edc3d4845b0c02 0x12063d884c10b06))) (q (q (w 0x74c0ce89e70f2d 0x160c41e87b697b3 0x6b459d4bdb8982 0x9a4137819d0b32) (w 0x198401b875d08fe 0x2f6c27c84b708c6 0x2f24133872f0f56 0x1dcc2408bbf0e8a)) (q (w 0x13042c187a90b0e 0x1d1223fc45b0f62 0x11fc240c1f3177e 0x116c3d885870ee6) (w 0x16a223fc4c10b06 0x11fe23f84c10b06 0x10c621a84310c31 0x12de0d6819d1675)))) (q (q (q (w 0x13060e98bd703ad 0x26a25ebc0151371 0x10d45dd49a98802 0x2f6e00981e29777) (w 0x1ec42b1845b177d 0x2f7e4bb84f097bb 0x2c644594be18aca 0x133426081a702b6)) (q (w 0x1ebc22d84d509b6 0x117c33085df0f62 0xe545dd4be388fe 0x2f845f1857309e6) (w 0x116c3d5878714b6 0x11fc22f865f0f5e 0x180c35386011042 0x1ecc3a2860711d2))) (q (q (w 0xb7c5ee85890ab6 0x1d722b9c7a90ac6 0x1ecc0ae80d5148a 0x1bd42cc855b0982) (w 0xaf416182c10e8a 0x20842b982b91786 0x116c39787ab0c02 0x117c33085df0f62)) (q (w 0x28fc36b457388fe 0x1664137827f0eba 0x99c17482bd0582 0x2ed439787ab1792) (w 0x19843d787a90ae6 0x120213fc47f08be 0x9fc3d8856308b6 0x5345c6427f8aba))))) (q (q (q (q (w 0x1e5a15ec1771666 0x59c0e942c19612 0x56c18b8bd88903 0x1ebc22d84930922) (w 0x1fc22b9c7a908fe 0x2a3c42346a78366 0x221410a885d02b6 0xbac2bd8601055e)) (q (w 0x6a43ae88a5099a 0x1ebc22d87ad057a 0x160c3da82df08fe 0x9fc3db87a9176a) (w 0x205424d8572971b 0x1ed43d487ab0f0e 0x2e343a288210b06 0x15ce13f87b70f62))) (q (q (w 0x16640ad817d1665 0x20562ef85830982 0x56c11a89010925 0x24062ef84c1102a) (w 0x6c42ce89fd03a5 0x204c2b989010372 0x1cbc3d582eb0c0a 0x160c3da87af08b6)) (q (w 0x117c33087a9176a 0x1ec45c6874508fe 0x15ce410827f0f6e 0x20540d680a71701) (w 0x2294141827d0dae 0x1eac410857304ce 0x1ebc22d872f0f5a 0x19842c187b505be)))) (q (q (q (w 0x2e343a2847f08be 0x15ce13f87b70f62 0x15cc40acb010a81 0x1ea45da85830f6a) (w 0x1ec45ea827f0f6e 0x24060bc84928ae7 0x12d42ce89fd8936 0x116c3d682bd114a)) (q (w 0x160c16f847f0f5e 0x9fc3db85730f52 0x56c579859c971b 0x12fc3d981d30d1a) (w 0x116c410855f096a 0x1ea42c1847f0f5e 0x1d1413f87b70ae6 0x160c3da8815171a))) (q (q (w 0x9fc3db87a9176a 0x11fc2518946897f 0x2f1c2c187b50f52 0x12f4230865f0c42) (w 0x1eac465855f096a 0x1ea45da87b50e5e 0x1d1415e88a50ae6 0x11fc3d784bf03e6)) (q (w 0x160c16f87ad08b6 0xb82230c27f0f6e 0x1804348855f13fa 0x1d1415e88a508c2) (w 0x2ed42b984bf03e6 0x116c39787ad0f56 0x1ea416f847f0f5e 0x9fc3db85830f6a))))))) (q (q (q (q (q (w 0x147c1c984f684ff 0x124c55a8b32857b 0xaf426c851e85c3 0x9dc1368598857b) (w 0x9de5b0849884db 0x754230caa90f2d 0x2ccc0a68b3b033a 0x1d142c3847f0f5e)) (q (w 0x1dcc22d8585177e 0x20410d44b584fe 0x13041278253028e 0x2a8c3ae84b502b6) (w 0x2084442855b0f66 0x17c42ef87b70b0e 0x1d1423f845f0cc2 0x116c2c287b1177e))) (q (q (w 0xaf20a3c27f0ee6 0x51c33d869112ee 0x1ebc22d87ab0f0e 0x16143db87a908fe) (w 0x9fc3b985870f6a 0xaf62c285a8828f 0x74a25fc27f0ee6 0x1d740ad826d096e)) (q (w 0x156c3d98aa3096a 0x1edc39787ab1042 0x19840a385870f6a 0x2efc3a2847f08be) (w 0x116c2c284bf0f62 0x9b225ac27f0ee6 0x126c3ae84f109b6 0x1cbc3d5849304ee)))) (q (q (q (w 0x1edc23f87af08b6 0x99c2c387b50b0a 0x74c25b84c089b3 0x13c424d89fe896f) (w 0x2a8c3ae826d09b6 0x19ec26c855b0f66 0x117c0a38661096a 0x116c39787ab097e)) (q (w 0x16143db847f0f5e 0x9fc3b985870f6a 0x118623081d6828f 0x124c599819704ed) (w 0x18f4525879684ef 0x126c2a2869711d2 0x56c24c8493062e 0x89c3478215049e))) (q (q (w 0x7bc0f5859900aa 0x2a8c3a286270eba 0x1ecc5df865f0cc2 0x15742ad87b108be) (w 0x1ebc22d872f0f56 0x16143db87a908fe 0x9fc3b985870f6a 0x1564658885028e)) (q (w 0x1d143ae81eb04d9 0x1ecc5df8aa30cc2 0x117e2ad87b108be 0x1cbc3d580550aba) (w 0x16143db847f08b6 0x9fc3b985870f6a 0x18f428f4055828e 0x116c3d5878712ee))))) (q (q (q (w 0x1edc3d4847f0f5e 0x1dcc2c387b50b0a 0x154348867b04fe 0x1dcc2c287b70aba) (w 0x1eac22f405584fe 0x1edc23f845b0e5e 0x1dcc2c387b50b0a 0x15740a3805504fe)) (q (w 0x9fc3b985850f6e 0x51e2c18bbe80ab 0x51c13fc55d0f61 0x2ad222fc5830f6e) (w 0x5dc24c8b330026 0x117c5de447f90ca 0x98c05386d6896b 0x121c133828302b6))) (q (q (w 0x19ec30587f905d6 0x1545e784f10d0a 0x1ea45da87b5093a 0x12fe22f847f0f5e) (w 0x264c5e4851d102d 0x1ec42af87b30d1a 0x12d43db87a9097e 0x1ed423f87af093a)) (w 0x25ac77308be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(22,1425454),(27,16308961463),(32,544755279439118145865691332752),(39,118211594469399),(42,14362107990),(44,193138595101796551330933891082),(48,1026931779137937562),(65,465561775529117575319551556915063255744546),(75,76473708738656327737770163),(108,15503171614),(115,121508115734677),(126,1967611635298214628990811881299983),(144,843872),(145,702614870398582801),(163,136904970092719),(164,2535563673064485448080016904937486),(165,14905419600110310195234),(177,36574286124867380446691360),(178,1324114368627277863),(179,1324114369164148775),(195,30226318708691662164000839),(208,1342130966025822218),(210,1139539913509036205),(230,136355079921832),(269,1378164161628233746),(280,931043344219167655751412547668),(284,11806208974138932191257),(290,14832607381),(291,117657945710681),(310,123617129618052973334986786),(315,1117019716348993702),(319,128657222770774),(350,117660697059414),(352,12987471651544270290976),(368,9150625516330419536014),(369,1026921882392559766),(386,53199119357155448965939336),(387,14794739153262386675778),(397,134156727763125),(400,1950085030084952102),(401,1468229558850879559),(402,1468229559387750471),(414,127007620407462),(416,133606300901577),(422,65289669010057027776749704),(424,1117027414004367539),(425,117571983916580067761995794),(426,1486246156249423882),(434,118211593429015),(438,111611974123661),(460,2028478670243140771177216585777168),(464,10551929453568162258958),(466,1522279351851835410),(474,1026942225639629000),(479,1103500670391722134),(482,23878056036510077672480790),(484,116560246309013),(486,2941263),(489,139104530219189),(496,127006881923177),(507,136353804386393),(511,222109200965650),(521,136905506832565),(523,136354006220952),(524,819754099772031030),(528,1121529913046376658),(536,123315045737123898500644930),(541,307039356319737415769300418588),(543,125359158263965),(547,1139536064882999453),(548,2744641),(550,684613670324084766),(551,614082942625095550971297529888),(559,1121520566391922774),(560,11142797238123048067110),(561,194621209395299),(563,15705358563),(564,16242229475),(565,16242262243),(566,136355885244595),(569,19647110815760756311769105),(575,1117019716348993711),(576,747804643539490373091471999016),(595,13282196222757367775272),(598,136355080093896),(599,128108541313191),(600,136355079848104),(602,68312204879481841572823088),(603,6126025588737216177983984385777702),(608,91284894117780385517895718),(610,1135036313881903306),(616,1058470171004715162),(622,2515288693821595292415957181939756),(626,130307833036972),(627,138554371571884),(658,129207381934285),(660,13724936101522781667380),(666,963853889651286094),(667,1135043461982863540),(668,1117027414004367540),(669,1135043461982617780),(672,124523823969265791388745760),(683,15638143161),(688,213863334035562),(695,129205569691802),(703,136355885326525),(709,1134986279256858705),(710,36573843362457421347078166),(711,1769950939722170378),(712,14315123789751604543522),(713,282280554021248159845097685010),(714,1823994135250616330),(715,1842008533760098314),(716,15089887040847405711394),(717,64680778336666088972140558),(719,3514655),(720,3547439),(721,91582698169463164836765710),(723,1117027411990945981),(725,3481873),(726,3514641),(727,3350805),(728,3449113),(729,3514649),(730,3547417),(732,3416349),(733,3383583),(736,1116998272918749241),(737,106114818744474),(738,14499591230488700059682),(739,14647165183078376472610),(740,14794739135668052885538),(741,14499591248083033849922),(742,217711624732778),(743,133606032556210),(744,3186983),(747,3350823),(748,3186987),(751,3350827),(752,10551974489564368805902),(755,3481903),(757,3837283081693209870350),(761,37783396438947093528903760),(762,2548015),(765,3547447),(766,11695686131284848214050),(767,3579064710499651502097),(773,3547457),(774,136354006221005),(775,1117020815256895700),(776,224308694499434),(777,9664208929),(778,3187015),(779,14942313105852063088706),(780,15052993570294320398402),(781,3252579),(783,3252551),(785,3984965147614729855008),(786,68916151262428048192077964),(789,2908499),(790,29319845686869884500394006),(792,12322888965331752706122),(793,11437373169657520209951),(795,1612355193965133894),(797,864792845160399020),(798,1657393389329195085),(799,10551929453568162258970),(800,824256049930616982),(802,3514711),(804,8670996656319238914201),(805,100617260548239),(807,12987052816778589241376),(810,500916249595990120877827675837286534676546),(811,128654807253146),(813,176478864670768),(814,3984857043629607616544),(817,1661885444017373222),(818,134704604553426),(819,133606435119279),(823,139103993348301),(824,2434149150677748454006948261855266),(828,1382641371768307722),(831,31434986188308769977663505),(832,133605831188693),(833,129758144340138),(835,3416435),(839,9298276039463032750258),(841,1896081971361808440),(842,24181431311140196295327758),(846,23879015370781403396653070),(847,123617277192009961460531234),(848,233653469315120),(849,1441249191900184608),(850,36573806468974221797482528),(851,13429788191944845393963),(852,9150625517433354133702),(853,12953559070),(857,133606166421654),(870,36574286156395326617550880),(900,16241369118),(914,194070782279728),(929,16926990841650492131713038),(932,3837359664877174784017),(933,14765211723),(934,3837359664879322398752),(935,136355079987377),(937,128657626071194),(996,1035926881885814886),(1015,6936809038262981484714),(1016,13429788191944845393964),(1017,1504255607157899334),(1018,125359158403281),(1019,11142049619144025038865),(1020,3383655),(1021,257522661627068779292225044518),(1022,2629919),(1023,1445673074652561430),(1024,26599578080260235488075790),(1025,1364647868610920486),(1026,1135040711928258743),(1027,136354877743200),(1028,2629935),(1029,1022413884181799054),(1030,2941215),(1031,1292568830941724704),(1032,139103053430938),(1033,3449209),(1034,1020127274367051691462654033952),(1035,1445722008624889912),(1036,3088753),(1037,1117012018828288152),(1038,1094503917638443206),(1039,1026940026482163865),(1040,3383599),(1041,262473513392650549699564290058),(1042,36573806509514864780902425),(1043,36574286124865180886564896),(1044,12986944725439260139551),(1045,1693419988130259032),(1046,2892063),(1047,1589788262728384526),(1048,12617924765),(1049,2892087),(1050,36573843430029008950460454),(1051,10551893412126692425745),(1052,3481959),(1053,3088695),(1054,133055269281878),(1055,9150625517433353994438),(1056,1026940026280878283),(1057,3023183),(1058,3547423),(1059,129204361674894),(1060,2515288693821595256373964144181282),(1061,11142297321521979711530),(1062,133603280740522),(1063,1441187618644942880),(1064,2482463),(1065,129204092256286),(1066,127008090284185),(1067,1040440377856114857),(1068,7121262966551994310710),(1069,127558852591791),(1070,11437526296992653131814),(1071,134156727763127),(1072,1657391190573965353),(1073,1364608281359892494),(1075,1139547611231568050),(1076,1445673074652528654),(1077,19647258394216945615552526),(1078,103914385932352),(1079,3514721),(1080,2892097),(1081,3481935),(1082,3514703),(1083,24181431311148993462222862),(1084,3449143),(1085,1292586425543950368),(1086,10884029409635961733186),(1087,309517956149306867213540851746),(1088,133605160050886),(1089,1445681871819423758),(1090,3383607),(1091,36574286084320138514333728),(1092,2629943),(1093,19647073926779507122053142),(1094,2810167),(1095,1292563883072208918),(1096,3449175),(1097,2810143),(1098,26599578080260235488083990),(1099,3383639),(1100,127008761258150),(1101,2547999),(1102,247613398103517356855681761290),(1103,1292563332980850710),(1104,26599578134329822517215302),(1105,16309330130),(1106,9150548936445525671993),(1107,1040432131183337622),(1108,139103523545288),(1109,1117010367546597430),(1110,2892119),(1111,1026926829993599151),(1112,9298028306845622304814),(1113,963869287847886934),(1114,14315123807345938333762),(1115,1135006073687965820),(1116,16309330098),(1117,139101174382746),(1118,2892079),(1119,29319845722916825407553568),(1120,129204428857510),(1121,129758144315567),(1122,1139547611231699122),(1123,1094504467595583658),(1124,19647258394225192422604814),(1125,3383631),(1126,3579064710502537232398),(1127,29319698112943135964528654),(1128,31435871776156540622946342),(1129,2744607),(1130,24181431293125797785845777),(1131,2941271),(1132,11806208971389616259097),(1133,1044962120432017583),(1134,1040432130981970062),(1135,138550747488286),(1136,1612355193964904486),(1137,19647110820264355939139598),(1138,14508844000472858901004302),(1139,1053948427959181486),(1140,3481969),(1141,233653200879664),(1142,127008090284182),(1143,19647073935791654179119126),(1144,1116994424628682904),(1145,10335445067),(1146,972895731307823254),(1147,1026938926702100680),(1148,12416622746),(1149,1400645325454360590),(1150,76171292811793488569360562),(1151,247607957051759260403119570954),(1152,127558852821167),(1153,13872496542212319518776),(1154,13872496542762679066649),(1155,11946639421),(1156,9150639008432972570679),(1157,19647258394225192691040270),(1158,11806717932574542856224),(1159,1116976274834137143),(1160,1139539360531988634),(1161,13872496542762075086873),(1162,13208332681418425950255),(1163,134706416500947),(1164,129207784259693),(1165,9298276039460146618464),(1166,1693419987257720888),(1167,184175177629744),(1168,864757652734271518),(1169,1139536064144818376),(1170,1117027414004408500),(1171,1445686270402904086),(1172,19647258430258388293386262),(1173,103915594293390),(1174,788222854663643278),(1175,1116998273120706712),(1176,1693488158186602552),(1177,133053592027315),(1178,9150449786876590481433),(1179,133605092835482),(1180,3449191),(1181,118211594215574),(1182,14430126247),(1183,8412710711340798935190),(1184,864790646137094288),(1185,15906717899),(1186,7084297404314104045593),(1187,827042481592598499952119332936),(1188,13872496542762007986201),(1189,31435871654542306642878486),(1190,1693488158186733624),(1191,133602945056918),(1192,133602945089690),(1193,106114483306650),(1194,819708462857895969),(1195,3023201),(1196,133605160050838),(1197,139103993176218),(1198,1026938926232289433),(1199,2914918847612801204241),(1200,133605831123098),(1201,12986944727638752886809),(1202,118211594494102),(1203,1400655221998616608),(1204,29319661219450040407744537),(1205,1292581477406097430),(1206,26599578134303431016529942),(1207,8929278094948869767372),(1208,29319845722928921377816598),(1209,14094540954),(1210,10551929440923711389721),(1211,15503999081),(1212,128657626120396),(1213,16926990841650492131688462),(1214,11806479192865420607517),(1215,11843201538727830872090),(1216,29319845722928921511723030),(1217,133053122166938),(1218,29319698144468883111936022),(1219,1292586425275514912),(1220,29319698112917294823981070),(1221,37782510927659966457446429),(1222,8322482272),(1223,118761685852310),(1224,1089974476131958954),(1225,134156727894199),(1226,4612122915974116933661),(1227,3984965147614125834310),(1228,1139528365683449910),(1229,29319698112943136233275424),(1230,11409768509),(1231,1292563883072307222),(1232,29319698112917294823981078),(1233,1657384043480358991),(1234,26599578080272879938953242),(1235,3579064710502537543712),(1236,12987052816778052313120),(1237,11437508310082001494038),(1238,9150404751430072582169),(1239,824251651682672790),(1240,12282306713),(1241,6789122479188201341073),(1242,15571149026),(1243,1441187618913378336),(1244,133603012305062),(1245,26599578134303431016529945),(1246,3984965150913935835206),(1247,36573991003987097997140038),(1248,207265190445136),(1249,1135036313882042570),(1250,532377691032703401500782886926),(1251,14497276114),(1252,127008023134358),(1253,1657384043010449456),(1254,73752592536779443454320793),(1255,101167352135847),(1256,12349530290),(1257,15906521293),(1258,55497419007051623021921723318199173186),(1259,136901480038553),(1260,1044962122311065769),(1261,9298276039463033012434),(1262,136904701657257),(1263,129204563075226),(1264,819684822149750799),(1265,29319845686895725909377038),(1266,454634856505789179925252620882860688588866),(1267,71032730596346049000423472),(1268,9298253517067185127626),(1269,118761685827607),(1270,86446313615642172389064735),(1271,14765604891),(1272,14764630091),(1273,10552235715936553009183),(1274,3837283091039662768160),(1275,14430126223),(1276,4464548965583463874585),(1277,96768768680078),(1280,827042477460455760500823244872),(1281,1441249191900151840),(1282,1445681871819456526),(1283,1121521666105204940),(1284,129208119345182),(1285,127008090284215),(1286,1139544311555875029),(1287,1044962121573015718),(1288,1139544311555596466),(1289,100059182276625),(1290,1121521666105114777),(1291,103375628089503363965288518),(1292,122105197422654854925770786),(1293,12148097178),(1294,1089992070465749194),(1295,3579060207452397232153),(1296,12953403549),(1297,118211594469529),(1298,136355079889064),(1299,62871706699349633019265160),(1300,127008023134391),(1301,75263602025646816876478609),(1302,118761685434439),(1303,16309223639),(1304,133605831155925),(1305,133606435258599),(1306,1445708812874612768),(1307,96768768655505),(1308,1094503914685259949),(1309,10551785325185745502233),(1310,127005942538390),(1311,127005942538393),(1312,1026935627563204762),(1313,13556752411),(1314,133603280740506),(1315,1044962120431952041),(1316,129205234163866),(1318,1094503917571219669),(1319,1044962122311000233),(1320,120960843423898),(1321,133603280724138),(1322,100059182276633),(1323,7121294492848293650486),(1324,100062068351030),(1325,136905506963637),(1326,1040428282691272873),(1327,96768768688271),(1328,11812593834),(1329,869296444452053046),(1330,118209782366383),(1331,1292568831210151968),(1332,8006855301971831169081),(1333,1139536064144801946),(1334,118761685827751),(1335,571996609764109550677930729494),(1336,9298023808193931870364),(1337,9298023808193931911324),(1338,13577767467951095291990),(1339,133605831139506),(1340,133605831139509),(1341,2028404386888390116774549011972106),(1342,1040432681274695830),(1343,1089977224910946458),(1344,1040450824424702118),(1345,8523422700980582056135),(1346,11031603344631304355874),(1347,1445681871819456550),(1348,128107534688406),(1349,1445686270402904102),(1350,1135036313881624730),(1351,15503999119),(1352,118210788769881),(1353,127008760971415),(1354,133055739773139),(1355,1035927976296177703),(1356,129207784546474),(1357,9664061455),(1358,12322888959833724805134),(1359,79171347423248),(1360,1657381842778980369),(1361,1135043461848514743),(1362,12617969311018801094687),(1363,12886081569),(1364,963817604559265807),(1365,12987070831177165439005),(1366,26296202859679909463449614),(1367,134156727894231),(1368,1504255607157899278),(1369,105558351159343),(1370,128104850071694),(1371,105557411618831),(1372,8929021365024385925136),(1373,1089970077414260850),(1374,8929093425371431690354),(1375,98967590600734),(1376,11812593837),(1377,810744701695361054),(1378,1026919682832425128),(1379,7084360468456138932288),(1380,864790096045736000),(1381,100617260753049),(1382,9298276039463032791218),(1383,1116998273120755879),(1384,1094503917571063974),(1385,8486466149785069477952),(1386,1094503917638443174),(1387,12416622762),(1388,101716571013289),(1389,127008760971335),(1390,9335142472474495918250),(1391,7969898751338826875028),(1392,139103993348269),(1393,96218878525582),(1394,833262149740863630),(1395,9150287705671201398812),(1396,4464575989929402900497),(1397,15705194650),(1398,100949106403997718168330257),(1399,819711762869313590),(1400,53199082463666751791022216),(1402,129207784521903),(1403,15504023778),(1404,129206173687917),(1405,96768768680081),(1406,810744701695172638),(1407,96218677321873),(1408,117654254436433),(1409,11812593815),(1410,8634098642579275219111),(1411,14094123101),(1412,1585320401323024416),(1413,1657391190574424112),(1414,13577348633185682464815),(1415,16979935389),(1416,2810159),(1417,14765670557),(1418,136355079987368),(1419,1094503917571219657),(1420,1121523315976249510),(1421,73450914538248339331809434),(1422,65288783476248604570755208),(1423,1508732266602610702),(1424,1134992876326101023),(1425,702640713217220636),(1426,1022423230701822124),(1427,13208337187767973437478),(1428,31133086873891927057096778),(1429,1135033558256771143),(1430,702618172557680668),(1431,1585315452715008030),(1432,56630687883294),(1433,1117019716348870822),(1434,6510223390),(1435,1135043460975263849),(1436,9664462929),(1437,1135036313881641130),(1438,1117025763930816617),(1439,1117021365884239977),(1440,1116991675178483832),(1441,15772025007),(1442,9298276039463032791223),(1443,1026940026146660506),(1444,66526426882078),(1445,124806650757288),(1446,1026921332368310440),(1447,819684821075894287),(1448,129205234163869),(1449,1693419988130259000),(1450,133056142106791),(1451,15089733908563597959195),(1452,14765605021),(1453,13577767467950625439792),(1454,96218677297297),(1455,1026921882392559769),(1456,109413756493990),(1457,133603012305074),(1458,1026921882392559783),(1459,2028448957264014187378789700739106),(1460,12323388864890323681350),(1461,1117012018828206232),(1462,11409006643),(1463,127558852731046),(1464,1053969871388991654),(1465,12618036865013211848726),(1466,12349530255),(1467,100617059385486),(1468,9298276030116378632278),(1469,1135036313881682090),(1470,79168125919262),(1471,1040432681274720431),(1472,8523422683936205406358),(1473,118209849516198),(1474,1040437628540108969),(1475,4464580488031405129753),(1476,1022418831984132266),(1477,6442835983),(1479,139100369076378),(1480,810742502202212376),(1481,1053941280395296874),(1482,623995229164649726271867469996),(1483,98967590600782),(1484,96768768688297),(1485,1035927975088218151),(1486,12987597757831394820128),(1487,963853886832238615),(1488,963870386016215063),(1489,69518842685763405895426071),(1490,79167052046361),(1491,98967590600800),(1492,2744631),(1493,255032272593907155633241767950),(1494,9150620988537844391975),(1495,1094500068206264470),(1496,29319845682374531277381654),(1497,12322780866295170981919),(1498,963823652343128097),(1499,11437373169657520111647),(1500,411077715929231053555777641852316439298066),(1501,122408351372412926619615298),(1503,138554237534383),(1504,52780920479773),(1506,13208395741161340067878),(1508,96721961212530328882053168),(1509,8539496118570289373311757392994342),(1510,129758144512175),(1512,139103992930461),(1513,584378731273494042020727169110),(1514,1058463565948133425),(1515,133603012305047),(1517,109413219557542),(1519,1657451671632838704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569751,get4 s2569751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c24e89010f5d 0x181c4748b0109ea 0x22943d48bb505d6 0x1dcc25a845f0f6a) (w 0x1ecc402803688bf 0x2a3225ac5630ab6 0x1b5a25fc56301aa 0x1366133828317a6)) (q (w 0x21bc5ad85690581 0xb06303860911d2 0x136e3d48bb505d2 0x58445989dd0f5d) (w 0x69c3d981d314b6 0x208425f855b033a 0x2d6a25fc75d0e8a 0x1ea425f867b0ad6))) (q (q (w 0x1ec426d82c30dea 0x117c3b984b50b12 0x1bd225ac55d0ac6 0xb0c15984bf81aa) (w 0x120c3d744db8572 0xe343f9827709ea 0xd3c0e9879702b6 0x208426684cb033a)) (q (w 0x1d143d485831196 0x13de26a8b5a84ef 0x147e24c831716d1 0x74c0ad81610f5e) (w 0x1334265819d069e 0x13dc46588210f52 0x2f2227bc60711d2 0x9dc342860b09b2)))) (q (q (q (w 0x9de2c187b50f52 0x1b5a26ccb5b0f51 0x2f24133828316be 0x138426c86850c16) (w 0x1ea43d6827709aa 0x2f2213bc5830f6a 0x9dc3ae88a509ee 0x1ea422f87450ee6)) (q (w 0x9de25a87b70b06 0x1ed43d48bb51029 0x1dcc13b84d98b06 0x9de3d884b50f6e) (w 0x3fc0ad8093129d 0x3340ce871303a6 0x88c2bb82b1055e 0x16ec2af87b31326))) (q (q (w 0x174424044f79042 0x2ed427b456b8b22 0x147a27bc7a90e8a 0x12e425d81d302b6) (w 0x181c474874516b6 0x121a28fc7a91792 0x15ce3d7849d02c2 0x13dc3ae88a50a3e)) (q (w 0x15441088cb0ff2 0x1ed422f87450ee6 0x9dc25a87b70b06 0x1dcc25a87b709b2) (w 0x70c5c4803684ef 0x156c3d9884d14c2 0xaba22fc7b70352 0x15ec2708193169a))))) (q (q (q (q (w 0xd3c18b88c311b6 0x1e5c1c68ab106fe 0x5dc46e81df008a 0x12d60d487a90f5a) (w 0xb540ad8b891371 0x11a424e884d090e 0x1ed40d484b50f5e 0x232c02a845f0b06)) (q (w 0x117e3a287b10ff2 0x23a4279856908ad 0x12d6304886f0c0e 0x2c0425a84db05d1) (w 0x1edc0d487a9176a 0xd3c4a344db8ee6 0x135445a88c30c2a 0x115c21b84330946))) (q (q (w 0x2c0437a84f509e6 0x1e1c234847d17a2 0x1ea42c187b50f56 0x61e1c6818689ef) (w 0x13d41db84010726 0x127431b85450a92 0x21bc27b84650f5e 0x181c304881311d2)) (q (w 0x22945da82eb0c0a 0x136c2c187a90f6a 0x1543d5874508be 0x1fe446582770ee6) (w 0x12fc483445f8f62 0x2ed416044bf8586 0x99c01b42c18f52 0x12fc16082e509b7)))) (q (q (q (w 0x1edc2ad87b30446 0x12fe23285728583 0x11943d7816108c1 0xb043ae855b0f66) (w 0x208413b87730f6e 0x19d435384808583 0xd8c30c86170bae 0x115c25284a307f6)) (q (w 0x21bc27a84f308b2 0x1186303860911d2 0xbac27bc267147d 0x11f4580844f08c2) (w 0x158c3d5878708d2 0x92c5da85830f6a 0x29c1fb44618f52 0x253c4dc82670d4a))) (q (q (w 0x1ebc24e848702b6 0x1545da846108ca 0x1ea43d887f91042 0x1e5a230c5830f6a) (w 0x22d430a832513aa 0x115c25183fb06c6 0x1e1c27a84f308b2 0x2ed423e88cb0f56)) (q (w 0x1824474886f1602 0x1ea42348bc90c0e 0x229425f85830f6a 0x160c3da84610eba) (w 0x1dcc02a845f0582 0xb063d887f904ee 0xb0222fca010f2d 0x2c0422744618aba)))))) (q (q (q (q (q (w 0x11ac0bb894f014e 0x2ed42c1827708ce 0x1202227c7a90ee6 0x129425183fb10fa) (w 0x13d422c84d70976 0x1824474886f09e6 0x136c5e444818c0e 0x11f43d587870902)) (q (w 0x1ea45da87b508ce 0x2c04259846b0496 0x12cc410844f0e8a 0x1dcc160858304ee) (w 0x113e23087b70f52 0xfec45a861508bd 0x116426b84b90946 0x1eac3c384f309ea))) (q (q (w 0x2c04259846708fa 0x21bc2c187b50f52 0xbac303860911d2 0x1ea45da844f114a) (w 0x1dcc23087b70b06 0x9de13b82c11196 0x2c04279857108ad 0x1edc3d48bb505d2)) (q (w 0x19ec32686010ee6 0x9dc3b984d904ee 0xb060f38b4284ef 0x1ec43b98bd504ed) (w 0x117e1b184dc889f 0x1ecc1e98afb1165 0x1edc53081a30abe 0x7cc3a281e70aba)))) (q (q (q (w 0x1dcc13b81ff0d7a 0x5e451b4461889e 0x79c23084670903 0x7fc35e81f30e8a) (w 0x113c259877304ee 0x15745df87b084ef 0x113e13b85850f6e 0x16143db84651079)) (q (w 0x1edc13f844f04ee 0x22ca230c2770b0a 0x81410082af0442 0x121c0ad81df05de) (w 0x2c0427a867b0ff2 0x119c234849d0352 0x15422784610f5e 0x9dc2c387b50f52))) (q (q (w 0x16143db827f0582 0xfec43f427f84ee 0x1ea45548ab0889f 0x168455481d488c3) (w 0x13d459d8685033a 0x124c599849b029a 0x9fc3a285870b0a 0x1ea43cb838d08ca)) (q (w 0x2aa443b44a584ee 0x132c266834f033a 0x1ea41c6827f0e8a 0x279c30f8324897f) (w 0x12c40ce85db0662 0x26d40e984b7031e 0x135427986850b42 0x1d14252815b097e))))) (q (q (q (q (w 0x161c23e84b304fe 0x1e5c1c684650b0a 0x166a252c2770f52 0x1c4c1238b9f00a6) (w 0xa9c17c8107026a 0x65c18b868f1676 0x2ccc24c814f029a 0x2a8c3ae87b50926)) (q (w 0x1ea43cb838d0b0e 0x119425281f50d7a 0x16143db855b0f66 0x91e13f874504ee) (w 0x89c198844f0a85 0x18bc459883f1026 0x69c23081730032 0x159426584cd069e))) (q (q (w 0x1eb43c384d509d2 0x161c3da87a90e5e 0x156c3d984650f2e 0xcc60f785850f6e) (w 0x27a4465834f08c1 0x12c44d183090cf6 0xcc4519849b031e 0x1ecc3cb84a5048e)) (q (w 0x1edc3d485870ab6 0x9fc3a282770b0a 0x91e1a78ab0831f 0xfec200826d0c31) (w 0x15a42b285f30a8a 0x18f427a84ef03d6 0x121c3fc867b0d22 0x2de43ae8b0102c2)))) (q (q (q (w 0x15439787ab0f0e 0x1d142c287b70f52 0x1ed43d7849d04fe 0x1d72198c2770b0e) (w 0x56c0b082671372 0x1fe440984870a8a 0xe3427a867b0cfa 0x127402a85650f2e)) (q (w 0x26e2227c4690f5e 0x5843ae822311fa 0x13c2230c58502b6 0x113e3d7849d089e) (w 0xb2c37a810f0e25 0x1514083826705f2 0x13ac2b4856508ae 0x161c3da849d0f52))) (q (q (w 0x113c53a85850f6e 0x1fe4437867b0d22 0x11a423084870cd2 0x63c3d7849d0662) (w 0x16143db87a900aa 0x1d1413b85870f6a 0xaf413b418f84fe 0x63c0f384a4857b)) (q (w 0x156c3d982bd0f62 0x129613b85850f6e 0x12742308663089d 0x1ecc25287af0662) (w 0x1ec40c781e70ab6 0x1edc3d48055057a 0x9dc2c387b50b0a 0x78a02ac27f0e8a))))))) (q (q (q (q (q (q (w 0x2c620c7cb7502ea 0x7fc550427782da 0xaf60ad81dc84ff 0x2d9a198c027087d) (w 0x179c0ec444f8726 0x1296026859488c3 0x75225bcba10e25 0x2b3413044bf90a2)) (q (w 0x6ec0e384ce89af 0x136e5818a7c89b3 0x284226ec19713b1 0xedc29444e9843e) (w 0x1bb21dbc5450a92 0x19e410d44eb84e6 0x14a61c787a48a3f 0x1e922b2c82f08b1))) (q (q (w 0xc5c24b45738092 0x115c1f985288af7 0x6f416e452988aa 0x34a2cdc2b1056e) (w 0x1e92002c0050b6e 0x21440ec40d380a6 0x156c380459d8206 0x16de1ce885e8b53)) (q (w 0xf6a2f8c0530f4d 0xb230fc2fb05fe 0x56c0e8862183c6 0x147a0e8c1e7008a) (w 0x1e8228fc13f010a 0x267c31f46278092 0x17f4162463d814a 0x138e27184ce858b)))) (q (q (q (w 0x1f8a2fec2691431 0x1bca331c55d0ab6 0x119437f46758586 0x1a3618f89148cf3) (w 0x211a353c1a916b9 0xe244c246bd82b6 0x138a36bc31907e2 0xfcc362472f834e)) (q (w 0x193a294c52908aa 0x193a3a2c7031646 0x1d1421c87ed0b16 0xe5c54f45298a52) (w 0x1d762ae87be8e8b 0x942255c4ab092d 0x72c53847a99066 0x1eae2ae876c8397))) (q (q (w 0x1eb60d1820303c1 0x1b3a40ac9e10e15 0x1b42417c90f135a 0x1b2a41ec90f126a) (w 0x21461e78ba1013a 0x26c432c0530205 0x21fe0b9889890fb 0xa0413e82bf0295)) (q (w 0xa060f9884f05d2 0xf82116c22d0a3d 0x228c3e843e1862e 0x1e842af87a29147) (w 0xaba47ec38d114b 0x9cc35a49018356 0x1a842df49358d8a 0x131e26389428d43))))) (q (q (q (q (w 0x1f324a1c1f31395 0x255c58449478abe 0x255c4d149ad9286 0x7cc55b49579612) (w 0xe343928b089397 0x2c24438884e8e4b 0x277626a86a093b3 0x278621b84330c31)) (q (w 0x279e0ec85f510b9 0x27a60b08b1f1539 0x2bb24fec7fd12f9 0x99c13149ff9196) (w 0x28060eb82eb02b6 0xbac444c889176d 0x940374a198236 0xc860f983209467))) (q (q (w 0x3122fec5fd05cd 0x23ec12a40c58116 0x292e2af871e91f7 0x119a53ac37700e1) (w 0x5845934a9f82f6 0x9cc1f985489553 0x2c0618f848a95e7 0x2afa58cc2210561)) (q (w 0x2c2258fc2d3059e 0x13ac3814b2790e2 0x1d6c13987a489d7 0x10641398b4096b7) (w 0xa6414e8abe8833 0xabc10a825496bb 0xe7e1cf889c96bf 0x56244ec10f0ddd)))) (q (q (q (w 0x157c3d84b678376 0x14c3d04b698f66 0x2e362af87e696f3 0x1f925cfc2cb0dfd) (w 0x1aba5dac7db16a6 0x2df25dec10f0232 0x168442281d70202 0x2f0e590872296fb)) (q (w 0x2f1e38e855d0e45 0x2f260a781530421 0x48e5de81230d61 0x11825dec0530e45) (w 0x257a230c5bf02c2 0x46435d4bcf869e 0x42c37b4bd38e22 0x46c08a86d097ab))) (q (q (w 0x46c09586ca97b3 0x1ab41058b9097bb 0x1b225f0c119022a 0x1b9a5f1c115021e) (w 0x2f8e5f186cb023e 0x2f9643e838d130d 0x2f9e36a84050f49 0x1dea525ca4b0e39)) (q (w 0x10143f64be9893a 0x10e43d34beb8dca 0xfd43db4bed8de6 0x4a43654bef8dca) (w 0x4543564bf18232 0x2aea5f8cbf10d62 0x82c17c4bf38ab6 0x2aea5fbc13317eb)))))) (q (q (q (q (q (w 0x2f943d34bf985b2 0x1d142b24bfb822a 0x2f943d14bfd9536 0x20025ffc3f5022a) (w 0x4545f24c01863e 0x11945514c0387ea 0x301e1648a38980b 0xdc6018285172e)) (q (w 0x300c5f287a09807 0xfd408a8bfb0aba 0x300e007894e97cb 0x30025ffc55b17fd) (w 0x2ffc5fd4c0180a6 0x2e343f54bfb87ea 0x2f945fd4b8d8cc6 0x14444e14be58b0a))) (q (q (w 0xda5ffc429085a 0x16145fd8be50516 0x24ee49d826297cb 0x2fda518ca3113b5) (w 0x123c1f44bf785b6 0x2e561428b94891f 0x2fee1118c07006e 0x119c359c0ad0d65)) (q (w 0x239c02a85870d1e 0x2f940e7822317f6 0x2fce5f988b691cf 0x2fee3d1838f0d85) (w 0x115422c838d17d9 0x301e02988cc97db 0x1e8c604c55b0f4d 0x30362ad87e89817)))) (q (q (q (w 0xe342b24c0f8fda 0x1e5c608c0530acb 0x23b42ab84949827 0x30561588257065a) (w 0x124260bc55b116d 0x11ac60a4c1988ee 0x211408080cd0ade 0x14c1c684590cb2)) (q (w 0xa141768bf31816 0x239c02a80ad147a 0x304a51ec11517ca 0x2f9408a8093015a) (w 0x15bc21184c49827 0x106c1848b8d182b 0x2fcc00c83e70776 0x2744131893b043a))) (q (q (w 0x131260dc469015e 0x301c1a78b8d0e5e 0x306c1428c0b17e6 0x45460980550b0e) (w 0x28f4473846917ca 0x2f9610e8bf2947b 0x304e165813305f1 0x211408180531815)) (q (w 0x8346098bed0cb2 0x24c1714bed97fa 0xa2c0a8814d17da 0x28f64738115147a) (w 0x2bc2c38c0d17d5 0x161451e840511ce 0xf945b583e891cf 0x24941df8538947b))))) (q (q (q (q (w 0x4ce09980f4877f 0x1c2639180370e11 0x156c391492591ce 0x36606c872296d7) (w 0x119c5a24bed91ce 0x156c38f8bfd9472 0xa2c55f82c917da 0x1c8c4928285051e)) (q (w 0x24ea473c58511ce 0x161c37149258156 0x161c607493b91ce 0x24ee49d828d006e) (w 0x1b825f6c28d006d 0x303e01b8c0d8ab6 0x14f4602855d0dbd 0x303447386e51276))) (q (q (w 0x1b92602c8e70dca 0x3032607c8e7181e 0x2e441648c0517fa 0x14f460782850516) (w 0x2e4647386e51276 0x5c60b881930925 0x30165c8828d147d 0x562431c86303a9)) (q (w 0x2bb43d14c0f8df6 0x10e422a864d1196 0x156c38087dd0d86 0x1e9c4ff864c95db) (w 0x2bb43f086c70a52 0x1eda4ffc53d07e6 0x69c1084aed8ab6 0x4c417c4c1b96f6)))) (q (q (q (w 0x249402a4c1d8596 0x69c54c8c1513fe 0x306c10e8c1d17e6 0x2e34234828d13a2) (w 0x24ec5c88c0517da 0xb245fa4925839e 0x87409a8bf31277 0x2fb44d889d1124a)) (q (w 0x1b0a492cb91051a 0x2fb408c86c70ab6 0x27424ffcb91124a 0x26c4083893b17ca) (w 0xa344928bed13fe 0x1c22492c5851722 0x249447386cb051a 0x92c42847098b0a))) (q (q (w 0x239e5f08bd890a3 0x117a338c46f0ce1 0x45c239445f88e2 0x2496232851288e7) (w 0xdf24c5c1251315 0xc3c3a949d1871e 0x1d4e57583af077a 0x6aa0e0c1c102b1)) (q (w 0x210c54e49ff8376 0x156c3e04b9189ea 0x2f963848be18f8a 0x1ef25f6c0d50b85) (w 0x246c3e24bf38242 0x1c6a48dc70917ca 0x15743604b319662 0x161448d4be58d8e)))))))) (q (q (q (q (q (q (q (w 0x21cc54e491b8b0e 0x1c8c084870497eb 0xb241638b40980b 0xb241638aba982b) (w 0x307e2ad87c49837 0x2f24610c2d905f1 0x308e1c88a9c9793 0x2e5230fc61f0f0d)) (q (w 0x1d743e24c258592 0x1ec41fc86de8ebb 0x23060b488c0984f 0x2cea614c1771665) (w 0x1c52615c2c90352 0x48e09186bf17aa 0x2f563e283f30f6d 0x21144378103165d))) (q (q (w 0x1fb2597c69b0d32 0x42437b4c2d8ab6 0x27ae18b89ea985f 0x10925f5cbeb0f89) (w 0xfcc5d34c31875a 0x1efa619c8b31682 0x246c0164c3587e6 0x30de10682f89237)) (q (w 0x63e17b82f5031d 0x30ac0d48b7b05f1 0x246c234818f171a 0x2d0c5c6418f8b0a) (w 0x246c2c2818f05e6 0xbb45fe8b94831f 0x63c2c28223006e 0x136c10e88ae831f)))) (q (q (q (w 0x1fba5cac17704be 0xbcc1768b250346 0x63c23f8475172a 0xc44520418f9236) (w 0xe3454e43118736 0x246e58381628fdf 0x1c32592c2830d49 0x1ada5cacbd917ba)) (q (w 0x272c0ec41298252 0x2b4c3b849cb83a6 0x2f661c6877095a7 0x2b1e15b8b8f158d) (w 0x242a615c4d50b01 0xadc158819d0572 0x30ee18f899a9873 0xba24a3c9470fa1))) (q (q (w 0x2adc2b24a87950e 0x10bc4c045658ee2 0x26062168429073a 0x1c32094c1290da1) (w 0x14c3cf489d913a 0x30fe1d48516987b 0x31063be855f0efd 0x310e36f855f0dc1)) (q (w 0x2274092811b0dcd 0x1dc408d8710913b 0x311e2228426988b 0x31263bd811b0e35) (w 0x1f6a625c11b0e41 0x1bba626c7dd0abe 0x271a627c7830872 0x4ac3564c518786))))) (q (q (q (q (w 0xe8c1cf412d825a 0xe8e59286ca873f 0x78c0f281911589 0x155c0a68b808d5b) (w 0x30fa23bc4770962 0xf0406145318a62 0xc3c1b58a1c8aaf 0x213c0f988829703)) (q (w 0x1aa660c86a89107 0x12da60cc1f309e1 0x4424b44b790a2 0x1dc0e2804290a3) (w 0x2a0c44041c580e2 0x30fe13f86c09507 0x242629c1e713e9 0x315606180c90482))) (q (q (w 0x1d5a62bc83d0ead 0x1c3455b877b1756 0x4c00783e69757 0x316e02486c698b3) (w 0x2fc436c8ba50e29 0x31166228798974b 0x31763df811b0ef9 0x4243864c5f8e3a)) (q (w 0x1b22630c6ef0da2 0x9e45374c638226 0x8e404c87fe94df 0x1b6409386be98cb) (w 0x21ec41b4127825a 0x2645d8412d871e 0x434631487b822a 0x319e194895c98c7)))) (q (q (q (w 0x22743ba8bc10ded 0x2f0644780fe913b 0x263a634c27d0b21 0x4a43ba498f815a) (w 0x20bc1754127824e 0x1b2c08e86e68253 0x1e9a630cc6118c6 0x4343c146758cea)) (q (w 0x8845624c638e0a 0x6aa562c2b30562 0x67415a4c6b8072 0xcb442d4c6d8572) (w 0x12ae0b684aa98df 0x31c619681790931 0x1b540958a3511b1 0x28d63cc87710eb6))) (q (q (w 0x2982639c29b1839 0xda44614c7583ce 0x9cc5e5436986ea 0x31461de8c509797) (w 0x2c22401c45b1005 0x223c43248bd917a 0x1240ff88e2911f 0x31e663a82ea98ef)) (q (w 0x31ee3ed88250dbd 0x1d7a625cc4b0f85 0xe3463d495592aa 0x1dc4471871098fb) (w 0x320616a8a3898ff 0x320e12e800f03c9 0xb2642c00f16ed 0x12dc3854c8783c2)))))) (q (q (q (q (q (w 0x645b044b79742 0x2e86029880096c3 0x1c42644c89307b5 0x322e3cb875b155a) (w 0x1ebc38d8aad0ec9 0x32360b083c48f5f 0x19c2647c0490205 0x324627a84f30372)) (q (w 0x21aa649c38d0f81 0x325e0248c9583fe 0x32661fe84030c31 0xb2438c87108b1) (w 0x1ff408044db89b6 0x327602987a29937 0x19ec22b836309e5 0x1ba1b1c3930c9a))) (q (q (w 0x327438f4c9f826e 0x328e029837e9943 0x2ac2652c3670735 0x111c07c4ca791a6) (w 0x32a658487a2888f 0x46c38f4cab8872 0x12fe25f8102995b 0x193422c4caf808e)) (q (w 0x32ce0c081d29963 0x1fc017818114f5 0x40c08081d703aa 0x29ee11788450b42) (w 0x75403f802f0b2d 0x16ec41088650202 0x6243384cb580a6 0x15c42c187ea8ce3)))) (q (q (q (w 0x15ae659856a8ae3 0x182c1758a7b05d1 0x2cc03d80fe94f7 0x1684500407b812a) (w 0x83455d40958c16 0x2e4045806f17ee 0xa5c55d40b7816e 0x32ce06a87008173)) (q (w 0x105205cc29b0171 0x32c50a834314a2 0x1f4400480a900ee 0xec17c80eb01de) (w 0x522077c0390172 0x31ac25987a300a6 0x1ecc22287eb14fe 0x1c2409983eb103e))) (q (q (w 0x2aec04582d9163a 0x82410680690ea2 0xec05c80ef03ce 0x1c0438f87d10072) (w 0x2aec1068a3281df 0x2dc07882db05b2 0x32cc007870101de 0x46408786e10d86)) (q (w 0x1dfc083871f022a 0x89415840b7995a 0x54c16d8bf7051a 0xd0c4208a4081df) (w 0x83401280c900f2 0x1f44046808b1576 0x2fe220ac0ef0172 0x105406080f1004a))))) (q (q (q (q (w 0x2aea078c0ef0172 0x22c0758415986e 0x308455d4a338172 0x28cc060802500d2) (w 0x1c0407780b901e2 0x1c7c08c810f0d86 0x2dc656877f020e 0xbe403480c081df)) (q (w 0x1892071c0e901c6 0x940138abb05b2 0x3c605c87d10182 0x3c4072808b0829) (w 0x20d205cc0b901c6 0x1f7459e831f02c2 0x1ecc3d1849707e6 0x316400980110ea2))) (q (q (w 0x1bc03c81cd00b6 0x1fa413380bb017e 0x30c3fa807881c7 0x1da407180f90662) (w 0xb6c5fb8587051a 0x2e40a6820b0072 0x43c36187010fa2 0x32b43bf81070232)) (q (w 0x2de38f80ef016e 0x2dc37081150e3d 0x2e603580f8816f 0x1e205bc0b70f81) (w 0xd4205ec0f3017a 0x14e2071c5810b06 0x21c2077c5810b06 0x211408140f1871a)))) (q (q (q (w 0x27bc43140f38c8e 0x12e43f184cf033a 0xa3626a834f016e 0x32d40ea84c30c21) (w 0x13cc342867b0b42 0x2dc39b8791051a 0xe34467428d86fa 0xd462c2877e8663)) (q (w 0xba44a182b91855 0x1964329860b11d2 0x10561c681f308b2 0x8c630c83390461) (w 0x22d2261c2c3136d 0x21e45db45618ac2 0x7d43fb46258b7a 0x217c12186ac8fa3))) (q (q (w 0x321415687528fbb 0x5d413147f7908e 0x210e421837c90e3 0xf5c2dbc51d0b6d) (w 0x250e1438260919f 0x5624f7cb1107b5 0x2642519c29d0532 0x20bc62b4a4195ae)) (q (w 0xd3c066869494a3 0x402588c42514d6 0x2c762148845019a 0x2fe65ca81130ee9) (w 0x115a610c0470201 0x44c4454c2b885e 0x44c6324c378132 0x31960f989f498af))))))) (q (q (q (q (q (q (w 0x1dc2656c1a918f1 0x26c1eb4cb396b6 0x44c4ba4cb787f2 0x1a9c1108b549973) (w 0xbac276845896ab 0x204c300864d0a92 0x21aa65dc5bd0b76 0x40c2dd86010bfa)) (q (w 0x53c0a9820e8bfb 0x68c1008a60997b 0x31e40228868997f 0x2812434c1a30f5a) (w 0x28160f9884f00a6 0x30da63cc5bb106d 0xe5c22b4cc183e6 0x8ae11585929987))) (q (q (w 0x230a2c9c38d08b1 0x6a662c4df06ae 0x107c28b4cc7803a 0x33260a78221158a) (w 0x2d62665cb570201 0xfc430c4ccd86ae 0x24743b24ccf87da 0xe1c30c491d8ed6)) (q (w 0xeb4112438b8716 0x334e2af876699a3 0x111e0138069088d 0x6140da823311fd) (w 0x2d4175807b0166 0x7dc0fd8c68816b 0x194a0c2c2e905ce 0x7de03284590b56)))) (q (q (q (w 0x63a0fdc28f031d 0x2d417342338b0e 0xa3e1ce89ba816b 0x1c0a2d5c7ff05cd) (w 0xe823ffc781021a 0x23fe3b4871f016e 0x1dfc3f48273109d 0x7cc0e94c698ed2)) (q (w 0x326e64d82e899ab 0x289a421c84309e5 0x10bc43d4a2786ce 0x33662228b5899af) (w 0x21da66dc423138d 0x29ec32c4cdd833a 0x337e02981f31612 0x3386138809911c5))) (q (q (w 0x2c9257cc34f15f1 0x18d41464ce387f2 0x1e4439b805314f6 0x211a146c0b70f9e) (w 0x33960d481e10316 0x259e139896710b9 0x1d0a673c86f08ad 0x218a674c2710226)) (q (w 0x30e415780cd033a 0xd561c3835499d7 0x33415c8a670201 0xe1e0f98c3919d6) (w 0x2092533c4fd07ad 0x20b407f4ceb871a 0x1b603680b899db 0x26405cc27104a5))))) (q (q (q (q (w 0xfcc27f854699df 0xc646484cf18c66 0x4041a78a429923 0x19642dd8ab11612) (w 0xe3404a85410c6a 0x1602521c1f300a6 0x26c45a682d509c2 0x110463388a889c3)) (q (w 0x8741df84e119e7 0x33d602a80ab070e 0x19bc00d817b08d1 0x33de055881f07ba) (w 0x23b418a84690cdd 0x2ac1d38cf7131e 0x2a6c00e864919ef 0x14f452188a519ea))) (q (q (w 0x192602a8cf30156 0x16040e381c114c1 0xa1c1df81591256 0x24ae05588710522) (w 0x2c132846d09c1 0x2adc1c689c519ee 0xb40558c410ee2 0x271602a85891256)) (q (w 0x33d60a9828705c5 0x13840d382d5055d 0x26c467a83bf02b2 0xb44e286491496) (w 0x14f42c48cf31256 0xb2324c0550156 0x1334521892b8352 0x251c3bc879d0e32)))) (q (q (q (w 0x192a4e2c47508f2 0x138602a80ab09c2 0x56424e8c531581 0x11fc1338291189a) (w 0xe34521802d10e2 0x13842358c41114a 0x162467980ab077e 0x982325c0550a7a)) (q (w 0x292a67ac287043a 0x33d41df864b09c2 0x192429e858919e6 0x138602a80ab138a) (w 0x192622084df0b01 0xd5c32482ab099d 0x3162324c4df12b6 0xefe1df8649103e))) (q (q (w 0x109423483dd10a1 0x11041ab866f0962 0x53c62c881f081a 0x2c7432c43bf877e) (w 0x233422c8441069e 0x19261c683eb103e 0xefc4528a4b18b2 0x78a1dfc589008a)) (q (w 0x79c0f9802d0032 0x1da422e87668c97 0x27d43fc82730c6e 0x188222ec49d0a82) (w 0x1174310c1e703e6 0xc5c4768019189a 0x1da222ec38d07ce 0x12742a4827319a6)))))) (q (q (q (q (q (w 0xb44098c71189a 0x192422c80530ca2 0x292c1c6845d07d6 0x16242358c41114a) (w 0x33c21dfc53d077e 0x191c44b85fb0d22 0xe7427e891a88bb 0x18fc066845d154a)) (q (w 0x1e222ec3f31976 0x32241d04649826a 0x1e43634851814a 0x325a48dc1e703e2) (w 0x2fe438a49c5822e 0x2e8258ecb950db2 0x2fbc3db86e51656 0x1b925d0c7c50e46))) (q (q (w 0x30446054bef981a 0x2e5446f8bef07ea 0x88c2c3858300aa 0x237e05680a70126) (w 0x160c46f822317c1 0x237c3fb802c91bf 0x9645ba825d0446 0x7cc3864259815a)) (q (w 0x16fc47484f084bb 0x237e0f987828fef 0x234e43288d31765 0x2ce25cac0530e35) (w 0xd146524b398e8a 0x41c0378aa6868b 0x302e066899c97c3 0x19c2606c39106fd)))) (q (q (q (w 0x23e40ac4c978672 0x2741ec4ca5831a 0x9641314cd387ea 0x6400b894e84b3) (w 0x300e0088c0299e3 0x15dc49786ad1201 0x1454402854f0a66 0xe744b64cf38446)) (q (w 0x90c47c885f019a 0x154c3d282a507f2 0x33cc2338857092e 0x253c049879d0446) (w 0x8cc3b881130f2e 0x338c3d24cf38daa 0x2e5c42b82930f3e 0x254452288f9037a))) (q (q (w 0x18042dd8cb9019a 0x33cc423802d109e 0x1b543cb87110226 0x88c4a780a7015a) (w 0x300c01b826719e2 0x335242bc2330ee2 0x90c0ce89931006 0x116c3fd480395ae)) (q (w 0x32045fe88050572 0x1e9424e8803172e 0x1dc40f9879f04ce 0xb4c37947fb8466) (w 0x1e9c29a898b1472 0x160c3cc8b9714da 0x1fec1448555052a 0x1dc401b826719e2))))) (q (q (q (q (w 0x5d4016816f02b6 0x1556119885702f6 0x15140ce83210d35 0x15dc3d2884d093a) (w 0x1454402851d0a9e 0xb43cf855508ce 0x215c0ad817502f6 0x8cc01b82670ee2)) (q (w 0xb542c443218446 0x1e9c2ae87a08a9f 0x173e5a585ce8aab 0x88c4a881bd194a) (w 0x1b423fdc23f031a 0x180417387811292 0x200e2de85bb1026 0x98413287fb1489))) (q (q (w 0x16dc65b47fb8446 0x215e086871c8b6f 0x213a536c5831719 0xaac5304817902e) (w 0x2ff61f987c0972f 0x229256ec15315b9 0x2ff45ce4ca580a6 0x7cc1a84b9d885e)) (q (w 0x319c02a435191ca 0xc2404c80a50dc2 0x31a62c28c6897fb 0x2e3423584950952) (w 0x3134195824b016e 0x16ec0ad81610c02 0x2ff405b810306a2 0x20aa1a8cb8d128e)))) (q (q (q (w 0x32941a84bfd87e6 0x48447e882486a3 0x16142c187e9107a 0x319c62180b7171a) (w 0x23f602a8309128e 0x15447e8c711899 0xd461a8802d08d6 0xe343a980cd0c59)) (q (w 0x2dc21788a511fb 0xd441e787c1014a 0xd441e7830912de 0x12f431b43518616) (w 0xc5c195899b189a 0x5d402280230036 0x26c01681010dc2 0x23f466f80cd0126))) (q (q (w 0x1cdc4528753071a 0x63c62087cf0f22 0x21143e083f3085e 0x2e7432687f90cb2) (w 0x1da453687e916d2 0x25bc3f180b706a2 0x1b0a25ec30b0612 0x6c626805b15d2)) (q (w 0x2b4235817518e2 0x31340bd849491fb 0xa0c47e802d164a 0x1fa40c787c11882) (w 0x310c1f58a070692 0x2b4633898f1512 0xd443b484bd0652 0xc2405b894708d6))))))))) (q (q (q (q (q (q (q (q (w 0x6ac0a98224831f 0x63c38f43519222 0x7fc51b86c2831f 0x56c30082eb03ce) (w 0x29431f8bc10b76 0x9cc3a980cd1496 0x160c3f485851882 0x2da43b48b8d016e)) (q (w 0xaac57f8aba897b 0xd444c148fd85aa 0x16ec3008c6886a3 0x292c1a880cd0c7e) (w 0x2da425e802d0b06 0xd463b48b8d016e 0x31040f98c930519 0xb452588a50b0a))) (q (q (w 0x251c0c788a90cc6 0x23f407744bd971a 0x1b8405483be81df 0x1f04626838d104a) (w 0x9cc452894718de 0x12b2331cc410ed2 0x11ac3f4866318e2 0x12f41a8818f016e)) (q (w 0x2e342c28b8d0b06 0x138420d8c5886a3 0xf3c0ba81210d5a 0x2dc3f48a65043a) (w 0x160c0568871061e 0x63c2358c71189a 0x13861a88b8d128e 0x8742c0824304bd)))) (q (q (q (w 0x257c36180ef05a2 0x2874066834f1496 0xc3c27087531702 0x251c0c788a9016e) (w 0x22941a88175171a 0x188c25c899a81df 0x313459e83f3063e 0x2da4649847f0f82)) (q (w 0x160c4bc87e9074e 0x2dc3f1846b062a 0x2e344a3818f1152 0x3ba0c7c8a506a2) (w 0x3be1a8818f0466 0x12f20c7c053070d 0x2a2c42740ef81de 0x5845998c4c86a3))) (q (q (w 0x8944b3814f02b6 0x2d9a25ec46b042a 0xfcc22a44e1840e 0x1f8e0298a7a8cc7) (w 0x299a12cc25904bd 0x309c3008887112e 0x24c05682e716d2 0x310c1318283023a)) (q (w 0x310415c89b102de 0xb4416a8b93059a 0x29b43f282d70dfe 0x23f65c680ef0abe) (w 0x1bfc16688571881 0x3bc2af8b8d05ae 0xc2c1d38a6a92df 0x10bc4fc87be946f))))) (q (q (q (q (w 0x299e65b8a4a93f3 0x3bc5b4894909fa 0x2ac43df49499886 0x3bc2af88a500a6) (w 0xaa42148a4b069e 0x27e44a480ad04ca 0x181446588971026 0x310c08e82e70c02)) (q (w 0x23f41338291031a 0xb3462082b9005a 0x1bfc16882d51726 0x29b43f28b8d05ae) (w 0x229247ec0ef0abe 0x313457f849d187e 0x11ac5328c71054e 0x29b43f282cd1882))) (q (q (w 0x157c16a8b9311fa 0x23a45c682d101de 0xae414182e70c0e 0x29b43f282cd1882) (w 0x3bc2af8b8d12de 0x1b7c05589ae9293 0x2e4c47e81691292 0xb44077855f05aa)) (q (w 0x26c45c940ab971a 0xb44077855f05aa 0x225c53348fd971a 0x221c17384fd0c02) (w 0x23f46218c270506 0xae44b780ab16d2 0x1f945c682cd1882 0x2ae077855f14da)))) (q (q (q (w 0x24a427f89050f7d 0x29b43f28a4b0132 0x9c417386051026 0x1bfc08e80ab0ece) (w 0xae4077855f05ae 0x4765c682cd1882 0x165c044803501bd 0x27842d7859916ae)) (q (w 0x1efc41484550672 0x204c437809f0a92 0x182452589290b72 0x148c29086030c0a) (w 0x215c44382e709fe 0x1cd43e587e504e6 0xb3462082b90f1e 0x2e4c0be82d70dfe))) (q (q (w 0x1d9c5c682d105aa 0x3bc2af811d0156 0x1e8201acb8d0b06 0x278430c8457070a) (w 0x18242dd886f1996 0x10041fd82e70c02 0x1efc53687e504e6 0xae43c787350f96)) (q (w 0xb5c37f82cd1882 0x157c01a80ab0ece 0x24a2044cb8d01de 0x13ec27f848513d6) (w 0x293c6268bb5093a 0x180430287f91026 0x9cc1f982e700aa 0x11ac2c18ab50fca)))))) (q (q (q (q (q (w 0x2e4c1668c410572 0x1d9c5c682d105aa 0xfac077855f0156 0x1efc0448045006a) (w 0xd652580ef0abe 0x402044c8570dfd 0xb406680df96f2 0xb346208089006a)) (q (w 0x3bc2af8b8d05ae 0x4741128910823b 0x26dc52586010b76 0x2ac0448035005a) (w 0xb3416882d71882 0x3bc2af8b8d0572 0x317450287a0806b 0x2644139819d1496))) (q (q (w 0x160c3f280350ece 0x2e342c28c41005a 0x2192044c0ef0abe 0x1502055ca430126) (w 0x7cc1c680ab0b76 0x160c3f28c5d0f42 0x2e342c28c410f7e 0x2ae52580ef0abe)) (q (w 0x1392044c02d0112 0x68c236858106d6 0xacc15884270852 0x644581411d8b06) (w 0xab45c9825f04ca 0x27d20bec1750346 0x22945ba838d04ce 0x5f453081e503ce)))) (q (q (q (w 0x12740ba8a4b18ba 0x3104235847f189a 0x1efc2c187e50b0a 0x22408e80ef0abe) (w 0x31f20becb8d006a 0x31c44a388a5077e 0x292c139845d00aa 0x1efc06a889d0ece)) (q (w 0x161462085830fca 0x22408e846b02fa 0x3bc2af8b8d006a 0x31ec103874486d7) (w 0x31c41b580a91606 0x68c22e8b9300aa 0x1d9c4c88a4b04e6 0x47406a817d113a))) (q (q (w 0x310401a846b0112 0x1efc2c187e50b0a 0x226077855f171a 0x3340beccbb01fd) (w 0x310c15884050132 0x110401a8c67044a 0x117402a89471152 0x1bfc092876704e6)) (q (w 0x1f943df8089088a 0x2e342c28c410b06 0xdae52580ef0abe 0x229436081ff0e49) (w 0x1bfc092842f00b6 0x3bc2af87bf088a 0x11b65c685851882 0x1b0405683f70e91))))) (q (q (q (q (w 0x2d9c10388711362 0x78c35681e503ce 0x313424e817508da 0x251c235836b08fe) (w 0x1bfc09285830fca 0x157c3df8089088a 0x2e342c28c4101de 0xdac055802c86d7)) (q (w 0x56c44c8c4c8157 0x180441081d31096 0x2644139819d109e 0xb40f980ab0ece) (w 0x111437f812506d6 0x251c23580891152 0x1f942c28c41006a 0x157c5c687bf0b06))) (q (q (w 0x46c525408981de 0x2e343df85851882 0x2402055c0ef0abe 0xd40e781f3097a) (w 0x157c3b381530fca 0xcdc0c3436b81de 0x2bcc2a48361090a 0x2c2c27d852113ea)) (q (w 0x2ccc6268bb5093a 0x1f2c235896702b6 0x181440986010ff2 0x9cc175860711d2) (w 0x61e077855f0fca 0x13fc5da81791665 0xbac3028813030e 0x9cc0a787bf08d6)))) (q (q (q (w 0x3bc2af87e50ece 0x1614620836b005a 0x310a0c3cb8d0b06 0x56c5e083bf0132) (w 0x16c22e81e300aa 0x251c0668a4b1606 0x1f943b382730f7e 0x61c0f381ff0d82)) (q (w 0xdac01680ef0abe 0x161462080890156 0x4da19bcb8d0b06 0x1cc03787f5018e) (w 0x2c0c02d8043003e 0x8ec22088a9088a 0xcdc158811d11f2 0x61c0f381ff0d82))) (q (q (w 0xd44a3836b005a 0x2e342c28c410b06 0x2240a980ef0abe 0x32ec4ba411d8156) (w 0x2da462183f704ce 0x5d45328acb04be 0xac448080cd1496 0x54c055811d043a)) (q (w 0x31043f287bf0112 0x157c5c685850b06 0x263a01ac03501de 0x962044c315140e) (w 0x2f12055c16f0526 0x1e82077c82b093a 0x7409b411d863e 0x20da03ac07500e6))))))) (q (q (q (q (q (q (w 0x26ea0c3c1ff0d42 0x154613871d0226 0x217c233839d0d66 0x1df43f286df1326) (w 0xa1414482870486 0xd452280cd16c6 0x90c11f80368487 0x309c1eb423f806a)) (q (w 0xaac32b42438f62 0xcde38487be850b 0xb9c30085bb01bd 0xb3461240df821a) (w 0xdc13380df0efa 0xae406a86ff0e3a 0xa144a880cd005a 0xdc01a40df806a))) (q (q (w 0x7740e18b92850b 0xa14601817515ca 0x37c11f80350556 0x217c1ce824286d7) (w 0x221c300851d112e 0x1b7c0898c2705ce 0x1c74532877d0fca 0x99c14582930522)) (q (w 0x24c0d18bd71726 0x37c1b587fb12a2 0x37e11f80350572 0x300c089828f0fb9) (w 0x1b7c3d88c270e3a 0xa443be8a650fca 0x2e4c14581690526 0x8fc3e681a316c6)))) (q (q (q (w 0x37c52280cd109a 0x25f437f4243806a 0x16ec3f3860101aa 0xa9465c81130b06) (w 0x1b7c13380cd0efa 0x2b405387b1066e 0xa2e01a8a450e3a 0x168a147cb7903b1)) (q (w 0x99c62e828f16f2 0x56c0ce82330efa 0x534426828b129e 0x37c121802d1202) (w 0xdc38e8035047e 0x16dc3c040df806a 0x1b443b982931006 0x224430082e71592))) (q (q (w 0x99c07f85bd0b76 0x204c4678546847f 0x180430283f9112e 0x1c3414982e70e42) (w 0x8fc3658abf0e26 0x99c16682d518c2 0x30943c1423f8572 0x25d42dd860105ce)) (q (w 0x1c143db86e50212 0x157401a823f178e 0xae4142826701be 0x33405680a701aa) (w 0xd4426895115ae 0x22da084c093050a 0x8fe60181ab13f6 0xb42398c9f0d8d))))) (q (q (q (q (w 0x79c11f81bf0346 0x300c133878305d6 0x1b946028bc7006a 0x79c0f181aa847f) (w 0x1e0c11f82eb02a6 0x25d42dd860103f6 0x1edc37280d5180a 0x99c06f855d178e)) (q (w 0x424142825b0126 0x29c05680351806 0x139211fc0cd0012 0x332446d8581144a) (w 0x284414481ab08ce 0x53c0a981570a66 0x90e01a8cf1050a 0x78c0c885cf0d59))) (q (q (w 0xa1412d81ab0517 0x8fc12180351806 0x24ba121c1090556 0x29c142824303f6) (w 0x70623c81c08487 0x8fe11f85830485 0x23e432b81bd0515 0xd4601823f148a)) (q (w 0x426084828504b6 0x29dc14a8ba10641 0x434016846709ae 0x2f1c3c1817502f6) (w 0x157406a81fb0e0a 0x1fec4a7828501be 0x76206fc0350212 0x205a11fc0530b46)))) (q (q (q (w 0x8fc390871b093a 0x90e1c68826847f 0x8fc3c0877507e6 0x27fc0df805517c2) (w 0xb416a884d033a 0x5d40bd800b02b2 0x147423d83211806 0x14541e98a77118a)) (q (w 0x56c13381fb153e 0xd4084894f031a 0x119a06fc0df050a 0x42653b83ad091e) (w 0x7ee106829b05f1 0x227411fc2d71061 0x15745c9425b8b0a 0xa160e788b1040a))) (q (q (w 0x157437f810f0f7d 0x354145cbc71786 0xa2a147c25b0562 0xa2e12d828f0596) (w 0x2f1c147c11b0f89 0xa96145825b0f06 0x157412d8c5d178d 0x1e0a12dc28b054a)) (q (w 0x31742ae828b851e 0xaae2958512854b 0x7ea057c0af17f1 0xc2463341fb826a) (w 0xcde0898ce0859b 0x4b2189c313146d 0xab4641412d8232 0xe7e17f839e86d7)))))) (q (q (q (q (q (w 0x337a0c3c391030d 0x22a458843bf8236 0x11b60d481e088bb 0x31da166c30d0599) (w 0x45c0c3430d822e 0x11ce1a38476830f 0x29dc1f4832d08cd 0x3fc02a8093075a)) (q (w 0x11de12d80350c7e 0x1efa23fc40f145d 0x120436044859556 0x79c0f981ff005a) (w 0xe7408e83da891f 0x123c23387db0a36 0x1f9423f8055014a 0x180417482e704e6))) (q (q (w 0x11dc2de85bb1122 0x1d9c1618c570dbe 0xd43be87e70dfe 0x354066825b01be) (w 0xb0e59583da823b 0xd4233851b073a 0x33423b85bd1122 0x1574247c76d014a)) (q (w 0x1b1a25ec0df023a 0x135e0f3848103fe 0x135c272c8df0059 0x4742ae8783097a) (w 0x12ec2f88862897b 0x285a26bc55d0fee 0x129c18183350676 0x2a9466787c48607)))) (q (q (q (w 0x59412a821b010e 0x13d43fb84d706c2 0xd427c847d0606 0x224443c8795019a) (w 0x14f42df88e90b7a 0x18e42f68599014a 0x171433685d30b92 0x1c1417482bf0576)) (q (w 0x9bc39d87d701aa 0x1e0c2dd860105d6 0x37c24743038aba 0x11fc02a84bd0606) (w 0x15743b6847704b6 0xd406680df023a 0xfac03e80b28607 0x1542f68a2f0436))) (q (q (w 0xaec0bf84bd0b92 0x26412882eb036a 0x1b94138823919de 0x96c01a84f90606) (w 0x1cec06a87050f06 0x16f443c85b10fae 0x1db423b85bb0c02 0x33406f811d0aba)) (q (w 0x145c1f589308607 0x592247c3ad145e 0x21c1ed848303e6 0x1a242e9821b076e) (w 0x5fc2e485c50bda 0x1540528bb70c7a 0xb9c0da82bb091e 0xc0c3f6827305d6))))) (q (q (q (q (w 0x204c43c88910c02 0x1f5c23b85bd0b76 0x1e0c382876d0e76 0x13e406f811d0aba) (w 0x354066825b006a 0x5fe1e78bd4823b 0x304419141b58fda 0x21c12a848302ca)) (q (w 0x175c31c8615074a 0xec44f08307116a 0x1f1419a8455086e 0x14742a185470312) (w 0xf5c44a839d0a2e 0xd427c87ed036a 0x193443c881304b6 0x16f4448861f0b76))) (q (q (w 0xf3c05280cd08ee 0x21e3eb80d50e0a 0x21a0dac3eb0b25 0x472043c11d0b0e) (w 0xa5c0ac43038b0e 0x30d43f243078536 0x1bfc18184850647 0x16ec32680870aba)) (q (w 0x354066825b08ee 0xc0e3d58766810f 0x169c215830f06b1 0x221a19ac2b10afe) (w 0x14743f682b917aa 0xcd43c182730562 0xc0c12d80350a2e 0x2a9219ac7ed01be)))) (q (q (q (w 0x151a1dbc3cf17aa 0x8b60148633045a 0x16542cb868b0461 0x170c38280cf0866) (w 0xd7c11682730f06 0x5fc3e2845508b2 0x1a4431f83a10052 0x225c42285fb0c9a)) (q (w 0xcd41ce83b70c8e 0x96c01a84f90fda 0x37c1818087079e 0x5fe3eb873b0f2a) (w 0x952118c34f0fe5 0xba4134851f03a2 0x29427c85870f06 0x18fc1d080290f2a))) (q (q (w 0x96c2fd82b10572 0x21c01a855d02fe 0x1d520e8c0df0606 0x6f445b88df13f6) (w 0xcd60f382b70562 0x119c24681e309c9 0xcd42978a5b0ab2 0x161c3c182e903ce)) (q (w 0x7443238aa507d6 0x1142ae817f04ce 0xd41ce825b0742 0xc0c04382b10572) (w 0x161c3c141d181be 0x5fc0e882e7066b 0xac415c825b0aba 0x74606f8303010e)))))))) (q (q (q (q (q (q (w 0xb21afc4810cad 0x17c41c343b780a6 0xc0c043835e8857 0x2f6c255448381be) (w 0x32ba246c277160a 0x22dc246802d03ea 0x27143d3448d833a 0x12341638783091f)) (q (w 0x29412d84830d8e 0xac40de82b902fe 0x37c1818087056e 0x1644f08b088907) (w 0xa40678b5707e2 0x225c437863f154a 0x1804304898d0b76 0xba443581cf00be))) (q (q (w 0xe743828cbd0426 0xb1c20982cf0f06 0x1e540528035029e 0xae429e87d70e76) (w 0x1b1a02cc1e7037a 0x8141038783091e 0xb42f884be891b 0xadc0ce80a504b6)) (q (w 0x79c06f8303010e 0x123445b448f8906 0x6f415c80a500b2 0x5fc12d8483091e) (w 0xc0c04382b70562 0x21140e8405981be 0x191c161417f8c16 0x119c28d839d02fe)))) (q (q (q (w 0xd43f380a500b2 0x12fa02cc0df0606 0x96c5bc886b18da 0x37c18180a5010e) (w 0x1df40f980590aba 0x12120bfc0590aba 0xc8a0e8c5bb0c9a 0xb0e08181d10b0e)) (q (w 0x170c37f8b79014a 0xc0c043825b02fe 0x5fe02c855d01be 0x147c191c5bb0c7d) (w 0x9cc4be89290c02 0x296c16787e50dfe 0x29401a84f9044e 0x120e15c855d0f1e))) (q (q (w 0x29412d86271929 0xc0c04382b10572 0x1642ae877d01be 0x17541378164890b) (w 0x147c2ca892904aa 0x221431f8029019e 0x21ac17486010b76 0xb3c37f835f03ce)) (q (w 0x29412d84f9044e 0xac415c878f0e6a 0x5fc06f8303010e 0x157424286c10efa) (w 0x123601a847d00b2 0x12340ac820706bd 0xadc15881bd0f9a 0xb406f8303010e))))) (q (q (q (q (w 0x157424286c102fe 0x81c4fd435f80b2 0x9cc4fe448d80b6 0x1bfc06887e50c7e) (w 0x2e4c167848314b6 0x1b041af8467091a 0x96c01a877d090a 0xac40de80590aba)) (q (w 0x37c1818087056e 0x2bea167c17f005a 0x124428435f850a 0xd7c3604483863e) (w 0x146c1ce87a10906 0x96c01a84670fb6 0x1642ae87cd02b2 0xadc15881bd058e))) (q (q (w 0xb406f8303010e 0xb0a1afc2cf02fe 0xd7c0b681e3008a 0xb1c37f8159050a) (w 0xadc0de82cf0b86 0x1f340bf802d0562 0x21c05280590aba 0x16606f830304b6)) (q (w 0x28bc637874f03c5 0xeb42c3817913ee 0x195c01a8a7708ce 0x11dc1f581d0810f) (w 0x33406a86ff145e 0x154181825b010e 0x1f9c01a80df00b2 0x20f40b187be82ff)))) (q (q (q (w 0xfac40f8a070fca 0x109c21783c71506 0x96c0bf811d12e6 0x29dc23388b90606) (w 0x1541d685170a3a 0x5fe01a80df00b2 0x1fb441e81630f89 0x2a0c1f5881f140e)) (q (w 0x25cc213842f078e 0x22e4181825b023a 0x145c28e8a7708ce 0x37c02c8055075a) (w 0x4760bf855d006a 0x1b9448985870fd9 0xfa42de80a91026 0x28bc196847707d6))) (q (q (w 0x157408e8087019a 0x145c233851d02fe 0x16402a83ad14ee 0x16606f8303006a) (w 0x21e3f2855d0fd9 0xffa02cc059178d 0x161402c411d8c2e 0x1f603e811c82ff)) (q (w 0x47616a82d11695 0x24b20dec58300b1 0x120c42886c5008a 0x34c1c341d1863e) (w 0x16044ee863e81a7 0x30cc5628cc9019a 0x32a161c3cf023a 0x64410380910272)))))) (q (q (q (q (q (w 0x6ec161814f0042 0xfac0f181e503ce 0x119c0bc83cf07ee 0x16c09c8c548587) (w 0xe34161800f000e 0xfdc069802d0f4a 0x96c4c68515047e 0x1f541e780590ac6)) (q (w 0x1e0406f876b0e42 0xfac0de83ab02fe 0x2b6c3ef42c3806a 0x1e9444881d107b6) (w 0x2d0431f816b0b7a 0xabc15881a3019a 0x14cc052839d0aee 0x38404841d18a16))) (q (q (w 0xb5406380c9056a 0x564150890f033a 0x54005888f0b3a 0x1264029815b02e6) (w 0x214418b831f0fbe 0x1e043ea839d00a6 0x1e94016876b014a 0xb0c299850b03a2)) (q (w 0x6f4390876b0756 0x96c06f803507d6 0x1e92070c17f00b2 0x1a8c4fd41d190ca) (w 0x2e3c1588b410572 0x1140e8802d15c6 0x33430588450742 0x294552896d0c8e)))) (q (q (q (w 0x37c390876b0f02 0xe740bf805904b6 0x33448640e181c2 0x294323896d0c16) (w 0x63c3ad41d1954a 0x29407942c383a2 0xb0c3ab8ab7154a 0xb0e2c9871481e7)) (q (w 0x25e2070c1bd01c1 0x1642ba81bd8612 0x1b14270880a859f 0x2ac44af802d008a) (w 0x158c4c682af01a6 0x16fc43985770faa 0xd3c06687a50c7e 0x1c8412d8425084e))) (q (q (w 0x5fc3c080df0ed6 0x22a428b851b0a66 0x16407088670faa 0x329c08140d3806a) (w 0x11de103848086bf 0x16428b857512f1 0x34c184803501c2 0x1dd40c7871481a7)) (q (w 0xe3422e40e187e6 0x1ad222ec02d00a6 0xba40f381ff0902 0x37c2c986590c16) (w 0xd428d846704b6 0x9cc22e80d307e6 0x11ec0bf85c104b6 0x37c01a80590a2e))))) (q (q (w 0x2b1a241c0d30a7a 0x126c0668317148e 0xe3436689a1130a 0x3044016448587e6) (w 0x1d5c052848d890a 0x119c28e825b0906 0x146c0bf85c107e6 0x37c01a80590a2e)) (w 0x241c0d30a7a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2435123355511966285834),(22,1425454),(26,1982698),(27,16308961463),(32,544755279439118145865691332752),(39,118211594469399),(42,1753174),(44,16913350834),(48,1026931779137937562),(54,66498631664601462463430801),(58,62871226962404327608664204),(61,708186330525489717430808944659),(62,289708195437664667597495754773),(65,465561775529117575319551556915063255744546),(67,138555110015096),(68,9187505487634125914295),(74,1072111387911702669827462397966),(75,76473708738656327737770163),(85,16711606441),(87,105555331112985),(90,239478555724302879372056982676053456799775627191435274),(91,16241279009),(92,11437274089914821189654),(94,36558171682005433899783182154179158156),(98,65288783476248604570755222),(105,128654806810711),(108,16913326110),(111,15704973490),(112,475422776749071810598143385632),(113,76473487377727443290259635),(115,121508115734677),(119,113652235457530702204698662),(120,1445708812606103584),(121,31905163738119099117438222336780402719),(126,1967611635298214628990811881299983),(132,8966171580345093513366),(142,139103456174248),(144,843872),(145,10470162465),(147,105563317993505),(148,96723215973969593341706272),(150,3579082724898160984081),(153,66498041368780108440174737),(163,136904970092719),(164,2535563673064485448080016904937486),(165,14905419600110310195234),(177,36574286124867380446691360),(178,1324114368627277863),(179,1324114369164148775),(184,1040455771018895529),(190,2454411749008239845541545320333334),(191,15705055410),(194,7870367244415686452791706793541649),(195,3984852540028033908753),(199,6567396710348444925983),(208,1342130966025822218),(210,1139539913509036205),(218,1585386372356235296),(222,128657626120393),(224,130304208887976),(226,62871669612204502599975048),(229,9298226471827102130332),(230,136355079921832),(232,3610486813194073697802031687008287),(251,240186966941090537341242687500),(253,869298093518168209),(269,1378164161628233746),(277,282280554353289553171869614098),(278,4192962067565624963148821973895515243332984847),(280,1504313882482171974),(281,1581239),(284,11806208974138932191257),(287,16980000925),(289,36574286124865180819456032),(290,14832607381),(291,1504313882482171918),(300,136901547188390),(301,15704932385),(302,105556404985886),(310,123617129618052973334986786),(315,1121523315976298665),(319,1657381842779119633),(320,8194885798074113179567715988537373),(322,76170960581241830085353644),(325,1135012667535400991),(326,40213609309650095603301628976665321503),(327,1134975280180633631),(338,1135035761842987039),(341,1139547611231699154),(350,792729753094307879),(352,15772016689),(353,1585315452647899166),(354,307039355139001662269479469084),(358,14430052505),(359,1103510565660729522),(368,9150625516330419536014),(369,1026921882392559766),(385,138554170064950),(386,53199119357155448965939336),(387,1026926830329102489),(390,2914878328410294370321),(392,114912522731674),(393,139102651064474),(397,134156727763125),(400,16308953166),(401,15237402448290388369434),(402,1468229559387750471),(408,3579064710502268796942),(410,138555176222784),(411,2398324453952106733582),(414,127007620407462),(416,133606300901577),(418,15638077643),(422,65289669010057027776749704),(424,19647110851799450009255968),(425,117571983916580067761995794),(426,12175328514744328478730),(431,29319366044502370287796238),(433,1855536377958367264),(434,118211593429015),(436,129207449002159),(437,824257149844807831),(438,111611974123661),(451,6567333650057050447886),(453,15052993570294656000066),(460,2028478670243140771177216585777168),(463,284756435391235138336973930506),(464,10551929453568162258958),(465,376370345749224577790527143966),(466,1522279351851835410),(474,1026942225639629000),(475,95662813470735),(479,2028481148540997140141485374849055),(482,23878056036510077672480790),(484,116560246309013),(486,2941263),(489,139104530219189),(496,127004733939783),(507,136353804386393),(511,222109200965650),(521,136905506832565),(522,5132053810957543026347911890198560),(523,136354006220952),(524,74960116241692341310070841),(528,1121529913046376658),(533,76168894235093969683087391),(536,123315045737123898500644930),(541,307039356319737415769300418588),(543,125359158263965),(547,42041460221606552703925741808837075081),(548,2744641),(550,684613670324084766),(551,16617317549041412627748213487919570978),(558,5132014193857771761741190847004703),(559,307042076882487431396084695084),(560,10588894999310626013198),(561,194621209395299),(563,15705358563),(564,16242229475),(565,16242262243),(566,129204428857486),(569,9150634526281272058006),(571,127005338443921),(575,136905506873497),(576,127005405601937),(577,4746603842523849152397416086315039),(578,189338178664298654506818480552409002780225261619372054),(582,189338178664298645534428049911767026388824506660806678),(594,122406174417886809864421391),(597,1121523314097250473),(598,136355080093896),(599,128108541313191),(600,136355079848104),(602,11843372698606636498976),(603,117659959230487),(607,14508844018487257410486286),(608,91284894117780385517895718),(609,11806479192864816627741),(610,1135036313881903306),(611,15906463915),(616,1058470171004715162),(620,129206173704365),(621,1040432681274703918),(622,1040455771153162409),(625,1058458625931321514),(627,138554371571884),(628,1139544311555612853),(629,9150404801458388541468),(635,127005875183673),(655,4206154914971909316618),(658,129207381934285),(660,871585959133831136440144814112),(664,1139544310817661106),(666,963853889651286094),(667,1135043461982863540),(668,1117027414004367540),(669,1135043461982617780),(672,124523823969265791388745760),(679,136352328294573),(682,16913350734),(683,65289853522512868277403784),(688,307043588039793474880213155906),(690,475398294783626893508454113302),(693,411078048925822023393198867443441444667426),(695,129205569691802),(696,9187568482496658776125),(697,1116958680366063631),(701,127558852329543),(709,1134986279256858705),(710,36573843362457421347078166),(711,1769950939722170378),(712,14315123789751604543522),(713,1585320401054588960),(714,1823994135250616330),(715,1842008533760098314),(716,15089887040847405711394),(717,9298023803246062305434),(718,14206428078128464511811598),(719,3514655),(720,3547439),(724,133051376967708),(725,19647258430245742634549270),(726,3514641),(728,3449113),(729,3514649),(730,3547417),(733,3383583),(736,1116998272918749241),(737,106114818744474),(739,14647165183078376472610),(741,14499591248083033849922),(742,217711624732778),(744,3186983),(748,3186987),(751,3350827),(752,10551974489564368805902),(755,3481903),(757,3837283081693209870350),(760,1134975278972657679),(761,37783396438947093528903760),(762,2548015),(765,3547447),(766,549912921612689062071761653171611609776142),(767,3579064710499651502097),(773,3547457),(774,136354006221005),(775,1117020815256895700),(776,224308694499434),(777,9664208929),(778,3187015),(779,14942313105852063088706),(780,15052993570294320398402),(781,3252579),(783,188030850195478),(784,91268995096625),(785,3984965147614729855008),(786,10588822942266880737311),(789,2908499),(790,29319845686869884500394006),(792,12322888965331752706122),(793,11437373169657520209951),(795,1612355193965133894),(797,864792845160399020),(798,26296202859679909463449626),(799,10551929453568162258970),(800,824256049930616982),(802,3514711),(804,62871263855890825760309384),(805,109410936954929),(807,12987052816778589241376),(810,500916249595990120877827675837286534676546),(811,128654807253146),(813,176478864670768),(814,3984857043629607616544),(817,12987052816778924843040),(818,134704604553426),(819,133606435119279),(823,139103993348301),(824,297137347494716231541116469282),(826,1134992873239355453),(828,8966158076141804273692),(831,31434986188308769977663505),(832,133605831188693),(833,129758144340138),(835,3416435),(838,108202661326189092844003375),(839,9298276039463032750258),(841,1896081971361808440),(842,24181431311140196295327758),(846,23879015370781403396653070),(847,123617277192009961460531234),(850,36573806468974221797482528),(851,129204361674897),(852,1117019716349272262),(853,12953559070),(854,8412548562510410989710),(862,129204361478183),(870,36574286156395326617550880),(875,3579060206902842753046),(914,3837359667078278545440),(919,129206375235757),(929,16926990841650492131713038),(930,9664471121),(933,14765211723),(934,3837359664879322398752),(935,136355079987377),(937,133056612188314),(942,16913350752),(980,1589801458478759958),(982,96218878451854),(983,569517102317698549896393785358),(996,1035926881885814886),(1000,1360112928807968785),(1009,71946493708433412669367604883407241247),(1015,12322888965331752706062),(1016,13429788191944845393964),(1017,1504255607157899334),(1018,125359158403281),(1020,3383655),(1021,133602944958614),(1022,2629919),(1023,9150449837458353037343),(1024,26599578080260235488075790),(1026,1135040711928258743),(1027,136354877743200),(1028,2629935),(1029,1022413884181799054),(1030,2941215),(1031,1292568830941724704),(1032,139103053430938),(1033,3449209),(1034,100059182391311),(1035,36574286156377732283752480),(1036,3088753),(1037,1117012018828288152),(1038,1094503917638443206),(1039,1026940026482163865),(1040,3383599),(1041,262473513392650549699564290058),(1042,36573806509514864780902425),(1043,36574286124865180886564896),(1044,12986944725439260139551),(1045,1693419988130259032),(1046,2892063),(1047,1116992773347090489),(1049,2892087),(1050,36573843430029008950460454),(1051,10551893412126692425745),(1052,3481959),(1053,3088695),(1054,1116998270905163831),(1055,9150625517433353994438),(1056,1026940026280878283),(1057,3984857051327128535054),(1058,3547423),(1059,129204361674894),(1060,2515288693821595256373964144181282),(1061,11142297321521979711530),(1062,133603280740522),(1063,1441187618644942880),(1064,26297162157928485549760526),(1065,129204092256286),(1066,127008090284185),(1068,7121262966551994310710),(1069,127558852591791),(1070,11437526296992653131814),(1072,1657391190573965353),(1073,14508844018487257410519054),(1074,10551893420373096783894),(1075,1139547611231568050),(1076,433331305141429975066521886742),(1077,19647258394216945615552526),(1078,103914385932352),(1079,3514721),(1080,101167352111254),(1081,3481935),(1082,3514703),(1083,24181431311148993462222862),(1084,3449143),(1085,29319845682378930330525721),(1086,86441406191725022686732313),(1087,127008761258153),(1088,133605160050886),(1089,2398328957002448109582),(1090,3383607),(1091,36574286084320138514333728),(1092,11843201539279130247199),(1093,19647073926779507122053142),(1094,2810167),(1095,195611453197918226425913270294),(1096,3449175),(1097,2810143),(1099,3383639),(1100,127008761258150),(1101,2547999),(1102,12886179873),(1103,1292563332980850710),(1104,26599578134329822517215302),(1105,15369650290),(1107,1040432131183337622),(1108,139103523545288),(1109,1117010367546597430),(1110,2892119),(1111,1026926829993599151),(1113,963869287847886934),(1114,14315123807345938333762),(1115,1135006073687965820),(1116,16309330098),(1117,139101174382746),(1118,1364644019581870112),(1119,29319845722916825407553568),(1120,1058446529558601897),(1121,129758144315567),(1123,1094504467595583658),(1124,19647258394225192422604814),(1125,3383631),(1126,3579064710502537232398),(1128,31435871776156540622946342),(1129,23879015370789649801011222),(1130,24181431293125797785845777),(1131,2941271),(1132,11806208971389616259097),(1133,1044962120432017583),(1134,1040432130981970062),(1135,1135012667535532079),(1136,1612355193964904486),(1137,19647110820264355939139598),(1138,14508844000472858901004302),(1139,54408192786748712834834463),(1140,3481969),(1141,233653200879664),(1142,127008090284182),(1143,19647073935791654179119126),(1144,1116994424628682904),(1145,10335445067),(1146,972895731307823254),(1147,1026938926702100680),(1148,12416622746),(1149,16624574905800796888285198),(1151,10552627581334896435214),(1153,13872496542212319518776),(1154,13872496542762679066649),(1155,11946639421),(1156,9150639008432972570679),(1157,19647258394225192691040270),(1159,1116976274834137143),(1161,13872496542762075086873),(1162,13208332681418425950255),(1163,134706416500947),(1164,129207784259693),(1165,5111682251538762150512594428239919),(1166,113648177664763678119362614),(1167,184175177629744),(1168,864757652734271518),(1169,1139536064144818376),(1170,1099011915513651410),(1171,1445686270402904086),(1172,19647258430258388293386262),(1173,15771983918),(1177,133053592027315),(1178,9150404794861318774800),(1179,133605092835482),(1180,3449191),(1181,869295894763405457),(1182,14430126247),(1183,8412710711340798935190),(1184,864790646137094288),(1185,824258249557745814),(1186,7084297404314104045593),(1189,31435871654542306642878486),(1190,1693488158186733624),(1191,133602945056918),(1192,133602945089690),(1193,106114483306650),(1194,100059920646177),(1195,3984965147614998290464),(1196,133605160050838),(1197,139103993176218),(1198,1026938926232289433),(1199,2914918847612801204241),(1200,133605831123098),(1201,12986944727638752886809),(1202,118211594494102),(1203,36572404367797585294180384),(1204,29319661219450040407744537),(1205,1292581477406097430),(1206,26599578134303431016529942),(1208,29319845722928921377816598),(1209,14094540954),(1211,15503999081),(1213,16926990841650492131688462),(1214,11806479192865420607517),(1215,11843201538727830872090),(1216,61056435924611024069853206),(1217,133053122166938),(1218,29319698144468883111936022),(1219,1292586425275514912),(1220,29319698112917294823981070),(1221,4612122915974116999197),(1222,8322482272),(1223,118761685852343),(1224,1089974476131958954),(1225,134156727894199),(1226,4612122915974116933661),(1227,3984965147614125834310),(1228,1139528365683449910),(1229,29319698112943136233275424),(1230,11409768509),(1231,1292563883072307222),(1233,1657384043480358991),(1234,26599578080272879938953242),(1235,3579064710502537543712),(1236,12987052816778052313120),(1237,11437508310082001494038),(1238,32644576212319888159924256),(1240,12282306713),(1241,6789122479188201341073),(1242,15571149026),(1243,1441187618913378336),(1244,133603012305062),(1246,3984965150913935835206),(1247,36573991003987097997140038),(1248,207265190445136),(1249,1135036313882042570),(1250,2914878330609317625873),(1251,14497276114),(1252,127008023134358),(1253,1360192643736616998),(1254,73752592536779443454320793),(1255,101167352135847),(1256,12322861933837510909966),(1257,15906521293),(1258,55497419007051623021921723318199173186),(1259,136901480038553),(1260,29319845682384428492775456),(1261,9298276039463033012434),(1263,129204563075226),(1264,123314123386407213708361757),(1265,29319845686895725909377038),(1266,454634856505789179925252620882860688588866),(1267,299601136580997818180438376462),(1268,255041945181199821217651351566),(1270,86446313615642172389064735),(1271,1364638521352568854),(1272,14764630091),(1273,10552235715936553009183),(1274,3837283091039662768160),(1275,14430126223),(1279,128654740144299),(1280,6491118844266153468700924303376398),(1281,1441249191900151840),(1282,23878683266345928916992031),(1283,1121521666105204940),(1284,129208119345182),(1285,127008090284215),(1286,1139544311555875029),(1287,1044962121573015718),(1288,1139544311555596466),(1289,100059182276625),(1290,1121521666105114777),(1292,240186664156269352916145717279),(1293,12148097178),(1294,1089992070465749194),(1295,3579060207452397232153),(1296,12953403549),(1297,118211594469529),(1299,7564079388915934544008),(1300,127008023134391),(1301,75263602025646816876478609),(1302,118761685434439),(1303,16309223639),(1304,9298276039463033053394),(1305,1121521663957368985),(1306,58035154640942757464096815),(1308,1094503914685259949),(1309,10551785325185745502233),(1310,9150553451042148909206),(1311,127005942538393),(1312,1089974476333301930),(1314,133603280740506),(1316,129205234163866),(1318,1094503917571219669),(1319,1044962122311000233),(1320,1116998272919207993),(1321,133603280724138),(1322,100059182276633),(1323,7121294492848293650486),(1324,100062068351030),(1325,136905506963637),(1326,1040428282691272873),(1327,96768768688271),(1328,11812593834),(1329,869296444452053046),(1332,8006855301971831169081),(1335,571996609764109550677863374870),(1336,9298023808193931870364),(1337,9298023808193931911324),(1338,66800826302568819349110920),(1339,133605831139506),(1340,133605831139509),(1341,71946493676246668789299004826024402958),(1342,1040432681274695830),(1343,1089977224910946458),(1344,1040450824424702118),(1345,73450766964290252902662348),(1346,11031603344631304355874),(1347,19647258394225192691089440),(1348,128107534688406),(1350,1135036313881624730),(1351,15503999119),(1352,118210788769881),(1353,127008760971415),(1354,133055739773139),(1355,1035927976296177703),(1356,129207784546474),(1357,9664061455),(1358,12322888959833724805134),(1360,1657381842778980369),(1361,1135043461848514743),(1362,12617969311018801094687),(1363,12886081569),(1364,108202698242195238399959087),(1365,12987070831177165439005),(1366,26296202859679909463449614),(1367,134156727894231),(1368,1504255607157899278),(1369,105558351159343),(1370,128104850071694),(1371,105557411618831),(1372,8929021365024385925136),(1373,1089970077414260850),(1374,8929093425371431690354),(1375,98967590600734),(1376,11812593837),(1377,810744701695361054),(1378,8966144543903720997018),(1380,864790096045736000),(1382,9298276039463032791218),(1383,1116998273120755879),(1384,1094503917571063974),(1385,1035945574924869696),(1386,1094503917638443174),(1387,12416622762),(1388,101716571013289),(1390,1139543758846927018),(1391,7969898751338826875028),(1392,139103993348269),(1393,96218878525582),(1395,9150287705671201398812),(1397,15705194650),(1398,138552827338838),(1399,819711762869313590),(1400,53199082463666751791022216),(1401,113643491624268673533354039),(1402,129207784521903),(1403,15504023778),(1404,129204361207883),(1405,96768768680081),(1406,810744701695172638),(1407,96218677321873),(1408,13208332681419566997542),(1411,14094123101),(1412,1585320401323024416),(1413,1657391190574424112),(1414,13577348633185682464815),(1415,16979935389),(1417,14765670557),(1418,136355079987368),(1419,1094503917571219657),(1420,133603280724122),(1421,73450914538248339331809434),(1422,12886147105),(1423,103915124400158),(1424,1134992876326101023),(1425,702640713217220636),(1426,36573806468974221193379865),(1427,1445708812874539040),(1428,31133086873891927057096778),(1429,1135033558256771143),(1430,702618172557680668),(1431,13909241392326823297038),(1432,126449676247070),(1433,1117019716348870822),(1434,6510223390),(1435,1135043460975263849),(1436,1179729),(1437,1135036313881641130),(1439,1117021365884239977),(1440,1116991675178483832),(1441,15772025007),(1442,9298276039463032791223),(1443,1026940026146660506),(1444,66526426882078),(1445,124806650757288),(1446,1026921332368310440),(1447,819684821075894287),(1448,129205234163869),(1449,1693419988130259000),(1450,8670992131276718596241),(1451,15089733908563597959195),(1452,14765605021),(1453,1116992768381034553),(1454,1121498023584800798),(1455,11437828095892047314966),(1456,13356171447),(1458,1026921882392559783),(1459,1026919682966642856),(1461,16912375838),(1462,11409006643),(1463,127558852731046),(1464,1053969871388991654),(1465,12618036865013211848726),(1466,12349530255),(1467,100617059385486),(1469,1135036313881682090),(1470,130871532847266911867846670),(1471,1040432681274720431),(1473,118209849516198),(1474,1040437628540108969),(1475,4464580488031405129753),(1476,1022418831984132266),(1477,6442835983),(1480,31435871731116696058331150),(1481,1053941280395296874),(1482,1035883994690215951),(1483,103915661418651),(1484,96768768688297),(1485,1035927975088218151),(1487,1053948428361220124),(1489,69518842685763405895426071),(1490,10201727009),(1491,98967590600800),(1492,2744631),(1493,569510453225519528251844984854),(1494,9150620988537844391975),(1495,1094500068206264470),(1496,29319845682374531277381654),(1497,12322780866295170981919),(1499,11437373169657520111647),(1500,411077715929231053555777641852316439298066),(1501,122408351372412926619615298),(1502,1134975281120272399),(1503,138554237534383),(1504,16926990787607296603275286),(1505,138548935098401),(1507,16913350686),(1508,58337460013472183598948496),(1509,1042418959786412277015595376678),(1510,129758144512175),(1511,7489733895890906857489),(1512,139103992930461),(1513,79171347398689),(1514,1135024762164027481),(1516,105559626489920),(1518,83569393803297),(1519,1657451671632838704),(1521,85772108308513),(1522,138554169753616),(1523,1116976276981882958),(1524,1035933475532513344),(1525,1135043455740772441),(1526,12953469085),(1527,138554706690072),(1528,83572548182049),(1529,1884256),(1530,15680196381248863199246),(1531,869295894763380881),(1533,1089950282312065105),(1534,13872496542763082063959),(1535,9298253517065238765722),(1536,255042247670909137507758366745),(1537,16308953231),(1538,1134992876326101017),(1539,29319698108436786014584863),(1540,16912375886),(1541,11409006619),(1542,1504245710948802574),(1543,810742502202245148),(1544,29319698108421941600968726),(1545,869295894964707473),(1546,1116998823144915064),(1547,1135006073687965811),(1548,1657384043480096815),(1549,1089977225380692082),(1550,869295894964707481),(1551,16912375904),(1552,10551749296938616569873),(1553,12322888959833657188366),(1556,9150625516330956480680),(1557,1585388571379499040),(1558,138555109081203),(1559,702614320642777113),(1560,133605428486346),(1561,9150548929847785488473),(1563,2398324453952576544793),(1564,53802880862786068028850190),(1565,255044967790932805512935850016),(1566,1035883992542601231),(1570,12885540897),(1571,139102315061402),(1572,1035933474257379361),(1573,136347495440417),(1575,9298023790046486437952),(1576,14832820437),(1577,6530615820439255449632),(1578,65289816399338940839149704),(1580,14497276047),(1581,9297807599670978142223),(1583,128655746220065),(1585,9298023790048297885727),(1586,3837283091039662759968),(1589,8633859946850014077069),(1592,127008761372847),(1593,869291496448434329),(1594,11745443889),(1596,15237366406848918536209),(1597,4746653345616207888986748932784160),(1599,58031317285805668635426830),(1600,1139544312159592621),(1602,100617059385495),(1603,96768432914478),(1604,1292580927314640918),(1605,64684246315537051739750414),(1606,255039526407083772286255489046),(1607,10551893412126692392977),(1608,4103500469015178422492514847139928739888300066),(1611,297137347494756763937762803746),(1612,123314123386405014953541657),(1613,19647258394216945615585294),(1614,1089933785140813839),(1616,133048557756431),(1617,12322785372643577421855),(1620,12987597761680021094432),(1621,106394400913231674891042845),(1622,11806974649298175066144),(1624,1855536378696826912),(1625,1116998272918601785),(1626,8377647825138995449960361045000223),(1628,10551929459065653248025),(1629,86744892106313027725754400),(1631,12953444525),(1632,2398324453402820730905),(1633,1585320401322639377),(1634,139103993176239),(1635,7305658334849832984718),(1637,1012721392766666868564733173774),(1638,129207381893277),(1639,123314123386405015691821122),(1640,968389930576674995),(1641,12618009843414642122777),(1642,1360122824748253222),(1643,66796730557873171841933337),(1644,16980197533),(1645,118761685868699),(1646,51684530623402246461054990),(1650,129204361699470),(1651,1932097572630560800),(1652,2398324455051618361358),(1653,36573806509514315025088537),(1654,1589788262728417302),(1656,16309084343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569751 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad2247c9210e15 0x3345a585ff08ee 0x117415782b10346 0x294139848c88bb) (w 0x123c24182b908ba 0x96c06f85c107e6 0x14cc233851d02fe 0x14f428b847b00b2)) (q (w 0x117601a851b01a6 0xb434d884510c9 0x2941f984850a8e 0x238a241c7570eea) (w 0x1236029848583e6 0x11dc5a544a7814a 0xfcc18686bf10d2 0x21144f94477814a))) (q (q (w 0x151c15c869b0562 0x129c0168477110e 0x22ac121875e88ef 0x14f41e7848308ee) (w 0xfcc59a88268487 0x37c22e82430e2a 0x119c28e817f04b6 0x34c28b85330a36)) (q (w 0x15d40de803500b2 0x6f602c80350a2e 0x2142121c0a516e5 0x107c408445d863e) (w 0x59223bc1bd00b2 0x2edc1ed85d5063e 0x221444b8595028a 0x180409f80850a3e)))) (q (q (q (w 0xac415c82e71252 0xe8431f8029019a 0x22aa042c0a510ca 0x5e41f04145879e) (w 0x204c1ea8549123a 0xb43268651112e 0x37c079875f0b26 0x34c29e817f04b6)) (q (w 0x37c45581bd073a 0x3ce069853d079e 0x1afc3008a030901 0xb4042830d0b76) (w 0x3843ba87890f7a 0x96c27c83f30242 0x6f41ce80d302fe 0x21607980a5006a))) (q (q (w 0xe8411681d10edd 0x225c42285fb0d22 0x214552896d0c8e 0xd427c80f3014a) (w 0xe74069817f04b6 0x19341614085837a 0xb424d885a81c3 0x147440984150a92)) (q (w 0xe342c988270ca2 0xf5418b8b310e2a 0x1c341ce80e1112e 0x16412d80851692) (w 0x11dc0de80d302fe 0x14f41398144810b 0xdf4050835281c3 0x241c4658c8f030a))))) (q (q (q (q (w 0x1964326860b108a 0xe3c2ff8829019a 0x24d4070875f0092 0x1d8439387590a7a) (w 0x16c66340e184e6 0x1d940c7802d02f2 0xf5c18b831f0126 0x164c326889707aa)) (q (w 0x123c3b380e10ebe 0x14f4528825b073a 0x21413981bd02fe 0x9cc45580df01a6) (w 0x34c042853d079e 0x19342c940e181be 0x1dd41f98aa5112e 0x21424780e10eae))) (q (q (w 0x96c06f81bd073a 0x1dc2042c0d302fe 0x1e62070c08502fe 0x21406980f387e6) (w 0xe7465d89ec8243 0x1d6c5ad879903a2 0x34c29e825b01be 0x48609080e1010a)) (q (w 0x37e04280df0eb5 0x18cc15d80290a3d 0x17ec17383a10c7e 0x198c32c860b108a) (w 0x9cc3c287990de6 0x484217844501be 0x96c01a84f901c2 0x1c4404280d300b2)))) (q (q (q (w 0x28bc02a4085810a 0x37e01a808501a7 0xb3c1968a230835 0x119c28b80df0a62) (w 0x1541d6886714ee 0x16601a8059010a 0x1b6206fcc5b0e45 0x1db2070cbe3185e)) (q (w 0x1f143f686e5120a 0x293c0c98a5c8243 0x5963d6802c828b 0x1dc20bfc18b0c81) (w 0x68c0f241858e4a 0x6f60228a9b005a 0x6f40b2c05302c9 0x8a428f41bd808a))) (q (q (w 0x41c07b889c83a3 0x96e6258780845b 0x1b42167c48f0e41 0x1dc43bd878119d6) (w 0xe8c39043538eea 0xe3437943a38e36 0x15a44378cc287c3 0x7fc174865d0c12)) (q (w 0x120e0c889b888ef 0x223a0b4c1691182 0x2f9c592448f8132 0x129e3cf86d50f4a) (w 0xf5225ec27919d5 0x9cc49444d7863e 0x10a454a842c89c3 0x132c0e084d289cb)))))) (q (q (q (q (q (w 0xdfc1e688e08383 0x95444683da879b 0x1d94052871a89f7 0x18c44f884d68a17) (w 0x14c608a8c008a5f 0x2752299cba9176d 0x150e1bd835d05fa 0xf545528aef0a15)) (q (w 0x15d61ea8b3107ae 0xe343cf8b0b0f49 0x22b426b457f89e6 0xe2421845a38b26) (w 0x1c821c4c45508b2 0x34a218c6cb0506 0x2afa069c3eb07e6 0x2c722d3c203040e))) (q (q (w 0x169c57e45af8b0a 0x16e635581fa8b6f 0x1c5458e82cb17c5 0x2d442d78bc68b8b) (w 0x2f8c38a45af8b8a 0x2b0a2d7c5af0b8b 0x2afa2e4c2f9052e 0x16e42e482c70592)) (q (w 0x53c2db45b98412 0x16bc2dc889c8b6f 0x2d545bd45b9820e 0x214c5a185a7055e) (w 0x16dc58f8bc7039e 0x2b1401a45c98b72 0x173e58f871901aa 0x2b5c06080150d4d)))) (q (q (q (w 0x111c2e781cf10a6 0x111e0458b1f0e32 0x16c40583d30069 0x111e2238b4314c2) (w 0x2afc02d801d0609 0x16e42e484470b4e 0x111e08385af0b6e 0x252a2d3c49d1721)) (q (w 0x27a22d7c31f014a 0x30a2dbc04b03ea 0x592120c0c90482 0x85402c4165808a) (w 0x125c18b8ca28b73 0x1bb411986ee8b93 0x28fa2e7c2790506 0x12d417545d3852a))) (q (q (w 0x173e2e786c8896b 0x175e01a822100b1 0x6260c48181090d 0x17b65dd856d0bf9) (w 0x21bc66180dd00c9 0x2cca032c3970b5a 0x10241f240dd89ba 0x18f438a43a98752)) (q (w 0x2fd42df44dd8ebe 0x16b6647838f0092 0x178412980450d79 0x17f604c88450bf6) (w 0x1964301cbd908b1 0x1d5c3c084050bfa 0x17f636880af14a2 0x180e05784050c05))))) (q (q (q (q (w 0x94448284a507fd 0x17ec40985e100f6 0x196432888450b6a 0x2642fe802d0c06) (w 0x1014394876f015e 0x29443ab87810da2 0xfac4408772815f 0x16fc4398989153a)) (q (w 0xeb44fb43ff8202 0x1145ec83fe894b 0x2b443b8877b0e1a 0x1d5a1ffc0110026) (w 0x11522dac851129e 0x2114326810307a2 0x10bc1c086351196 0xe742168427069e))) (q (q (w 0x1141ff80cd0b6a 0x1dc43b9870d001e 0x4c56884a515a6 0x7421e8c7750022) (w 0x4145db84fb0062 0x10b40528161073a 0xd3c60180d50eae 0x21142fd88730702)) (q (w 0x13e402286470c86 0xc625287730ede 0x32454e82670a65 0x5841ec83eb08a2) (w 0xc44a78757014a 0x16c3b88ad3005a 0x1dd4553889d163a 0x12943b983d1020e)))) (q (q (q (w 0x4c568877b0e1a 0x1140078011000e 0x7465ec87748063 0x294a1e8c2c71631) (w 0x2c5c18a43ff858e 0x11c53d4533949a 0x154c12c41f183e2 0x16d659286d88aa7)) (q (w 0x1d3223bc39708ed 0x79c56045fd83e6 0x180e42782eb005a 0x160c38282230b51) (w 0x2272313c259139e 0xf8437b46398b0e 0x1c141d685a88c83 0x2b442d4466d8b06))) (q (q (w 0x1b5c2f6468982f2 0x1b9c02980a51762 0x1bdc37886e90df2 0x189c37685830e0a) (w 0x1bfa2f6c5870dde 0xb4344868b8aba 0x1c14379889d0bda 0x19b437a85870b06)) (q (w 0x115c2ae89e48d13 0x225c439864d06f6 0xfb405283db0c86 0x22742d186e707e2) (w 0x160c38286f10df2 0x161c1c6831f073a 0x1bd437b86270dda 0x1a2437e86f30cda))))))) (q (q (q (q (q (q (w 0xb42f686f286f7 0x22742ae86ff0d4e 0x19b437a85830e0a 0x17b62c3837b0032) (w 0x25a436481390191 0x5c00685ed1646 0x1bbc37b837b062e 0x1bd431386ed0b0e)) (q (w 0x164c379437b8cda 0x225c55286e68bdb 0xfac32084590c9a 0xe7433686f506f6) (w 0x1bdc44e86270dda 0x2a74379437b8b0e 0x27dc24b86f50dfa 0x1882320c0450022))) (q (q (w 0xbac129866d82b6 0x1b2437a8271013a 0x189c3768411080e 0x101e2c386ef113a) (w 0x14bc01683690895 0x23bc016452f8d1a 0x103c33380930d92 0x1bf4297805507d2)) (q (w 0x145c492845b042a 0x157438086ff0a26 0x190420386f30ab6 0x17ec46588970ff2) (w 0x116432c864d0c16 0x1c141f585510a9a 0x227431386ed0b06 0xdec2c386f70dde)))) (q (q (q (w 0xda41db86e6880f 0x18c41a784250896 0x157437f86f7153a 0x24921b4c5830e0a) (w 0xda437e881d0a96 0x156c2ae87010dfe 0x1b9a1b4c5830e0a 0x14be58380cd0c7e)) (q (w 0xc7c39285691379 0x126c25786fd0c42 0x10842ac892508b6 0x1bbc44e830b0a5a) (w 0x156c38085870dee 0x271c37a855d0dfe 0x10862c1870506f6 0x2114326852f08ad))) (q (q (w 0xda4257c6351196 0x227431386ed0842 0x271c37a85870dee 0x1bda1b4c37b080e) (w 0xda437944af895e 0x2a3c33c870086d3 0x2a7437e855b0aba 0x12bc1b480450de6)) (q (w 0x1c1420389c70dea 0x227431386ed0b06 0x16a21b4c37b0b0e 0x31c21080910826) (w 0x1b24006801706f6 0x6431084b504e2 0x1bdc44e83690026 0x189c37685830e0a))))) (q (q (q (q (w 0x1c021bdc5870dde 0x103c197855b15aa 0x1b241bd8551067e 0x157437f84b504e2) (w 0xda400980190c42 0x160c38286f7113a 0x161c37786270dda 0xcbe37b83e10de6)) (q (w 0x1621b4c3ad160d 0xcbc56b82370352 0x1bcc18686ae86f7 0xa7c04c819115f6) (w 0x99c2c386ef0dda 0x180a14fc6c9065e 0xc3660786f3164e 0x161c37786f70526))) (q (q (w 0xc32203c32f04ce 0x1bdc203829f053a 0xdec19782670dde 0xa763738587113a) (w 0x99c37b89d90de5 0xb42c386ef065e 0xa762c3889d053a 0x18042dd81650201)) (q (w 0xa4c0ac86f30c06 0x161c37786fb0512 0x18e4066832f04ce 0xa7421784290dce) (w 0x180419186f482cb 0x15b438082e71862 0x1b9c0b286ed0ab6 0x99c2c386ef0e0a)))) (q (q (q (w 0x160c21480cd065e 0x59631c829d085e 0x16ec37388370de5 0x1abc0ff82eb0c02) (w 0x10a4066863902ca 0x161c377829d085e 0x303a0b2c32f04ce 0xdec3d686ad031a)) (q (w 0x1abc0228053005a 0x1bec379895f0d2a 0x594373834f065e 0x2ac214ec6f707c2) (w 0x180437988cb037a 0xa4c12b8c0f0c06 0xd3c13386ef0dee 0x23e42c1859b02ca))) (q (q (w 0xcbc31c829d019a 0x115a0b2c6e70b0e 0x15411283e106d2 0x1824442886f0c66) (w 0x85413386f70c02 0x33447c85830b36 0x161c1978639053a 0x5960b286ed0dce)) (q (w 0x79c0168b430d15 0x18e40b282eb109e 0x161c37785830e0a 0x25020b2c32f04ce) (w 0x28c44e341bd829e 0xa7602a83ad04af 0x1ab214fc0151525 0x2a8c01b8c0309d2)))))) (q (q (q (q (q (w 0x7fc4fa430d82ea 0x59437d830c8647 0x2c8c24e8322861b 0x2a3c02d86fd0d5e) (w 0x1bdc44e81650e06 0xf844fa432385be 0xb7c37b889d09d6 0xcbe0b28703093a)) (q (w 0x2f2c32880d30bd9 0x1274197862102b6 0x1bdc44e86ed0e06 0x59418684eb0646) (w 0x5e4170432f85be 0xc8c19786fd05c3 0xc360b2830d09d6 0x17f2170ca8f05c1))) (q (q (w 0x34e379838d01a6 0x1c0c24e86f7113a 0xb7c186802d02ca 0x5ec06e82628647) (w 0x124c0cb8b3281bb 0xa845088acc865f 0xda61978173159e 0x2441e482490a29)) (q (w 0x1bd45c386c9018e 0x124418588ed0936 0x2c00c883f0d52 0x1bb438186fb02b6) (w 0x1bf414f80dd06d2 0xda60b282df0646 0x9fc0838af10d5d 0x1a5c30588e9109e)))) (q (q (q (w 0x2bcc37b427f8d36 0x64c37986f504fe 0x34196849b029a 0xda424c84931666) (w 0xa7c06e86ed09d6 0xb419186fd151e 0x9fe0b28703061a 0x2cec1568b1b17fd)) (q (w 0x2ccc0a7814d0d1e 0x161437d80190656 0x5360b2827f0dde 0x1b9c08380a51821) (w 0x1bcc1f986c918aa 0x2a240ad86f5170e 0x20fc35484990616 0x126c2ae86ff029a))) (q (q (w 0x161438287030df6 0xb8437586f7053e 0x1bbc11986ed02ca 0x1baa0a6c9b504fe) (w 0x122437f8161108e 0x1c1432188390aba 0x1b245f18824861b 0x1c0c1f080a90b9e)) (q (w 0xc341ec432382ca 0x12741f986f3063e 0x152186c1650e06 0x6c049830d0646) (w 0x15a44e08bfc861b 0x1bf424e85f30ace 0xc8e0b2870307e6 0x1bdc195c5850e0a))))) (q (q (q (q (w 0x5940a683e1053a 0x9fc37786f70b0a 0x1264191829c829b 0x534006800b07c2) (w 0x1bbc2c287050dee 0xfa20a6c16504fe 0x9fe0068009075a 0x6661a581990961)) (q (w 0x1a443fc8b2d0c6d 0xa760b287030dea 0x98c275832b0ddd 0x127414e854904ce) (w 0xf840cc84970dfa 0xfcc004800b001a 0xa760b287030dea 0x594133826309d5))) (q (q (w 0x116c14e86f68657 0x17ca13fc27f029a 0x30c42178a2f07d6 0x20d214ec1650e06) (w 0xc340b085cf062e 0x24f437583eb103e 0x1bec3338a2f094a 0x8cc376827f0e06)) (q (w 0x119437e81650b12 0xa741ab83ad029a 0x1c0c37e849d0ac6 0x1194191805502ca) (w 0x1a2c379838d029a 0x173c51f84ea84ff 0xa760b2870304ce 0x15213fc27f0ded)))) (q (q (q (w 0x1c0c1f583f318b2 0x17b2186c6f702ca 0x152434c886f113a 0x594381849d061a) (w 0x9fc38285850dee 0x1bd455686e6861b 0x88c4fb86ed113a 0x119402c82150a22)) (q (w 0x16140a6830d0dfa 0xc36022827f0e0a 0x2a44fa864b07cd 0x2b9c02a83e1113a) (w 0x59438183eb07e6 0x13d2191c6ef0dee 0x121c0ad83e10c42 0x1a4434b87f911d2))) (q (q (w 0x1c0c24e83230a92 0x1bdc0a6845b02ca 0x9fc38285850dde 0x19b442e4323861a) (w 0x182c2fd86ed05d6 0x16432c82150446 0x1bdc0b2870308b2 0x9fc38285850dde)) (q (w 0x161444e430d861a 0x1bdc1f0830c8697 0x119413f87050696 0x215402a414d829a) (w 0x5341f583f315ce 0x53637b81650e06 0x5360a683230df9 0x12740ba80d30dd5)))))))) (q (q (q (q (q (q (q (w 0x29c37e889d0656 0x5342e784eb053a 0x1c142c286f70dde 0x34e0b2870304fe) (w 0x16140a6c55b0e09 0xa76069870104ff 0x31943758c5303c5 0xe3414e86ef0656)) (q (w 0x2a40b28703093a 0x23b400c86fd0de6 0x15405483e718b2 0x59438183f315ce) (w 0xb7c44e86f707d6 0xa7413f86ee853b 0x213a14ec0d30e02 0xe4c21d40f181e2))) (q (q (w 0x152422c84550672 0x1824409886f1206 0xc360f982eb0c0a 0x182437b886f0bd9) (w 0xa740698035195a 0x29c43843238dde 0xc8c13385cf09d6 0xc8e37781650e06)) (q (w 0x156c01a8ae10e09 0xb8c23480d30e02 0x173c2758a3f014e 0x1c0c06986fb04ce) (w 0xc32195c6ef02ca 0x1c0c37886f90ac6 0xa74069870102ca 0x1bac195814d0dee)))) (q (q (q (w 0x1bbc06987010646 0x34c380827f113a 0x1b645c387c281a7 0x30443d1414d8ebe) (w 0x2dc3e087e9080a 0x8cc3b480990b0e 0x67464e84be82cb 0x1d4213fc2331306)) (q (w 0x17a20b2c71f02ca 0x7d43e8886300ca 0x260c0ce8047808e 0x4d409886c30e02) (w 0x19605b871f0466 0x84413f80931365 0x2dc03282f903ce 0x1d440b286e10f82))) (q (q (w 0x54c0a789330e3e 0x8cc112823b046e 0x59664e810080cb 0x5c00a874f092d) (w 0x9fe00e80c10196 0x26451d8279133d 0x11a413f86e1053b 0xbdc1088b7b0fd2)) (q (w 0x8543b485870b0a 0x8dc0a9814f0e3e 0x33411982250476 0x3543808035055a) (w 0x20b4661421180ca 0x1b8409a86c31842 0x1f043f48439053a 0xbe42c285870fd6))))) (q (q (q (q (w 0x35438080b70422 0x89411b8065019a 0x1d4410a871f1266 0x1faa032c2330ed2) (w 0x161405b87c11956 0x2fb2108c5bb0c9a 0x844380427f80ca 0x42c610421184fe)) (q (w 0x1d4405b81648217 0x102404841658422 0x1ecc04980c90182 0x84605b88ff0206) (w 0x8442dd864d1951 0x1b0c0128af1008a 0xbbc0ce8439008e 0x306c16382f105da))) (q (q (w 0xadc3e087010592 0x1fac05b85c30562 0x1d440b280cd1176 0x11e38f80650466) (w 0xee41ca839300f9 0x241422a84590166 0x1d0c3e08279080a 0x19342c387e904f2)) (q (w 0x16f42dd88130b62 0x1f3c3c880990206 0x1c7c37082330ed2 0x4543e04065808e) (w 0x11c032871f0dc2 0x2192023c7511942 0x10e414640658132 0x1cdc1c683bf085e)))) (q (q (q (w 0x7cc3e087cf0f22 0x1e8c3a880470efe 0x10bc3a58ab080fb 0x14c3f183bf0c6a) (w 0x1f438080d50f46 0x1f043e787910e6e 0x11c3bf81f3016e 0x4bc05e40478ea2)) (q (w 0xc7c1f983d880fb 0xd3c21789e28167 0x109205ec42d084e 0x16ec1a7864d1856) (w 0x2f406681010d2a 0x10e42198560825f 0xd425987cf0f22 0x11e023871e82cb))) (q (q (w 0x150427985710fd1 0x3c42342118cf6 0x11c01a827f802a 0xbb613c8252851b) (w 0x115a177c29504c1 0x180432682e90422 0x80c1038aba8423 0x185419242f1808e)) (q (w 0x10dc32a88b513aa 0x116422b89a907f6 0x182446588e910de 0xbde1c686010c0e) (w 0xc360238b430069 0x1fac304856919cd 0x2ae416882e90cba 0x2dc023805f05e2)))))) (q (q (q (q (q (w 0xb4615c830d03ce 0x70c0a782c70425 0x232c12388c28647 0x11432e821109aa) (w 0x2aec1028ce50efe 0xd405b80470646 0xb440e182b903ce 0x91e3d1830d071a)) (q (w 0xe5c3d18c790421 0xbc455e86c30efe 0x33418681e7016e 0xd4123871f1492) (w 0xd740b24211808e 0x2fec1be812d0dae 0x1a9c02286c30f46 0x21cc12a815b108e))) (q (q (w 0x18fc2de85bf10f2 0x84410e8769014a 0xabc10a80cd016e 0x35438081a90e3e) (w 0x11c01a82471492 0x10dc19981648423 0x2dc09688d50bfe 0x354380871f019a)) (q (w 0x11c01a82471492 0x103c0634165871a 0x30dc4b386e10fd2 0x2ae4353815b0016) (w 0xd405b80470d86 0x8ec3b4828d03ce 0x1b0c178821d15ae 0x8443d987a302ca)))) (q (q (q (w 0x91c15782150e3e 0xc3401a80470352 0x64c0c58496808f 0x5960bc86a6816f) (w 0x1f02108c1c31711 0x8441574047808e 0x8460bb81df16fe 0x125c1be849b123d)) (q (w 0xd3c35b80130722 0x6445a684d90406 0x79c42380450ef2 0x6a40bb877103be) (w 0x5dc4238b750466 0x91c64288a6848f 0x91e119873f0352 0x444647428d806a))) (q (q (w 0xb46601828c8223 0x6ec14684830425 0x5dc16881e311ba 0x1620ddc2330e7e) (w 0x80c1038ac9043e 0xa3411982470e7e 0x1cfc0dd84810376 0xef428b41bb8466)) (q (w 0x2b440234247878e 0xb465ee86d8851b 0xbe2178ca77008d 0x8cc08388e70546) (w 0x8f611e8bec8547 0x14dc29d83ad0cc9 0x1b442c28587047a 0xeb418d423d85a2))))) (q (q (q (q (w 0x1b4411e858517de 0x129403b423d85a2 0xeb44e38b130fea 0xbe40ca8bef0db6) (w 0x8f42c382a3041a 0x1b4408386cb0b0a 0x1b4416586d905a2 0x1b645f18ba505a2)) (q (w 0xa8e5a786b4847b 0xdfa168c5730d89 0x4643e1430d8c6a 0x1e6218dc7210d8a) (w 0x1ef43af86bf0b6e 0x2d7a195cb390e8e 0x16742de819d10f2 0x532199c1610206))) (q (q (w 0x1f0c54b87bd093a 0x2edc0c181d6829b 0x179c2de887902ba 0x2ecc3c241838b7e) (w 0xce643982fb05fa 0x27ba1a5c51b008d 0x141c1a54369873a 0x33721a5c39d08b6)) (q (w 0xdee26584cd069e 0x16da024c0491845 0x79c0ef43978722 0x11b416a80868773) (w 0xb560b580111682 0x2941decbaf0f69 0xee4022800f10d6 0x286c3ea82d503ba)))) (q (q (q (w 0xacc15c89510ed6 0xe8404983bc83bb 0x2bfc2dd82d10206 0x70c1748b410c02) (w 0xae43ea81dd03ce 0x286c159876b0e42 0x2bfc5a041dd92a2 0x1ffc08b82d30d8a)) (q (w 0xacc50d878103ba 0x2e6460a41dd8e42 0x286c3ea81dd115e 0x246401a41dd8566) (w 0x1b1408b83910cba 0xee43908b7700b6 0x24cc11981750f02 0x77423487a50572))) (q (q (w 0x2d020eec2b70566 0x6a450d8ce515c6 0x2d040e18a5e85ab 0xb540d48a1b0566) (w 0x9fc53e893285ab 0x2b5456c82b3056e 0x77452e816d0326 0x19fa0b6c1a905aa)) (q (w 0x29f408b849b04ce 0x1e940e781bb11b6 0x26408842d58e42 0x31c34286e3108a) (w 0x216c24d8b151542 0x9fc5a181e70f4a 0x53c3b58a410d8a 0x6a456889910476))))))) (q (q (q (q (q (q (w 0x9fc5a181e705aa 0x6f2088c6c50e42 0x11a44c88bbf0b0a 0x61a16ac2a90352) (w 0x1e0408b895f15f2 0x1f5416a8221115e 0x5b45a187a5019a 0x2bd20c3c6c50e42)) (q (w 0x1e042348117179e 0x4440c38233109a 0x4c00387210d8a 0xaa45a181db00b6) (w 0x6a43d2816d019a 0x1e0408b8c9a8223 0x29840f38323115e 0x3343ea80450e42))) (q (q (w 0x44415782b902da 0x44602d86c50352 0xd208bc585010d 0x44408b416d894a) (w 0x5b6088816c822f 0x30320c3c1110069 0x7fc4e280491922 0x9a447488730722)) (q (w 0xe8455685bf04de 0x854111876b014a 0x61c3d2873900b2 0x45c3c0816d0f6a) (w 0x11402d86c50636 0x32a024c7210222 0x45e0cc84b1032e 0x1b920b6c80d0915)))) (q (q (q (w 0x1f6a0c3c6df0aba 0xc7c59581db8aba 0x4ec47d42a98aaa 0x11a09fc13d027e) (w 0x113439042d5918e 0xe461d680468647 0x11a10fc21f008d 0x145402342218442)) (q (w 0xee62898046875b 0x11a1dec517008d 0x119402343c78a32 0x101e27c853887c3) (w 0x11a209c4f908d5 0x144402344218a1a 0x89627c8224889b 0x11a22cc52b008d))) (q (q (w 0x13e41d743ab8756 0x11962878046875f 0x11a111c223008d 0x24dc023446b8a5a) (w 0x120e27c89168903 0x11a234c4f908d1 0x276c023449992c2 0x12d64a78046895f)) (q (w 0x11a274ca0d008d 0x220402344eb8d02 0x143627c8a1c8a0f 0x11a01bc037008d) (w 0x296c023450f94f2 0x144e27c8a7e8a23 0x11a28acacd008d 0x28bc0234517968a))))) (q (q (q (q (w 0x146e55780468a33 0x11a295c993008d 0x199c023452d909a 0x14de51c80468a5f) (w 0x11a29cc959008d 0xf4c023453b975e 0x1506402804687a7 0x26421a0c341008d)) (q (w 0x2494023454b89f2 0x15865ff80468a9b 0x11a2b4cc31008d 0x2a0c02345719902) (w 0x16a64a880468ae7 0x11a2dbc4f90ea5 0x13e407142ab8556 0x173e56a804681c7))) (q (q (w 0x11a2f6ca45008d 0x1fec02343218642 0x17fe27c89828bfb 0xd2084c109008d) (w 0x11fc023403589f2 0x180e27c8bee88ff 0x11a30ac8b9008d 0x13e456e462199e2)) (q (w 0x139627c84e48c4f 0x11a0b4c169008d 0xffc02343d187a2 0x13e6299804687ff) (w 0x11a018c031008d 0x95c02343a98752 0x1296252804684af 0x6a023c247008d)))) (q (q (q (w 0x28f420d83dd0692 0xf7622682ae848f 0x47608e85770759 0x41220dc39115d5) (w 0x325c2784533913e 0xe54227457789e6 0x1bfc087871c889f 0x1906087870a8c73)) (q (w 0x1614321c55b0ed9 0x207c66280348c97 0x19562ad876d0ec6 0x1d7c332c2f70eb5) (w 0x1d8401a855f195a 0x156c3b583cf0eb2 0x20bc376870b021a 0x195632587570caa))) (q (q (w 0x156c01a8cc50ed9 0x19563b18655140e 0x1a0a333c5830c85 0x207c0ce866d89be) (w 0xaec15f81290ad6 0x1d5c4db81f3109e 0x182c2d0876d0b0a 0x115432c855b006a)) (q (w 0xfac3b187270ec2 0x199c32a802d0dda 0xe543a6412988fa 0x1994140456b8946) (w 0x1d5c0f9856b0c2e 0x1c9c3b0855f0b0a 0x1dac1e783eb0eb2 0x10e421b84330eda)))))) (q (q (q (q (q (w 0x195401686ed0252 0x1d7c37686410cce 0x127452c874c8253 0x192c3ab812503e6) (w 0x1dac09487650ebe 0xfac32a802d0cce 0x164c3ad41298dda 0x128c22f428187d6)) (q (w 0xba427a84f3057e 0xcc418c89e088bf 0x78413e80450b32 0x7e40168cad0352) (w 0x117c0f381f303fa 0x1d843b5875b071a 0x1541f587590e4e 0x16143ab84330ac6))) (q (q (w 0x157c47480350b06 0xa0432c86530c16 0x1bb432086ed0252 0x22fc06d81f683c3) (w 0x1d1415181ff025a 0xfac09286b50eb6 0x12740b2876481b7 0x115432988e909ea)) (q (w 0xefc01682c107d6 0x1d8450a876b071a 0x36c3b187590e4e 0x16143ab8125006a) (w 0x143206dc6ed03c2 0x49618783570882 0x1d6c06d8583082d 0x1c2c0948035024a)))) (q (q (q (w 0x1b3a06dc6430ebe 0x23341d78115103e 0xeec5ac8053069e 0x1114016875b0e16) (w 0x1db45e8895b188e 0x1d8c2ad803501aa 0x36e3af80db07d6 0x49643e83f5130d)) (q (w 0x1d7a094ca550d9d 0x1d5a096c70b021e 0x7de4aa81e18b0a 0x1ad2096c12d0dd9) (w 0x15740a441f99426 0x1cf43ad88150293 0x1544aa87570412 0x1d8c06583eb103e))) (q (q (w 0x79c0fb876d020e 0x25543ab41ff8ebe 0x22c18cc8590583 0x1dc01d81ff08bf) (w 0x7fe096810700e2 0x41c07582f90581 0x3a45a344a3825a 0x25541dd875705f2)) (q (w 0x128c0658343062a 0x4b41b981070ec6 0xb6442c406b80d6 0x32c3fa806d0582) (w 0x117c09681070ec6 0x41c0ff806b00de 0x36c2b4406b825a 0x66c06483450c1e))))) (q (q (q (q (w 0x4b452b8011001e 0x41c4aa875705f2 0x1d5c17c858701da 0x1ac033808d12aa) (w 0x302033c107025a 0x41c033806d801e 0x41c036406780d6 0x128c03c406b80d6)) (q (w 0xc640358067020e 0x19e096806b0116 0x7dc06a856f0605 0x25543ab806714c6) (w 0x295c1604067825a 0x1ae0338025025a 0x9c3b1843f0259 0x216417c406d80ce))) (q (q (w 0x4b4083808b0176 0x1a453182f88177 0x2ec03680f90072 0x19c03589550eae) (w 0x4a40fc812d020e 0x1a61ab856880cf 0x17aa035c3e1177d 0x1b60f784a102be)) (q (w 0x2ee183801d0195 0x40a074c33f1501 0x924048412992d6 0x147428d412d8796) (w 0x1d9431b882b08b6 0x1d8c2838573062e 0x24742c28a5082bf 0x11040af84f9103e)))) (q (q (q (w 0x19343fc8763087a 0x10bc22a86511026 0x5f20afc76b00ce 0x19c2c2875714a2) (w 0x24c155876b0e16 0x334283875f07d6 0xe441f484270152 0x1db46768aaa82fb)) (q (w 0x1bb4066870b02fa 0x24c0338b13084e 0x1d7c1f5839107d2 0x281c28c417d8a0e) (w 0x7de3b1839112e6 0x1c40398859026d 0x1141f4800d0546 0x19c07f81010126))) (q (q (w 0x115432685bb0e16 0xddc28c847f07d6 0x33406a844b06de 0xe4403384af03ee) (w 0x1ce275842f0a1e 0x204c24a882b0ec9 0x19441a083290ed6 0x1cc22a88a90556)) (q (w 0x146449e83eb0ebe 0x14743b1839100ce 0x1d7a039c42f0a36 0xfac0fbc75b134e) (w 0x5f41a783170a32 0x1ce03380730ad2 0x19c1f4831703ed 0xfac2b4834f0722))))))))) (q (q (q (q (q (q (q (q (w 0xa0428c417d8a32 0x3fc2dd864d0ebe 0x5f404980670e16 0x5f61c88427019a) (w 0xa8c39e86a708cd 0xc5c1988815065a 0x13c385875b00ce 0x334385893d0c5a)) (q (w 0x1cc1c883b50902 0x5f43af838d085e 0x19c1f5875b0ec6 0x57c49e8b70809f) (w 0xf0c03980d70896 0x102c1a083eb0ebe 0xe440be804f0612 0x13e42f9876480e7))) (q (q (w 0x11143b6855d0ece 0xe3421780730dda 0xc241f5875b0ebe 0x102c3b5876302fa) (w 0x135a027c519009e 0x8ec11240738762 0x3020afc2b101ea 0x11d457b40218042)) (q (w 0x7de29a879882fb 0x6820fcc27305cd 0x14c38c41ff8366 0x2f3401681f306f6) (w 0x544564847908ea 0x1e741c6815502ae 0x18cc38c42818f76 0x12742a4869b0bf6)))) (q (q (q (w 0x2b243ea84191866 0x5440ab81551166 0x8543e485830ec6 0x1f342ae87d900b2) (w 0x14ac0a881550a36 0xa0423a847b006a 0x1614140c17d02ae 0xe3459487c88557)) (q (w 0x30cc3ce817d069e 0xe7466884cb1166 0x157430a88a30f9a 0x11e423a8587182e) (w 0xaac45b82810466 0x1eec0ab815502a2 0x55633d84f482a3 0x1520abcbd50fd9))) (q (q (w 0x24c18b83df07b6 0x54418a417d873a 0xaae0a888408503 0x2572160c151103d) (w 0x54447b431582a2 0xcfe0a8883e8633 0x281a0acc15102b1 0x5443fa434182a2)) (q (w 0xdee0a8843e86ef 0x248a1d8c1511429 0x54445743b582a2 0xf0e0a88b4c8777) (w 0x24fa1e5c15116c9 0x544171440b82a2 0x10660a8853a85c7 0x28ca030c15100c1))))) (q (q (q (q (w 0x5445b3443f82a2 0xc1e0a883068897 0x13e2044c1510111 0x54405d445f82a2) (w 0x54604e82ec8177 0xffa176c5850eb9 0x157438e88530ab6 0x2afc2c281cf0e46)) (q (w 0x184a100c2050402 0xf2c12c4447888e 0x187a23ac1530512 0x1e2223cc787014a) (w 0x126c4a6447b8236 0x125623d870e8903 0x1e12251c76f109e 0x1e2417e82fb0fe6))) (q (q (w 0x180425144d79196 0x128e3b7827309ae 0x128c275c5830f25 0x2452251c55d0f2a) (w 0x1c3a27cc30105f6 0x7cc0eb825301f6 0x12543b740fb84e6 0x14362c18794892b)) (q (w 0xbac19cc3390c0d 0x9cc38781f308f6 0x156c286450f8f26 0x14363a0876f0a1e) (w 0x1e14029838d10ed 0x143e17e8a8d033a 0x35437883390985 0x1e540f987890a1e)))) (q (q (q (w 0x1dbc24a83e10b06 0x1d04251878f0e1e 0x6c441143398a1a 0xbac174826904de) (w 0x182c2d0884b092a 0xce43c684f90cd6 0x7cc000872b0f16 0xce63a084a30ede)) (q (w 0x16842fd80fb109d 0x58431b866b0c16 0x143e139830105f6 0x8d427888190a89) (w 0x5742e785910936 0x14ae395878b02b6 0x3ec2fb88e917bd 0xb5426a83e103e6))) (q (q (w 0x3ee3a0850f0f1a 0x19ec12788610455 0x3ec2f2882110f2 0x68426a85d90a56) (w 0x1e2c0ce81b105aa 0x7cc00180010e56 0x1e3c287878d04e6 0x25dc2a240018e82)) (q (w 0x93c10a83ad0a3a 0xe43c881307c2 0x13d42a484510f11 0xc0ad85cf0936) (w 0x179441088130cf6 0x94405886d281f7 0xeb40be82150192 0x152428e83eb0a9a)))))) (q (q (q (q (q (w 0x204c43c88910a8a 0x1ae2058c10707c2 0x13d41c1806300ee 0x6640c980b10cfa) (w 0x173c599832f0936 0x7540ad8045051a 0x7cc00080fb03a6 0x143c3c683e104e6)) (q (w 0x41c3c787410f26 0x126c0cc80b08003 0x56c14685cf065e 0x417286050006) (w 0x1e341f0827303e6 0x1e3c3a087930a1e 0xbac26b86008003 0xce43c982730002))) (q (q (w 0x1d04251876f03e6 0x1fcc3c440018a1a 0x161c3c9400390ea 0xbec1c688a107e6) (w 0x43c482ff05fa 0x95a031c7850f0e 0x13e43c7878d07c2 0x1fcc31789390aba)) (q (w 0x1e542ad83910f12 0xbf417d85870b0a 0x1d04000878500c6 0x18e23c870e8003) (w 0x2c63c9863711ae 0x3ee23481470069 0x12541af824d1959 0x211c2c380450ede)))) (q (q (q (w 0x18d4305870f0002 0x56c17d82fd0fe6 0x146c22c8794828f 0x51c3c784670aba) (w 0x18dc245879301f6 0x1e243f9862f1272 0x418082fd05f6 0x2c207dc7850f1a)) (q (w 0x1e3c2ae87950b06 0xa058c30105f6 0xe3c282fd05f6 0xe04317889100c5) (w 0x417e8847008a 0x122c0ad80fb0f0a 0xbec18080030cd2 0x3ec3c680b10f1a))) (q (q (w 0x1fcc2248cac8007 0x11ec3c9878904e6 0x161438785830ede 0x156c3ca82fd05f6) (w 0x18e3c28001006a 0xf4c570814502b1 0x1ae1f0806b0352 0x2a9c34e40b18002)) (q (w 0x77c022805b0776 0x334156870f03ca 0x5e4170844d15d6 0x43c282fd05f6) (w 0x175c2ae87950b06 0x18c058878f00b2 0x24c17740018006 0xfcc30f86d30f26))))) (q (q (q (q (w 0x18bc450889107ea 0xbf417d87f3071a 0x1e1c000875905fe 0x43ac82230f0a) (w 0x4ac4d340038f12 0x146423f83eb0da6 0x8cc3b782fd05f6 0xc3c480010eb2)) (q (w 0x18dc514878c80c7 0x18bc49c80630f26 0xc0417e82fb0fe6 0xe443c480010eb2) (w 0x145a001c7850006 0x9fc3a040639712 0x24c01a878511a6 0x1c3c08d82fd05f6))) (q (q (w 0x43ac82330ede 0x13aa058c0030f12 0xbec5e684d5137e 0x1e543c280350602) (w 0x25207dc0030ab6 0x2ecc31a814583e6 0x1e1407d874100a6 0x1c3c08d82fd05f6)) (q (w 0x43ac82330ede 0xc3c684690f12 0xbec3f940b18162 0x302c17440fb85fa) (w 0x1140f3860b0d3a 0x3ec42381df0c6a 0xbf417d81770352 0x8cc3b7870f0236)))) (q (q (q (w 0x2c401a87850f12 0xe00087590006 0x14c31a80930289 0xc3a08bb311a6) (w 0x1e24387811b0f0a 0x8cc3b782fd05f6 0x1b32000c0010eb2 0xe3424e85a309fa)) (q (w 0x1f142c287748007 0x3ee05581588163 0x51636a8cb90f2d 0x84a0a3c80f0201) (w 0x6a40d281df02fe 0x5f62348035177e 0x98c174836b1339 0x16ec133860104be))) (q (q (w 0x1140f38101028e 0x6ec0d4884703be 0x74e01a8177039e 0x74c0ba827f02f9) (w 0x5d43538233006a 0xc944ea417d806a 0x172c2df861d10e6 0xe3420183fd0bc2)) (q (w 0xf3c2af835b0f8a 0x1c8c3d3847d0fae 0x74e00086030ab6 0x204c43c89ab0a89) (w 0xa042548bea8457 0x125c016805303a6 0x1c8c3b6827f0152 0x282c47683a7002a))))))) (q (q (q (q (q (q (w 0x1e9c01a89c7065a 0x180a0e9c55b07d6 0x10a43e2872319ae 0xe9c14083570152) (w 0x1f12126c55b006a 0x6742ce825f822a 0x14c66087830a26 0x1db405487230c06)) (q (w 0x5843d380930ab6 0xd42348bbf005a 0x156c3b681d30fc2 0xbbe1f583e485cb) (w 0x10bc5e188bd03b1 0x10a4030819d0f8a 0xca4140835709a2 0xfac391805307ce))) (q (q (w 0xb40b082ef074e 0x1f8401a8469177e 0x1e9c2ad876d03a6 0x3152172c55b05ca) (w 0x1b9408386c7003a 0x1c1451d81010216 0x7640ce8a988217 0xc3c08585bf0bce)) (q (w 0x58423483eb006a 0x13142ad81d30fc2 0xb42ad87a700a6 0xd40e98469177e) (w 0xc5c590869c85df 0xbbc1a7842307c6 0x14c06a80cd07d6 0x11a45df802d0f4e)))) (q (q (q (w 0x156c391803503a6 0x1e0c2c38b3685df 0x140c6608939090e 0x41429986030b7a) (w 0x14c17780930152 0xb9406687230f4e 0xd45df802d02c2 0x1db40e987e108d2)) (q (w 0xe1422b41058ab6 0x3ec1488bea83a7 0x23e41ab872f02b2 0xf9c1d38b610502) (w 0xd4056898f138e 0xa461f581050ab6 0x14c13388df028d 0x5f41f3802d16c2))) (q (q (w 0x1c14391810d015a 0x1e9c14880cd01aa 0xfac08282330f06 0x237c50041058ab6) (w 0x179c30082330f06 0x14c08085bf0b76 0x434056817d005a 0x33406a87050e46)) (q (w 0x156c3d382330f06 0x5f60d383ca821b 0x1e0c4ce88df1191 0x98c0be815b0466) (w 0xd42ad8267015a 0xd5c1404291821a 0x5ec07483a700c2 0x30b2172ca0b1452))))) (q (q (q (q (w 0x1e0c1ab80890d4a 0xa4417287e10466 0x4342ad8035020a 0x30b411a816285cb) (w 0x22417381ed058a 0x1964305809503d2 0x10bc22187c508aa 0x8cc3c187d70e76)) (q (w 0x41414880ad01ae 0x109a044c3a70ab6 0x10a206bc3a718a2 0x35c172842d0112) (w 0x72c2674089821a 0x281206bc0350566 0x166c06b81cb833a 0x1e9c119878311f2))) (q (q (w 0x5f406b42358ab6 0xd411a826104c6 0x72c3c140d78466 0x1e9c02982910466) (w 0x246c485417d8ab6 0xc6409b81a10692 0xf9c1f483150bba 0x34418b83830b2a)) (q (w 0x21945d9837d00fe 0x18042dd88cb0202 0x29c417381ad0392 0x5f415b82b3133a) (w 0x2b406b834f06ae 0x1e0c39d855f006a 0x1c14148810d0466 0x156c3d380530112)))) (q (q (q (w 0x8cc3c1828f0002 0x1fe2ad87230ab6 0x77c56c81c30425 0x2b40ba86a710e2) (w 0x1fc01681a91492 0x1fe01a8233021a 0x1ff411c40898bfe 0x301a068c11300ca)) (q (w 0x211c01687c51786 0xd3c082893d13ee 0x156c39180350f4e 0x22604480d50846) (w 0x16f427f88131225 0x436166831881af 0x2db46744113938e 0x152a068c05301a2))) (q (q (w 0x1e0c27381530592 0x9fc016872301a2 0xb341f386030f4e 0x271c1d382810652) (w 0x133c2ad807f0eda 0xa72068c089006a 0x1c143918a3b01ae 0x35e2ad80cd01aa)) (q (w 0xd043018c2d0bfe 0x1db408280d10582 0xb2068c55b00fe 0x23a402984f318ea) (w 0x164c1c686531312 0x1c8c06687c51786 0xdd466684290f4e 0x133c26a855b020a)))))) (q (q (q (q (q (w 0x2260688089006a 0x58c22a84ff0f51 0x1f1413c8099022a 0x180c214842f020a) (w 0x10b41d38281059a 0x156c391807f0eda 0x28d41df87c481a3 0x34461685870f06)) (q (w 0xe9c2178281059a 0x1f5c39d842d0852 0x6a4016807f020a 0x156c3918089006a) (w 0x318c21540d18002 0x6a401685870f06 0x3542ad8723006a 0x58e04480d1055a))) (q (q (w 0x35c37282c10225 0x4140688163185a 0x3462ad807f0eda 0x180c6028c110f89) (w 0xb408280930152 0x1c8c04480350352 0x11843f040d78ab6 0x14c06b88ed0216)) (q (w 0xb40ce807f0eda 0xc3c04480350352 0x3542ad872301a2 0x10a42ad87a7019a) (w 0x23b423484ca81af 0xb403f876d049a 0x107c3d383090352 0x22401a855b138e)))) (q (q (q (w 0x35e06880d706ea 0x182443785930f4d 0x161c3c1812b11b2 0xb403f876d020a) (w 0x156c3e280350352 0x22406b840f0c06 0x24e440980ee81af 0x1fc4136867681df)) (q (w 0xe344d184f5036e 0x93c29f810b8f4e 0x1f5c39d855f09fe 0x21e41ad807f0eda) (w 0x30b42f288210cf6 0x156c3e280d101ae 0x164c5f68b208227 0x14243d38723042a))) (q (q (w 0x48405483e9073a 0xcfc3e2845b0226 0x41407787e1065a 0x344184855b00fe) (w 0x178c34380d7185a 0x17a443785e51026 0x1f14085854881df 0x1f8419684970936)) (q (w 0x19ec077815b02c2 0x157c2f288211026 0x1db408287d70e76 0x156c0d4802d00fe) (w 0x3441ad8089006a 0x2122077c0d7185a 0x188c3a68523036e 0xe342af855b0d9a))))) (q (q (q (q (w 0x8945f687a71786 0x126c25887c5029e 0x5843f0832d092e 0x1f5c39d815b02ba) (w 0xb403f876d020a 0x22401a855b0352 0x30b4068835b0612 0x2ef43d340d181ae)) (q (w 0x67407780d103b2 0xd42ad81a9005a 0x13fc34940d18112 0x9cc0ec89e70bca) (w 0x1fc3b68105177a 0x2240d4802d033a 0x1e0c06b8c2d006a 0x752077c55b01a2))) (q (q (w 0x1a6c2d08bbd11be 0xcb424b849b0a92 0x3bc0ad81610fc2 0x6a4016819d020a) (w 0x1e0c1398089006a 0x156c03f876d01a2 0x156c3d380d7185a 0x4644658cb081a3)) (q (w 0x1b1c3e289d10b16 0xb4029834f020a 0x3443d380890352 0x301a06bc55b006a) (w 0x6a4016834f020a 0xd406887a70112 0x90411240898ab6 0x170c16080a9003a)))) (q (q (q (w 0x2c84372878301aa 0x22408381150236 0x3441ab807f0ab6 0x156c3e280d7006a) (w 0x213a03fc55b0e46 0x1074205408985ee 0x35e21185fe81a3 0xe8a077cb951735)) (q (w 0x17fa082c4a700a6 0x4140bd84910992 0xf9c00d842307d6 0xca400f8a3d163a) (w 0x1141858a89059a 0xd455b8b8b1536 0xfac1608104803f 0xfa41f2889d065a))) (q (q (w 0x2adc00f83191626 0x1fc2c185851716 0x7e01a835701a2 0x211c0ba80d71279) (w 0xd400f802d0352 0x5e4234401f808a 0x2e2a068c84715ea 0x2adc58e83eb020a)) (q (w 0x161418a83e70b06 0x1fc234866f01af 0x11400f80d1005a 0x712082c019006a) (w 0xc5440d810b826e 0x1c8416780888227 0x22600087170e22 0x32cc66a8809109d)))))))) (q (q (q (q (q (w 0x133c0ce808900a6 0x34c44e811309be 0x24f455b83a71716 0x5ec47685850b06) (w 0x56c00c800b020a 0x33641e7855f0ab6 0x3440168a9b00fe 0x41601a8045003e)) (q (w 0x125c2c181990035 0xc64212401b865a 0x132c06b85790652 0x41400d84690cde) (w 0x7c068802d00fe 0x129a00dc035008a 0x2adc044833d00a6 0x16142c180d30736))) (q (q (w 0x156c00fcb8b17c6 0xb406a83cf0abe 0x2b400a80a904fe 0x22601a807f0036) (w 0x35404485850215 0x11413f802d1536 0x1fc00d80090152 0x19b401a4089806a)) (q (w 0x35e03f808901a3 0x156c00fc01f0215 0x2405683cf0abe 0xb454d80a9002a) (w 0x416022801b04fe 0x19bc23480b7041d 0x161409b808915e2 0x1fc06a80d7034e)))) (q (q (q (w 0xb454d80a90012 0xd400d801704fe 0x38c1584017808a 0x5c4ad81048113) (w 0x1fc16b8585006a 0x22426385fe81af 0x6c056842901ae 0x22603f80170626)) (q (w 0x2242228585003d 0xb454d801712b6 0xf3c2af855b04fe 0x5400480ad00fe) (w 0x11401a801b0152 0x2b8c50d81588013 0xb3a00bc1a919ca 0x97c391401b8b06))) (q (q (w 0x173c24083ac803f 0x8540ad805907c2 0x21e4409825104a6 0x35e1c889c88113) (w 0x1cca071c47501f5 0x3ee09d81411602 0x18fc02280cd002d 0x2a2450741058742)) (q (w 0x54196828c8217 0x69c2a5401581ae 0x20ec2a3411385a6 0x4ae0b081508243) (w 0x165a0a7c0010b29 0x421d415d8002 0x5f6000861682c7 0x163a0dbc0010c31))))) (q (q (q (q (w 0x45ab41c58002 0x72e0008bba8393 0x20a107c0011771 0x44f040838002) (w 0x160008004846b 0x29ea11cc0010a3d 0x464c424d8002 0xa3e0008cb484bf)) (q (w 0x2d2148c0011995 0x41cc40b58002 0xb960008cce853b 0x1f8a177c0010715) (w 0x422742fb8002 0xbfe000838885fb 0xbda0f8c00103e1 0x3542d440018002))) (q (q (w 0xc061b78a7485ef 0x492070c0e10b89 0x54c0894125822a 0xc261fa85308227) (w 0xc2e0528c890c7d 0x109a10cc21904a9 0x74513430f8722 0x4641bd86c70ad2)) (q (w 0x259416087c51786 0x41c1c884a50a72 0x1fc00f86e50e46 0x30e406681468633) (w 0x1e0c111826711be 0xdc19080530466 0xa2e119828a864b 0x162196c3250059)))) (q (q (w 0x70c5cb43398446 0x6a415789df00c6 0xce41118325005a 0xedc19040638e46) (w 0x1c8c080804508da 0x33417386010b76 0x14dc2d482b90386 0x6a61198783034e)) (q (w 0x26c25a81090f6d 0xae406685ab0126 0x68c0d482af0b52 0xa5414988b70dca) (w 0xdc13380630512 0xcb411987830446 0x638e46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337788649274131938465353141693186077),(1,299616249924842123846734176288),(2,153137782305472522),(4,14429347855),(10,129208120172658),(11,129204361576590),(13,1139516271055282206),(15,138546786869273),(16,6789163015433339715732),(22,1425454),(24,1058451475145834560),(26,1917043),(27,12349530226),(32,544755279439118145865691332752),(35,121510330515570),(36,136351187067000),(39,118209714733110),(42,1753174),(44,1917106),(48,111064097464474),(49,1135007719733739552),(50,86441110935733452277014553),(51,12214255649),(52,1058466873141207154),(53,129208119844978),(54,463914745238724622),(57,103366958025213128301256783),(58,62871226962404327608664204),(61,708186330525489717430808944659),(62,4462667441651053929332178511077516),(63,16913195123),(65,56831271426894235268499945912483307554),(66,15704932439),(67,138555110015096),(68,127247965455200005283831830),(74,1072111387911702669827462397966),(75,76473708738656327737770163),(85,16711606441),(87,614089290961820438820022648863),(88,8322285632),(89,103367622153040725921095702),(90,29233222134314316329594321042099601097795785900042),(91,127006882013353),(92,11437274089914821189654),(93,65289115477109534427873425),(94,63474287563835883835883534),(98,65288783476248604570755222),(104,139101979623539),(105,1277980),(107,127008022642802),(108,16913326110),(109,119309226369078),(110,1117019716348993686),(111,1134986279256711183),(112,10470228001),(113,16711606444),(115,121508115734677),(116,127008157278374),(119,8486321985116822626319),(120,29319698108431838816362528),(121,66526426882126),(125,1612415116274950179),(126,1967611635298214628990811881299983),(130,86446866860338396717645855),(133,1040449724912812182),(134,118211661627545),(136,1117021911949369464),(137,1058445979601313907),(139,74961997971732838896312468),(142,1139514621520314482),(144,1400686012351053880),(145,10470162465),(146,29319661219454987001913369),(147,105563317993505),(148,26599578134303431016497166),(149,93696215596118192817561625),(150,16442949781),(151,63472184558449734371762190),(153,66498041368780108440174737),(159,247723820377620494),(162,86446091993499562355712026),(163,19647110820264355939172366),(164,309514329519489537056660905998),(165,14905419600110310195234),(166,74961887138119616733831215),(167,222653386473482),(168,11437526309087280939033),(170,226506375299120),(171,1135043459901522009),(172,12081004712),(174,224852409729034),(175,66497856874319423049252979),(177,37480390175749196260900892),(178,129208119845009),(179,1324114369164148775),(180,1058446529491443826),(182,1292589724481404966),(184,1040455771018895529),(190,1824012830304206920),(191,100617193595030),(193,86743637538542289527496718),(194,58032276701169277657808928),(195,138554169819160),(196,1612345298024603689),(199,6567396710348444925983),(204,16644907145),(208,1342130966025822218),(210,1139539913509036205),(218,1585386372356235296),(219,1837523629186318408),(221,127005874454574),(222,105565264421008),(224,1058470170803470504),(226,216056316706826),(228,1841990941372817435),(229,14942425704640249831496),(230,136355079921832),(232,12885565504),(233,12986944727638216384544),(237,128658296512614),(238,9150620984692910014584),(240,139100435251254),(248,1072086299564918101250582765585),(251,117657945448526),(252,11806461178467179749408),(253,869298093518168209),(255,1342132619454013450),(256,106114751782942),(263,50180385232885341968731617219062284306),(264,8523418179786486702250),(268,11437499269896189689875),(269,1378164161628233746),(271,100617462112370),(272,12148170866),(273,12282388594),(274,100067639189619),(277,127243907144476693860114454),(278,8117432186925086769185),(280,1504313882482171974),(281,1581239),(282,15052993577442286829597),(284,513438948245331978),(286,118207700803608),(287,16980000925),(288,7969808679346279465096),(289,103366957998188231465033759),(290,14832607381),(291,614083851644317516068470046862),(294,8782530966035846037480816169443342),(299,9298276030116445962354),(300,136901547188390),(301,136352327729185),(302,105556404985886),(303,15052993577442018426905),(310,123617129618052973334986786),(315,1121523315976298665),(319,15772016791),(320,14228750536),(322,76170960581241830085353644),(325,1135007719733075999),(326,1058472919313989746),(327,1022662088029581465168818470943),(328,123623216746345976574484494),(334,247617025176164644919093821456),(335,15503999127),(337,819734300642762767),(338,1135035761842987039),(340,1135035764393566279),(341,119311240405195),(350,792729753094307879),(352,119311441690777),(353,1585315452647899166),(354,307039355139001662269479469084),(358,14430052505),(359,1116998272918429726),(360,1116971880478400527),(362,1062978720179241074),(368,136354945843375),(369,101167352086678),(370,15052993577442018517068),(374,15705055328),(375,1837523629186359375),(376,124259243802738),(379,100616723734642),(381,8782530970267713599941270992846879),(382,247617327407619541427951116322),(383,1010265462141132823407404638240),(384,8154384206473894936712),(385,138554170064950),(386,53199119357155448965939336),(387,106115288629401),(388,31133418915283602346598425),(389,26297162157928485549760538),(390,1945599024791339022),(391,120960708722802),(392,114912522731674),(393,139102651064474),(394,118211191816345),(396,1135025313664696353),(397,136349106503713),(400,12281856078),(401,1116976276981882910),(405,8486322024705751253079),(407,1117019716349010086),(408,3579064710502268796942),(409,465496586640511594948123082766),(410,138555176222784),(411,2398324453952106733582),(412,15704973426),(414,127007620407462),(416,136903762043084),(418,15638077643),(421,97863179329587),(422,65289669010057027776749704),(424,19647110851799450009255968),(425,74961887183155610859798560),(426,12175328514744328478730),(431,29319366044502370287796238),(433,1855536377958367264),(434,118211593429015),(436,1364706691409035286),(437,824257149844807831),(438,111611974123661),(443,14832836817),(445,14832697501),(451,6567333650057050447886),(456,14430134386),(459,3800421135786149535761),(463,284756435391235138336973930506),(464,10551929453568162258958),(466,1522279351851835410),(468,968391028141899890),(469,14295916658),(470,134155586650226),(471,117661972979827),(472,136903761952921),(474,139102315430088),(476,134155586912370),(477,106114953126063),(478,134154512908402),(481,100617327837352),(482,23878056036510077672480790),(483,1099002567986659442),(484,116560246309013),(485,101167352086695),(486,36573806432953122299363342),(488,106115020046450),(489,139103388999794),(494,1022433126507692146),(496,129208120270962),(507,136353804386393),(511,106115020177522),(515,1117027411990839411),(521,15705333875),(522,5132053810957543026347911890198560),(523,136354006220952),(524,118207835979890),(525,128657290117234),(528,134705409581170),(536,1116976274834137118),(543,136901614207129),(547,96211629776926),(549,98967926169768),(550,124808731189362),(558,255041945254986797511415685134),(559,1058472920589369458),(561,194621209395299),(562,134704335839346),(563,15705358563),(564,15436898419),(565,136905641074802),(569,9150634526281272058006),(570,16711606453),(571,4612122903329397538833),(575,136903627317362),(577,134704537428083),(578,19647110815760756311769102),(582,23878683266345928245895190),(583,195611453197918226425913270297),(588,124259109388402),(594,14429577330),(595,614087778328423547984385794080),(597,1121523314097250473),(598,136355080093896),(599,9298276030116244635762),(600,136355079848104),(602,100616455241842),(603,117659959230487),(606,36573806509514314957979673),(607,14508844018487257410486286),(608,91284894117780385517895718),(609,11806479192864816627741),(611,15906463915),(620,129206173704365),(621,1040432681274703918),(622,55009666959171736945557530),(624,36572404390318332344270870),(625,1058458625931321514),(626,117661301424243),(627,138554371571884),(628,1139534964968824946),(635,127005875183673),(637,26297162157928486757777430),(643,118761685827698),(645,1035927976699158551),(648,136904365744242),(650,9298276030114432434290),(652,14497276018),(653,134155586953330),(658,129207381934285),(660,871585959133831136440144814112),(662,103366375325810),(663,129207046103154),(665,16624574865262352122691598),(668,118761685434482),(672,1135031363327942770),(673,6774587281134563385326454354542662),(677,846776797584769139),(679,136352328294573),(681,136904835522726),(682,16913350734),(683,65289853522512868277403784),(688,9298217470124734234738),(690,475398294783626893508454113302),(695,129205569691802),(696,1139539910623338610),(698,12618608874393092939858),(699,7464223872398003729398358012690466),(701,127558852329543),(703,13577920657408903618608),(710,36573843362457421347078166),(712,14315123789751604543522),(713,1585320401054588960),(716,15089887040847405711394),(718,14206428078128464511811598),(719,3514655),(720,3547439),(721,31133418919791602369683488),(723,36573806464478870050832398),(724,100616723710066),(726,255044967754003262176997064721),(727,257522661221303457866307723295),(728,3449113),(729,3514649),(730,376370345749260619233137909792),(731,128657223008371),(732,1916979),(733,3383583),(736,1116998272918749241),(737,106114818744474),(739,14647165183078376472610),(740,827014072463315075702471385119),(742,217711624732778),(743,1058473471284396146),(744,3186983),(745,136904701304985),(747,1917109),(751,3350827),(752,10551974489564368805902),(755,3481903),(758,103366375194738),(760,1134975278972657679),(761,37783396438947093528903760),(762,2548015),(765,3547447),(766,100615649935474),(767,100066967896179),(769,138548666589208),(773,3547457),(774,136354006221005),(776,224308694499434),(781,3252579),(784,13356163186),(785,3984965147614729855008),(786,10588822942266880737311),(787,1139510772894089331),(789,2908499),(790,29319845686869884500394006),(792,12322888965331752706122),(796,1053928081825996833),(797,864792845160399020),(798,26296202859679909463449626),(799,10551929453568162258970),(801,138550679855158),(802,3514711),(804,62871263855890825760309384),(807,12987052816778589241376),(811,128654807253146),(813,176478864670768),(814,3984857043629607616544),(817,12987052816778924843040),(823,139103993348301),(824,297137347494716231541116469282),(826,1134992873239355453),(838,108202661326189092844003375),(842,24181431311140196295327758),(847,123617277192009961460531234),(850,36573806468974221797482528),(853,12953559070),(870,36574286156395326617550880),(875,3579060206902842753046),(935,136355079987377),(942,16913350752),(983,569517102317698549896393785358),(1015,12322888965331752706062),(1016,13429788191944845393964),(1017,1504255607157899334),(1020,3383655),(1022,2629919),(1024,26599578080260235488075790),(1027,136354877743200),(1033,3449209),(1034,100059182391311),(1035,36574286156377732283752480),(1037,1117012018828288152),(1040,3383599),(1047,1116992773347090489),(1049,2892087),(1050,36573843430029008950460454),(1052,3481959),(1054,1116998270905163831),(1057,3984857051327128535054),(1058,3547423),(1059,129204361674894),(1061,11142297321521979711530),(1063,1441187618644942880),(1064,26297162157928485549760526),(1066,127008090284185),(1069,127558852591791),(1070,11437526296992653131814),(1073,14508844018487257410519054),(1074,10551893420373096783894),(1077,19647258394216945615552526),(1078,103914385932352),(1079,3514721),(1081,3481935),(1082,3514703),(1084,3449143),(1085,29319845682378930330525721),(1086,86441406191725022686732313),(1087,127008761258153),(1089,2398328957002448109582),(1090,3383607),(1092,11843201539279130247199),(1093,19647073926779507122053142),(1095,195611453197918226425913270294),(1096,3449175),(1097,2810143),(1099,3383639),(1100,127008761258150),(1101,2547999),(1102,12886179873),(1104,26599578134329822517215302),(1109,1117010367546597430),(1121,129758144315567),(1125,3383631),(1128,31435871776156540622946342),(1130,24181431293125797785845777),(1133,1044962120432017583),(1135,1135012667535532079),(1136,1612355193964904486),(1137,19647110820264355939139598),(1138,14508844000472858901004302),(1140,3481969),(1141,233653200879664),(1143,19647073935791654179119126),(1144,1116994424628682904),(1145,10335445067),(1146,972895731307823254),(1149,16624574905800796888285198),(1153,13872496542212319518776),(1154,13872496542762679066649),(1156,9150639008432972570679),(1157,19647258394225192691040270),(1159,1116976274834137143),(1162,13208332681418425950255),(1171,1445686270402904086),(1173,15771983918),(1180,3449191),(1181,869295894763405457),(1182,14430126247),(1185,824258249557745814),(1186,7084297404314104045593),(1189,31435871654542306642878486),(1193,106114483306650),(1195,3984965147614998290464),(1197,139103993176218),(1201,12986944727638752886809),(1202,118211594494102),(1206,26599578134303431016529942),(1208,29319845722928921377816598),(1209,14094540954),(1213,16926990841650492131688462),(1214,11806479192865420607517),(1215,11843201538727830872090),(1216,61056435924611024069853206),(1218,29319698144468883111936022),(1219,1292586425275514912),(1220,29319698112917294823981070),(1221,4612122915974116999197),(1222,8322482272),(1226,4612122915974116933661),(1227,3984965147614125834310),(1228,1139528365683449910),(1229,29319698112943136233275424),(1233,1657384043480358991),(1234,26599578080272879938953242),(1235,3579064710502537543712),(1236,12987052816778052313120),(1238,32644576212319888159924256),(1240,12282306713),(1241,6789122479188201341073),(1242,15571149026),(1243,1441187618913378336),(1247,36573991003987097997140038),(1249,1135036313882042570),(1251,14497276114),(1253,1360192643736616998),(1254,73752592536779443454320793),(1257,15906521293),(1259,136901480038553),(1263,129204563075226),(1268,255041945181199821217651351566),(1272,14764630091),(1274,3837283091039662768160),(1279,128654740144299),(1282,23878683266345928916992031),(1284,129208119345182),(1285,127008090284215),(1292,240186664156269352916145717279),(1293,12148097178),(1295,3579060207452397232153),(1296,12953403549),(1299,7564079388915934544008),(1301,75263602025646816876478609),(1302,118761685434439),(1310,9150553451042148909206),(1311,127005942538393),(1316,129205234163866),(1320,1116998272919207993),(1324,100062068351030),(1326,1040428282691272873),(1328,11812593834),(1332,8006855301971831169081),(1335,571996609764109550677863374870),(1337,9298023808193931911324),(1346,11031603344631304355874),(1347,19647258394225192691089440),(1350,1135036313881624730),(1351,15503999119),(1352,118210788769881),(1355,1035927976296177703),(1356,129207784546474),(1357,9664061455),(1358,12322888959833724805134),(1363,12886081569),(1364,108202698242195238399959087),(1366,26296202859679909463449614),(1368,1504255607157899278),(1369,105558351159343),(1370,128104850071694),(1371,105557411618831),(1375,98967590600734),(1380,864790096045736000),(1385,1035945574924869696),(1387,12416622762),(1391,7969898751338826875028),(1392,139103993348269),(1393,96218878525582),(1397,15705194650),(1398,138552827338838),(1400,53199082463666751791022216),(1401,113643491624268673533354039),(1405,96768768680081),(1412,1585320401323024416),(1413,1657391190574424112),(1414,13577348633185682464815),(1415,16979935389),(1417,14765670557),(1422,12886147105),(1424,1134992876326101023),(1429,1135033558256771143),(1431,13909241392326823297038),(1432,126449676247070),(1433,1117019716348870822),(1434,6510223390),(1435,1135043460975263849),(1436,1179729),(1439,1117021365884239977),(1441,15772025007),(1445,124806650757288),(1449,1693419988130259000),(1452,14765605021),(1453,1116992768381034553),(1454,1121498023584800798),(1461,16912375838),(1463,127558852731046),(1466,12349530255),(1470,130871532847266911867846670),(1473,118209849516198),(1474,1040437628540108969),(1476,1022418831984132266),(1477,6442835983),(1481,1053941280395296874),(1483,103915661418651),(1485,1035927975088218151),(1487,1053948428361220124),(1489,69518842685763405895426071),(1490,10201727009),(1491,98967590600800),(1493,569510453225519528251844984854),(1494,9150620988537844391975),(1496,29319845682374531277381654),(1497,12322780866295170981919),(1503,138554237534383),(1504,16926990787607296603275286),(1505,138548935098401),(1507,16913350686),(1508,58337460013472183598948496),(1510,129758144512175),(1513,79171347398689),(1516,105559626489920),(1521,85772108308513),(1522,138554169753616),(1524,1035933475532513344),(1526,12953469085),(1528,83572548182049),(1529,1884256),(1531,869295894763380881),(1536,255042247670909137507758366745),(1539,29319698108436786014584863),(1540,16912375886),(1541,11409006619),(1543,810742502202245148),(1544,29319698108421941600968726),(1545,869295894964707473),(1547,1135006073687965811),(1548,1657384043480096815),(1550,869295894964707481),(1551,16912375904),(1556,9150625516330956480680),(1558,138555109081203),(1565,255044967790932805512935850016),(1566,1035883992542601231),(1570,12885540897),(1571,139102315061402),(1572,1035933474257379361),(1575,9298023790046486437952),(1578,65289816399338940839149704),(1580,14497276047),(1583,128655746220065),(1586,3837283091039662759968),(1589,8633859946850014077069),(1592,127008761372847),(1593,869291496448434329),(1597,4746653345616207888986748932784160),(1599,58031317285805668635426830),(1603,96768432914478),(1605,64684246315537051739750414),(1606,255039526407083772286255489046),(1607,10551893412126692392977),(1622,11806974649298175066144),(1625,1116998272918601785),(1631,12953444525),(1632,2398324453402820730905),(1638,129207381893277),(1641,12618009843414642122777),(1642,1360122824748253222),(1644,16980197533),(1645,118761685868699),(1652,2398324455051618361358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569751 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e031828b0e45 0x1edc39180a50b59 0x4265df802c8137 0x17f40f88469006a) (w 0x2a7404980cd0c6a 0x1c8c06f85ad11aa 0xe3c02f873b0fae 0x1e0c3db831f08fa)) (q (w 0x26e04d876d0466 0x9cc2a3850104a1 0x6a657d8bf081bf 0x7c6391811b0f05) (w 0x14c097c38d025d 0xc7c1fa88008517 0xa561f989868527 0x19c2192c5510e9d))) (q (q (w 0xbac2c9822f0676 0xcb6300864d05d2 0x90219dc8db0059 0xa0219fc0a9003a) (w 0x161400f4349811a 0x132412b435b8ab6 0x35415983910ac2 0x2f8c2c28bc717da)) (q (w 0x2f8c165811506b6 0x23c45fb435b8b0e 0xd6c11e436f8466 0xbb41048b42847b) (w 0x2fb21adc23d174a 0x8f41b78ba7046e 0xdbc5d382d905f2 0x8de11e81070b0e)))) (q (q (q (w 0x2fca1b7c23d05d9 0x16143e2855b0b9e 0xdbc6098197031a 0x1fa0cbc23d046e) (w 0x17d412942378b0a 0x543de8a971096 0x8dc1ff819d0356 0x8cc2c387c304f2)) (q (w 0x2e9c38a809903ce 0x82c10686d9005a 0x8f41198067032e 0xf844da419786b6) (w 0x2e940cb80e0846f 0xb041b38310832f 0x914075807d081a 0x2a406080e50192))) (q (q (w 0x8340fd80250536 0x316203ec107032e 0xdec01c80f9017e 0x56400e82cd060a) (w 0x65c60e82cb052e 0x26ca075c07d020e 0xa5c045823d8152 0x82c03e810702b2)) (q (w 0x2e9a03ec19701d6 0x3ae6078abf021e 0x91662a855707c9 0x156c01e84a500dd) (w 0x2a400e82450582 0x2f0c1058197020e 0x1f40fd80eb0b0a 0x156c5e1403d832e))))) (q (q (q (q (w 0xc1603e8585048b 0x3021adc6390f7d 0x9405483a90122 0x3ac08381970536) (w 0xc1401e807d0592 0xef4124823c804b 0x161403f82210722 0x65c0128107052e)) (q (w 0xf606b8bf2804b 0xa5c0128bc90245 0xdea03ec107032e 0x4643604091859a) (w 0x230c100855d05da 0x2a42c2831905f2 0x10407c837906da 0x22c14b807d0122))) (q (q (w 0xb640838153032e 0x562020c0250246 0x8605483070042 0x48c0cb810705b6) (w 0xa0203ec041004a 0x30c011800d11ea 0x2a4010803f0582 0x65c083807d01f2)) (q (w 0x3602080250246 0xdec20680a915bd 0x940918197020e 0xc9c140400d801a) (w 0x1b1c08c87228043 0x2a40cb40238f8a 0x1061bd8068807f 0x1b02034c07f178e)))) (q (q (q (w 0x157403481190082 0xb34140856300fe 0x340128123011a 0x1fc01e400d832e) (w 0x362b1800d007e 0x9400685850045 0x1dc1b9806e801b 0x2c74048889c804b)) (q (w 0x35444e403d801a 0xc62020c00d007f 0xb5c62f80698aba 0x2c74054889d199a) (w 0xec02080f7001a 0x227401e81070582 0xf60068b1d154e 0xa040ac83290699))) (q (q (w 0x1c201cc03b0072 0x324046803918b2 0x7401e833f0186 0x2c7444e8aa70152) (w 0x1ef201cc00d020e 0x34553403d9892 0x10400e8b1c8083 0x6442254041801a)) (q (w 0xa82038c1e303ca 0x160c203846504ca 0x138c62f80690b02 0x64431d844b0386) (w 0x641b8802500e2 0xf9c1408443144e 0x23416689c718b2 0x41c19f80c90186)))))) (q (q (q (q (q (w 0x2a9c44e80410072 0x660068b1d0152 0x41c05f82d701f1 0xb041b98377113a) (w 0x6420780390b12 0xc42034c00d163a 0x227408380c101ca 0x101c1c8407d963a)) (q (w 0x304045807d0b02 0x2274020810700d2 0xaac1a183770152 0x10242c482c106e2) (w 0x2c7400c840f0072 0xddc2124041801a 0x6420480410556 0x3601c800d163a))) (q (q (w 0x9200cc1f10f89 0x31cc31c40258326 0x175c65f8b930776 0xbe408f8b9e8073) (w 0x175c01c83bb0dbe 0xa6c0d44039820e 0x175c1798cbf1726 0xaa201ccc5f0072)) (q (w 0xdec0088971067a 0x3dc0378383085e 0x31ac00e89ff0c92 0xb2c06a86c10566) (w 0x1c741ad80a50232 0x8cc3b38039020e 0x1542c387e507e6 0xe662f8585001a)))) (q (q (q (w 0xe436f81150e39 0x1062c287e68073 0xe3436683eb138d 0xe4428d851d0f42) (w 0x119c01a87e50072 0x35a034c587167e 0xd4034807d8152 0x2362c387e480d3)) (q (w 0x24603487b107e6 0x2e4c0d5820518e5 0x88415980f7037e 0x4c45f682cb01aa) (w 0x10bc01a84390dfe 0x33457540418082 0x1964422863f073a 0x1154326889707ae))) (q (q (w 0x1d9c05280410072 0x1a43d8871d0466 0x101404640418122 0x164a034c0410dbe) (w 0x16410a82511066 0x1b7c3f282790072 0x23611987670082 0x1b7c3b387b1013a)) (q (w 0x8cc3d080690082 0x23404985388123 0x2443d08069006a 0x24c06b40918b0e) (w 0xe3463d8035011a 0xe43f2841704f2 0x10436f82330ece 0x161c04887a100d2))))) (q (q (q (q (w 0x1a62fd82508083 0xb2046ccbf0059 0x2b8c01640918346 0x30e255802c817f) (w 0x1a3412a82150695 0x219401640e582c2 0x1dd4057870c81d7 0x3de170802c815f)) (q (w 0xb2034c0690c8d 0x1a466940f9820a 0x1ff40824069842a 0x5c016411f995a) (w 0x3ae08280ea802f 0x21e444880df07ad 0x1ac01640df9026 0x4162c2818680d7))) (q (q (w 0x2d20a9ccad0059 0x2d62d9859f0c02 0x312094c39d0251 0x4ec0ec40c58532) (w 0x225c2ba4191827a 0x2c2433187a4832f 0xe3c14a8c8e8347 0x78e31283a08353)) (q (w 0x7c6231815d0cc1 0x8f61c6832d09e9 0x926237847109e1 0x173c44c8349022d) (w 0x115a08bc45f07c2 0xbfa132c385086a 0x9ec2cc829584be 0x21bc327427b84ca)))) (q (q (q (w 0x61c686090002 0x268a11ec67b0479 0x93214bc46f08e2 0x15214cc05303e6) (w 0x4ec66a42ab8832 0x5f411a81d285b3 0x52e15d814b0b32 0x1b1a0bec2bd0059)) (q (w 0x3f4198409b8136 0xaaa07ec3f3071a 0x193a0e9c093014a 0x19340fc82ab94b2) (w 0x15d432388970c16 0x87c4a141f987e6 0x188c25c89a6843f 0xaf61ab83b48577))) (q (q (w 0x146216dc12f0f85 0xb02170c59307d6 0x14e44b286e3057a 0x211407f80930132) (w 0xe443e182e10cb2 0xbb61f98592857b 0x93202dc05b0059 0xbaa17fc5a10322)) (q (w 0x2dba0fec26f03fa 0x270c214430582f6 0xc661c8812e8623 0xf941f383a70041) (w 0x29406b80548043 0x10e431643278126 0xcb616080208653 0x1da19ec60d08bd))))))) (q (q (q (q (q (q (w 0x18400e8193068a 0x226454784931666 0xcfe18382f880c3 0x1efa01cc0390f7d) (w 0x5040f840418082 0x94c11482388283 0xa6014816104aa 0x21142fd80ff0206)) (q (w 0x15c0e285a481ff 0xc7c14b854280af 0xfc41f6838d1612 0x191c2fd812a838b) (w 0x7d40b081d68257 0x1bcc35786fd0096 0x7c613585988097 0xb20fac2090059))) (q (q (w 0x5ac016417982f2 0x82642d802c82d7 0x6aa0efc1df0059 0x79401641ab839e) (w 0x5de0bb802c83cb 0xb2102c2050059 0x80c0164207840e 0x8a6461802c8407)) (q (w 0xb211cc3bb0059 0x2984016429794ba 0xd16423802c8687 0xb202ec1cf00b9) (w 0x14bc0164349956a 0xd365c4802c8697 0xb21adcc290059 0x73c32b427784ee)))) (q (q (q (w 0xdb6638802c86cf 0xb21b7c1cf18d5 0x277c01643719492 0xdd65e6802c86e7) (w 0xb20d2c1a50059 0x2e5c016436b86d6 0xa16142802c86ef 0xb21bccafb0059)) (q (w 0x9fc016416982d2 0x5960b2802c84ff 0xb20e7c1cf0655 0x77401642118422) (w 0x126024802c83bb 0xb2088c1110059 0x804016417582ea 0xcae223802c8403))) (q (q (w 0xb2038c0710059 0x47c0164381970a 0x47e0068054805b 0x114c08f80730105) (w 0x232c44b886f0b26 0x12742a486910d32 0x20e18b88e080e7 0x1fe412983651229)) (q (w 0xe921b2c161110a 0x118c05183b30c56 0x1a341ec83d50a8e 0x221441c86450d22) (w 0x2afa1c1c5f70bf2 0x2732062c0c51456 0x11ac1d58411008e 0x56c24d85ce808f))))) (q (q (q (q (w 0xf840cc89b4870b 0x6360c681588333 0x15ea1c4c4d50aed 0xf041d7438b82b6) (w 0x3d62228c4701ea 0xe3e3de83f70b69 0xe2e0eb838b06fd 0xe66304886f05c1)) (q (w 0xa52186c0950619 0x26c3f0426584ca 0xa562c2877a8137 0x8d442280090521) (w 0x255c200868515a6 0x1ca431189a3132e 0x1bbc5f487710eee 0x1c343c08775113a))) (q (q (w 0x1354587834f0b0a 0x11a41ba810909a6 0x5ac0ef42359256 0x2341ff8b4b040a) (w 0x5520b5c1091256 0x79c24387f917b2 0x794643846302b6 0x1dec018861b093a)) (q (w 0x16142e687810eea 0x55649584b30ac6 0x79c44e8c4f0309 0x127400b8c8701aa) (w 0x1e043ba877b0062 0x24ac11a815502d6 0x148c29082fc82ab 0x23a45a9857f09de)))) (q (q (q (w 0x127430286071026 0x1cb43cd879902a6 0xdd426a8b5b0f4a 0x24558416b88d2) (w 0x19ec18f88cb00aa 0x61624e89a3132e 0xdf45a9852105dd 0x16ec46588130522)) (q (w 0x15430086050012 0x1bdc2e0802d02a6 0x1d7c38a87b90e62 0x61616f889d030a) (w 0x1a143da884501f1 0x79c09784f30012 0x1f0c1a18423071a 0x6143b581dd0e42))) (q (q (w 0x1354269834f02d6 0x424587889d06ea 0x55416f892b08d2 0x616000815282d7) (w 0x1ef4102c6fd04e6 0x1d943ef87c70f3e 0x158c587889d02d6 0x24ac25984690212)) (q (w 0x1e5a0b5c15505be 0x1d6c388802d0696 0x152016c2df1966 0xc5c18f83eb0a0e) (w 0x8d624e89bf0c46 0x13c139818501a5 0xfcc61d41858966 0x8a41a7818500aa)))))) (q (q (q (q (q (w 0x8d41c684d508e2 0xc7c0b680f8830b 0x79415e815b00aa 0x7743908111019a) (w 0x2c3c2b181850ed6 0x1f1c10240f99256 0x2fcc07c87650fbe 0x227430d8463005a)) (q (w 0x12cc2b18b0f0b9a 0x5ac0aa82df1256 0xb60aa82df0b12 0x9fc07cc26705c5) (w 0x2c2c342860b02a6 0xdd426a8109034a 0xe34421411188d2 0x227408887bd0f3e))) (q (q (w 0xd3c022804903ce 0x13541a281df161e 0xdd40ba810909a6 0x55416f892b08d2) (w 0x4742c44111805a 0x44429681690446 0x24ac0aa82df005a 0x11a42c18108805b)) (q (w 0x2943164111805a 0xd2c44e8c4f00aa 0x5c1c680cd01aa 0x1dc43ab870d0eea) (w 0x11dc35d40318062 0x5c1b8805b0572 0xba44bf8054823b 0x3540f386750696)))) (q (q (q (w 0x1e9c08e80cd0686 0x24ac3ad87110f32 0xb42c385830062 0x2f45f9411d8222) (w 0x11402d844d1672 0x52a0aac01706e6 0x3ec27982490372 0x19ec0a982e90312)) (q (w 0xfc430589390c9a 0x18d431788cb07da 0xc7c1c687f3134e 0x274c15c83dc81f7) (w 0x136426a84e70cba 0x79c084892b0452 0x1f8428583288297 0x52c1a780fb0e36))) (q (q (w 0x79c084845b071a 0x34c1a5805517e6 0x554066834301aa 0xc4084892b023a) (w 0x44401685870b06 0x35402d80168063 0x161c018889d154e 0x70c0714017805a)) (q (w 0x11a429685a906ee 0xb400b85830212 0x131c04b40179256 0x336411f8445188e) (w 0x2274016c0d505ae 0x25e11282b68063 0x3ee1a7842f16b1 0x106a088c0170069))))) (q (q (q (q (w 0x193208ec2f1055a 0x52e32783f3032e 0x1f7c168845d0f49 0xde20a9cb390296) (w 0x54c3904155840e 0x55459c814b0ed6 0xab4575839d17e6 0x2442eb805902b2)) (q (w 0x119c088811d00aa 0x3f44d2414b802e 0x2f1c04382a907e6 0x3f6181875d0aaa) (w 0x21442ac80450691 0xfac1ce8465087e 0x287c4c28aeb030e 0xaa41c680a5055a))) (q (q (w 0x1d742aa8bc700b2 0x14440ac85830606 0x24408e80550296 0x476088801708ce) (w 0x7920a5c39104ad 0x4441c884a5127a 0x27c41854155823a 0x10bc3ef831f0c62)) (q (w 0x21cc32681a305da 0x18f42df85bb1966 0xc7c15d41698c7e 0x1d6c3b388ab093a) (w 0x5ae02a876b0eca 0x2cd416783f300e5 0x1c1c388871b0e42 0x2f64569899a82db)))) (q (q (q (w 0x2604270834f0ee2 0x77415983f30572 0x5b40b480a5019a 0x15402c821502d6) (w 0x138460584dc82d3 0x1f0c3ba85c1014a 0x8540b4875f0e2a 0x5f20b4c05500b2)) (q (w 0x160c0b4416b808a 0x44400b81550b0a 0x3f402a4111823a 0xe840b5825482d3) (w 0x5ae2fd8845014a 0xba4436855d0ef9 0x5ac15c81e714e6 0xf6a0b5c2150c16))) (q (q (w 0x18d432387f311e6 0x5ae05282b302d6 0x10bc43982310849 0xc2c31685bf073a) (w 0x161c0b580cd0c7e 0x164154838d014a 0xc0c3ae8555178e 0x4440aa805502d2)) (q (w 0xc2088c017023a 0xcfc37240318b0a 0x157400f8285054e 0xe408385d700b2) (w 0x4440188091002e 0x4762ae8018803f 0x5c01c8031003e 0x15745e1401f8222)))))))) (q (q (q (q (q (q (q (w 0xe42c28a210063 0x2274587811c82ab 0x5c01c801f02aa 0x161c08e401f8222) (w 0x44400f80390b06 0xd419c401f802e 0x5e00b801f0073 0x1c843ef82430f49)) (q (w 0x1542ba88ab07e6 0x1f1404d87a6803f 0x9fc56b80c08137 0x7240b140c19256) (w 0x7142c94111836e 0xcac2c3870c823b 0x7940c5815882ab 0x2fe50d80bf190e))) (q (q (w 0xa8a0b1c1bd05b9 0xd120b4c1010c7e 0xf0a005c0070016 0x16da0b5c2070406) (w 0x5b6209801706da 0x5b20bac37300b1 0x1134575416d9256 0x24ac00b816d01ee)) (q (w 0x5f62ff816d82ea 0x5b415989530a9d 0xa5c00980b6830b 0x5d4110818502b2) (w 0x5c0b6817d017e 0x5d644482e682db 0x1620bec09312f5 0x24ac0b68185855a)))) (q (q (q (w 0x189c05b82128313 0x4c0b283430b0a 0x5c0c4817903ca 0x82405b84b08317) (w 0x42e13f81790216 0x70c0b182c70471 0x19342948c1e82c7 0x6f410081690b76)) (q (w 0x42c02a81630a96 0x5e40f280130316 0x5c06a834302ca 0x42e0c4816d019a) (w 0x58e04682c71695 0x302085c10b0069 0x7d411d8ba50016 0xd340b182f9055e))) (q (q (w 0xe0404681091696 0xfc08380170b0a 0xd4085818902da 0xffc04681588017) (w 0x1522046c0170702 0x294425b83f7165e 0x111407381390196 0x10842c485811672)) (q (w 0x70c0e38c59055e 0x2d2c150849b064a 0x1c0de80b7092e 0x114024805b0026) (w 0x5e407b834303ca 0x2c0c4808d02da 0xc940644045802e 0x6f405b84970542))))) (q (q (q (q (w 0x3c0098007024e 0xd0c0bc81e500b6 0x23400b8045020e 0x136a003c1890016) (w 0x5dc1ad832f02e2 0x70c1a68b748017 0xd1449581df0566 0x1c0bb800b0826)) (q (w 0x126c4fa4045802e 0x99c5538b39092e 0x1141b582630026 0x77c10881e702d6) (w 0x8cc209892b068a 0x1c00581770376 0xf8401c4045802e 0x5c003800b008a))) (q (q (w 0x2e4958034800f 0x84c0de81c30a95 0x16c00980c30b0e 0x2c0bc81e503be) (w 0x162005c017000e 0x56413b8aeb089a 0x2c03580070122 0x70c5a54045802e)) (q (w 0x4c54781df0186 0x11415980bf02f2 0x612022c017000e 0x11400b800b00d6) (w 0x23647585be8093 0x1540468169178d 0x2ce424d855118b2 0x79c009805b0412)))) (q (q (q (w 0x1240bc834303ca 0x1c2c18045019a 0x11600b800b00d6 0x160c02282a502a9) (w 0x2c03580070b0e 0x2c03585d7002e 0x154c19d400b802e 0x96414480710026)) (q (w 0x5c0058177000e 0xfcc60387a6800f 0x30b4576855b0162 0xc441a782df00fe) (w 0x1c23486ab048a 0x89415885c30b0a 0x242a005c587006a 0x7e43d2401383e6))) (q (q (w 0xe840758b8b156e 0x21144db870d014a 0x15400f86470c16 0x26642d1875a802f) (w 0x5e02a80170eca 0x240868013015d 0x2fcc213839d002e 0x67415c895b0afa)) (q (w 0x4e00382d7113a 0x2c00982250561 0x1c3442887568027 0x5e02a8ab715a6) (w 0x16ba009c0130069 0x1e0c59b87a704e6 0x156c3b687230fc2 0x7e03f8c2d15da)))))) (q (q (q (q (q (w 0x33540ea884b01dd 0x7c003404583e6 0x2382009c0130016 0x15449c82c1145a) (w 0x26405285e50da2 0x5842ce89cb0126 0x1dec3c08757156e 0xf3200fc0070e1a)) (q (w 0x1dd418b8049871a 0x15404982c107ce 0x123c2d7888f0da2 0x1274003875702c2) (w 0xcc017869480b7 0x4e00980968067 0x143e380010f79 0x2e6c0b0809f005e))) (q (q (w 0x213c44188e3028e 0x7cc09e856304e6 0x29643af4001800e 0x2a14260406b89ea) (w 0x160c00940718362 0xdfc1aa8bb28027 0xa3c1f38629062e 0x51c3008093005e)) (q (w 0x2460f9884f11c6 0x180428187f91229 0x25e0b0884f06a2 0x2be0d98a8503fd) (w 0x1f843d380a51919 0x156c3b688df0e46 0x93a05bc07f15da 0x2da05fc21704d2)))) (q (q (q (w 0x4e00580070026 0x227405bc2d701e9 0xada060c107001a 0x30400c40c3833a) (w 0x2e00580130ab6 0x62009cc3d000d 0x67450d40e78ab6 0x27e04f821881df)) (q (w 0x1804410800103a9 0x16143bd8273109e 0x4c00385830fbe 0x7cc14a40138e36) (w 0x4e00387e10026 0x2bb405283c50f4d 0x3d62ad800700fe 0x160c1f380830f01))) (q (q (w 0xb6a041c6d10582 0x160c3718b5b021a 0x15404182eb04e6 0x26405289390c02) (w 0x16142f288210126 0x3d44ad81d711ca 0x20e01a800702c2 0x1e6450c85831965)) (q (w 0x14c02a85850ee2 0x58407a80830012 0x6c4414083800e 0x5842c2870d01eb) (w 0x6c04b40f7800e 0x1542c28b310e1a 0x20c39180f70012 0x157c2ad8013000e))))) (q (q (q (q (w 0x1c077859c8037 0x17c403f8aed014a 0x74401940838ab6 0x160c3b8801f0342) (w 0x7bc0f585c70bb6 0x256c11387290eee 0x1c0f980070b0a 0x7c0298ab2803f)) (q (w 0x4c0b080830b0a 0x2c01a855f0ab6 0x972005c01b000e 0x6c00587230b0a) (w 0x1aa005c55b000e 0x1a142c1876b093a 0x1a009c76105fe 0x4c3ab401b902a))) (q (q (w 0x156c3b680070b0a 0x7c0f981e0803f 0x1d94385876d0036 0x2e003855b0016) (w 0x1e9c1a7816111a1 0x2fcc18887e1166e 0x39c23485870ab6 0x1c0058067023e)) (q (w 0x6c2c280c08037 0x14ca005c0350016 0x29402988510a0a 0x1db43d38b2b02c2) (w 0x7e07283da8037 0x2bb43f0801b0e45 0x334003855b00fe 0xe24266401b8016)))) (q (q (q (w 0x6740008269057e 0x11442789b703e6 0x12cc003877b0dfa 0x18042df85e711d2) (w 0x7cc00b40018b76 0x58429981d70a0a 0x354003813f0002 0x294234801b0b0a)) (q (w 0x15431f85bf0bce 0x83a035c00b019a 0x7cc0fe80bf013e 0x2e6c3cd872d136e) (w 0x18040358053156e 0x16fc2dd88790bce 0x1c02a863f0b7a 0x2c00d8585019a))) (q (q (w 0x16c18a883c80d7 0x2ecc18b81f30f02 0x134c1a785831566 0x5840eb81d9033a) (w 0x179c43981910002 0x1ac00481010b7e 0x35406680070cde 0x11a4005801b0b0a)) (q (w 0x16e2c2801a8003 0x7f466a8071136d 0x58407a406b83e6 0x196a038c0070e1a) (w 0x7cc66a806b015e 0x21bc33d811c8107 0x17a4410809f90ea 0x9a438a8b350106))))))) (q (q (q (q (q (q (w 0x154598809704de 0x1c44038800900a2 0x1c6c0b0805b0e1a 0x1c00087070e2e) (w 0x1d92000c01b0966 0x205400381f30026 0x438585850eae 0x1ca2000c0070036)) (q (w 0xd2009c13d05b2 0xfac16140018002 0x125c1ef89c68037 0x84049822b0936) (w 0x182443786050036 0x1c2c2870d109e 0x1c5459a864e8037 0x34400d871300b7))) (q (q (w 0x208443781d5033a 0x220c300860902b6 0x7cc1678721109e 0x1c00085850e1a) (w 0x232c1c5401b8e22 0x3194300849b1042 0x6a038c1f3109e 0x21bc02d401b8b06)) (q (w 0xb3c390884f0c12 0x161400487130e1a 0x6e2c1801b000e 0xcb202dc95b0659) (w 0xe340ce86d901a2 0x24c04c8071140a 0x20e0038485000e 0x256c06882ad031d)))) (q (q (q (w 0x2fe1608854812f 0x1c041890f012e 0x334049805a8107 0xcdc0a38c7f0daa) (w 0x1c0418ab31966 0x401a801b0b0a 0x16ec300884e8107 0x8f43e140e58742)) (q (w 0x7cc4db84bf0362 0x18040728b5b04e6 0x2941d0813f0b76 0x423e808300aa) (w 0x6d2041c0070036 0x16ec42a87750c9a 0x1b4402d80cd0202 0x16e2c280930132))) (q (q (w 0x56c24d84ed0b91 0x6da072c88f0456 0xd7c4d483fb06ba 0x9b43ba8bb11822) (w 0x1ca400381eb01ca 0x16f42c287810eee 0x16ec32685bf10e6 0xe343ba40e58206)) (q (w 0x1614115849b0716 0x16fc43985e70b7a 0x400d80070206 0x3bc05f883c81df) (w 0x39425f819d01a2 0x1dc4003801b00b6 0xd42c280830f02 0x2f64327405b8002))))) (q (q (q (q (w 0xe842dd864d0eea 0x20c3c0805b00aa 0x37a02dc01b0b0a 0x15430280a501e6) (w 0x1e94659800905d6 0x16c0298ab71566 0x6e003801b0b0a 0x30441af835d04bd)) (q (w 0x160c00d405b90f6 0x238c42a882e8037 0x7cc04b80210126 0x17440b34021800e) (w 0x60413e81b10b22 0xf14471886b097e 0x59c0a181a08107 0xbc0a785d50bba))) (q (q (w 0x7cc5028883028e 0x154155875e805f 0x7cc12686590042 0x1d5c3b0872701b6) (w 0x1c3ad876b0b0a 0xd43858007102a 0x6e00d85830002 0xca010c55b0669)) (q (w 0x19cc05787f106c2 0x9a40d885c70aee 0x237c42789b703aa 0x179c30087d70f4e) (w 0x16ec0c1855b11d2 0x2941d0813f0b7e 0x1fc02a403385be 0x11f429e80210066)))) (q (q (q (w 0x164a010c0070966 0x19343d38c1f02ae 0x1541d085bb0ab6 0x400d802100fe) (w 0x86000801b01b2 0x8400380531811 0x9e409040218036 0x362019c15107f2)) (q (w 0xd401080010036 0x10bc5ac86ec8003 0x2ac45848439069e 0x190a010c6590c6a) (w 0xc12000c01b0002 0x6e0568a0b08e6 0x139204bc58300aa 0x301c4c4834f019a))) (q (q (w 0x1c2057c38d00a6 0xfcc1fb878109ee 0x1c029838d015e 0x1b52038c3cf0466) (w 0x1dc41338283147e 0x4440a340af8466 0xe4c1ca80af1206 0x196434d81a30c9e)) (q (w 0x1dc4396879b05fe 0xfcc00382331566 0xb458740bf8f4a 0x574050896c805b) (w 0xe540db839f0392 0x68c32784370866 0x2bc42740d187e6 0x13406886590c16)))))) (q (q (q (q (q (w 0x1cb43b887a5017e 0x8cc00380710f36 0x1c601680d30ac6 0x2841318267005d) (w 0x7cc041817b0126 0x2e2c05887c30f72 0x1c03887990e62 0x158c23e84b30496)) (q (w 0xbe00080970b06 0x1c60bd85530609 0xe3409285d30c05 0x307c003855b0f4e) (w 0x162403880550002 0xbe0008233005e 0x400d80710001 0x1c62c18b6a8037))) (q (q (w 0x3c41338a3f0861 0x1c54038872107e6 0x1c4c119870d0e22 0x1c000802f0036) (w 0x2a641a08cda8037 0x38c0e081a7151a 0x11a42c180ab08ea 0x2512017c0010036)) (q (w 0xd4c36882670796 0x4bc1d38281059a 0x1dc43c08775015a 0x1e402e40718466) (w 0x244189881b048e 0x220c50280cd0276 0x18d41338195028e 0x2540bf8b83026e)))) (q (q (q (w 0x10c056816f1362 0x1c0f9802d0466 0x1744d884a680bb 0x2b8403883870786) (w 0x12cc0048bf30cde 0x4003801b08d2 0x1fba017c07f005e 0x1edc02982fb0c6a)) (q (w 0x1e9c3c188df0f8a 0x160c3f0873b0fae 0x411980070ab6 0xa02ec02f0036) (w 0x1dd43b9807187e6 0x1e63bd87710f02 0x105203fc38f0f85 0x4bc24183af087a))) (q (q (w 0x26c402983f700fe 0x2b840c7821d02b2 0x1a9203fc00708d2 0x129c1f980a701f2) (w 0x1e7c3cc87a50f2e 0x11a4570800700fe 0x6c000823300f2 0x1f1203cc05d005e)) (q (w 0x1f843d381570006 0x1e42ad8c2d15da 0xe00d802f00ba 0x196418b8a910b25) (w 0x240568095061a 0x26119870d03e6 0x1c4c2c180710e41 0x1c6c00380010012))))) (q (q (q (q (w 0xc59a87110036 0xc38a800316d6 0xe17f86588003 0xb9a000c0010069) (w 0x7a40f6827b0d3e 0x1804326800984ca 0x219444980b28037 0x11bc2388c18805f)) (q (w 0x1c601f80c080bb 0x161444e80d5016d 0x2ea03cc00d020e 0xdec045815b01d2) (w 0x6740af8c1711f6 0x14c0fd8113042a 0x2fb451082cb01aa 0x34c3d386c70dca))) (q (q (w 0x43c08c80790f06 0x29408380b1022a 0x1c000811f00ce 0x1c400040798ab6) (w 0x1c4073800080e3 0xd403c82df00ff 0x16142ad8b20806b 0x401a800b01aa)) (q (w 0x2c01f800080f3 0x39a005c079006a 0x8cc00080710466 0xb4c15a40018016) (w 0x16145b5400b834e 0x1b52000c00100fe 0x7a01acb9b0172 0xc24367403f863e)))) (q (q (q (w 0x1c64bd87af0ebe 0xd9438d828f0f3d 0x1734308861b08c6 0x40038391009e) (w 0x213c30088210026 0x400a835303e6 0x160c52885630966 0x129a03cc007163a)) (q (w 0x29441a9814d01e2 0x15243d2407f963a 0x225c422869110ca 0x126c18b83d90c8e) (w 0x5640b985cf051a 0xf8450483d315c2 0x15425b83f700fe 0x2944000800700f2))) (q (q (w 0x223a03ccb1d0b06 0x1dc43bd809902c2 0x330203fc70d0eae 0x1b42041c0651736) (w 0x14c01a407f80fe 0x18044718885102a 0x372045c84f03e6 0x24600083e1053e)) (q (w 0xd4c04ac267006d 0x1c5419180f0812f 0x67406685a88143 0x2840298a05028e) (w 0x1c0f980010642 0x2c7404b8001012a 0x3342fe40978002 0x1c43281010126))))))))) (q (q (q (q (q (q (q (q (w 0x1c02980010642 0x25a055c0010642 0x1e62c180790122 0x1dc43688bd90249) (w 0x262c00240918eea 0x7dc3d3814500f6 0x16ec2d8872d0daa 0x181402680531716)) (q (w 0x7cc42788e30c02 0xe2416a4005896e 0x6740d8822f11d2 0x12fc43585bf0276) (w 0x40298865078a 0x1ee00381f308fa 0x25e36a82710eb5 0x1c048800500f6))) (q (q (w 0x12dc02a8a0900f2 0x14f458e8001002a 0x1540028090815f 0x1c0578a51163a) (w 0x400a8a0900f2 0x2462468006800b 0x2e8c54b80210ed9 0x213c30580531106)) (q (w 0x1b54041875a815f 0x213c30085bb015e 0xb8438a40838116 0x182443780830e22) (w 0x1403c807f109e 0x20e0008b1d000e 0x10bc62780d5061d 0x1d5c3b886d110f6)))) (q (q (q (w 0x4003870d0eea 0x2a5c32682e08117 0x1c43283c50b76 0x4bc53440af8002) (w 0x2bc04983910a72 0x1c02981f30002 0x9c438540b1812e 0x22c05880b38d96)) (q (w 0x2c7400280790106 0x6bc2cc82648107 0x16ec5d5859d0c9a 0x9d4135809902c2) (w 0x2adc3bd807f0bc2 0x1d5c3b886d10f06 0x1c3439487770eea 0x243f0407f963a))) (q (q (w 0x2a5c0b086dd0f8e 0x180402988e3111e 0x22e43285bb0c9a 0x1d7c36780090ed9) (w 0x19340c8808b0ec2 0x16fc2dd85e70c02 0x2602988e310ca 0x222c12988850035)) (q (w 0x19642b689628117 0x1e7c3d380ff02ea 0x1e6436a875b1736 0x2c600380010012) (w 0x1c6c39181610115 0x1b2c38887150e16 0x1c05887070e2e 0x9c401f86dc8117))))) (q (q (q (q (w 0x24e44488879000e 0x1b3c1848764807f 0x21942de803f0ebe 0x25c059803f800e) (w 0x20c02a84b70116 0x1e40038b1d00fe 0x150401b4005800a 0xfa203fc00107c2)) (q (w 0x1dcc1c880ad0c42 0x1dec00083210526 0x1c343ba86d1156e 0x1e4002807f000e) (w 0x1be400d407f963a 0x17b406a86f70d92 0x25f417382eb0572 0x179c0c885bb0c02))) (q (q (w 0xc8402980ab0b7e 0xda00dc0070002 0x99c00d40838002 0x6e00080630106) (w 0x40038399109d 0x18e38a80010642 0x419083f501e1 0x18c3894083800e)) (q (w 0x25438a86cb0106 0x458e807f0036 0x2942002c079000a 0x16410a82510b06) (w 0x21e404c80050037 0x1d5c38680650b7a 0x2c7400386d10ee2 0x1962ae878280c7)))) (q (q (q (w 0x18e002877d00c6 0x35c10a817d009d 0x160c528807980b2 0x1fe000800700a6) (w 0x264041c5b911dd 0x1c03f86d50eb6 0x160c528809080ff 0x1b54041875a8117)) (q (w 0x1403f84b70116 0x1fe0318b1d000e 0xc0c0c3827100f1 0x1554000800700a6) (w 0x20e066841a80f3 0x18c58e800500f1 0x854674407980fe 0x14c1818085030e))) (q (q (w 0x1e402a80070aaa 0x1e6031800500fe 0x1c432889b0035 0x24c1c88a3c8037) (w 0x1e423384e90036 0x2c742c18001000a 0x2f0200dc001009e 0x2e6c04b80990106)) (q (w 0x400d86d50eb6 0x18c58e8007000a 0x9c40c3401b80f2 0x2640c340098012) (w 0x402780070012 0x2c74002801b0aaa 0x1c2004c07900c6 0x14c01f8085042a)))))) (q (q (q (q (q (w 0x6e25b8055000e 0x17e4442804d0169 0x25c0fb803503c6 0x1cb436a875b1736) (w 0x15425b801b0f36 0x1400380790012 0x282004c063163a 0x1c4458e80070b06)) (q (w 0x1b2c031870b04e2 0x240028bc70012 0x1522002c0050072 0x17ec3488253070a) (w 0xc5c6698647112e 0x261fa83e114de 0x69c140887f02b1 0x2a34288849906ae))) (q (q (w 0x6e00083e10622 0x27404282a900d1 0x1e7c14587bc806b 0x1201fc0070e36) (w 0x30443e1404d8b0a 0x304436c40638f4a 0x2e2c40040698daa 0x29bc13c83170012)) (q (w 0x41f08a09000e 0x1d6c608875e8013 0xfdc03180690012 0x282400a8055096e) (w 0x8cc00080070b0e 0xa2c36a4009800a 0x161c00240718db2 0x1b40f581f080f3)))) (q (q (q (w 0x2bc247805b027e 0x264003838d00a6 0x11bc24e88070f4a 0x26407f866b090e) (w 0x1c400381610002 0xe4401f814b08b6 0x1c004804d0466 0x16e03c8001000a)) (q (w 0x1c6c39084bd0e29 0x2402d86cb0e22 0x8cc000804f00f2 0xa4c3af405b800a) (w 0x20543ad86cf0eca 0x198c2b3890480db 0x1ef43ef88130c9a 0x30042de85bb0fc2))) (q (q (w 0x1964331407190fa 0x1e9c01980ff0ace 0x2e6c3cf87a50f32 0xce003800100e2) (w 0x1b8c36e802f0db1 0x8cc00380330daa 0x4ac669402f800a 0x2cc438d87210e2a)) (q (w 0x134003802f0d96 0xbc036870a805f 0x15425b807907ee 0x14119800700b6) (w 0xc643ae40098012 0x4940278054805f 0x1d7c0008007071a 0x1f82019c75b0d9e))))) (q (q (q (q (w 0x4017405b83b6 0x222017c00700a6 0x1a403185bd04f2 0x15425b83f70742) (w 0x8cc0038053005e 0x1403c8009009a 0x2402685550002 0x2f1c00282330066)) (q (w 0x1eda017c009009a 0x15740a58279006a 0x404381870eba 0xc0c002804108ce) (w 0x1e40178009009a 0x4ca004c0050466 0x126404784af083a 0x35411085610992))) (q (q (w 0x41658bed1442 0x3845d285870b0a 0x412017c0050012 0xbc5e3875d022a) (w 0x1600280090b0a 0x2392004c0010029 0x1dd454b8b8b03e6 0x313c5d840158e2a)) (q (w 0x14c5cd402f8ee2 0x1e9a019ca1911c6 0x30440f986f3132a 0xe740974035805e) (w 0x1c55b8771002e 0x3ac1c6808c802f 0x19a43fc809e809b 0x1a62218ccc80c7)))) (q (q (q (w 0x20543ad82990041 0x1d843ab875f0eda 0x11fc00240218e4e 0x21e400f406d8002) (w 0x3fc2de86470cd6 0x1dc43bd8ad30742 0x2940008007156e 0x1e6000851880e3)) (q (w 0x32cc1398bad0789 0x5400b81f30066 0x5e02a8007014a 0x1c6c39083f30d49) (w 0x1fe38682cf0e2a 0x213c261807b0f4d 0x2632017c007005e 0x180401787750986))) (q (q (w 0x1c052863f0b76 0x33406a802101a6 0x1c0008a090036 0x1b402a85830a7a) (w 0x1ee0d88670805f 0x4fc43584bf13d2 0x14c1c686d7009a 0x13613481f3014a)) (q (w 0x2214014c0290c7d 0x29400080070b76 0x1a7c17284548107 0x18041b189b70ada) (w 0x239407f86590106 0x1e7c3cd872d0f4e 0xcc137804d1736 0x294038801503e6))))))) (q (q (q (q (q (q (w 0x15429e80070002 0x160c03680070042 0x7fc5434015805e 0x72c2ef869f135a) (w 0x128432f866100a2 0x2aa423189e9093e 0x584031868d03e6 0x1c6c3888b350e46)) (q (w 0x1c5c386870b0e2a 0x15401780150e0e 0x12cc000806d0b06 0x1d409c4015800e) (w 0xcbc0c9839b0192 0x2a3c0b985cf1132 0xf4c0218159053e 0x66419e8ae10cde))) (q (q (w 0x1400083e10012 0x1492010c589005a 0xe4403c82c10882 0x169a016c0050002) (w 0x1d9440a81f314b2 0x1d5c3af876b0eb6 0xbc00b807e805f 0x1624010802d00aa)) (q (w 0x1200ac007002a 0xb6000822313ae 0xdc4d8828702b1 0x401685890ae2) (w 0xa200ac015000a 0x17942f488790b3e 0xa60528001000e 0x1406a817300c1)))) (q (q (q (w 0x22742c18aa7020e 0x2b2400083e1002a 0x41f08ae107a6 0x2f6456988a0805b) (w 0x33641ce834f188a 0xfcc00684451626 0x160c12d811f0eea 0xb60168015113a)) (q (w 0x173c5478025022d 0x5cc00083e1000a 0x66457083d3174e 0x160c553810707c2) (w 0x960008015113a 0x2c3427a83610539 0xc742fb83ef11d2 0x252c129858d0b5e))) (q (q (w 0x9401e8a97100e 0x46c13981f30f72 0x2a9c02f80a5005a 0x160c12d811f00ce) (w 0x15a012c007002a 0x16840eb884b0056 0x20d434d80a3063e 0x58424e8af30b1a)) (q (w 0x1c6c16781f307e6 0x1c1c3868a090e2a 0x1c2c1825b004a 0x19c553805f0002) (w 0x6a012c015023e 0x54012889d01aa 0x24e400f401b8042 0x18bc2fd801f9122))))) (q (q (q (q (w 0x2adc56987ef0c6a 0x47c0068007188a 0x47c052803d0eea 0x8600a80670036) (w 0x75c2f28879003d 0x47c6228b8b063e 0x47c05281f3000e 0x8408d8a9700ce)) (q (w 0x1c00a801b007a 0x2c4c1b480448037 0xac415b80ed033a 0x11c14080270196) (w 0x1a41d880d5000e 0x45048b31000a 0x21cc118842c803f 0x95427d85f7073a))) (q (q (w 0x2c5ae801e8043 0x5840028021042a 0x2cc406a80070e36 0x1302005c0011412) (w 0x1a342ee866b0b42 0x3140a0814f035a 0x14400580930146 0x12cc59a81f313d2)) (q (w 0x1c34383811f020e 0x19c504871b02c2 0x227403483b1000e 0x31140028001002a) (w 0x6c38a8015154e 0x58406181d88017 0xf1a00fc215000e 0x1a3428e839d08b6)))) (q (q (q (w 0x224449c85470aea 0x8600080071026 0x86c34885270a8d 0x53c34685ef0ff2) (w 0x9e00080070282 0x17940138051003d 0x94c10a80810042 0x3114598838310ba)) (q (w 0x6444e84b301aa 0x5843868707004a 0x19c0008a090e36 0x96c1f982cf000e) (w 0x1c5400a811f0016 0x29c002400b8036 0x98410f818c8033 0xbdc0d38019096a))) (q (q (w 0x2c00280010446 0x192005c015113a 0x56005877d0b06 0x155400cc28b000d) (w 0x6e2c180010722 0x12fc046826900f5 0x219409f8aad10d6 0x15541f88053071a)) (q (w 0x16410a80a5006a 0x1a142bb401f83e6 0xbfc13481b10976 0x294556886b097e) (w 0x249c175402183e6 0x11f429e801e804b 0x6c02a8583000e 0xd7a00dc5830eba)))))) (q (q (q (q (q (w 0x15540298bb101f6 0x160c3ae8583000e 0x6c00080d503a6 0x18fc06782c48037) (w 0x26dc107819f0aba 0x4c425806b0b3e 0xa42fc805d0c02 0x239412a86850106)) (q (w 0x1b402a80a501fe 0x7cc1a8826f04d2 0x16402d821502c2 0x6c2c180070002) (w 0xc0a009c00b002a 0x4e00580130b06 0x2c0098583178d 0xe4400c87708027))) (q (q (w 0xfcc2b240158002 0x1c00a8055014a 0x9200dc7750f02 0x7cc04980191966) (w 0x400380d70722 0x14c010401f842a 0x9cc65987d30e72 0x8540f980251212)) (q (w 0x1c23e80a500b2 0x7e02c801f00aa 0x17040f983270049 0x1c02c8215003e) (w 0x2c009801b0002 0x205400182aa8037 0x13c02a81f30ec2 0x1d7c3ab80070002)))) (q (q (q (w 0xe00d80130ed6 0x1dd200dc1f30049 0x2e6c1a84015802a 0x7e00380191966) (w 0x201c3e185c1102d 0x146c28e8391003e 0x41788015042a 0x2c003801308ce)) (q (w 0x4c00180170006 0xc009802e802b 0x540278055000e 0x24c00d40038002) (w 0x1c2c000800701ae 0x1c0788710802b 0x85400a805507e6 0x1c6c0b08350802b))) (q (q (w 0x1c02c8215002a 0xb3c386800b0e16 0x4c00187150e42 0x2c3a001c00b0072) (w 0x354222822d06de 0x227400382a505ae 0x4e0018aa70016 0x3364116803b06b1)) (q (w 0x2a9c00582d7088a 0x2f1c001889d01aa 0x1614001c00b0026 0x8dc0e680768017) (w 0x4d4064829b05e6 0xc0008199000a 0x33434a8c8a8027 0x7042b78215069e))))) (q (q (q (q (w 0x99c14d83070a2a 0x282400280c90482 0x4c54d82330332 0x41f0829f151e) (w 0xf2200ac0070006 0x4b41d683b90756 0x409882f5018e 0x288200bc003000a)) (q (w 0x541838123034e 0x4c59c80170192 0xcf40cc829f151e 0x141f080090b0e) (w 0x2600080030016 0x1f2009c5870005 0x4a200ac0050002 0x64052805307e6))) (q (q (w 0x15543ae8303010e 0x154009800b178e 0x540018233000e 0x2a3c03740178012) (w 0x2bac4a9844d037e 0x4d4003800106ce 0xc1058005003a 0x8345108af08033)) (q (w 0x11340ac81ab151e 0xf441b38aeb0032 0xc09a8001000e 0x5a00cc005003a) (w 0x2c00c80d50062 0x5e00180090082 0x21c5f280a50351 0x2f1c2aa875d0606)))) (q (q (q (w 0xc11980550016 0x6e2ae80228033 0x5c00980150032 0x2c00180090082) (w 0xb0418085248013 0xe4403c84a5003a 0x1400181350002 0x3241a384ac802b)) (q (w 0x14008800f0336 0x3c6098af0801f 0x741838159041a 0x3e0028003026a) (w 0xc000856f07a2 0x22ac52c80728023 0x1c9c3ad876b0eca 0x2fcc13382150c7a))) (q (q (w 0xb2449d81a7055e 0x15400281350002 0x212a00bc0030466 0x14c40a879f0052) (w 0xbe40ce81e710c6 0xc1c00782c707fe 0x1409a80070002 0x15400b80030466)) (q (w 0x4c00a8011019a 0x18c244400f8012 0x1c845988161093a 0x1c2c38a87110e36) (w 0xc1198009000e 0x4c259800f002f 0x17ca007c01500aa 0x10e438d872107e6)))))))) (q (q (q (q (w 0x34c5f9810f166a 0x2c00880d51786 0x5402a80090026 0x8cc07e400f801e) (w 0x52c02a800b0006 0x400484670026 0x56005800f0023 0xaa40b080530091)) (q (w 0x16c2aa875d010e 0x1c00a8067178e 0x119c009814b00aa 0x2c00780010012) (w 0x115a007c0030466 0x179c326804b0872 0x1c6a00ac5bf0b76 0xe843588711072e))) (q (q (w 0x245200aca9b002a 0x33418b8b7d0cd6 0x116c054897307d2 0x1e40a581610582) (w 0x340278391007e 0x2a6c00580050002 0x240098007001e 0x1e7a006c0030466)) (q (w 0x3541ce8333017a 0x5405281530596 0x3c0e78b391536 0x240018233000e) (w 0x22ac18f8330802b 0x5c00a875b0eca 0x12cc54d800b0136 0x3402a81cf0026)))) (q (q (w 0xc1198007001e 0x79c63940158012 0x52411081a702b2 0x2f4c1f98bed1442) (w 0x54011831b0246 0x40068055039e 0x3c54d800b000a 0x8cc0048013000e)) (w 0x2c00880018006 0x3c00080410036 0xb0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h55 h56 h59 h61 h67 h79 h93 h95 h97 h103 h109 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569751 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1210,Z2240,Z3614⟩,⟨(R u1 Z420 1),Z1412,Z2598,Z3830⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2922,Z3958⟩,⟨(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),(R Z3228 u125 125),Z4077⟩⟩,⟨⟨(R u67 Z175 67),(R u93 Z1268 93),(R u109 Z2311 109),Z3649⟩,⟨Z525,Z1442,(R u56 Z2654 56),Z3868⟩,⟨Z791,(R Z1768 u3 3),Z2968,(R Z3979 u79 79)⟩,⟨(R Z1048 u29 29),Z2068,Z3339,(R Z4109 u103 103)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1328 82),(R u109 Z2363 109),Z3719⟩,⟨Z612,Z1515,Z2719,Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z3091,Z4020⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3465,(R Z4138 u112 112)⟩⟩,⟨⟨Z361,(R (R Z1390 u95 95) u123 123),Z2512,Z3774⟩,⟨Z698,Z1617,Z2788,Z3937⟩,⟨Z935,(R u34 Z1917 34),(R u61 (R (R Z3149 u29 29) u45 45) 61),Z4042⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3536,Z4157⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1216,Z2253,Z3618⟩,⟨(R Z483 u2 2),Z1424,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z778,(R u98 Z1735 98),(R Z2936 u59 59),(R Z3963 u79 79)⟩,⟨(R u18 Z985 18),Z2016,(R u128 (R (R Z3316 u112 112) u120 120) 128),(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3670⟩,⟨(R u67 Z547 67),(R u93 Z1479 93),Z2681,Z3875⟩,⟨Z795,(R u67 Z1781 67),Z2990,Z3987⟩,⟨(R u93 Z1064 93),Z2093,Z3388,(R Z4115 u112 112)⟩⟩,⟨⟨Z309,(R u82 Z1334 82),Z2375,Z3745⟩,⟨Z616,(R u93 Z1528 93),Z2745,Z3918⟩,⟨(R u18 Z896 18),(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),Z4026⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),Z3491,Z4142⟩⟩,⟨⟨Z391,Z1395,(R (R Z2538 u81 81) u97 97),Z3791⟩,⟨Z705,(R (R Z1630 u31 31) u64 64),(R u56 Z2872 56),Z3941⟩,⟨Z948,(R u98 Z1936 98),(R u61 Z3185 61),Z4047⟩,⟨Z1184,(R (R Z2222 u111 111) u123 123),Z3542,Z4165⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1231 u120 120),Z2265,Z3633⟩,⟨(R (R Z510 u66 66) u73 73),Z1428,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z782,(R u98 Z1740 98),Z2958,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z1007 82),(R u56 Z2021 56),Z3321,Z4097⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1303 18),Z2341,Z3684⟩,⟨Z572,(R (R (R u93 Z1496 93) u95 95) u125 125),(R Z2699 u120 120),(R Z3897 u79 79)⟩,⟨Z815,Z1799,Z2997,(R Z3999 u112 112)⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3434,Z4119⟩⟩,⟨⟨Z316,(R (R Z1364 u31 31) u59 59),Z2453,Z3760⟩,⟨Z620,(R u93 Z1533 93),(R Z2751 u125 125),Z3925⟩,⟨(R u82 Z909 82),Z1856,(R u128 Z3114 128),Z4031⟩,⟨Z1135,Z2174,Z3498,Z4148⟩⟩,⟨⟨Z401,Z1400,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z718,(R u128 Z1648 128),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3947⟩,⟨Z952,(R u98 Z1943 98),Z3197,(R Z4067 u103 103)⟩,⟨Z1190,Z2228,Z3561,Z1190⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1251,(R Z2274 u112 112),Z3641⟩,⟨Z518,Z1436,(R (R Z2646 u119 119) u123 123),Z3863⟩,⟨Z786,Z1751,(R Z2963 u125 125),(R Z3974 u79 79)⟩,⟨(R u82 Z1012 82),Z2033,Z3328,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2345,Z3703⟩,⟨Z594,Z1500,(R u61 Z2708 61),Z3904⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1811 34),Z3015,Z4013⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3452,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z323 u3 3),Z1370,(R (R Z2460 u47 47) u64 64),Z3764⟩,⟨Z677,Z1538,(R u56 Z2767 56),(R Z3931 u112 112)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R (R Z1901 u69 69) u97 97) u103 103),(R Z3121 u123 123),Z4036⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3517,Z4152⟩⟩,⟨⟨Z405,Z1404,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z723,(R Z1653 u95 95),Z2912,Z3953⟩,⟨(R u67 Z962 67),(R u98 Z1950 98),(R u128 Z3217 128),Z4072⟩,⟨(R u56 Z1197 56),Z2233,Z3578,(R u56 Z1197 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1211,Z2241,Z3615⟩,⟨(R u1 Z421 1),Z1413,Z2604,Z3831⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1720 34),(R u61 Z2930 61),Z3959⟩,⟨(R u18 Z981 18),Z2011,(R u128 (R u127 Z3291 127) 128),Z4078⟩⟩,⟨⟨(R u67 Z176 67),(R u93 Z1274 93),(R u109 Z2320 109),Z3661⟩,⟨Z528,Z1444,(R u56 Z2664 56),Z3869⟩,⟨Z792,(R Z1769 u3 3),Z2969,(R Z3980 u79 79)⟩,⟨(R u93 Z1051 93),Z2080,Z3341,(R Z4111 u103 103)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1329 82),(R u109 Z2364 109),Z3721⟩,⟨Z613,Z1516,(R u61 Z2720 61),Z3915⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),(R Z4022 u103 103)⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3467,(R Z4139 u112 112)⟩⟩,⟨⟨Z362,(R (R Z1392 u95 95) u123 123),Z2513,Z3784⟩,⟨Z702,Z1623,Z2789,Z3938⟩,⟨(R Z938 u3 3),(R u34 Z1922 34),Z3177,Z4043⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3538,Z4159⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1222,Z2257,Z3619⟩,⟨Z497,Z1425,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z779,(R u98 Z1736 98),Z2946,(R Z3964 u79 79)⟩,⟨(R u82 Z997 82),(R u56 Z2017 56),Z3317,Z4087⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),(R (R u109 Z2327 109) u125 125),Z3672⟩,⟨Z548,(R u93 Z1481 93),Z2682,Z3881⟩,⟨Z796,(R u67 Z1782 67),Z2992,Z3989⟩,⟨(R (R Z1072 u69 69) u81 81),(R u109 Z2096 109),Z3395,Z4116⟩⟩,⟨⟨Z310,Z1341,(R Z2381 u112 112),Z3756⟩,⟨Z617,(R u93 Z1529 93),(R (R Z2747 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R u128 Z3108 128),Z4027⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3493,Z4143⟩⟩,⟨⟨Z395,Z1397,(R (R Z2539 u81 81) u97 97),Z3792⟩,⟨Z714,(R (R Z1631 u31 31) u64 64),(R u56 Z2875 56),Z3943⟩,⟨(R u67 Z949 67),(R u98 Z1937 98),(R u61 Z3186 61),Z4048⟩,⟨(R u56 Z1186 56),Z2223,Z3543,Z4166⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1234 u120 120),Z2269,Z3635⟩,⟨Z512,Z1429,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z783,(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),(R Z3970 u79 79)⟩,⟨(R u82 Z1009 82),(R u56 Z2025 56),Z3324,Z4099⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1305 18),Z2342,Z3686⟩,⟨Z588,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2700,Z3900⟩,⟨Z817,(R u34 Z1801 34),Z2998,Z4005⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3437,Z4121⟩⟩,⟨⟨Z320,(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3761⟩,⟨(R (R Z643 u29 29) u45 45),(R u93 Z1534 93),(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨(R u82 Z910 82),Z1868,(R u128 Z3115 128),Z4032⟩,⟨(R (R Z1151 u31 31) u55 55),Z2179,Z3500,Z4149⟩⟩,⟨⟨Z402,Z1401,(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z719,(R u128 Z1650 128),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3949 u103 103)⟩,⟨(R u67 Z953 67),(R u98 Z1944 98),(R Z3203 u64 64),Z4068⟩,⟨(R u56 Z1191 56),Z2229,Z3572,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1260 u29 29),(R Z2275 u112 112),Z3642⟩,⟨Z519,Z1437,Z2647,Z3864⟩,⟨Z787,Z1752,(R (R Z2964 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z1021,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3333,(R Z4106 u103 103)⟩⟩,⟨⟨Z288,(R u82 Z1322 82),(R Z2354 u45 45),Z3704⟩,⟨Z605,Z1512,(R u61 Z2709 61),(R Z3906 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z3017,Z4015⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3460,(R Z4134 u112 112)⟩⟩,⟨⟨(R u67 Z332 67),Z1375,Z2488,Z3765⟩,⟨Z679,Z1540,(R u56 Z2768 56),Z3933⟩,⟨Z917,Z1905,(R u63 (R u61 Z3125 61) 63),(R Z4038 u103 103)⟩,⟨Z1161,(R (R Z2196 u47 47) u59 59),Z3521,Z4153⟩⟩,⟨⟨(R u1 Z411 1),Z1406,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),(R u61 Z2917 61),Z3954⟩,⟨(R u67 Z963 67),(R (R Z1979 u47 47) u55 55),(R u128 Z3218 128),Z4073⟩,⟨Z1199,Z2235,Z3579,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1213,Z2242,Z3616⟩,⟨(R u1 Z423 1),Z1421,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1723 34),(R u61 Z2931 61),Z3960⟩,⟨(R u18 Z982 18),Z2013,(R u128 (R u127 Z3294 127) 128),(R Z4079 u103 103)⟩⟩,⟨⟨Z184,(R (R Z1285 u73 73) u81 81),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3665⟩,⟨Z531,Z1446,(R u56 Z2665 56),Z3872⟩,⟨Z793,(R Z1770 u3 3),Z2977,Z3981⟩,⟨Z1053,(R Z2089 u45 45),Z3384,(R Z4112 u103 103)⟩⟩,⟨⟨Z300,(R u82 Z1331 82),(R u109 Z2365 109),Z3722⟩,⟨Z614,(R Z1525 u29 29),Z2732,Z3916⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z4023⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3488,(R Z4140 u112 112)⟩⟩,⟨⟨Z377,(R (R Z1393 u95 95) u123 123),Z2525,Z3787⟩,⟨Z703,(R (R Z1628 u31 31) u64 64),(R Z2802 u120 120),Z3939⟩,⟨(R Z940 u3 3),Z1929,(R u61 Z3182 61),Z4044⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3539,Z4160⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1225,Z2258,Z3620⟩,⟨Z498,Z1426,Z2624,Z3849⟩,⟨Z780,(R u98 Z1737 98),Z2947,(R Z3966 u79 79)⟩,⟨(R u82 Z998 82),(R u56 Z2019 56),Z3318,Z4091⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3680⟩,⟨(R u67 Z558 67),(R u93 Z1490 93),(R Z2694 u120 120),Z3895⟩,⟨Z797,(R u67 Z1792 67),Z2994,(R Z3993 u103 103)⟩,⟨Z1076,(R u109 Z2102 109),Z3397,Z4117⟩⟩,⟨⟨Z314,Z1349,Z2446,Z3758⟩,⟨Z618,(R u93 Z1530 93),(R (R Z2748 u119 119) u125 125),Z3922⟩,⟨(R u82 Z906 82),Z1850,(R u128 Z3109 128),Z4028⟩,⟨(R u82 Z1121 82),Z2166,Z3495,Z4144⟩⟩,⟨⟨Z399,Z1398,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨Z716,(R u128 Z1645 128),(R u56 Z2878 56),Z3944⟩,⟨Z950,(R u98 Z1938 98),(R u61 Z3187 61),Z4049⟩,⟨Z1187,Z2224,Z3559,Z4167⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1235,(R Z2270 u112 112),Z3637⟩,⟨Z513,Z1430,(R Z2644 u123 123),Z3861⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2960 u123 123) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z1010 82),(R u56 Z2028 56),Z3325,Z4101⟩⟩,⟨⟨Z255,(R u18 Z1306 18),Z2343,Z3688⟩,⟨Z590,(R (R u93 Z1498 93) u125 125),(R u61 Z2705 61),Z3901⟩,⟨Z820,(R u34 Z1802 34),Z3001,Z4007⟩,⟨(R u18 Z1087 18),(R u34 Z2128 34),Z3439,Z4122⟩⟩,⟨⟨(R Z321 u3 3),(R (R Z1367 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨(R u109 (R u93 Z654 93) 109),(R u93 Z1535 93),Z2753,(R Z3928 u103 103)⟩,⟨(R u82 Z912 82),(R Z1877 u45 45),(R u128 Z3116 128),Z4033⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3505,Z4150⟩⟩,⟨⟨Z403,Z1402,(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨Z720,(R u128 Z1651 128),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3950⟩,⟨(R u67 Z960 67),(R u98 Z1948 98),(R u128 Z3215 128),(R Z4070 u112 112)⟩,⟨(R u56 Z1192 56),Z2230,Z3575,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u93 Z1262 93),(R u109 Z2307 109),Z3644⟩,⟨Z522,Z1440,(R u56 Z2652 56),Z3865⟩,⟨Z789,Z1754,Z2965,(R Z3976 u79 79)⟩,⟨Z1023,Z2064,Z3335,(R Z4107 u103 103)⟩⟩,⟨⟨Z289,(R u82 Z1323 82),(R u109 Z2361 109),Z3706⟩,⟨Z606,Z1513,(R u61 Z2717 61),Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z3071,Z4017⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3463,(R Z4135 u112 112)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u103 103),Z1381,Z2499,Z3769⟩,⟨Z680,Z1552,Z2778,Z3934⟩,⟨Z922,(R u34 Z1910 34),(R u63 (R u61 Z3126 61) 63),Z4039⟩,⟨(R Z1176 u95 95),Z2198,Z3524,Z4155⟩⟩,⟨⟨(R u1 Z414 1),Z1407,Z2594,Z3828⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),(R u61 Z2918 61),Z3955⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),(R u128 Z3219 128),Z4074⟩,⟨(R u56 Z1200 56),Z2236,Z3602,(R u56 Z1200 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1214,Z2252,Z3617⟩,⟨(R u1 Z426 1),Z1423,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2932,(R Z3961 u79 79)⟩,⟨(R u18 Z983 18),(R u56 Z2014 56),(R u128 (R u127 Z3297 127) 128),Z4081⟩⟩,⟨⟨Z185,Z1288,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3668⟩,⟨(R u67 Z546 67),(R u93 Z1478 93),Z2671,Z3874⟩,⟨Z794,Z1780,Z2978,Z3983⟩,⟨(R u93 Z1058 93),(R u109 Z2091 109),Z3385,(R Z4113 u103 103)⟩⟩,⟨⟨Z308,(R u82 Z1332 82),Z2374,Z3724⟩,⟨Z615,(R u93 Z1527 93),Z2736,Z3917⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3489,Z4141⟩⟩,⟨⟨Z389,Z1394,(R (R Z2537 u81 81) u97 97),Z3789⟩,⟨Z704,(R (R Z1629 u31 31) u64 64),(R Z2805 u120 120),(R Z3940 u79 79)⟩,⟨(R Z941 u3 3),(R u98 Z1932 98),(R u61 Z3183 61),Z4045⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3540,Z4161⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1230 u120 120),Z2259,Z3632⟩,⟨(R (R Z509 u66 66) u73 73),Z1427,Z2636,Z3854⟩,⟨Z781,(R u98 Z1739 98),Z2948,(R Z3967 u79 79)⟩,⟨(R u82 Z1000 82),Z2020,Z3319,Z4093⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),Z2329,Z3683⟩,⟨Z565,(R (R (R u93 Z1495 93) u95 95) u125 125),(R Z2696 u120 120),Z3896⟩,⟨Z814,(R (R Z1793 u97 97) u103 103),Z2995,Z3995⟩,⟨(R u18 Z1077 18),(R (R Z2114 u73 73) u97 97),Z3420,Z4118⟩⟩,⟨⟨Z315,(R (R Z1363 u31 31) u59 59),Z2448,Z3759⟩,⟨Z619,(R u93 Z1532 93),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u82 Z907 82),Z1852,(R u128 Z3110 128),Z4029⟩,⟨Z1129,Z2170,Z3496,Z4147⟩⟩,⟨⟨Z400,Z1399,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z717,(R u128 Z1647 128),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3946⟩,⟨(R u67 Z951 67),(R u98 Z1942 98),Z3194,Z4065⟩,⟨(R u56 Z1189 56),Z2226,Z3560,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1239,(R Z2272 u112 112),Z3639⟩,⟨Z516,Z1432,(R (R Z2645 u119 119) u123 123),Z3862⟩,⟨Z785,Z1746,(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u82 Z1011 82),(R u56 Z2031 56),Z3327,(R Z4103 u103 103)⟩⟩,⟨⟨Z256,(R u82 Z1316 82),Z2344,Z3691⟩,⟨Z593,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2706,Z3903⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),Z3013,Z4011⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3445,Z4123⟩⟩,⟨⟨(R Z322 u3 3),Z1369,(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨Z671,(R u93 Z1536 93),(R u56 Z2756 56),Z3929⟩,⟨(R u82 Z914 82),(R u109 Z1886 109),Z3117,Z4035⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3506,Z4151⟩⟩,⟨⟨Z404,Z1403,(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨Z721,(R u128 Z1652 128),(R (R u56 Z2885 56) u64 64),(R Z3952 u112 112)⟩,⟨Z961,(R u98 Z1949 98),(R u128 Z3216 128),Z4071⟩,⟨Z1196,Z2231,Z3577,Z1196⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1265,(R u109 Z2309 109),Z3645⟩,⟨Z524,Z1441,(R u56 Z2653 56),Z3866⟩,⟨Z790,Z1763,Z2966,(R Z3978 u79 79)⟩,⟨Z1027,Z2067,Z3337,(R Z4108 u103 103)⟩⟩,⟨⟨Z293,(R u82 Z1325 82),(R u109 Z2362 109),Z3716⟩,⟨Z607,Z1514,(R u61 Z2718 61),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3086,Z4019⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3464,(R Z4136 u112 112)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),Z2511,Z3773⟩,⟨Z692,Z1606,Z2787,Z3935⟩,⟨Z924,(R u34 Z1916 34),(R u63 (R u61 Z3135 61) 63),(R Z4041 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3525,Z4156⟩⟩,⟨⟨(R u1 Z417 1),Z1411,Z2597,Z3829⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u61 Z2919 61),Z3956⟩,⟨(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),Z3222,Z4076⟩,⟨(R u56 Z1202 56),Z2239,Z3613,(R u56 Z1202 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
