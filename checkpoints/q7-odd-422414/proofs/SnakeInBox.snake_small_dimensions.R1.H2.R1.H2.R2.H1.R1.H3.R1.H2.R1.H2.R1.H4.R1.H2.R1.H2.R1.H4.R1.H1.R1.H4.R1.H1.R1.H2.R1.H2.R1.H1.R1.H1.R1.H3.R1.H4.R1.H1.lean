import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 96768768655502) (lf 972895731106496662) (lf 3309933)) (node (lf 46731190542357) (lf 3825655833) (lf 1585318752055656480) (lf 126454441230366)) (node (lf 1302559) (lf 1745097) (lf 7852679221) (lf 1302559)) (node (lf 1384489) (lf 15906611405) (lf 3457327) (lf 1384489))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 119311441666201) (lf 3219847)) (node (lf 100615985504407) (lf 33539064422427) (lf 127558852821190) (lf 119858981978166)) (node (lf 1318945) (lf 14430101703) (lf 2007261) (lf 1318945)) (node (lf 15637749897) (lf 5436465229) (lf 3350935) (lf 15637749897))) (node (node (lf 43432789794827) (lf 7852171315) (lf 120410684874907) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 13355992207350703931434) (lf 119861129461846)) (node (lf 270361) (lf 15638077641) (lf 3326211) (lf 270361)) (node (lf 128655344107691) (lf 120410953392339) (lf 3359055) (lf 128655344107691))) (node (node (lf 114910844559501) (lf 11437260579116744491030) (lf 121510733389981) (lf 1245208)) (node (lf 50031738707979) (lf 516143) (lf 64329148424243) (lf 50031738707979)) (node (lf 56628540153895) (lf 128656686547147) (lf 3440927) (lf 56628540153895)) (node (lf 15906218125) (lf 14832836821) (lf 3318163) (lf 15906218125)))) (node (node (node (lf 1630345) (lf 3288719401) (lf 5973401685) (lf 3359091)) (node (lf 1237015) (lf 466985) (lf 63229100089443) (lf 100067235512366)) (node (lf 86441664369572614550798350) (lf 47834058006599) (lf 134706416484532) (lf 86441664369572614550798350)) (node (lf 3825606697) (lf 44535523106831) (lf 3277107) (lf 3825606697))) (node (node (lf 5033287691) (lf 63225878470707) (lf 119311240331416) (lf 3408255)) (node (lf 118209782161559) (lf 67623924949019) (lf 127008761233574) (lf 133053121708086)) (node (lf 2214846489) (lf 5436416071) (lf 16443482301) (lf 2214846489)) (node (lf 58827026571307) (lf 114912858284177) (lf 3506497) (lf 58827026571307))) (node (node (lf 11745239183) (lf 12416622771) (lf 120960977551514) (lf 1179664)) (node (lf 1269787) (lf 4094124077) (lf 129207851638955) (lf 133055269191766)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 3514795) (lf 88521357598865)) (node (lf 7315234859) (lf 119861130461395) (lf 3162451) (lf 7315234859))) (node (node (lf 7674638247921714299016) (lf 100617327796375) (lf 995415378645057692) (lf 113260167282716)) (node (lf 120409073901723) (lf 4228309023) (lf 13651140117478999998514) (lf 120409073901723)) (node (lf 1324114369164148775) (lf 6241755211) (lf 3178789) (lf 1324114369164148775)) (node (lf 26941189316623) (lf 14832803989) (lf 3514795) (lf 26941189316623)))) (node (node (node (lf 1368215) (lf 11215841098488869093392) (lf 5973401673) (lf 3342709)) (node (lf 47830836387863) (lf 101717040857256) (lf 15705358563) (lf 119858445107246)) (node (lf 88521357615247) (lf 1468229559387750471) (lf 206715166064696) (lf 88521357615247)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 3424567) (lf 7046897705))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 67626206978123) (lf 3539327)) (node (lf 14429905047) (lf 94905178124558541550600218) (lf 1621353597059530792) (lf 128655343566906)) (node (lf 270367) (lf 7047094345) (lf 778303) (lf 270367)) (node (lf 58827026554891) (lf 63227757764691) (lf 3195205) (lf 58827026554891))) (node (node (lf 113811198713999) (lf 12685090997) (lf 6241869901) (lf 95667712540696)) (node (lf 50029859676187) (lf 103916399665309) (lf 129207784521898) (lf 128658296356966)) (node (lf 88521156264080) (lf 50033081278475) (lf 3457297) (lf 88521156264080)) (node (lf 11879686315) (lf 6241820755) (lf 3473751) (lf 11879686315))) (node (node (lf 1812111379) (lf 828762948696850582) (lf 778271) (lf 128653330300956)) (node (lf 1286173) (lf 4094042145) (lf 134706483585203) (lf 1286173)) (node (lf 12282306727) (lf 7315529805) (lf 3309861) (lf 12282306727)) (node (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 3424615) (lf 11142112670088899641358)))) (node (node (node (lf 1188989886728962057) (lf 97318457409680) (lf 729161) (lf 3449251)) (node (lf 47832446984211) (lf 1531963) (lf 1612345848116297798) (lf 133052584837166)) (node (lf 87971601793174) (lf 127008023060679) (lf 8255266907) (lf 87971601793174)) (node (lf 12416589993) (lf 114363102478478) (lf 3391803) (lf 12416589993))) (node (node (lf 25840603766799) (lf 133053122248883) (lf 104576584825608357357961242) (lf 95667175669776)) (node (lf 84628054252200188107210760) (lf 103916399583387) (lf 1925227) (lf 126457662455886)) (node (lf 2214830097) (lf 14027399367) (lf 3195139) (lf 2214830097)) (node (lf 129205167038635) (lf 63227757748243) (lf 3162439) (lf 129205167038635))) (node (node (lf 113811198828687) (lf 31339772698647) (lf 12839352759550854397980) (lf 117657945423896)) (node (lf 32437673615371) (lf 12684992669) (lf 130307833036972) (lf 32437673615371)) (node (lf 1482925) (lf 129206509478091) (lf 3490073) (lf 1482925)) (node (lf 12685025453) (lf 14564368595) (lf 3391835) (lf 12685025453))) (node (node (lf 5570224147) (lf 3825655861) (lf 6376054863) (lf 102265185058846)) (node (lf 121506572230797) (lf 1441185969377509408) (lf 134156727763122) (lf 121506572230797)) (node (lf 127005875364007) (lf 15906480331) (lf 3309863) (lf 127005875364007)) (node (lf 97318524477583) (lf 119311441649815) (lf 3211625) (lf 97318524477583))))) (node (node (node (node (lf 1171593) (lf 96218677297294) (lf 118761685827734) (lf 3342701)) (node (lf 99516339658901) (lf 3825639449) (lf 1585318752055590944) (lf 128653464518686)) (node (lf 18144022454287) (lf 1745101) (lf 1675403390463148084) (lf 18144022454287)) (node (lf 3288670247) (lf 14832738445) (lf 3506479) (lf 3288670247))) (node (node (lf 110512261177481) (lf 63225610018867) (lf 119311374647496) (lf 3416479)) (node (lf 118208171548823) (lf 67624059232299) (lf 127558852821158) (lf 126456051843126)) (node (lf 18144022470681) (lf 15503843527) (lf 2007229) (lf 18144022470681)) (node (lf 8560118009301034123400) (lf 5436465225) (lf 3375425) (lf 8560118009301034123400))) (node (node (lf 43433863536651) (lf 4094107701) (lf 120960977617098) (lf 119856431841296)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 130307900334283) (lf 126458199326806)) (node (lf 270353) (lf 15638143177) (lf 3350935) (lf 270353)) (node (lf 1417261) (lf 133605092925651) (lf 3457359) (lf 1417261))) (node (node (lf 114910844690577) (lf 101717107957927) (lf 14832853149) (lf 86871887822876)) (node (lf 102815008792731) (lf 516127) (lf 67627683307571) (lf 102815008792731)) (node (lf 56628540203047) (lf 128657491853515) (lf 3473695) (lf 56628540203047)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 3375457) (lf 8707709976289488486540)))) (node (node (node (lf 1237135) (lf 3288719377) (lf 5973401673) (lf 3391859)) (node (lf 17044108140563) (lf 466969) (lf 194620672491619) (lf 102266258800686)) (node (lf 86441664369572614550765582) (lf 56630687899719) (lf 206715971502168) (lf 86441664369572614550765582)) (node (lf 3288670217) (lf 12322848423588720623686) (lf 3309875) (lf 3288670217))) (node (node (lf 2885902347) (lf 11289920813158069854226) (lf 1794139) (lf 3441023)) (node (lf 12282224791) (lf 67623924883483) (lf 1908841) (lf 113262180548666)) (node (lf 2214846489) (lf 7047028807) (lf 134156258083004) (lf 2214846489)) (node (lf 58827831877675) (lf 114912791199944) (lf 3522881) (lf 58827831877675))) (node (node (lf 13892722831) (lf 12685058227) (lf 120410617757850) (lf 133050571571216)) (node (lf 17044376608787) (lf 4094124061) (lf 129758144512202) (lf 126458467762266)) (node (lf 88521223381137) (lf 1663051) (lf 3547567) (lf 88521223381137)) (node (lf 4094042157) (lf 133055269994707) (lf 3342675) (lf 4094042157))) (node (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 778331) (lf 117658213859356)) (node (lf 102265185861787) (lf 4228243487) (lf 13651140116928103333938) (lf 102265185861787)) (node (lf 100617059377319) (lf 7315497035) (lf 3195173) (lf 100617059377319)) (node (lf 25841409253391) (lf 1761367) (lf 3539297) (lf 25841409253391)))) (node (node (node (lf 1630359) (lf 97318524526737) (lf 5973401625) (lf 3252619)) (node (lf 47832447000599) (lf 101717040857240) (lf 16242229475) (lf 126455514972206)) (node (lf 88521357582479) (lf 118211393167559) (lf 8255332459) (lf 88521357582479)) (node (lf 11879653543) (lf 113813078204559) (lf 3506487) (lf 11879653543))) (node (node (lf 112161730035853) (lf 133603213615283) (lf 67626206978075) (lf 83572547584016)) (node (lf 963870386419859607) (lf 94905178124557991190806554) (lf 15638249672) (lf 1523770)) (node (lf 2214830105) (lf 7047159881) (lf 210014908956734) (lf 2214830105)) (node (lf 10994520702001000833034) (lf 47834460741651) (lf 3227973) (lf 10994520702001000833034))) (node (node (lf 11745353871) (lf 12416622741) (lf 6241869853) (lf 100065759117336)) (node (lf 50031738724379) (lf 12685107381) (lf 200118431744044) (lf 1884262)) (node (lf 160532187676712) (lf 12175256455500821782538) (lf 3490065) (lf 160532187676712)) (node (lf 12684992683) (lf 7852433491) (lf 3490135) (lf 12684992683))) (node (node (lf 3422724115) (lf 101167352037526) (lf 6376087639) (lf 1277980)) (node (lf 51131384569877) (lf 1441185969646010416) (lf 133605898215603) (lf 51131384569877)) (node (lf 127005875314855) (lf 7315628109) (lf 3326245) (lf 127005875314855)) (node (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 3457383) (lf 11142112669538808283150)))) (node (node (node (lf 10268844169) (lf 97318457376912) (lf 5973286937) (lf 3506553)) (node (lf 47832447049751) (lf 33539064487979) (lf 1612345848116297766) (lf 102266795671606)) (node (lf 87971601793166) (lf 14430052551) (lf 8255266875) (lf 87971601793166)) (node (lf 11879653513) (lf 114363102445710) (lf 3440955) (lf 11879653513))) (node (node (lf 43432789811215) (lf 133053390684339) (lf 104576584825608357357895706) (lf 100065222246416)) (node (lf 119309428007061) (lf 102816351084699) (lf 58830516477995) (lf 128656685744206)) (node (lf 270365) (lf 14564270279) (lf 3260675) (lf 270365)) (node (lf 129205167055019) (lf 63228026183699) (lf 3342663) (lf 129205167055019))) (node (node (lf 82209907429036952849072136) (lf 11437260579666835947558) (lf 14832853205) (lf 119856968712216)) (node (lf 50029859659787) (lf 851282596235411612) (lf 1990771) (lf 50029859659787)) (node (lf 12081004712) (lf 129207314784459) (lf 3522841) (lf 12081004712)) (node (lf 11879686285) (lf 14832804051) (lf 3440987) (lf 11879686285))) (node (node (lf 3422773267) (lf 3825655849) (lf 6376054815) (lf 113260301500446)) (node (lf 121506572181645) (lf 696397) (lf 133605831098546) (lf 121506572181645)) (node (lf 15503581351) (lf 13758980237) (lf 3162411) (lf 15503581351)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3342697) (lf 792729753094504590))))) (node (node (node (node (lf 1237129) (lf 1450033) (lf 118211594469526) (lf 3285391)) (node (lf 117108525703317) (lf 466997) (lf 1585318751787155488) (lf 1294366)) (node (lf 17044242358287) (lf 14228750536) (lf 16443662549) (lf 17044242358287)) (node (lf 3825541159) (lf 1695823) (lf 3522863) (lf 3825541159))) (node (node (lf 1812062219) (lf 63225878454323) (lf 119311374647448) (lf 3359103)) (node (lf 12282175639) (lf 67624059232283) (lf 1044962122311188646) (lf 128655075131446)) (node (lf 2214846493) (lf 15503909063) (lf 1941725) (lf 2214846493)) (node (lf 1400875) (lf 5436465169) (lf 3440961) (lf 1400875))) (node (node (lf 43433863667727) (lf 4094074901) (lf 990912328639266970) (lf 126453501706256)) (node (lf 7969822190145161576584) (lf 1548349) (lf 130307900334251) (lf 128657222615126)) (node (lf 88521357631641) (lf 14564270217) (lf 3449251) (lf 88521357631641)) (node (lf 3288703019) (lf 133605361361107) (lf 3490127) (lf 3288703019))) (node (node (lf 6493974569610265067656) (lf 101717107957911) (lf 14832803997) (lf 95667980976156)) (node (lf 120407194837147) (lf 4228341791) (lf 13651140117479000129618) (lf 120407194837147)) (node (lf 1324087980348211239) (lf 1679437) (lf 3490079) (lf 1324087980348211239)) (node (lf 1433647) (lf 14564368533) (lf 3440993) (lf 1433647)))) (node (node (node (lf 1368207) (lf 3288702993) (lf 729175) (lf 3424627)) (node (lf 30238247673875) (lf 101717107974297) (lf 194621209395299) (lf 113261375242286)) (node (lf 86441664369572064459407374) (lf 56630687948871) (lf 206715971502136) (lf 86441664369572064459407374)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 3326259) (lf 7046832169))) (node (node (lf 5033385995) (lf 11289920815357093109778) (lf 67626206978131) (lf 3473791)) (node (lf 14429708439) (lf 94905178124558541550665770) (lf 7047274569) (lf 117660227125306)) (node (lf 2214846481) (lf 4899528713) (lf 1007711) (lf 2214846481)) (node (lf 32438747488267) (lf 114912656949392) (lf 3547567) (lf 32438747488267))) (node (node (lf 96217938927759) (lf 12148170901) (lf 1810525) (lf 85772107743256)) (node (lf 17044376608779) (lf 4094074909) (lf 129758144512170) (lf 128657491050586)) (node (lf 88521290514584) (lf 50033081294923) (lf 3383707) (lf 88521290514584)) (node (lf 7315267629) (lf 133055538430163) (lf 3359063) (lf 7315267629))) (node (node (lf 7674638256168252850312) (lf 101167352135846) (lf 778327) (lf 119857237147676)) (node (lf 119857371906203) (lf 4094107697) (lf 134706483716307) (lf 119857371906203)) (node (lf 11745435815) (lf 5167996941) (lf 3227941) (lf 11745435815)) (node (lf 11142112670088899674150) (lf 12617996333166656897094) (lf 3162467) (lf 11142112670088899674150)))) (node (node (node (lf 1630375) (lf 97318524493969) (lf 729173) (lf 3375481)) (node (lf 30238650327059) (lf 101717040758936) (lf 16242262243) (lf 128654538260526)) (node (lf 720663361889681550) (lf 127007486189767) (lf 8255332443) (lf 720663361889681550)) (node (lf 12416524455) (lf 114363102478534) (lf 3522871) (lf 12416524455))) (node (node (lf 1171471) (lf 133603213631667) (lf 67626072694811) (lf 85771570872336)) (node (lf 1253401) (lf 103916399648939) (lf 15638249640) (lf 117661569302606)) (node (lf 2214830105) (lf 5973286921) (lf 3162371) (lf 2214830105)) (node (lf 102816082665643) (lf 63228026200147) (lf 3293509) (lf 102816082665643))) (node (node (lf 13892837519) (lf 16443187381) (lf 6241820701) (lf 102264782405656)) (node (lf 32437673615379) (lf 12685107373) (lf 15906726093) (lf 1917034)) (node (lf 1417385) (lf 12175328519691929477130) (lf 3211543) (lf 1417385)) (node (lf 11611234445) (lf 7852499029) (lf 3539287) (lf 11611234445))) (node (node (lf 1812127763) (lf 100617260679318) (lf 6376087631) (lf 95668115193886)) (node (lf 121506840682651) (lf 1441185969646010400) (lf 134156727894226) (lf 121506840682651)) (node (lf 15503532199) (lf 14027432139) (lf 3162407) (lf 15503532199)) (node (lf 97318524510375) (lf 119311441748167) (lf 3506535) (lf 97318524510375)))) (node (node (node (lf 11342651529) (lf 97318323159184) (lf 729113) (lf 3539321)) (node (lf 10256777044238889312274) (lf 33539064487963) (lf 1612345298024710182) (lf 113261912113206)) (node (lf 87971601760398) (lf 15503794375) (lf 8255135803) (lf 87971601760398)) (node (lf 15637815465) (lf 113813011087502) (lf 3473723) (lf 15637815465))) (node (node (lf 43433863553039) (lf 3825639475) (lf 104576584825607806998102042) (lf 102264245534736)) (node (lf 119309428072601) (lf 103366643826858) (lf 13355992207901063921738) (lf 1687630)) (node (lf 2214797329) (lf 15638012103) (lf 3285391) (lf 2214797329)) (node (lf 102266259734699) (lf 12470512451469814947858) (lf 3244363) (lf 102266259734699))) (node (node (lf 82209907429036952849055752) (lf 11437260579666835947542) (lf 121510733455517) (lf 126454038577176)) (node (lf 50031738740763) (lf 516155) (lf 67627817787475) (lf 50031738740763)) (node (lf 1368103) (lf 129207314800843) (lf 3359007) (lf 1368103)) (node (lf 15906250925) (lf 16443416787) (lf 3490139) (lf 15906250925))) (node (node (lf 5570256915) (lf 3825655833) (lf 6375989279) (lf 117658348077086)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 2007157) (lf 8117414157133615939732)) (node (lf 15503646887) (lf 14832771277) (lf 3359023) (lf 15503646887)) (node (lf 96768768688294) (lf 118761685926086) (lf 3391851) (lf 96768768688294))))) (node (node (node (node (lf 1368201) (lf 3288719405) (lf 1777753) (lf 3482023)) (node (lf 116560313417877) (lf 3825541145) (lf 1859683) (lf 133051511095326)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 16443662517) (lf 86441664369572614550798358)) (node (lf 2751782921) (lf 44535523139599) (lf 3211569) (lf 2751782921))) (node (node (lf 2885804043) (lf 32439284424723) (lf 119311374549144) (lf 3383707)) (node (lf 14429659287) (lf 32439015923739) (lf 127558852591782) (lf 1490998)) (node (lf 2214846493) (lf 1646665) (lf 1941693) (lf 2214846493)) (node (lf 32438747504683) (lf 114912858316945) (lf 3473729) (lf 32438747504683))) (node (node (lf 10671497359) (lf 7852236853) (lf 120960977617050) (lf 128652524994576)) (node (lf 7969822190145161560200) (lf 4094124085) (lf 130307900137643) (lf 1753174)) (node (lf 88521357631633) (lf 15638012041) (lf 3482023) (lf 88521357631633)) (node (lf 4094009387) (lf 133605361377491) (lf 3539279) (lf 4094009387))) (node (node (lf 7674566190327676371080) (lf 101717107859607) (lf 14832738461) (lf 100066027552796)) (node (lf 120409073885339) (lf 4228309039) (lf 13651140117479000129586) (lf 120409073885339)) (node (lf 1324114368627277863) (lf 5436448843) (lf 3522847) (lf 1324114368627277863)) (node (lf 26941189349391) (lf 16443482325) (lf 3490145) (lf 26941189349391)))) (node (node (node (lf 1630351) (lf 3288670225) (lf 5973401625) (lf 3309941)) (node (lf 30238650343447) (lf 101717107875993) (lf 133606435250403) (lf 117659421818926)) (node (lf 88521357615255) (lf 1468229558850879559) (lf 206715971371064) (lf 88521357615255)) (node (lf 3825541129) (lf 12322848423588720590862) (lf 3359031) (lf 3825541129))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 51133398278171) (lf 3506559)) (node (lf 118209782210711) (lf 94905178124558541550665754) (lf 7047274537) (lf 119859250413626)) (node (lf 2214846481) (lf 5973352521) (lf 1007679) (lf 2214846481)) (node (lf 58827831894059) (lf 1728595) (lf 3178821) (lf 58827831894059))) (node (node (lf 113810124972175) (lf 16443154611) (lf 6241869909) (lf 86871619387416)) (node (lf 32437673631771) (lf 4094009373) (lf 129758144315562) (lf 1785946)) (node (lf 88521290514576) (lf 58829979639883) (lf 3326217) (lf 88521290514576)) (node (lf 7315365933) (lf 1744981) (lf 3424599) (lf 7315365933))) (node (node (lf 7674638256168252833928) (lf 101167352135830) (lf 778319) (lf 126454307012636)) (node (lf 119859250954395) (lf 4094107681) (lf 134706483716275) (lf 119859250954395)) (node (lf 127005338443943) (lf 6241787981) (lf 3260709) (lf 127005338443943)) (node (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 3342691) (lf 11142112670088899674126)))) (node (node (node (lf 891803995751956616) (lf 97318457409704) (lf 5973385241) (lf 3424633)) (node (lf 47830836371475) (lf 101716906541208) (lf 1892455) (lf 1425454)) (node (lf 720663361889681550) (lf 13893181639) (lf 8255332411) (lf 720663361889681550)) (node (lf 15637749927) (lf 936862535504150670) (lf 3359035) (lf 15637749927))) (node (node (lf 17043571204107) (lf 102266796671155) (lf 104576584825608357357961290) (lf 86871082516496)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 15638003880) (lf 119860592590926)) (node (lf 2214830097) (lf 7047028745) (lf 3187075) (lf 2214830097)) (node (lf 129204361732267) (lf 63228026216531) (lf 3342661) (lf 129204361732267))) (node (node (lf 13892968591) (lf 1499191) (lf 6241755165) (lf 113259898847256)) (node (lf 50029859659795) (lf 12685107357) (lf 15906726061) (lf 1982578)) (node (lf 1482921) (lf 120410416455883) (lf 3424537) (lf 1482921)) (node (lf 15906218155) (lf 7852433429) (lf 3359067) (lf 15906218155))) (node (node (lf 3422740499) (lf 1515577) (lf 6376087583) (lf 100066161770526)) (node (lf 121506572230805) (lf 1441185969645944864) (lf 134156727894194) (lf 121506572230805)) (node (lf 12282355879) (lf 14832738507) (lf 3211559) (lf 12282355879)) (node (lf 97318524510351) (lf 119311441748119) (lf 3539303) (lf 97318524510351)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 119311441764505) (lf 3187075)) (node (lf 10671562903) (lf 67624059232307) (lf 127008828350631) (lf 117659958689846)) (node (lf 87421510402190) (lf 127008023109831) (lf 2007277) (lf 87421510402190)) (node (lf 15637881001) (lf 1712209) (lf 3522875) (lf 15637881001))) (node (node (lf 25840603750411) (lf 4094074931) (lf 121510733439131) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 13355992207901063921706) (lf 133054732320846)) (node (lf 2214797329) (lf 14564335817) (lf 3293443) (lf 2214797329)) (node (lf 128654538801323) (lf 12470512453668838203410) (lf 3342667) (lf 128654538801323))) (node (node (lf 114909770817679) (lf 11437260579666835849238) (lf 14832853197) (lf 128653061865496)) (node (lf 50031738707987) (lf 516151) (lf 67627817787443) (lf 50031738707987)) (node (lf 30239724216359) (lf 119860593524939) (lf 3408159) (lf 30239724216359)) (node (lf 12684992653) (lf 14295916693) (lf 3244381) (lf 12684992653))) (node (node (lf 29139004497941) (lf 466999) (lf 1585318752055656528) (lf 119857371365406)) (node (lf 8117414157133615890572) (lf 1679561) (lf 7852679253) (lf 8117414157133615890572)) (node (lf 1035927981531660455) (lf 15906513101) (lf 3440943) (lf 1035927981531660455)) (node (lf 96768768688270) (lf 118761685926038) (lf 3457387) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1236cc3c707f9 0xe6c1ac86db867e 0xce41cc46dd873a 0x29c20146df873a) (w 0xd6418283130dc3 0x1576313855c8dc7 0x1b9e08386e58b46 0x1972374c6190afd)) (q (w 0x189c2d146eb883a 0x1bbe20e86608ddb 0x15822d5c54b0b55 0x16a2378c5f10c32) (w 0x1bce2b282f90a92 0x185a37ac0c9057d 0x1be62d286f78c32 0x13b426586e30ddd))) (q (q (w 0x147c203832107fa 0xcfc21446fb8a0a 0xe5427683fd0dfb 0x1bfe282851f0996) (w 0x100a380c48f0941 0x1c161cd87038016 0x1012383c3410686 0x10841824709814e)) (q (w 0x132c1ac86e30e17 0x141428f870909da 0x1c26313857c8dc7 0x1c3617082df0d11) (w 0x143c085855d0c29 0x11ac13f808f0262 0x1b3c35386850cc2 0x15400682750e1a)))) (q (q (q (w 0x1b741fb803500ae 0x18642f2470f89fa 0x1c4e24287118c2e 0x9fc09887158a1e) (w 0x1b3c353868508d6 0x4c423884848e2f 0xd241cf87168e33 0x100c00280b1015a)) (q (w 0x1bec27e84f10e1e 0xd64182870706ba 0x1b8e37186ff0a0a 0xff4202800b0db9) (w 0x178a36ec5050dc6 0x189429946e38aba 0x189c30a46fb8a9a 0x151430b850e8dff))) (q (q (w 0x1c3e31385e28e0f 0x14cc2f186270c49 0x165a38dc4850e2f 0x17842b845978c4e) (w 0x1c7617e81530b6a 0x1c7e28786fb0c29 0x1c8628786f905f1 0x1b722f9c5470be5)) (q (w 0x341cd46dd8642 0x12a425083410e47 0x1bb42be4315862a 0x1c9e28283c88e4b) (w 0xe7237fc6ff0b1d 0xd7422147298016 0x1b7636e86c68e57 0x110a396c197096d))))) (q (q (q (q (w 0x2c1cd472f878e 0x1b6e1ba86da8e63 0x1b7436a47338736 0x1cd61d483048dbb) (w 0xc5c1824737874e 0x50c13f87148e73 0x103423686a70c92 0x13bc1cf83a704ea)) (q (w 0xc141ac84cb0732 0xc5c00a8013001e 0x1c5628f850509fa 0x1cd239dc54b0acd) (w 0x12c1ce839b06b2 0x154e2f485528e6b 0x5dc39ec1bb0405 0x1d060b181ec8e7f))) (q (q (w 0x1a9c052823504dd 0xa2c13f86b30cc2 0x14cc287851d04ee 0x15342a286250c2e) (w 0x1a9a30bc5e30bca 0x1c8413b827f04e6 0x15c00686970416 0x9ca390c39b0016)) (q (w 0x185c242474382ee 0x11b427e8721073e 0x132a30bc143081a 0x147c1ae844309da) (w 0x15c39f451f8a42 0x1a5c35986a70e43 0x185c17082dd05be 0x147e38a851f0d9e)))) (q (q (q (w 0xaf230bc0c90581 0x147c324473f846a 0x1b5436e87150e6a 0xc5425b451f8a0a) (w 0xc5625084a9032e 0x1b7636784530ce5 0x18c238ac62f0a65 0x159e2b385330a96)) (q (w 0x1cd62c086070ac5 0x1aba3a2c2cb0ce5 0x1a6a357c5190a36 0x1b023a3c2dd05be) (w 0x4223a4c46b08da 0x1ccc1ce474b81ba 0x129c0cf826c8e67 0x11c433f474d82e6))) (q (q (w 0x6bc0f7474f88d6 0xb8416e868a8ea3 0x114c0a2866a8ea7 0x103420e86c10cb2) (w 0x1d5609084850906 0x47a3abc17b094d 0x9fc12d4759815e 0xce419f84028eb7)) (q (w 0x1d7e39a81088ebb 0x42437ac2c50de9 0x151c2d1856305ea 0x15362be85810a9a) (w 0xba4095808f0215 0x165e2cb85a28afb 0x128a36dc3d90db5 0xb5c15f476182f2)))))) (q (q (q (q (q (w 0x1d9602c811a8ec7 0x1d9e05184210181 0xbda3b4c28f017d 0x17a42f3476b85ba) (w 0x170a3b7c5a90edb 0x17a42e245c38c0e 0x16423b8c5830b8b 0x1b8c24145458a8a)) (q (w 0x175e31385d68ee7 0x188c2cc47758bc6 0x1dde18f83948b33 0x1122315c62b0a65) (w 0x1c2a3bcc45f06ae 0x151c2c0470b883e 0x1dee2d381f10a8f 0x143a3bec6270b1d))) (q (q (w 0x1df42d1477f8df2 0x164a3c1c25f0f03 0x159412f87858a92 0x173e30c85ce8f0f) (w 0x1e2e1f887898ac2 0x15822e6c6270b99 0x1e14130478d8a8a 0x181c316478f8aca)) (q (w 0x7c42c0c5330b02 0x16162a585848f23 0xc123c9c17904e9 0x17342f1479588be) (w 0x15962a485648f2f 0x15262a485e70905 0x16222f3c05903fd 0x14f62b7822d0a7a)))) (q (q (q (w 0x15ca2b7c5af05f9 0x19da2a1c1530a86 0x3a408f457385be 0x1e6e23686ac8f33) (w 0x47a3cec1bb099d 0x189c2e0479f80b2 0xe3c3d0c5e30b83 0x176631185d88f47)) (q (w 0x16423d2c5c30ac5 0x1e2c08545918dd2 0x1ac428e86cc8dd3 0x5e425346af8d5e) (w 0x1e9e0bc82028d9b 0x14cc17b86ed0c49 0xb8c17086748c4b 0xb8c379810a8ceb))) (q (q (w 0xfa407b80868ddb 0xfa6244868281ef 0x42a3d4c24d010d 0x1eae17581f10e6a) (w 0x42a317c5e90c5d 0xdd41d647ad8ace 0x1ebe1cd839d067e 0xeb23d8c40d0d1d)) (q (w 0xe6a3d9c3010606 0x55c14947b58646 0x82c17c4293852a 0x183630c860c852b) (w 0xe6a304c6270c11 0x51408c46278642 0xa423dcc0a30f6f 0xd823ddc15502b2))))) (q (q (q (q (w 0x1ef6223844b06ee 0x1efe35081630d95 0x14423e0c3210739 0x94415f47c38c2a) (w 0x165c15747c58492 0x1f2630f85348f8f 0x1f2e0a980010ad2 0x143a0d4c1a90362)) (q (w 0x188c30547cd89fe 0x1f3e0d781f28c17 0x1f460f7872505ed 0x14d629b85350001) (w 0x70229bc0130735 0x165c15847d383a2 0x1afa3eac2f50b2f 0x11bc34e46bf88de))) (q (q (w 0x1f6607484468faf 0x1f6e235846f0d6d 0x14c429682290565 0x152e2a5859e8fbb) (w 0x19622cfc2810a1d 0x58c24e47df84fa 0x1f8e02a811c8fc3 0x1ad23f2c35d0739)) (q (w 0x1d241ae87e788da 0x1e043ad47e988de 0x9fc17c47eb85f2 0x1fbe0d282028fdb) (w 0x1e523f8c1bb03fd 0x1e56221845b88b6 0x14223f3c46f0fcd 0x1e0412e47f387c6)))) (q (q (q (w 0x181c2ff47f585ea 0x1f74260859d0bff 0x74c0ec81fe8b3b 0x1fe60c981fe8fef) (w 0xf2a2fec6230bf9 0x152c156462387ba 0x1ff602781508ff7 0x1f6a3ffc0e90585)) (q (w 0x187c2e4480180aa 0x13f428745c98b5e 0x20161ae844a9007 0x1292403c4ab0a21) (w 0x82c32444a58956 0x112a405c6971013 0x18642f8480d878e 0x203e18f839c8be3))) (q (q (w 0x204600880150809 0xe62409c3e10609 0x541cb481580b2 0x56410e4817801a) (w 0x1b6e36d84029033 0x10122cec4890b39 0x55414b481b8642 0x207e209850e903b)) (q (w 0x86610d81550431 0x16ba10dc0590739 0x16be17e80010f92 0x88611082270f95) (w 0x9d23e4c48709ed 0x8d41614821846a 0x8e01183049047 0x1122412c3c707fd))))))) (q (q (q (q (q (q (w 0x1b82413c45f06b6 0x1f1c3b546e18e16 0x14bc3fa47c78596 0x20a61ae83948feb) (w 0x20ae296840f0901 0x20b6202833b07fd 0x137c29ec53d02a5 0xf1c367482f8482)) (q (w 0x20c628b851d0dae 0xe0e1be838300d1 0x14b4083878907dd 0x112c1bb84469067) (w 0x11ec0488106906b 0x20e611a84fa906f 0x18a238bc7170901 0x14cc21b883b8bb2))) (q (q (w 0xd341a885ae886f 0xd0419c84a6869b 0x9743c6810a86a3 0x93c2788508907b) (w 0x1dfe3bf82f4907f 0xb0a420c0e9057d 0x210e074844b0992 0x21161f887970909)) (q (w 0x211e06e82e5020d 0x14641a780d10875 0x212e37184849093 0x213601d83a50212) (w 0x80a427c31f0809 0x1dd424047f98ff2 0x135426548518872 0x47242ac35910a7)))) (q (q (q (w 0x8d427b48578292 0x216e072811a90b3 0x217624287a10715 0x9723c2c7850ba5) (w 0x212c083485f8f1a 0x1e2e3c581069097 0x1212430c2e90136 0xe9431c48638746)) (q (w 0x14cc31785d290cb 0x211a433c3f10c5f 0x14ca423c51d0ace 0xa3c13946298c52) (w 0x16dc17e486982e2 0x163e387858e8b6f 0x174a387c1210231 0xba443345d38bd2))) (q (q (w 0x152c31848678136 0x21b629982b310d7 0x18c42cac5ad0b29 0xa04437c53304ba) (w 0x4c1ff48718126 0x3c1ca487387fa 0x4413743958732 0x1dd4241487584da)) (q (w 0x21de04d81068eeb 0x140c2da85e10c1d 0x664139460f85fa 0x17942e783ee90f3) (w 0x21f6009827490f7 0xbf243fc1730945 0x5425145b38b66 0xc8c25448818942))))) (q (q (q (q (w 0x128439684a89107 0x22161ad87948e5b 0xbf2159c0dd0565 0x11c08e45b58b6a) (w 0xbf2444c0ad110f 0x1e8c24245c98b92 0x17762f485dc8f47 0x972435c86b0a65)) (q (w 0xd7c265488b8136 0x21ae43582ae911b 0x1d4a37cc6f905e9 0x10e2447c67501d2) (w 0xe7241dc5331076 0xc7c1fe48918992 0xee01d81089127 0x15f23a7c8010e9d))) (q (q (w 0x294434457d88e2 0x21a616f875a9003 0x1d5243bc2e910ed 0xba441e47558e92) (w 0x21162368844907b 0x213242ec46f10b9 0x11c4425484d88fa 0x214623588509097)) (q (w 0x22a6c2e30a99 0x1504000453f8a7e 0x14e629c80008a83 0x54a000c53b0001) (w 0x15ac0a9453b8ad2 0x15ae2b681528ad3 0xbf20a9c57102a5 0x18c429942fd8b62)))) (q (q (q (w 0x14ce31685328adb 0x15422abc6190aad 0x17a42ac45518c0e 0x156e2d6855a8ab3) (w 0x16e22b8c61f0bd9 0x187c2ba45ad8c3e 0x15ee30f857a8aeb 0x15a229cc6210a71)) (q (w 0x188417e45698c42 0x15ae309856a85fb 0x22d8c6130b65 0x178429f40018c0a) (w 0x16ce2f085b48a7f 0x16322a7c5a10a9d 0x16842a0458d8b42 0x16861ee883e8a83))) (q (q (w 0x21da1bfc37f09b1 0x4bc42645b588f6 0x178623d88668b73 0xbd22f4c00d04e9) (w 0x12bc38e45ed8596 0x74c0df4605895a 0x184e16182bf0c0f 0x162a30cc6fb0b45)) (q (w 0xf7427d461f8a7e 0x1e94084462189ee 0x38c15f462d8722 0x1e9604b85408c63) (w 0x67c25b483f8216 0x219e30c82f8909b 0x111a3e4c21f0f91 0x20cc2b34877875e)))))) (q (q (q (q (q (w 0x10122b3c091106e 0x15940834837864a 0xeec1a648958e2a 0xeee30c82f4869b) (w 0x12c244bc09307dd 0x47244cc5690bf2 0x16ec187489b8156 0x3242da45bb8a82)) (q (w 0x227e1d783fe913b 0x10122edc60d0bb5 0x17241de48a1801e 0x10de1a78436877b) (w 0xffa2e4c1910961 0x119c18248a38146 0x145438a48a588ca 0x180e2a18602914f))) (q (q (w 0xff2454c14105e9 0xf341fe48ab875e 0x22be24784ca915b 0x22c628283c309e9) (w 0x13da459c0a90805 0x22de11888b58a0e 0x22e61b783690715 0xe3c1c580290a81)) (q (w 0x1e41df85cb1177 0xd821dfc3ed07e2 0x172428745cb86f2 0x177c22c450b8a16) (w 0xa41aa45c98b62 0x19a1aac38f0716 0x2c441b438b86f6 0x22fe1928402917b)))) (q (q (q (w 0xdce1b983690979 0x120225ec3c710e5 0x14223b7c2f50ede 0xc7425448c1849e) (w 0x2132462c17d1187 0x12a42518273063a 0x201e40384a6863b 0x14a627c8529057d)) (q (w 0xafa43dc87b0901 0xddc44648c781ce 0x8e2457c48f115e 0xb0c16088c98496) (w 0x233618d84029197 0x1b82467c4df04b9 0x8cc27b48d18636 0x168c17c48d38a0e))) (q (q (w 0x235e18683ec91ab 0x112246cc34b0891 0x145c37d436186c2 0x237611a826c91b7) (w 0x56a46fc087018d 0x150c30848e185aa 0x118422e830491c7 0x239605688be88bb)) (q (w 0x1c52473c0ad0805 0x92411d45498a92 0x22fa474c27504e6 0xf2c22148eb8162) (w 0x214e1ad885291db 0x6ca477c2390579 0x13920d9c53b0af6 0x312272c62b0c1a))))) (q (q (q (q (w 0xed41a6457b803e 0x18bc1db88d6869b 0x23c08343b58a2a 0xdf61be83048c5f) (w 0xb0246bc235057d 0xbc03248f181d2 0x23d612888e091e7 0x14ea47bc23510e9)) (q (w 0xc7c25045718ae2 0x23ee1ec872a91f3 0x6f21abc35711d9 0x15a42c341bd83ae) (w 0xc8438242118422 0x1c1620788968b0f 0xe721abc30306ad 0x33441f48978646))) (q (q (w 0x24061483f8212 0x117422448ed8026 0xc3e18783ec91fb 0x14aa47dc3e111f5) (w 0xd741ca48ff8b42 0x240e1a1872c9203 0x241618f88f90b0e 0x23e448283410e59)) (q (w 0x1c4424048f9863e 0x241618084688e23 0x12be25781610935 0x47a483c09b0215) (w 0x10d4083490980aa 0xddc409443587de 0x242e25584a69027 0xe52486c04b0f69)))) (q (q (q (w 0xc0c211490f86b2 0x13f427c491185fe 0x245610f84ea9227 0x129a48bc17d1105) (w 0xf3248cc17d0646 0x12c313491b87b2 0x128648184a08c4f 0xfba481c0110805)) (q (w 0xedc1f6491d876e 0xf1c18983fc923f 0xff62a582b08627 0x12da490c0a10239) (w 0x10e2491c343033a 0x103c34740d381a6 0x1cb6247872c924b 0x6ec100817b0921))) (q (q (w 0x24a6056811e924f 0x100a495c35d112d 0x1464352492d8642 0x24c60dd82c2925f) (w 0x1342499c0110401 0xe9c1b14935891e 0xf6439943a7873a 0x24de40d83210806)) (q (w 0x1dbe20e828b0edd 0x150249cc72503dd 0x14ea49dc0d501b2 0x80a49ec2070412) (w 0xdc4269493f8992 0xb1c14182f486e3 0x81c10481528507 0xb0412582c29283)))))))) (q (q (q (q (q (q (q (w 0x250e07382c08497 0x13d24a2c45310a1 0x8024a3c3e307b2 0x6ec16049498092) (w 0x253624789469297 0x80a4a7c7970e31 0x1ba23e9c2010fa6 0x1641cd46e98122)) (q (w 0x254e2e687c292a3 0x140a4aac37506c5 0xde41af48e391c6 0x255e2688379899a) (w 0x10962128301084d 0x7f2213c2e30e29 0x11dc084495982de 0x11c4342495b81a2))) (q (q (w 0xc84025839692bb 0x257e22d8446872f 0x111a2b5c56b0b79 0x257a2dec30507c2) (w 0x258620283ff0676 0x69416585970ed5 0x14c41008203040a 0x1f1a2cbc1210a5a)) (q (w 0x4842968531040a 0x166c2a2875a8f8f 0x1f1c0ff81a50fba 0xf044af459b8452) (w 0x1f76056895c8eb7 0x100a3c1c78305f1 0xf6c1be49639236 0xce41bec44b0892)))) (q (q (q (w 0x86c3f487d292cb 0x257405680130022 0x13d412782368fd3 0x25541cd496789f6) (w 0xe6a4b4c21b12ab 0x206c10d86db8db6 0x1a40a8496b8642 0x25be056811c92db)) (q (w 0x257402987e712ba 0x25ce1e384fa92e3 0xf1c27a824f09f5 0x25d60e387ca849f) (w 0xf1c127823709f5 0xf1c2cd86be92ef 0x14c42cb815d1022 0x3a435580c912e2))) (q (q (w 0x2b408f80e50cd2 0x1f6c029846d0d6a 0x16f22cdc46f12ba 0x5dc2cb45bd906a) (w 0x39408886ab0cd2 0x11bc4ae80c901d2 0x166c3eb89710fb6 0x44402987588223)) (q (w 0x1ad44ae859b0fae 0x9ca088c46d08de 0x2ac08f459b82f2 0x47c05686c68d7f) (w 0x4444ae805908da 0x13ec2ce86c88faf 0x6940e08159046e 0x1676362869f0a5a))))) (q (q (q (q (w 0x87c11484fb0d91 0x12442ce81ff0f8e 0x1b0c1a5835d0882 0x540bd869f0436) (w 0x1e6c335859702ee 0x47407280c908da 0x1643eb80e90fd2 0x86a2cbc95d0222)) (q (w 0x165c190881b0882 0x1643eb80e90fd2 0x25aa2cbc95d0222 0x5422cec059015a) (w 0x9f43c146c9817a 0x165c2ce86c08f07 0x2574236846b0222 0x2b43a7811c8223))) (q (q (w 0x100a2cbc74912ba 0x1d26190881b07b2 0x1ed23a7c0551135 0x6f426547c780aa) (w 0x11bc35e41bd89a2 0x1f6e1a184a68faf 0x1f5a3f4c31f0951 0x25ae4ae889b80aa)) (q (w 0x25c64b5811d12b9 0x1e6c0d782cb0fa9 0x14b429880c901d2 0x1a3c4ae811b12ba) (w 0xd7436281350222 0x11b43f38597073a 0x11b43ef411192d6 0x44442d866a8a5b)))) (q (q (q (w 0x27c00986590a5a 0x11b44b5859712ba 0xe744b283988223 0x2ac088869e8a5b) (w 0x4464b8846d12ba 0x4422cbc3190609 0x4464ae8971015a 0x13aa335c35d09a1)) (q (w 0x43c49b479b875e 0x13a2087c11112ba 0x16140f641118c16 0x1f56114825a89d3) (w 0x43c4ae87dd023d 0x203c36d884e821f 0x1c940f646db863e 0x1f7618f84a68e4b))) (q (q (w 0x1f7e1a1833d0805 0x1f5a3f3c4410809 0x34474410f821e 0x3400784a88faf) (w 0x259618c840290b7 0x43a3efc7df0965 0x1122087c95d1136 0x12a244dc0e508c6)) (q (w 0x2ac139495d8026 0x25c61ed83ca92d7 0xb0a4bcc2651211 0x11b436346078c0e) (w 0xf144af410f821e 0x11431b497b860a 0xe431f497d807a 0x1eb24bec97d0cf6)))))) (q (q (q (q (q (w 0x26c1f7497f808a 0x1a1406786729303 0x26c41e49838d66 0x1b4c1868390930b) (w 0x1fec2b649878d7a 0x114c3ba843a8ff7 0x4723bac5310a5e 0x262e04f898980a6)) (q (w 0x7f24c6c40d10a1 0x15ca4c7c1ff001a 0x6d40ad457385c6 0x264e17186849323) (w 0x26560bb80a504e9 0x1dd61a783a50ee9 0x4724cbc053023d 0x266e4518999817a))) (q (q (w 0x5a388c7110a1d 0x123c254499d8646 0x268624784a2933f 0x7f24d1c2510579) (w 0x221a4d2c199032a 0x14c10149a78292 0x200e37b88029353 0x263629783b71319)) (q (w 0xa424d5c2d511dd 0xf6c1e449ad832a 0xafc1248238935f 0x80c0db87d29363) (w 0x26d626b84cc9367 0x1fde0da87f70581 0x201a4dbc9971325 0x1ec424285e50dee)))) (q (q (q (w 0x1e8a403c531117e 0x14c434787b1061a 0x3c40386930806 0xe94349c035001a) (w 0x4840a480bd0c72 0x15434682770232 0x47c4db82e11326 0xb7c35347a39326)) (q (w 0x264c04f87a2900f 0x268e12489a28f47 0x1af24dbc3af10a1 0x5dc10149b9874a) (w 0x26ee4c98053100e 0x1a3c20389b71141 0x114c1d2898d0d26 0x18e441081370d32))) (q (q (w 0x154023800d0d1a 0x28406482770a5e 0x19944478691100e 0x1e8c4c9875301c6) (w 0x120a349c9bb05c2 0x175c2f189a710ca 0x175e298852f0872 0x13e2432c0a11335)) (q (w 0x1a642f282351006 0x1a3c3d883b70902 0x9dc29883af10ca 0x4ec447869108a6) (w 0x1d4c0718665100e 0x14c617087a31326 0x101c3d8892d0d19 0x4ec29888510bae))))) (q (q (q (q (w 0x38c332869308a6 0x26ec44787530d22 0x1e8c06482e10a5e 0x175e4c988070142) (w 0x114c09d87b110a1 0x1a44064852f0a62 0xb84071866501d2 0xa3c2eb815b036a)) (q (w 0x264c3d18807051a 0x18e409b87748a63 0x14c402a80470d1a 0x6d434886650d2a) (w 0xb8407480e30372 0xa3c2eb815b0192 0x264c3d18807051a 0x18e602982008a63))) (q (q (w 0x744298875302ee 0x201c146828f02b6 0x240a298c5d71326 0x9d400a800d1332) (w 0x3ba349c0a10576 0x8ec0a28865078e 0xa344ca898b00a6 0x175c29886930ea6)) (q (w 0x14c64c987a3100e 0x9d22ebc52f1289 0x1d4c14b81770492 0x18e43a946958a62) (w 0x10a231cc199032a 0x2bc34a47538636 0x258a31cc7470c72 0xa4a34ac811002a)))) (q (q (q (w 0xaec10147478a62 0x1e8e0bb877584ea 0x14c056811f0e8e 0x2b44cb46398c72) (w 0x1ec60bb82748e8f 0x1a5a428c0e30e8d 0x18e631c886585c2 0xaf2447c30d0d39)) (q (w 0x6ec4ab494585a6 0x26360dd84d092af 0x80221fc43f135d 0x5b44a4499582f6) (w 0x24ce00589329293 0x624ccc2d50579 0xb5c4a14019866a 0x250e2d6853a866b))) (q (q (w 0x10ea069c51d01a5 0x39c223499b869e 0x26ee1a184b6936f 0xcec38049bd833e) (w 0x1dc40f847018686 0x270617f84b6937f 0x219a1ccc35d0731 0x12da4e1c14104fa)) (q (w 0x107432c49c58682 0x103c35a49c7881a 0x103c32f46b58cae 0x272e11d826c9393) (w 0x65e0ce81970401 0x273617f83630dbd 0x462091c1230c5d 0x18da317c11b0016))))))) (q (q (q (q (q (q (w 0xdfa4e7c1310286 0x61c00c437f83ba 0x61e23d89808033 0x269a48ec4731239) (w 0x2c43d84981813e 0x212623a8848934f 0x1d2a01dc47d0075 0xb74141447788ee)) (q (w 0x1d2e23d89068507 0x20ca213c471084d 0x11d41da48338a5e 0x10de28c8436876b) (w 0x1e0a3e8c2e10fa1 0x11ec374478385be 0x241e16f89c28dd3 0x1c122b3c47b0acd))) (q (q (w 0xb9423b446d88da 0x11ce239891e85cb 0x10da23bc2e90e95 0x5043b7443788ea) (w 0x1d2e02c89688e0b 0x22820ebc1d709b1 0x5dc474476f8016 0x175e1db85d6923f)) (q (w 0x14b24b4c44d088d 0xe94334452d86ba 0x57410049c38c6a 0x5dc10049d1806a) (w 0x128c46184b693a7 0x275e0bb896a93ab 0x27660bb80ab04d5 0x9ba4edc34f0981)))) (q (q (q (w 0x6ec4c749dd8c72 0x27861ee83fe93bf 0x56a054c0a904dd 0x71c0d949e3845e) (w 0x279607682c08367 0x13d244bc057112d 0x32c2a049e7878e 0x39c22440cb819a)) (q (w 0x27ae024820293d3 0x9ca4f6c9e310e9 0x278c13749ef8026 0x129a4f8c01102e2) (w 0xc1c25249f3864a 0x340058272894b 0x25a61d7896893eb 0x9bc139817313c5))) (q (q (w 0x27e6058827293ef 0xefa4fdc30d0cf5 0x8a412e43bf861a 0x27fe16982be93fb) (w 0x1a72500c77b05e5 0x120235cc6b902c6 0x146c1584a03821e 0x145c28986b0940b)) (q (w 0x26c04786588d63 0x1f5616e87d48cb3 0x196432980910d3d 0x7bc3b8838c8cb3) (w 0x13a6274856c8d3f 0x1b623b8c3c712c1 0x1b6219ec33d0686 0x12f219cc339067e))))) (q (q (q (q (w 0x111c406833d1026 0x11f4316433d878e 0xc3402283908c5b 0x258604d825e9027) (w 0x7c40f6802712e9 0x1d4e3a98404804f 0x9ca435c2dd10d5 0x13f43e44a07814a)) (q (w 0x17c428688690936 0x26d23e4c6f70a8a 0x6e439f49b58372 0x9f409482f49413) (w 0x28364f882729417 0x1eaa113c22704c1 0x163430847ab808a 0x283e0cc82168b1b))) (q (q (w 0x13e2433c27f10cd 0xc341c74a11846a 0x20760ac881c9427 0x19f250ac16d0401) (w 0xa2c4544a178072 0x286608786fa9153 0x38c3174a1b8b46 0x27b640089ec943b)) (q (w 0x281a431c41910c5 0x5ec4414a0782fa 0x287e499859a9107 0x287a510c16903d9) (w 0x5e44ea819d033e 0x65c4ea47618ec2 0x27bc25441978946 0x287e25189d5033e)))) (q (q (q (w 0x1c9e42c87271071 0x288250fc17d143d 0x1c62510c53b0aea 0x17fc25f4719880e) (w 0x289602b87d29447 0x14d2513c05713a5 0xff42b64a2981b2 0x11c409883ba87fb)) (q (w 0xd661ac84ce8777 0xf22238c35b099d 0x28a2310c4fb0c42 0xef421c4a2981aa) (w 0x28ae2ba853a877b 0x15b2516c10f0c51 0x146c362456d821e 0x28c6087886a945f))) (q (q (w 0x14ea50dca1b05e9 0x25429a4a339452 0x11fe20c847e946b 0x1fee16e81af0ff5) (w 0x19f251bc03f0a7d 0x7742674a398cb2 0x6bc1564a3b83a2 0x21fe0cf887e947b)) (q (w 0x1302269c60309a5 0x180e24486290bfa 0x250246dc2dd11b5 0x9fc3334a3f946e) (w 0x187e30f822c9483 0x7ca3f6c20b0fd9 0x80239ac10b0e6a 0x80434b4a4380ae)))))) (q (q (q (q (q (w 0xd40ae81e9148b 0x1ec30f4a47840a 0x187e02b899480f7 0x16d24cac20f05f1) (w 0x20ca42fc09b10be 0xc343f04a49885a 0x293613c853a9497 0x21124f5c1bb13d5)) (q (w 0xc26184840b0746 0x1922422c0570405 0xe9435b49b99372 0x6d410981fe949f) (w 0x9fc145865294a3 0x1964049864e94a7 0xb843284a5587d6 0x2966022810a94af))) (q (q (w 0x5ac1004a5b8122 0x13541ac416b842a 0x1e460b1879086b3 0xfba52ec24100f5) (w 0x1c5c44a85d3085e 0x146435d442f8e2a 0xf43e846bb8d6e 0x9fc31d4a5f8416)) (q (w 0x298617b82f50416 0x1b3a2e5c4c70b95 0x16da531c67301a2 0x21a2532c45708aa) (w 0x29922c8c1f30b22 0x26fc5094a678a82 0x5cc4e549bf82c6 0x284e13b82729397)))) (q (q (q (w 0x29a60f882f902ba 0x1b06360809b0d41 0xaf2535c78112c1 0x10cc5244a6d85ae) (w 0xb8c53582f89493 0x173421a4a6b8262 0x10d62f585e30e76 0x10d621a8a490901)) (q (w 0x15242ec83670875 0x2672524c4510c52 0x6c052804b02fa 0x20e04180be933b) (w 0x15ea05fc2d51411 0x155404e457b851e 0x15562c081f2813b 0x160614682310151))) (q (q (w 0x282649e857502d1 0x21ba435c22910d5 0x18d2537c21f0112 0x1242538c13b0286) (w 0xe8c23f4a7382fa 0x10ec1a6843888ff 0x17042e683be869b 0x9fc2068510877f)) (q (w 0x1b5428c86ce94eb 0x27c023811494ef 0x29e613f869c822b 0x29ee11483b709d5) (w 0x37e06f80e10a7d 0xaca070c3b10b5d 0x7440ad42b3835e 0x114c3b9895a94fb))))) (q (q (q (q (w 0x1a0c28d86788ee7 0x1a6c28d86a494ff 0x1acc0d786d49503 0x21ae28b886a9507) (w 0x1982542c0ed057d 0x5043274a878282 0x103c21a4a898262 0x10be2078091085e)) (q (w 0x10d609581270c99 0x10d432781350cc5 0x193618686d2886b 0x12024cdc5191335) (w 0x4fc3274a8b8dde 0x4ac3194a8d825e 0x19ca546ca8d0c6e 0x1aca09ac661026a))) (q (q (w 0x1ba2547c6d50a36 0x2c4104a91861a 0x2a460228a909527 0x100a24fc49f0809) (w 0xc0c2144a958942 0x2a6618f8a94952f 0x272a54dc9c50735 0xc7c20149cb82ae)) (q (w 0x1ab651786ac953b 0x1aca3e1c6fb0f85 0x1d4c1ff4a2f9062 0x2a7e18f87328ea7) (w 0x14263f989e10a11 0x26e23afc75f03dd 0x1b123f9c39f0736 0x2ac44349c99392)))) (q (q (q (w 0x11c057811c910f 0x277605789dc93c3 0xaba52ac25714a9 0xb7415842af85ba) (w 0xab616e82ac8563 0x28123a8c2dd0ea1 0xba40914a0585ba 0x204e23c88128247)) (q (w 0x282a3d5c47d0f55 0x11bc4314a0b85be 0xa56170829490c7 0x261251ec51b1479) (w 0x146c3fd498588f6 0x217e174885e8ff7 0x218252dc47914b5 0xb843f6486188f6))) (q (q (w 0x1e4617387908fdb 0xaca53dc51514f5 0xb7443642b38a32 0x28061708a0090db) (w 0x1642433c2df10cd 0x11f44bf459185ce 0xff616e83fc88fb 0x20fa235c46b0ee5)) (q (w 0x14541a6447b88f6 0xefe23c83be869b 0x27f223cc2e912c1 0x11bc23f477385ba) (w 0x11fe174888a88df 0x28f241fc4751335 0xbac52d488b85ba 0xace16e82b292c3))))))))) (q (q (q (q (q (q (q (q (w 0x11f21ddc2e30775 0x49c235447d85d6 0x25fe17389be88d7 0xd32301c5130c05) (w 0xe941c6434d88ea 0xf6c181836088eb 0x1a521b0c7bd0796 0x258a1e5c0af01d2)) (q (w 0x6fa34ac76f001e 0x27ec340496383a2 0x197c28d86549337 0x18f428e8642937f) (w 0x27f60bc89d493f7 0x227a51ec63913ad 0x15dc0b4489f880e 0x72c11f81830ad2))) (q (q (w 0x1d441598a0503e6 0x158c2cc8547035e 0x1aca159c0dd0abe 0x166636b855f8a2e) (w 0x18123a8c40d0d8d 0x60c0d94a5b8a02 0x50432a41b3847e 0x2a8602688568cab)) (q (w 0x2a8e0d282c50fa1 0x21ea392c72505ed 0x112c22483af089a 0x2a961ae81bc90f7) (w 0x13e2553c1490cc1 0x4c43314aa98786 0x4c433d4aab8276 0x2abe2318446955b)))) (q (q (q (w 0x1b3a558c1310d01 0x2ad63598ab38a3a 0x177438b889f0871 0x10e644a80890e2a) (w 0xa5244fc2c70455 0x265230cc2e10c32 0x3c416d49958512 0x190e527864285b7)) (q (w 0x293e1d7844d0885 0x18ce0a181410c65 0x20a2070c3b901c1 0x124a1bec35d06fa) (w 0xd743f281bd0646 0x28960bb8a24837b 0x80410181991321 0x2ae600a8402956f))) (q (q (w 0x55413889f70475 0x8ee25b89bd02ae 0x9c63a483cd1035 0x272a4dec5051551) (w 0x295451c487f90fe 0x27de0b188689397 0x2a8251cc0e90c5d 0x27dc3694a558146)) (q (w 0x27c3f149f78d4e 0x1b40ed80329543 0x27dc34b4aa980ce 0x1b662cb86d89577) (w 0x1c0a55ec0ad1211 0x49431a4703801e 0x37421c4125825a 0x18d60a1863e8873))))) (q (q (q (q (w 0x19fa31fc1430c8d 0x4c43414abf8262 0x2b0e0a0865e9583 0x43c505808f0dcd) (w 0x43c0b185548dcf 0x25be026896e8aab 0x41a562c13b0cd9 0x11a2563c10f0f0e)) (q (w 0x22bc24783811162 0x176406986729593 0x21cc1d780d38c52 0x43c28e82dd089a) (w 0x241617f89049597 0x1ba565cacb0d9d 0x31407d87bb141e 0x844f0876712de))) (q (q (w 0x2a2c4dc81450146 0x152438a839f0eda 0x2294559810f089a 0x10e207dcacb05ba) (w 0x1a14087851d05ba 0x1d9e142853a8873 0x3ec22684390d9d 0x10e605888cc81f7)) (q (w 0x43c16e851d01a5 0x113443983af158a 0x2b446640d381f6 0x1a12069c0d3114a) (w 0x3ec06987bb8262 0xc6448188c281a7 0x4ec33940fb891e 0x25be0878717119b)))) (q (q (q (w 0x34c20382dd089a 0x2a1a4f0c6cf0a3a 0x43c20387170e16 0xb74226851d1567) (w 0x1b3c4f0846701a6 0x278652982f881a7 0x264255ccab91041 0x29c45f49918466)) (q (w 0xb044c882be9597 0x5f405888209323 0x1ee607187b8959b 0x12a2567c3250ead) (w 0x1b52568c32502f6 0x2b4e0878391069e 0x263a56ac0e31251 0xddc3ce4ad7840a))) (q (q (w 0x9fc3e443818702 0xf6c1f088728f93 0xf6c1f38a1095b3 0x1b4c0b186a687b7) (w 0x2b6e06986b287cf 0x3ea56ecad908d1 0x1e1c52c40fb8e02 0x2541de4787821e)) (q (w 0x292419784150bb2 0x152438b8629112a 0x101c451432f821e 0x1bec2f1896f1516) (w 0x43c21b8519075e 0x4621dec44d0daa 0x20fc064852914de 0x14641d786290bb2)))))) (q (q (q (q (q (w 0x14a6087844d086e 0x14a441fc13b0ce1 0x1b3c13f83bd0242 0xcba1decadb0d7a) (w 0x1adc334867b01a2 0x212433940d18d76 0x146431485d90d0a 0x34436786d5021e)) (q (w 0x11341f583bd1556 0x16ba068c6a709b6 0x12040218077082a 0x7c4434825f095a) (w 0x1c243be87c90eda 0xbe42d185a50b52 0xcbe087827f02c6 0x18da068c80701a1))) (q (q (w 0x1c7209bc663026e 0x120423782cd082a 0x43c2d285e505ea 0x243818382877b) (w 0x20bc28740098806 0x1dc004840712de 0x15144fb825f0112 0x82410383bd0dee)) (q (w 0x58c19782051012 0x113433986d304fe 0x215a004c6bd06ca 0x34c004432f8146) (w 0x2b5c17c40098d4e 0x1a5c466800881a7 0x2b2456c84690702 0x2b72004cadb01a2)))) (q (q (q (w 0x344004870d0702 0x2acc455400995b6 0x1b3c36a8a77086e 0x178c53b86fa81a3) (w 0xe06087844d1516 0x1e1c04788d10cc1 0x9fc369868502c6 0x34435e43838d4e)) (q (w 0x119c22688a50632 0x3460048525115e 0x119c45288d10701 0x13cc45043818012) (w 0x287456a82bf0226 0x1a5c35e838301c6 0x22341af88a50f3a 0xb5c23380d10702))) (q (q (w 0x346292800915b6 0x287445288d11511 0x2b6c23380d10242 0xd7c3ce40d18012) (w 0x15ca089c4670a4a 0x24068870d10a2 0x146432d400995b6 0x24bc35040d18cbe)) (q (w 0xe0e087883a8703 0x148442c8acd0921 0x2ae21dec00915b6 0x56a233c4290162) (w 0x16040548469851e 0xf6c11a890508ce 0x2456d83bd017e 0x20243af86848153))))) (q (q (q (q (w 0x3403289cf12fa 0x1a5c4108a0f000e 0x2c447b81a50cea 0x32407180f501f2) (w 0xb5c08988d70e7e 0xef456d80bf0152 0x4da004c10f0012 0x43c38840a9824a)) (q (w 0x41e087810681eb 0xfb2085c10f0215 0x43c2424113821e 0x4260878108824b) (w 0x10ea086c10f0219 0x43c2414137821e 0xf6e08783f0877b 0xfba1f6c10f07e5))) (q (q (w 0x43c21e43ef821e 0xe36087838c87e3 0xe421c7c10f071d 0x43c2a64391821e) (w 0x10ee08787ac87e7 0x20f221ec10f0dd9 0x43c38b4467821e 0x120e087886e8903)) (q (w 0x1c7a242c10f10e1 0x43c31544ad821e 0x14a608787148a4b 0xd52299c10f0a65) (w 0x43c45d4355821e 0x15ce087886c8a9b 0x229a2c0c10f1129 0x43c45c45af821e)))) (q (q (q (w 0x18ae08788da8c53 0xc3a31bc10f0e09 0x43c4c3430f821e 0x19a6087871a8cb7) (w 0x241a272c10f09c9 0x43c2a44675821e 0x48e08781228a93 0x219a34fc10f0d3d)) (q (w 0x43c3fd46b7821e 0x189608786248ddb 0x13a2301c10f0c05 0x43c3c844e9821e) (w 0x1c16087897e8df7 0xff2386c10f1491 0x43c54543fd821e 0x10be087842e8e23))) (q (q (w 0x1d7a38ac10f10d5 0x43c39a4717821e 0x11d608784748e37 0x1c4a38fc10f0f85) (w 0x43c30c4713821e 0x1cd6087878a8c33 0x29623afc10f108d 0x43c43d478b821e)) (q (w 0x9a40058202821f 0x1e462e983da84d3 0x196632c89cb0ced 0xfb23cec01513dd) (w 0x261435147ad8f12 0x19023e1c6c30d02 0x6ec4f24641942e 0x1a5600586948ff7))))))) (q (q (q (q (q (q (w 0x105e20b841b0b6d 0x24b220dc6e50211 0x11441de483b8162 0xdd41d5483d8742) (w 0x21263b68a02908f 0x33c08448518b52 0x21663b6812490af 0x219e2ae85e30249)) (q (w 0x25d20f6c18503d9 0x7bc03a802b030a 0x1614085810903e2 0x462435c2430e76) (w 0x2882436c0e3028e 0x21ac17b41ed83da 0x41a435c5ab05f2 0x1c604580b700e2))) (q (q (w 0x22e2d5858514d1 0x54c13c82c705e5 0x57c0d381ad0a7e 0x16ac2c281f103de) (w 0x18407f486f85be 0x21c639d856c80c3 0x15ca43dc8c10a55 0x214c182488d835e)) (q (w 0x140c2c6822c912b 0x15842a284788b1b 0xcfc19d88289147 0x47c3fe81189053) (w 0x25ac47b83ca8ffb 0x284412a8ab68797 0xebc50848a791ee 0x22be4aa839c9157)))) (q (q (q (w 0x176e27585db07e1 0x22ae1f784fd1155 0xe941de87a108e9 0x22e60bc84a888eb) (w 0xe0e28a83b70705 0xf6a45dc28d04dd 0x174c23948c18f0a 0x24161db83f091b7)) (q (w 0x4221afc37706bd 0x8a435943778e76 0x1e263c483ee920f 0x7260e781c90561) (w 0x257c1a580c90c59 0x32408442b18886 0x235650c88d4925f 0x1e0a4b5c0ab11d1))) (q (q (w 0x1b9a4b7c08f0252 0x1e0423c46e78252 0xc2e185849892eb 0x28b224cc5d307d9) (w 0x2943b441118222 0x1b940834769803a 0x1bce379810892fb 0x34a4bfc5ff0a65)) (q (w 0x5ec42249878376 0x22660c688989397 0x8cc4c8843f09f1 0x153c532443f82ae) (w 0xedc1a783f08a9f 0x1a8434e86a513df 0x27bc34346a18d52 0x19ee33d867f0d06))))) (q (q (q (q (w 0x16da1b3c36706a5 0x14a2204c4090816 0x15342df46a58f22 0x44c17d83b306aa) (w 0x146c2e085cd077e 0x49433485e30a3a 0x1f2a17dc2dd061a 0x2dc0c581cb048a)) (q (w 0x1c605c82f900e2 0xbd4106820f0ecd 0x3ac223418b85ee 0x26940ec815a841f) (w 0x5dc122c25103fa 0x94415c899684a3 0x176a128c7431326 0x32436a834f0912))) (q (q (w 0x47c39e86bd0da6 0x87c02988450f4e 0x23c436783b70a5e 0x1b5c51e86c704a2) (w 0x5dc13a81771042 0x9d415d899684a3 0x9460bb899304a2 0x168c2ae86170075)) (q (w 0x7f4122820505f2 0x15c35e827704a2 0x19240298685025a 0x8bc0bb8ab70092) (w 0xdac26941fd8e86 0x12fc26084e7048e 0x17fc106848905ea 0x2354369860d0b56)))) (q (q (q (w 0x604292856d0a66 0x12544f1851310b6 0x6940dd81b50daa 0x1924342812d03fa) (w 0x1b5c55b804900a6 0x9dc117821f04a2 0x7f60bb88210e86 0x9d2106c28d08d1)) (q (w 0xbd20fec17703fa 0x15942d1807180e2 0x28642c080250ab2 0x264c094843b0a52) (w 0x66449942458d0a 0x7f2128c15b03fa 0xebc2b343558016 0x1f1436b80c9114e))) (q (q (w 0x104c09482450a26 0x2ac36386851326 0xd5439e86d5134e 0x99c13b808904a2) (w 0x83433081fd04ca 0xd564be82f484a3 0x99412881b51331 0x5dc136825183fa)) (q (w 0x2372132c1fd04d2 0xa2c12242698022 0x2c433086c70826 0x144c0558089014a) (w 0x7f412882690dae 0x7f613281bb0daa 0x1302122c9931459 0x1b0433f425192fe)))))) (q (q (q (q (q (w 0x1aca132c47307b6 0x15ca134c6cf01ba 0x1e143b943b38452 0xcbe027832e877f) (w 0xc14011833f00d1 0x54e16381528047 0x9ec1648a330211 0x2354312873b04f2)) (q (w 0xb1c29d44698ada 0x15360828a35055e 0x16042418a291499 0x15b42a582210a9a) (w 0x11a4164827b0082 0x28642d182f705f2 0x1c5c15287d084f7 0xaac20d876a88d3))) (q (q (w 0xa8e02284690546 0x492155c3750715 0x106e1f7838b8f2e 0x492234c46313d1) (w 0xd7436f454d8f42 0x21ec1ee852a8acf 0xf7616b8463136e 0x6ec0ff81930e79)) (q (w 0x15ce13f87ea83ff 0x176e16b80e30581 0x185e034801b0299 0x1b5c354c5150d9d) (w 0x1b7e16988e08d83 0x622b9c52f0ae5 0xef4092832d0a9e 0x1db40f8838f00b6)))) (q (q (q (w 0x16a438485c10aa2 0xe9429785a30b4e 0x16e16b86308033 0xfba196c09f023d) (w 0x18c03043a589ba 0x153e022839080c3 0x82c01c877b0529 0xad429545518a5e)) (q (w 0xa34117826e8b4f 0x1a04095865c8b83 0x1b0c217865c8c63 0xfba3b5c6cb0d02) (w 0x14942e7848112d2 0x1e461bd80328ef7 0x1e5e52b82e11249 0x273a3d0c2e10a51))) (q (q (w 0x13323e8c12100ca 0x21c417244cd8376 0x1d7e16e875e8fd7 0x21c639d81070d09) (w 0x229e0ca87c502b5 0x1992492c09307b5 0x1a2c06480e30bae 0x25e415f45d785ba)) (q (w 0x3a42eb869092f3 0x1e5c347814112f2 0x1a2c29886390ca2 0x10342eb463985ba) (w 0x199409d83cb0d1e 0x1a2c07480e30d22 0x15435f43cb85ba 0x1a6431c83cb0ca3))))) (q (q (q (q (w 0x28448446398d1a 0x1afc05587fc8d7f 0x1afe16e868b05ae 0x14c434787970bad) (w 0xadc1e5869113ba 0x199409d86bf01d2 0xb74345863905ae 0x1a321e5c6990d1a)) (q (w 0x224439f45d78ca2 0x540b8849111ea 0x154410826f02fa 0x175c07486210156) (w 0x1a2c1e5823513ba 0x1a14344868d05ba 0x201a1e5c2e105be 0x56a2ebc6850156))) (q (q (w 0x26cc13a81990492 0x1644eb81770402 0x14c415d89d88c73 0x38c0a88177108a) (w 0x175c3cf811d0c72 0xf2c3428059100e 0x7041ae80ee8a63 0x70415d87b08383)) (q (w 0x1643cf81770406 0x51c1098063102a 0x274c0558059023a 0xf2c34280590a62) (w 0xaec13a41c1900e 0xb743d186aa8a63 0x47c0e083cb100e 0xf2c34280530d0a)))) (q (q (q (w 0x70634288070156 0x7060e081011325 0xdd61ce83750735 0x1c8a1e5c5cf0a49) (w 0x1441cd45d7802a 0x19961d781128c73 0x1a26090874f139d 0x1a2e00a80131041)) (q (w 0x1d342538351096d 0x110429188d68d1b 0xd8c248883909ee 0xb5c076468f846a) (w 0x1884264873f0586 0xe74346868f0fca 0x2ac005839b06ea 0x1a2c11a80110162))) (q (q (w 0x268c05f815a8d1b 0x9d40b888f70992 0x147c27b4691846a 0xe7434784b90d22) (w 0x9d4006817d06ea 0x1a3634582350d1a 0x1af2347c00d1525 0x74c45346918d1a)) (q (w 0x9bc13a88d71046 0x14bc54841d3846a 0xd5e22f83568d33 0x280a35fc1591355) (w 0x1d362268723881a 0x1362037c14d00dd 0x4923cbc1d70d7e 0x11443547a3881a)))))))) (q (q (q (q (q (q (q (w 0x17341d247b18a5e 0x1d6e180875a874b 0x1b5c289c5130da9 0x201e4e483ee8ffb) (w 0xcb241cc30d0cc9 0x3cc17a432d80a6 0x1aa448c52f016e 0x201c362406b8c2e)) (q (w 0x7cc09883f28c2f 0x201e47b87fc8d8b 0x143a453c27706a9 0x104c2e686f71156) (w 0x19f417a85a30b4a 0x9dc21a88a70c9e 0x201c3fe852f058a 0x2c405280ab05ae))) (q (q (w 0x1ff439f88230192 0x270426c464f8112 0x124421f86cd0a56 0x56428388b5037e) (w 0x5663fe868b02ae 0x201c1338ab7037d 0xae40ac87fd0d1e 0x201c40e864f0162)) (q (w 0x2adc3094159814a 0x1ff434781590f8a 0xa5a0acc80704ce 0xfcc0f9426791a6) (w 0x1f44342852f008a 0x1cfc0d2896303aa 0x1c0ad869705aa 0x234c348868f02ee)))) (q (q (q (w 0x6540ae827714e6 0x201c3fe81591042 0x1cfc4d188e0887f 0x1884349826689b3) (w 0x10fc07484d914e6 0x56441081d3032a 0x56654787fd100e 0x99e20384bd0ea1)) (q (w 0x25cc1e3849f0921 0x127e2318aaa887f 0x136631e851b0c8d 0x106e35687510835) (w 0x29fc4df898109b1 0x136609881410286 0x2aaa31ec2d7118d 0x1364090863d1472))) (q (q (w 0x2b1428c883e8c9f 0x2afc28c8ac08cfb 0x193c26c867d00b6 0x193e175878a89b3) (w 0x215a33ec2e70e81 0xb7c373469385ba 0x1b3628c89da8d5b 0x17b2373c2ff11a1)) (q (w 0x4b42a845ed85ba 0x1c5e17587168aa3 0x2b1a175c2eb0e35 0xb74151471b85d2) (w 0x10be095842e8547 0x1e1a392c2e10e49 0x1b0435042e985d2 0x1cfe1708a608d43))))) (q (q (q (q (w 0x21c2132c3eb04c9 0xb74159474185c2 0x4ce09988908567 0x21aa318c6310ed5) (w 0xb8404542e385c6 0x6601e80188117 0x8ea173c2e70aa9 0x4e400c423b8686)) (q (w 0x101419284908033 0x1b1c04483c712e6 0x1ff429785b5020e 0x244c40f413989b2) (w 0x1ff430b865f075e 0x2974287434387d6 0x28522aac02508fe 0x140d1476b80ae))) (q (q (w 0x17542d582f48f0f 0x136429789c707de 0x56452982c507d6 0x148c27c83af057e) (w 0x47c04482bf0ffa 0x1cc2c6452380a6 0x2dc12e824107ae 0x14bc04982810b3e)) (q (w 0x17542ca855b0826 0x56a1ebc5cd0c2a 0x129c2838201033a 0x1b4427c805302f6) (w 0x141c0ad458d8ffa 0x14c27c8927033a 0x1b2c0bd84a9094e 0x1aec186858d0a32)))) (q (q (q (w 0xfbc18383af0e96 0x6d420983d707b6 0x1ff414c84d909b6 0x56407483810126) (w 0x97c0ae89a88b1b 0x9f417a85a30efa 0x24c2c682bd058a 0x148c07480d10702)) (q (w 0x148e26c81590a5e 0x10b430d876d1055 0xa041eb86170686 0x13643fe84db0a32) (w 0xe04049829907d6 0x20aa1a1c0d102b2 0x16ac2ad876d0266 0x13f4287861d0c36))) (q (q (w 0xf5c1f783af09f2 0x1ff426d84130502 0xe04049829909b2 0x16c33680d102b2) (w 0x181c42040d18686 0x148c068813381d2 0x3a4196813281a3 0x1b42068ca7701a2)) (q (w 0x67c25341338a32 0x148e07287b68687 0x2a3a2c6c0e50c5d 0xcc438e40d181a2) (w 0x60c11f836f07aa 0x974501850f0a22 0x16542f1861504be 0x106c1f785d50b9a)))))) (q (q (q (q (q (w 0x72c20683eb0a5e 0x17542d582f505f2 0x103413f852f07de 0x181e20680f48837) (w 0x26c26c83af0835 0x56454080d114fe 0x185e1f587508837 0x1f4012823f0f95)) (q (w 0x9740c381cb0306 0xbe42da847704be 0x16ac39d85950b9a 0x1dfc287861d0c2a) (w 0x106c27c84fd0c2e 0x13643fe852f04fe 0x2a040688a7f0136 0x15c54d407d82b2))) (q (q (w 0xc8c3ab861f033a 0x185e13f86a68837 0x1cec44e461b82b2 0x143c162861d057e) (w 0x1a9c297840d0efe 0x13640ac861b0d0a 0x34403e84f909fa 0x81c44c461f8ffa)) (q (w 0x1d5e0ac86a68da3 0x165430a855508ed 0x20cc2ea85cd0e76 0x1d5c04d840d030e) (w 0xa6426c87fd09b6 0x1a1430f83af00fa 0x1f60ac861701a2 0x11fc166802500f5)))) (q (q (q (w 0x165417a84770b6a 0x19fa068c5ab0e76 0x11e22aac6830a32 0xf54501461f948e) (w 0x6342a186110a06 0x178c30a85110a1e 0x14bc17c87fd09b6 0x2a14357450389b2)) (q (w 0x59c24b849112e6 0x14f42bb825b03d2 0x1b1c26d852f0ad2 0x802308c7fd00fa) (w 0x82434b8a77087e 0x22404a80350c22 0x15743be81070212 0xb3416782050a06))) (q (q (w 0x14bc17a82f9058a 0x1ff403e86c709b2 0x299a078c10101e2 0x1aec0208a0310c6) (w 0x13dc1e384910db6 0x25401a84fd09f2 0x41c084850f0112 0x16a42ae86f70eda)) (q (w 0x14bc07885a30b4a 0x1ff403e86c709b2 0x1dfc1e3891281e3 0x14bc14c82cb0d5e) (w 0x1ff403e86c709b2 0x140e0448836887f 0x143c30e873b020e 0x25cc27c849109fa))))) (q (q (q (q (w 0x10fc0788381078e 0x1f436384d90a5e 0x1b1a078c7fd02b2 0x18463fe807d097a) (w 0x3c6078840714ee 0x22433fc3c7106d 0x14f235dc84110e2 0x26fc0c180b700e6)) (q (w 0x224051825f04ba 0x1aec5408a7f0cfe 0x16ac2ad859505f2 0x187416282cd059e) (w 0x13f421f850f0efe 0x184427c8491080e 0x136c29783c712e6 0x56403e86c709b2))) (q (q (w 0x29dc30d80f10ffa 0x19c428c866c80e7 0x19fa078c6af00b6 0x3c44b98491015a) (w 0x3c63fe807d0d8e 0x564540813914fd 0x198c09c8666887f 0x187439d843f0c7a)) (q (w 0x13e420384fd0a1e 0x1f436383c70c22 0x3c430d87fd02b2 0xe438b407380e6) (w 0x1cc53b40f18416 0x4e639b862680e7 0x240a21fc035126d 0x1fa442d831f153e)))) (q (q (q (w 0x101c26c80f48a33 0x1cc0648447089a 0xf1c27c84fd0c22 0x1ff403e86c714ee) (w 0x184441a870b14a6 0x1cc0648a77078e 0x1ff40ac807d0d8e 0x56411a86ae80e7)) (q (w 0x136601e864882b3 0x18463888a190bc5 0x263a30dc92f0581 0x64c43c41b7836e) (w 0x1ee11e807a8cc7 0x42211ec51d0fd5 0x219c084466d8aca 0x1aee04782e88ce3))) (q (q (w 0x1a143abc0450d79 0x1ede18681128f17 0x4ce0b181330f7d 0xe023dfc27f0fe9) (w 0x1b0403982350266 0x51c44341338d5e 0x11244b8844a8f97 0x1fae01a82e68897)) (q (w 0x1cf2403caaf02a1 0x271c1f7481f802a 0x193632686bc9047 0x20ce351809b0d01) (w 0xfbc35180930cb9 0x4ac34c465d8f6e 0x6c0a480c08d33 0x1af438286d28d47))))))) (q (q (q (q (q (q (w 0x61c4478832906b 0x44c4cd83ef0226 0x20de02b85669067 0x30241fc0890905) (w 0xff2129c0c504a6 0x4b41714857835e 0x2372433c8090c92 0x8621a1c1730686)) (q (w 0x190a0edc1db00ce 0x120433489c308a6 0x6b402182e68c87 0x89e04c822690d7) (w 0x21c63fe823300e5 0x6460c881850935 0x22ba24dc40d0cd1 0x1641018879802a))) (q (q (w 0x19f60d7867c911f 0xc12448c8291129 0xe4244ac8fb1052 0x136c34a489d8b8a) (w 0x229e1e3876e8d2b 0x1c064a687010609 0x2a22455c6c10cd1 0x1caa463c1210e9e)) (q (w 0x14b41e280eb08ba 0x21344fa40eb8602 0x73c2b5835288bb 0xb3c33741cf86d6) (w 0x73c25f848903da 0x7bc2748029030a 0x14cc2ff856d0b0a 0x1720c2c2430382)))) (q (q (q (w 0xd9c1a9864506da 0x6a42df8191031e 0x87c27583b90a82 0x69425d81b1057a) (w 0x182c29985f3030a 0xb1446a8243145a 0xb8a02ec1c10c4a 0x1a1c32581858072)) (q (w 0x7042b6805d031f 0xee448a405d8152 0x6440d281a9057a 0x14cc2f984890c06) (w 0x1a020c8ca2d0c16 0x90c2b68191030a 0x6a631282c511aa 0x63c0d481910c89))) (q (q (w 0x235412186c70ada 0x2a402e8625058a 0x10ac07380e90d8e 0x6440c7405d8382) (w 0x7bc0e1864103da 0xb1416081a5037e 0x95c46a86250486 0x1ff42b685850d2e)) (q (w 0x112c328834b139e 0x1e842a9825700ba 0x7f434b8495122e 0xe1434887fd0382) (w 0x1760fe86971012 0x19420c2c20b0309 0x4b40c2418f81d2 0x15b402e86470d06))))) (q (q (q (q (w 0x1a5c0c786910ffa 0x1761c281c103fa 0x13440d280f10c91 0x3c606486970926) (w 0x24641a8845d0fc9 0xd741ca817d0646 0x39c05480f0825b 0xeb2054c35d0896)) (q (w 0x2a434240f18ace 0x1a440fe805d025a 0x134202ec18f070a 0x124c00a80130a62) (w 0xd7409687e50896 0x2a602583850d22 0xebc36387510225 0x126a0c8c795060e))) (q (q (w 0x6a61c281c1118e 0x1f440dfc7510cd1 0xb54295837f03c2 0x6c40085c102b6) (w 0x12c36381a9014a 0x6a61c281c1073e 0x188c4db8aab037d 0x1ff41cf818f0352)) (q (w 0x116c1c281c10d22 0x3020d4c3a90152 0x9dc3ce41c387b2 0x5360a68aa8839f) (w 0x12c0d481cf0735 0xb3451f41cf80ba 0x1b1c33980970212 0x1a5c06487410d0a)))) (q (q (q (w 0xcc0ea88450582 0x286c10282c500d6 0x12c0c78aab11aa 0x15941ab81a9039e) (w 0x7043fe856d0a52 0x63e1c286910152 0x18f419a81d707b9 0x1a441ab80a9031e)) (q (w 0x1740d485d7070a 0x78c07c887a80bb 0x1b7c18089e50582 0x9d40cf89e3096e) (w 0xe5400589f50992 0x24640be87b50f8e 0xe143488917092a 0x67c4fa83748153))) (q (q (w 0x5f41a889c5075a 0x2a207cc9190646 0x86407c83950986 0x1a4448b84950e42) (w 0x12d2054c05d070a 0x1a1207cc0a9033e 0xd04259418f90ce 0x3e44fa879d0736)) (q (w 0x26d44f140f98152 0x1a44054849310ea 0x1741ba8363070a 0x2a64fa879d073a) (w 0x5540b887871419 0x1c8407c82190152 0xe7402e837506c6 0x21f2054c9f50f3a)))))) (q (q (q (q (q (w 0x1c8455b88af045e 0x235207cc05702ee 0xe140e088090d12 0x2a413b80f90d2e) (w 0x1741c286910d82 0x192401c86848153 0x3e63d186c28073 0x23520aac1590d81)) (q (w 0xf5452d41599016 0x235428786d70396 0x16ac14585111152 0xdbc50c86150ada) (w 0x17436086690902 0x231c33083850382 0x6a634686d3138e 0x5c48883e50e71))) (q (q (w 0x85c0c987690af6 0x6c052806d03b6 0x9dc4f6406d8096 0x15b42d5820505f2) (w 0x70402e868d0d82 0x2a40368121070a 0x7444f241cf8352 0x81431282c5039e)) (q (w 0x70402e868d0d82 0x52c0908981070a 0x73e0d480a900da 0xb020e8c7910729) (w 0x1a40e881df03aa 0x1b40a580ed039e 0x12c00d898100ba 0x6fa034c1a90152)))) (q (q (q (w 0x2604034839f0f76 0x17434686c10352 0x1a61c281c10152 0x231c4e383431155) (w 0x70402e839f138a 0xc8c4ce8919070a 0x1a43da80a900d2 0x9b2034c0a90096)) (q (w 0x231c46a827713c6 0x554100820514a2 0x1a40bb89eb02d6 0x70402e80a90096) (w 0xa34135405d870a 0x1740528a7d13c6 0x21140b5820114a2 0x2a4025806902ee))) (q (q (w 0x1a60c2856c80bb 0xe5a036c00b0a6d 0xc8437087370556 0x1d24090801b0096) (w 0xa3404140a9814a 0x3041f080608107 0x7640338737010a 0x108a017c8f3005e)) (q (w 0x15ec00b8085062e 0xbc0ad81710ed2 0x2a43a78aab0106 0x484344804b0036) (w 0x8640d1402f814a 0x2161ef81c280cf 0xb6407f81e10a55 0x30645389368153))))) (q (q (q (q (w 0x1ff40398235151d 0x23ec060842281ff 0x5ae058881a8183 0x61637e842507b2) (w 0x61405280c11569 0x231a060c0ff067e 0x99c55a402f805e 0x1540c78696830b)) (q (w 0x159c41b83a9006a 0x1f9427985e8831f 0xc14183808910a6 0xebc1e2811307de) (w 0x178c2e6818f0f2a 0x1b1c0c281250bd6 0xbc1cf8ab506ba 0x166407f80c11076))) (q (q (w 0x3044808ab48183 0x124c44840c181fe 0x1d2434883cd025a 0x17441d80b11036) (w 0x30607f83850182 0x1b1a096c1571031 0x444ae418590e6 0x216c0bd8196831f)) (q (w 0x6a60be831c832f 0x67e251819f13a9 0x6861a381a1096d 0x165417c861f08ed) (w 0x6120dfc5ab0e76 0x61a0c2c407081a 0x47a0e1c1bf0baa 0x73e02981770eea)))) (q (q (q (w 0x29448f41d18156 0x198c1248a7c83ab 0x76e0fa89d704ea 0x1b020efc2810d75) (w 0x15b20f0c7fd100a 0xe8c2db41e38ffa 0x105c2408669089e 0x7b6294876d107a)) (q (w 0x82e104828711a9 0x35c2c0807907e1 0xf6a10bc5290bba 0x262a121c30d081a) (w 0x2c39e426b828a 0xa0412f426d8022 0xa362098924850f 0x7ea155c2490f25))) (q (q (w 0xcc444c41fb834a 0x6740c984a685b3 0xd0e0bd89ea863b 0x160450d829d0905) (w 0xd1e162852a853b 0x1b5a1a8c5650f41 0x11442b74353933e 0x25cc36b4357889e)) (q (w 0x198404986a686c7 0x11e40c481f086cf 0x151c2b0854502be 0xf441a41898ac6) (w 0xf61c286a70c92 0x1b5a1b6c8a1023d 0x141c36b437f89f6 0xf601e86bc8753)))))))))) (q (q (q (q (q (q (w 0x14a21d6c8110405 0x2aac31243b98cda 0xee21eec6b30e8a 0x136435e43b9808a) (w 0xf1e1e386d687bf 0x1b5a118c2310dad 0x13dc36b42338466 0xf9627a86d687c3)) (q (w 0x1b5a1f8c4f90dad 0x136c24a4417891e 0x109627786d68847 0x1b5a22ec4f30dad) (w 0x136c11c448f89da 0xf3626d83cc8473 0x1b5a24ac5050dad 0xf0c36b44a38a3e))) (q (q (w 0xf161e286d68787 0x1b5a259c4f10dad 0x203436b4235846a 0x124e26d8492896f) (w 0x22b225dc8210dad 0x22c436b44d989b6 0x13be39686d689db 0x1b5a278c9470dad)) (q (w 0x25dc36b43138626 0x93e12786d689e7 0x1b5a27ac4db11d1 0x136c3eb44f792f6) (w 0x13ee26d89b089f3 0x1b5a25ec4bd0dad 0x23dc36b450593ce 0x147e45a86d68a0f)))) (q (q (q (w 0x1b5a298c9670dad 0xce436b433d867a 0x14de3b886d68673 0x1b5a2a9c8d30dad) (w 0x188436b456b916e 0x166649a86d68af7 0x14222dfc4db11dd 0x26f436b450989b6)) (q (w 0x9c626d82708b83 0x6f211dc4db0475 0x136c43f41bd89b6 0x2600486d68baf) (w 0x1b5a2f4cacd0dad 0x264436b46038e5e 0x2fe05f86d68c3f 0x1b5a310c4db1191))) (q (q (w 0x1f2436b46238db2 0x191e26d896a8c83 0x1a821b0c4db06c1 0x268436b464b89b6) (w 0x198e26d867a8ca3 0x1b5a336c4db0f2d 0x74c36b467b8d22 0x1a1e26d88ca83a7)) (q (w 0x1b5a344c4db1235 0x1a3c36b467f8cfe 0x1a2e34586d68d1b 0x112a347c4db0d7d) (w 0x99c36b444b89b6 0x3ee07d86d684cf 0x247a348c7010dad 0x136c0ea46a189b6))))) (q (q (q (q (w 0x1afe41286d683ab 0x1b5a0f0c4db03c1 0x3ac36b46c18e4e 0x1b0e26d88aa81d7) (w 0x78a36bc8a70dad 0x1d1435941e389b6 0xfd41a2801689b7 0x73a1fac7530852)) (q (w 0x154c0ad41cf815a 0x1fc44c78491036a 0x1b6636f82bc8853 0x16ac0dd827f01a5) (w 0x120453b8a030bd6 0x73c353812105be 0x14c056811d080e 0x54481874701d2))) (q (q (w 0x56c0ee852a8e03 0x1b6415b82330b42 0x1c04226842903ea 0x5b448188110d12) (w 0x1d1c074817b002a 0x29dc35b41f580a6 0x7d4100873d040a 0x4843a380e90d4e)) (q (w 0x73c02980ad023a 0x7d624486cc839f 0x235215bc3c70f79 0x1224511442994a6) (w 0x91c08847018a66 0x15b42a582251116 0x8963c7810c8223 0xd32390c2291119)))) (q (q (q (w 0x16bc2ee876d08de 0x11be26a8470869b 0x2472238c2ff152d 0xa448243cb8796) (w 0xd5c29a80db0212 0x25c33484810652 0x14a42ee85650796 0x180c19c88468b5f)) (q (w 0x180e27e850c8673 0x1432393c14313f5 0x14f237cc27f0df2 0x96c12f80770482) (w 0x59e0b3825a8a7b 0x19ba19dc33b0fb5 0x1e24085413b8276 0xaec26283e08cdf))) (q (q (w 0xec41ea84e48e5b 0xc2e198830a8763 0x8e2187c3b7061d 0x3f615f80fd049a) (w 0x1cbe029817b0405 0x1cba39cc3670905 0x108c0cb47418376 0xbd23a0c6970e82)) (q (w 0x16ac179474784fe 0x1aa41e542f38ada 0x1a8605886a08797 0x20ea138c0b104e1) (w 0x173c411475387ee 0xe140e086c70a4a 0x1d4c06083af0112 0x126429440a5814a)))))) (q (q (q (q (w 0x10344a783ee8933 0xebc1cf86c70112 0x4e23a9c06d0d0a 0xf823b4c7530786) (w 0x29c3a947718946 0x1acc3af86ce8eeb 0x56a3c3c685151a 0x86414981a3136a)) (q (w 0x1b623c4c7870aa6 0x117410c82930346 0x2243c487870992 0xe7400880050ed2) (w 0x2c1ba83050682 0x1dd42c383c307f6 0x163a983f7014a 0x1dc20d1c4c91089))) (q (q (w 0x290c25c812d046e 0xe7400887690346 0x9b43a983fb0016 0x161a002c0a5000a) (w 0xfec00284d90f66 0x1b0a0d1c75307ee 0xe7c1c281c10dde 0x1d4c00287750c4e)) (q (w 0x29c54440058346 0x1f92002c753000a 0x1d4c1fd80050016 0x1d4c1fd8728800b) (w 0xe4097810a8347 0x159404486970c92 0x130201cc5130a52 0x28b42fe86d50fde)))) (q (q (q (w 0x107432f42198a26 0x8dc24486ea846f 0x29c5468219024a 0x108c3f48a190bc6) (w 0xe7c1c281c10a26 0x70400580390736 0x441a583fb070a 0x1d4c1e380050346)) (q (w 0xe439b87308073 0xe63a983c107f6 0x8a40d286870cf1 0x18342fe84eb0982) (w 0x1a042928a2d07d2 0x1fa401c86770d06 0x68c1a584410022 0x7041e385130846))) (q (q (w 0x1d4c05283af070a 0x2c4574039800a 0x143a9803907f6 0xe601a88ae800b) (w 0x1b41f7839f0715 0xebc04486c7138e 0x2940568004814b 0x27c5438005013e)) (w 0x5800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801930),(2,14161666199),(4,995415378846400626),(12,794794682604969048601052512273),(17,537330057645358923178858102924),(19,6125441223305713281891541409120274),(23,13893034017),(28,1053962173465280527),(29,86441110967250403264249873),(30,569514684466248488866837561391),(45,102816283877533),(46,117661637238967),(48,66498631664601462463430801),(51,70124486723186872284217480),(52,4501284803002698555409),(53,62870636585529175610343564),(54,13960339607),(55,515036254908655010448426500232),(56,435608955238943129185374137743920800645130),(57,15704932475),(61,4206118888923669422090),(62,128654806835287),(65,55315034689386229911437448),(66,7859263322892843270280),(69,130872972157180921396854798),(78,14462634693044667080722),(84,9003001995006777204884),(95,1058448729051603058),(96,13893034107),(101,224852208492571),(104,71946777681973695237281626077134053405),(105,11806704430571552440352),(111,222657212014619),(112,4243142995755611521034),(117,581898015011997952938223976562),(120,71032472517629884062892174),(122,522468140215894048),(123,121508115734677),(124,12987543773460409483296),(125,1058472920455127154),(126,544750443698991235197847158899),(127,15704973435),(131,10551816850933027127318),(132,10551816850933027127310),(133,10551816850933027094542),(134,10551816850382935736334),(135,66196141802109452939427862),(136,302092130150919268696267857967),(137,1540279456911474758),(138,720663361889706129),(145,10551785325185745502233),(146,193519952724000),(150,12148154512),(153,8634112174265387573287),(154,10470228001),(155,12765696388745191309338),(156,118211728760977),(157,126454307012641),(166,515044717389392312852649459848),(169,1819487788522111016),(170,128657491681403),(172,6420115523071635816480),(179,6288274916705013683695291581448232),(181,118211594543287),(194,1720409),(195,12617969311018801094687),(196,710603878974028884937411911694),(197,14316114587168257867793),(199,15503999127),(200,12618559352397029245127),(203,15503999151),(207,127008761127078),(208,1908873),(212,127008761110678),(217,151046216098989402852495253514),(219,129204428857517),(222,71032472508611137922777203),(223,130869429986006400537722911),(225,217903744076348828622075985951),(228,11585104777371481120794),(231,118210050777247),(232,102816619552927),(233,842273745968218226),(234,837770147750158451),(235,130307833036971),(237,6752305564330484818070),(239,23878314290927109606203417),(240,945869731537051763),(241,237510216015934),(246,123314935016117161911648281),(250,109412029908202684592807978),(253,792729752825872427),(254,12550856879),(255,1058448728514699406),(261,4501284803003302543385),(262,101717107900569),(263,8117553796211801309340),(264,1918682085339255078928),(267,36875595138968064400547859),(269,932356186829086879),(272,2176963526717732093962),(274,153521189446252416439614095374),(275,93694961032858202682998803),(280,100617462112370),(281,102816485367922),(282,102816619585650),(284,100067639189619),(285,70428452365695938834120819),(286,3357586677029776121870),(289,1540287703248658454),(290,27918581882),(293,102816485294234),(295,1017933926738862194),(296,4501487493026295562282),(297,7969808679346279465096),(306,846816880043695580120248672326),(307,14697775193),(308,119859249930267),(309,96217939026073),(310,129205167054999),(312,981902930159788147),(317,302081248158232183759377268767),(321,1441184319908610073),(323,11437260579115939078166),(326,1540278906014588953),(329,12416630936),(330,1441182670238515217),(334,302076110112804846343171596310),(337,37177383804452262679674911),(341,8523229028602338467990),(342,11585104750433446281258),(343,11585104750433446281242),(344,36558212251783651926418835229141884942),(345,5821316506247402456388216608251918),(347,8634062633025789968498),(364,3874275667174708617260),(365,851282596235411485),(369,15975096566455256473614),(370,10551947470165694996494),(371,4501469454986473979918),(372,195611453197918226425913270294),(373,14206428078128464511811598),(377,549473243426652208),(381,282281462043940593504478519328),(382,216059672625224),(388,391856603189739542),(389,13208332681419567013961),(391,6937391256114866212516770131591240),(393,8080646800015688802418),(394,127008761307334),(398,127006882013353),(406,96217939001497),(407,968387730009694353),(410,120409073991837),(412,8117553798962124275826),(413,127008157278374),(414,1049459124130234482),(417,1058472918575866001),(419,134156258082877),(422,4243165518151996129306),(424,19261243439),(425,1058472919313989746),(426,18740564065534770753519638),(427,213311497658440),(428,129206509478058),(431,121510666289355),(432,8634062632476034154611),(433,1017933926738837618),(435,100065759387671),(438,968389379277144214),(440,200118431785004),(441,13355992207350704087117),(443,15975159608603635302414),(444,8670987648019868508330),(446,8670956116774760267930),(447,124258908258418),(448,1053962171786944566),(449,4243165518152533000218),(454,1504246261309063182),(455,1504246261309030414),(456,1504245711217672206),(458,13960339658),(459,968388282987135121),(460,1058466322915647630),(466,124826129301236979065348118),(467,70730204169238078947467406),(468,16443154546),(470,968389380351017102),(472,36876480690787039637577790),(473,4501523500381562552346),(474,34760417753075723381891134),(476,36875152363058853505654810),(477,67074236284959),(478,193520221159456),(479,12654984380961251581974),(481,118211795902578),(482,120410819158130),(483,120410953375858),(485,65890700330010193659674646),(486,119860996235379),(491,849264045624973512290808889369),(493,1540279456911376406),(494,6862900449931172495408),(495,113259361722383),(496,134155586650226),(498,134155586912370),(499,126456051392551),(502,1540278906820018198),(503,1540279456911474710),(504,134154512908402),(505,91583030719763249501560846),(506,65592158768899718504431758),(510,549472143847800858),(516,224306345467980),(523,129208120270962),(525,15503843503),(529,15705333875),(530,134705409581170),(531,28723593247),(532,6715299457048007540768),(535,409875399007526937),(538,86871888822305),(539,3948017612972844769342),(540,118761685852343),(541,4501284794756294164494),(542,2066251526631850164238),(543,118211392749583),(549,986405979695562867),(557,14832853192),(558,124808731189362),(563,16926990841650492131688462),(564,120410080764061),(565,3357667743472269107214),(566,1540278906819895321),(567,129207314784426),(568,14564303000),(569,12618090910408166268998),(570,3394556734617197617166),(571,10551929453568162258958),(572,11437373169657520111647),(573,1012721393541556220450100715534),(574,4501361364196363853846),(575,11437373169657520209951),(576,549489737980166176),(577,4501284807952044539926),(578,4501397401241263685657),(583,134705409843314),(585,15436898419),(586,16443416690),(588,4501397412237386694678),(589,549486988664225824),(591,121510733004833),(592,127008761389254),(593,134704066871402),(594,1040455769877454919),(598,549502932119699512),(599,1612345298024587305),(601,134704335839346),(603,986406529451376754),(605,842273746773524594),(606,120411020517490),(614,1062978719843836079),(617,490934144315260968),(621,12483526717),(626,4501528034770401509438),(628,4501284803553461092390),(630,124259244089458),(631,1058472919448469618),(632,124259378307186),(633,8338914727845095194738),(634,837770147146154099),(635,986400482003206258),(636,837770146072354931),(637,6936818046562150334579),(641,127008023134231),(642,1099002568590942322),(643,102816686727282),(644,1103500118286581875),(645,13873572903073956429896),(649,15704481907),(652,1040455773166665935),(655,124256962101362),(657,986375740105891990),(658,28186722366),(660,28723593278),(662,1058466322848104590),(664,1017928976990388338),(665,28455157822),(666,26105495562),(667,986406526230118514),(668,26373931018),(669,213308745809960),(670,51509958160858186767807399212435701798),(671,27179237386),(672,27447672842),(673,224853617901608),(674,3449143),(675,3481903),(676,549489737443295264),(677,3547451),(678,184174103887904),(679,12322780866295170981919),(680,4538151269552756088849),(681,124257364779122),(682,1053962170176331806),(683,3449113),(684,3514649),(685,3547417),(686,3383583),(687,12483256435),(690,3514655),(691,1058466322848489614),(692,216057524879400),(693,124257096343666),(694,28992028734),(695,213310893555784),(696,195166803951656),(697,4538146767603067306016),(698,3186983),(701,1017933376915914866),(702,1288059732078305294),(704,4501284794756294197270),(706,3547439),(710,120407261962397),(711,2892087),(712,2029367053930761338894),(714,3547447),(715,1040449725651321031),(716,1058472919582457970),(717,1040432681274695830),(718,118211392954527),(719,1693417237471748121),(720,16443400371),(723,9003074078441150505131),(725,3547457),(726,3187015),(727,2474738725360848844226782466146335),(728,218258695880776),(729,222656742391880),(730,10551929453568162258970),(731,224306009833544),(732,3246982775430384402449),(733,3763487111394866905098),(734,986407629500252314),(735,6936818044912748806259),(736,118211795632242),(737,3481935),(738,3514703),(740,3431499767861029175324),(741,130305953980587),(742,3383639),(743,3449175),(745,3514711),(747,8523413677836462268531),(748,3416411),(749,102815747006621),(750,3514715),(752,4501401918585793077279),(755,932341891634380959),(756,1040449723973427314),(758,1441184320109936669),(760,3449191),(761,3481959),(766,3416427),(767,3481963),(769,206724628545592),(770,3874280172425214066732),(771,522468140148785184),(772,3383667),(773,3416435),(774,3449203),(775,4317051569790144544820),(776,684614219744133152),(777,1053945129088696474),(779,1491001),(780,549469944019157009),(781,708158528884607334404543733774),(783,6936818041063652671602),(784,103916064104563),(785,69823546729544850863652978),(786,549473243426586656),(787,118211460325521),(788,1504253408134668358),(789,27716902971),(790,195616893917576365164294520846),(791,10738720922),(792,69521278372114506787373118),(793,10201727009),(794,113259361976353),(795,50581696118809),(796,936862535235526801),(798,120409074057373),(799,128652524994593),(800,15532671977602480005158),(801,539804122564168689678352367648),(803,837770147146227827),(805,7018293144695921571928420030791706),(806,126457662332999),(807,10551893420373096783894),(808,1058473471284396146),(810,102264782405665),(812,963870386419859479),(813,12323460982407812431886),(814,846820506821127387566534443087),(817,57493857441348988631825441946956185626),(818,1540347076943732806),(820,549487538420039712),(821,1058470171944542378),(822,8744810645413869043827),(823,217903744076348815426325757966),(824,26599319789814406535397390),(826,67073900675097),(829,102816619053134),(830,91277847448039477437923375),(831,1040451924875460722),(835,842273197286178931),(836,119861331779699),(837,109413957820530),(838,102816619290738),(839,842273197487636595),(840,1058472920589369458),(841,10551803340134145040398),(842,119861197004915),(844,304564382751077437900759228441),(847,198094285300995605387404460046),(848,968376186748395635),(849,7969709596305985274001),(850,4501401918585793134614),(852,14630740083),(854,270246216292581401),(855,128657491705979),(856,128655343706227),(858,963883580156223566),(859,67073900675104),(860,8486430115490425069607),(861,195611453197918226425913270297),(863,986407080079573106),(864,8338910223695779127410),(866,3793251321277264415711282537422862),(868,977382834770772112),(870,13355924648408021327914),(872,3874275662226906292271),(875,120410952818802),(877,1040449725315334286),(878,14631010397),(879,12685107368),(880,118211191816345),(881,2892063),(882,2629919),(883,14430052505),(884,217903743633626957657296543758),(885,126454038577241),(886,481918149437308975),(887,1245273),(888,2941215),(889,18740416455553384058142734),(890,102816283074587),(891,3449209),(892,4280113033550749949984),(893,4501469454986541129742),(894,119311240405144),(895,3088695),(896,36876480735830733566230570),(897,14497276047),(898,255041945181199821217651351566),(899,231454982996024),(900,3383599),(901,119311441690777),(902,4501415423886579990554),(903,87421510402081),(904,193524247789600),(905,207263848071200),(906,517946946456313882),(907,14508844018487257410519054),(908,193528609767455),(909,16926990787607296603275286),(910,3099395317540793450536),(911,549496335049932856),(912,36876480731300742438445082),(913,193520221216800),(914,2213825487468602114080),(915,981886983012835361),(917,1058466873409683663),(918,73753219811632046230691954),(919,127005338452127),(921,977397681265098894),(922,217903743633626957657296551958),(923,116562259992721),(924,450656117982421177213250887730),(925,3547423),(926,1058448728514674830),(927,11806735941475158581280),(928,1040434328931033134),(929,101167352111254),(930,10469482555),(931,1441185969646002208),(932,118211795869846),(933,8634058125027579388063),(934,193528878260256),(935,113811735707807),(936,1753177),(938,12987489730268841107536),(939,113252852031503),(940,968374535870169230),(941,120410953392282),(942,118211527385238),(943,409860003831472150),(944,127008761110703),(945,102816283861146),(946,932341340871843994),(947,213309081354280),(949,113811266068649),(950,3514721),(951,14430126223),(953,11437499272096421175318),(955,1040449725382910154),(956,120410416455834),(957,542264285352453642214298615830),(958,3383607),(959,4280040975956712030240),(960,2629943),(961,2029358041783033077782),(962,2810167),(965,113260301246479),(966,2547999),(969,1040432131183337622),(970,120410617757896),(972,986391133402873998),(973,13651540941144370987058),(974,13356171447),(975,932341340804694166),(976,28723593263),(977,193519885615136),(978,1842020078430904330),(979,1040432130981970062),(980,116560246309013),(981,23878056036510077672480790),(982,1292580927314640918),(983,977394931881607310),(984,130870758228136502707355679),(987,12618036865563303231567),(988,968376734893449369),(989,1294369),(990,1053962723422486682),(991,4538169288350117396502),(992,118211393175694),(993,4665484102188652763256395961466894),(994,102816753819802),(995,127007553347743),(997,100615985537169),(998,1693416687716180024),(999,91277847263391892178780174),(1001,1053944579131490446),(1002,11437499272096421175334),(1004,990912328639144095),(1006,1044962121573064870),(1007,128108541436054),(1008,13208332681418425950255),(1009,113810192195734),(1010,1058466322848465038),(1011,8080642289818387308694),(1013,5276318300864011165738),(1014,1441182120482701329),(1017,108861315989585),(1018,37176682814670511326625814),(1019,842269349196808334),(1020,96218677321870),(1021,71032435529555147406688412),(1023,986391134678106271),(1024,12282306713),(1025,231463640039480),(1027,8080619748727553458320),(1028,9664077871),(1029,11678122033),(1031,1040449725315760270),(1032,14430126247),(1033,100949106358957323512569887),(1034,936862535503962271),(1035,114363102478503),(1037,118211594543254),(1038,12416557208),(1039,1058455326389821582),(1043,129207314784410),(1044,1058466323519627465),(1045,12987061821229064519705),(1046,118211594494102),(1047,37178785752499914044407826),(1048,118211660963899),(1049,846820507706706249576388157522),(1052,12618523262569463603279),(1053,118761685901495),(1054,1585317101915709472),(1055,5571466183503442796594),(1056,986391685037965471),(1057,71032767710572707816292511),(1058,113811198918822),(1060,235851418894368),(1061,26599319789814406535397398),(1063,1040449725517127830),(1064,176477790994464),(1065,129207784661197),(1066,129207784562893),(1067,4501487472134567878682),(1068,235851150393376),(1069,15503999119),(1070,3246987288378746650656),(1071,26296202859679909463449626),(1072,26599578080272879938953242),(1073,193519348686880),(1074,1425471),(1075,1950137806642995214),(1076,170427993702438),(1077,36876037883342183842832395),(1078,842260552030011537),(1079,130868396936808676827742222),(1080,128655411290235),(1081,14497276114),(1083,120960977158227),(1084,1053962173465026702),(1088,15571149026),(1089,127008761307311),(1090,1058466323049849032),(1091,100616052662417),(1092,118208238706833),(1094,4501487471584208085018),(1095,8634058125026035843231),(1096,8670987648570362593487),(1097,1040450275608510671),(1098,1058466323519627468),(1099,127007486197935),(1100,3874275662226906292268),(1101,120410080534685),(1102,1932087675817869326),(1103,92487031332919954129707026),(1104,118211594076303),(1105,10588822942266880737311),(1106,14832697501),(1108,175926021685273),(1111,1053962173465280654),(1113,972895730301067417),(1116,1040455772025577647),(1117,824258249557745814),(1118,127008023134391),(1119,127008090284182),(1120,1400667868462891030),(1121,127008761258150),(1122,127008761258167),(1126,1277985),(1127,767560003142944981578380926998),(1130,549473243158151200),(1132,120960977158219),(1133,15827824379233628250182),(1135,534854176828936409132123234440),(1137,4317051569788533702696),(1138,127008090284191),(1139,118761685827743),(1141,127008090284215),(1142,972886933268275348),(1144,986391685037899935),(1148,127008761372879),(1150,986399382491603098),(1151,1062970472500002995),(1152,129207314809039),(1153,118761685827751),(1154,104576584920183399508426778),(1155,102262299353139),(1156,113810125045910),(1157,127006881923177),(1158,127007553347729),(1159,129206576603341),(1160,14564376781),(1163,127008761307319),(1166,12618090910408166268950),(1168,824246703410585742),(1169,15638143153),(1171,8375664079363223412878),(1172,118208171557006),(1173,1058472920723611790),(1174,118761685901462),(1176,1058448728716075162),(1177,11812593815),(1179,118211392749710),(1180,11843088944889862635534),(1181,224854087557147),(1182,213308745850927),(1183,8670992143371077992590),(1184,222104838873135),(1185,179773641162792),(1186,102816485359786),(1188,96768768680081),(1189,1058449279075868826),(1192,936862535235526815),(1193,188573224206392),(1194,8634058125027915120782),(1195,8670987648019868377263),(1196,1040428282691272873),(1197,86441553689108172293513230),(1199,120410617741466),(1200,86441406191725022686732313),(1202,1040450275608436886),(1204,120406858768467),(1206,515036255019335474890482483336),(1207,247724370334834713),(1210,11843201539279130247199),(1216,10671562897),(1217,102265185861659),(1218,26296202859679909463449614),(1219,96722736381154319212675104),(1220,96218006151318),(1221,96218006151321),(1222,1058470170803527855),(1223,11812593834),(1225,1294399),(1226,1441185968370745361),(1235,118209782366383),(1238,101717040857255),(1239,121510666354899),(1242,129207784399021),(1243,990912328639144093),(1244,13825605713),(1245,15638143144),(1251,14362542169),(1253,127007485976746),(1254,1053962173465305230),(1255,10604380193),(1256,96768767614991),(1259,101167352111263),(1263,129205167063215),(1264,11806735945873339318304),(1265,842273747646120104),(1272,842274297670369447),(1273,127558852731046),(1275,1396242340536270895),(1276,118209849516198),(1278,1040455771018879144),(1279,102816485359770),(1280,2213861516815712436238),(1281,193520221224992),(1282,11585037196439035658266),(1283,127005942538393),(1284,30829600882747126399172647),(1285,1441184869798633497),(1286,842274297670369430),(1287,101716705263788),(1289,100616455241785),(1292,27716960318),(1293,549473243426652192),(1294,102815075917981),(1295,15503999159),(1298,1053956124741918895),(1299,113811735838895),(1300,213858971279387),(1301,162181455118376),(1302,27918286910),(1303,118211661480059),(1304,549472143847866394),(1305,2176950012070290776091),(1306,1751930493697449994),(1307,1823983689688825871),(1309,129206173704365),(1311,1918682085888138297359),(1312,100066027577372),(1313,113811266068646),(1314,96768164479022),(1317,108202661326189092844003375),(1319,120410079993939),(1321,12215058489),(1322,968370137823649937),(1327,2914855805465093472273),(1329,119857236664347),(1330,224306613780509),(1333,3209985700644386029599),(1334,102816283967645),(1336,10470162465),(1337,128658095661223),(1338,206715166056503),(1339,15705260155),(1340,113261912113209),(1341,111829881506892948957519927),(1342,98967926169768),(1344,1053944579600900150),(1345,128655343083563),(1347,1245217),(1348,10604445729),(1350,86871620321313),(1351,15704998011),(1354,1040455773166551190),(1356,1040455773166624918),(1358,1040450275608486038),(1360,113810192195737),(1361,6973639401789924311054),(1362,8670987648569691291822),(1363,88521357533208),(1365,10604478497),(1366,113260301500449),(1367,120410617389210),(1368,126454441230369),(1370,14631256187),(1373,1396242340537286706),(1374,118211392823450),(1375,119857371365409),(1376,128653464518689),(1377,128653061865505),(1381,127008090284185),(1383,127558852731055),(1384,127008761372847),(1385,12323478933583866413070),(1386,968376734893449358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2961fc841f0e65 0xc0c23083cd0011 0x70604982868347 0x86644980051539) (w 0xaf211bc4ab0c05 0x5d41a94287858a 0xd062b387948607 0x105c10c84f10a31)) (q (w 0x1e54414831286eb 0x1cca189c3c706ba 0x24da1c5c0570642 0x1b6a1cec26d00ae) (w 0x36c08443cd8162 0x119429543e98082 0x2c420143f787c6 0xfe6203868b138e))) (q (q (w 0xfc21fdc7350d09 0x17d412a85d31072 0x5740b8849d02b6 0xc341fd808904ea) (w 0x121c20b86310d8e 0x141c11a89930d82 0x19ec54481550372 0x1cb429543fb8d52)) (q (w 0x9d40b8815b04aa 0xfe41fd80090162 0xae411a80c10192 0x5540dc86a90a0e) (w 0x5540dc8507041a 0x7f435941558d52 0x143c280889887f3 0x233c28643fb8a22)))) (q (q (q (w 0x107e29786f70a8a 0x1186094827d05d1 0xc12232c1b913e1 0xcec1e088fd06b6) (w 0xcee47588bd02fa 0x16442bf84df0e0d 0x130613f852f03e6 0x47a26cc0e91251)) (q (w 0x15fe0568519808e 0x15341c6458781d2 0x1aa43cc855e8a9b 0x110434345f5806a) (w 0x1aa41ae878a8c07 0x2042318c5f50a26 0x6ec39e81770c06 0x144c35486310d2e))) (q (q (w 0x124a301c55f006a 0x18c639e898d02f6 0x1a5c2fa87c10f15 0xd42af86030c62) (w 0x1bf40a645f58a26 0x1e2c34b414d8dc2 0xd400987e504da 0x1aa428985f5015a)) (q (w 0x144c23786a88beb 0x17d62fa855e88df 0x7fc3fb824b02b5 0x2c450646038376) (w 0x92c16a82390cbf 0x1a0613b82c30582 0x9dc32f86e714a5 0x1aa4413875b060a))))) (q (q (q (q (w 0x1a0628986810372 0x27e232fc65f0c2d 0x1f9c267468388ca 0x1a3c26b80b10f3a) (w 0x144c0dc86a90a26 0x1a0413b865f099f 0x14bc49c82f88cbf 0x131427683048d03)) (q (w 0x5540e946c389aa 0x1af20aac6a90162 0x1b66342866108c2 0x1b64002873310e5) (w 0x2b400586a707ce 0x6ec34b80890162 0x1aa437380fb0602 0x10fc17546fd8636))) (q (q (w 0x1a14047812b0db2 0x1bf43738661034a 0x6ec34b83e70d4e 0x24da095c6a901f6) (w 0x4fc42c443f80aa 0x7cc32489b90b06 0x4fe2978035008e 0xcc0c9802302a1)) (q (w 0xfd408e8ad502fe 0xf9c095843f027e 0x6ec34b81b9034a 0x1b9c33080fb0602) (w 0x1aa437e8403080e 0x25b2011c2ff0636 0x283c02d811d0066 0x1a0c11a81550d1a)))) (q (q (q (w 0x1d7420183450046 0xbfc373831b0dfa 0x8e35481b90376 0x65429583a902b5) (w 0x74c25d80090572 0x6e435480c10d06 0x19241ef84748257 0x16c4c088cd0dba)) (q (w 0x1e2c362413f8d7a 0x4fe297813f0d0a 0xaec2c8836d0f15 0x5560d2821f0966) (w 0x2f407a811d0f75 0x123c3b78873030a 0x4fc1a584310996 0x69429584fd02aa))) (q (q (w 0xa4c13b86a70d9e 0x6ec34b83e70012 0x1a0a09fc6a90256 0x1d1c17a86a704ee) (w 0x2aac4ad855d0b46 0x6ec34b86850f16 0x297c32441558ce6 0x46408f8121008e)) (q (w 0xb5c15c8155015a 0x6ec34b81a5058a 0x4fc03341858d7a 0x1a8c00e80150fbe) (w 0x101c37788e711ca 0x6ec36e808701ea 0xea40ad849509fa 0x4ac30b81b90a56)))))) (q (q (q (q (q (w 0x14bc3678185015a 0x8c35486c30012 0x2b542388702803b 0x233400e40678f72) (w 0x14ac24a830500ce 0x2429786cf030a 0x7601186a90d86 0x1c74176841501e9)) (q (w 0xb3416787170746 0x1b740aa8a6308d6 0x13f435e81a50ce6 0x60424a830506ca) (w 0x6e429583a902b6 0x4c40dd86970f16 0x1b3c0c2801d0d0a 0x1aa436180090a5e))) (q (q (w 0x3c03240678046 0x29c00f814b0806 0x187200fc4070dde 0x3d4287843306ee) (w 0x8144048031003e 0x4c40d2852f0d02 0x9dc2838616803f 0x1a143c58067003e)) (q (w 0xea4182815b003a 0x61429584fd092a 0x6ec34b81b90012 0x1aa436186cf0a5e) (w 0x128c29540098046 0x7e16b88a5003b 0x101c37780a71259 0x81c03b882e8063)))) (q (q (q (w 0xbe455d825f031a 0x17942d585950c82 0xc407a8a030bd6 0x185c00e844d119a) (w 0xf9c36986a70532 0x14bc0dd869706ea 0x12e4361801f0182 0x1c9409c8808803b)) (q (w 0xb1415a85c1119a 0xdd41f3801f003a 0x8c36180090182 0x1a5c0d286a90972) (w 0x9403d40098376 0x16d423b826108f2 0x1a9a00ec73b0b2a 0x1ada00fc2e10e72))) (q (q (w 0x8e35386490286 0xc6228844f0c1d 0x1960e6820909a5 0x82c103823f0a85) (w 0x19d40f684831436 0xa52033c14104fa 0x8dc1f04087827a 0x57403984170ca2)) (q (w 0x1bdc12e825f043e 0x19fc53b40f58a8a 0xc1434889648257 0xbfc19284ee827b) (w 0x4ac20b84ed027a 0xc9407d84ee8257 0x120422986ce81f7 0x128422e8404827b))))) (q (q (q (q (w 0x286a09fc8bf064a 0x14d20a5c2e10c2e 0xa1c35941558086 0x7cc0c2c1a50536) (w 0x1dc11f893d02aa 0x97c12d86b7043e 0x1af435383e70c2e 0x14cc2a385250a8a)) (q (w 0x87c0c2418d8296 0x1b3c36e8136830b 0x4720c9c4db0f32 0xa40128193028e) (w 0x13c0c282e70a6a 0x28b42ec81590da6 0x185c12f808900ee 0x2aec11f893d07ce))) (q (q (w 0x1adc0a585250a8a 0x422014c6a703ca 0x28d451b81f30056 0x24f44a080290d0a) (w 0x2aec12f8077047e 0x1adc2a285470aca 0x149429985290296 0x185c35381e507ce)) (q (w 0x1b1c02586da8053 0x1a9c21d84770112 0x14ea0c2c5290aca 0x97c12d8a35047e) (w 0x8240c281e9007e 0x1adc2a282071012 0x185c35385250296 0x22436d41858052)))) (q (q (q (w 0x7a400e41938d8e 0xb8421d856d11aa 0x35c2dd401d8136 0x160424c840b004a) (w 0x145421583cb0876 0xfe44324195876e 0xd2c2a6420b85ba 0xa1e16a82c0846f)) (q (w 0x82e16f820b0d4d 0x82c2b642938a52 0xfa451a8356852b 0x19a424085650746) (w 0x180a14dc20b0a52 0x11dc2da80350192 0x9743c6810685bb 0x4c40e142df8416))) (q (q (w 0x278c4a241c38416 0x131c2d342e182b6 0x22fc11d84a685cf 0xbfe07d832502fa) (w 0xf1c00480bf05c1 0x2c425d81711022 0xb6c22c436581fe 0x9cc31b85df103a)) (q (w 0xe8c1d082c50b62 0x130c118885d0a56 0xf8c2e08661150e 0xc1438583cf09e2) (w 0xc1c00a834b06b6 0x1014203845b0f2a 0x28bc28e86bf105a 0x1af41b286b3156a))))))) (q (q (q (q (q (q (w 0x82c07f80b10182 0xd2c555862c85b7 0xc1c34289b70192 0x1e6422d895f0f2a) (w 0x1af4450882d080a 0x161c03743658416 0xcd44dc803306db 0xb9c50781410a9a)) (q (w 0x207420383450cc2 0x1d7421c86e70a12 0x1af41a5835b060a 0x17d435480b10182) (w 0x157c11780ff03fa 0xaec26842e785b6 0xf0424982e70892 0x2c42af85f506ca))) (q (q (w 0xb6c35480c101fe 0x22c1b6880a85cf 0x20742f58a0f0066 0x10e43738711068a) (w 0x116c22f88cd0eba 0x7f434b844d08c6 0xd9417f82e686cb 0x17d435480b104e6)) (q (w 0xb9e16d855f01fe 0x56c23284cf050d 0x8bc173817104c6 0x8be16d855f01fe) (w 0x19240d2846f0299 0x2aac1f9855103e6 0xf0420187990d0a 0x1c4088015001a)))) (q (q (q (w 0x18f40fe86970bea 0x9dc13a815d0d52 0xb6c2af822f04de 0x2003c20b0162) (w 0x8b450085890086 0x14f403b8241040e 0x168c3be886904be 0x1af430b87470efe)) (q (w 0x10fc0c086970242 0x3b40ad81cf023a 0xb1416b82d305aa 0xf1c00482c3057a) (w 0x57414c80070d4e 0x100c203800d1022 0x61058011002a 0x7cc37081a508dd))) (q (q (w 0x158c35d85470cc2 0x1a5c09381090cbe 0x1a9c06484410c62 0x1f9435e85f5000e) (w 0x10e10586850d52 0x1a1c34b81a50981 0x18f433980431262 0x435485f50f32)) (q (w 0x540068403080e 0x1c35380111022 0x132425b400182ba 0x10e161800906c6) (w 0x11820a6c32506a5 0x29b40764181811e 0x82c36e863681db 0x6439f422d8cc2))))) (q (q (q (q (w 0x260446686491016 0x19cc162822d016a 0x73c07182bd0d2e 0x10c35e800701da) (w 0x1cec093810881db 0x1b4c183849d0bee 0x10d40ef41278416 0x49c20280a70cc2)) (q (w 0x19cc34b83e70f16 0x39c24386850e7a 0xf1c1b188430dae 0x40a680070d4e) (w 0x10e02180c90d7a 0x10e021800901d9 0x1e0c3428089087d 0xf9c330863312de))) (q (q (w 0xd6434b880b0dc2 0x5341ce83210272 0x1c35380010b82 0x21cc38c86848003) (w 0x1d241e1839f015a 0x21c32481390c4e 0x164c3be876d0b46 0x1b84330827d04b6)) (q (w 0x1a5c1ba83e706b2 0x87c353839d0642 0x185c12d40878416 0x1aa4043800081db) (w 0x653b8009000e 0x260437786dd1405 0x1c35385731016 0x2aec2c9876d119a)))) (q (q (q (w 0xf9c53b80090bb6 0x87c00381cf0d2e 0x1aa453b80010086 0x1594098861a810f) (w 0x1a5c55d878b0b26 0x1a14021821f000e 0x1dbc1d641278416 0x49c0a6c95708ba)) (q (w 0x1aa400480010086 0x3b2093c08714ee 0x2aac4ad85610a8a 0x1e2c09382d70ce6) (w 0x1b3c043868507ce 0x1a5c10f80070d4e 0x240008043029a 0x3ec1058a770d52))) (q (q (w 0x203a000ca770d52 0xfa40d9400992aa 0x1adc50582510c9e 0xa6425484870252) (w 0x97c2d58483069e 0x82c140856d0b2a 0x436782930aca 0x2242f486a70daa)) (q (w 0x1a1405386610022 0x2c00486bd015a 0x29b2004c0fb064a 0x10dc12886dd034a) (w 0x121c10586cf069e 0x1b54000813f0942 0x10141d788bf01f6 0x612008c3250012)))))) (q (q (q (q (q (w 0x1a141058649025e 0x4e402b80550d2e 0xf0c00886bd0db6 0x17a41928009080a) (w 0x91c44c40098002 0x82c26d8a1a8023 0x15940f386928087 0x1a1429483dd07fa)) (q (w 0x2aac26d86730d66 0x1bfc28740878416 0x1a941c4866881db 0x24421d89c70416) (w 0x82c09886c70cc2 0x49e1cf83bc8123 0x22e40bc83930fa5 0x1f3c51f84e88253))) (q (q (w 0x4be10585330a8e 0x12020a6c4890da9 0x82c1c141b38416 0x1b7409a8a0283bf) (w 0xa5a0f3c9c7026b 0x58c0e0422d8a3e 0x8a416f422f8416 0xc2131c6b304d2)) (q (w 0x178c2878a030482 0x15842ae83290dee 0x16d4430884b10be 0x185c098820b0136) (w 0x1b1c3a882d58d4e 0x904198803085b7 0x178c28785111406 0xb7c2b0855d0dee)))) (q (q (q (w 0xc610581071096 0x7c2000c0011569 0x82c0f741f18416 0x7ce10581f283df) (w 0xbda120c20b05f1 0x82c08342e78416 0x42e105810a820f 0x432084c20b0211)) (q (w 0x82c12e410d8416 0x97e105825e84bb 0x96a17ac20b05e9 0x82c130425b8416) (w 0xbde105843a84c3 0x16e217cc20b0efd 0x82c24142ff8416 0xd661058484869f))) (q (q (w 0x28621b2c20b1095 0x82c256436d8416 0xdde105852486eb 0x14ca1c1c20b1459) (w 0x82c2c043898416 0xee105803a8727 0x19a21cec20b0769 0x82c37443a98416)) (q (w 0xed610584e4875b 0x1a7a1dec20b0a91 0x82c01343c38416 0xf3e10588a8804f) (w 0x1c321eec20b0c49 0x82c23d43e38416 0xfd6105842e87e7 0x27821fcc20b0e3d))))) (q (q (q (q (w 0x82c069440b8416 0xac610582b081a7 0x1c2217c20b11a9 0x82c4ca40718416) (w 0x62e105818a8863 0x94213dc20b04f5 0x82c4c342518416 0x10de105877a886b)) (q (w 0x19c2068c20b01a1 0x82c321443b8416 0x1186105861088b3 0x89a232c20b1435) (w 0x82c11e42278416 0x1a61058068847b 0x7b20acc20b02b1 0x82c0df41ed8416))) (q (q (w 0x85e1058216837f 0xa721dcc20b0771 0x82c41f429d8416 0x11d6105849a88d7) (w 0x78a0c4c20b0311 0x82c21441e38416 0x11ee10586f88853 0x892240c20b0e8d)) (q (w 0x82c1a642258416 0x120e1058700869b 0x442242c20b0f9d 0x82c17941118416) (w 0x59e105816685e7 0x19ba247c20b0b5d 0x82c1d844998416 0x70610581c08763)))) (q (q (q (w 0xd521f4c20b07d1 0x82c37943558416 0xf2e10583ca8937 0x3d2033c20b00cd) (w 0x82c09e40f58416 0x636105818c827b 0x612014c20b0051 0x82c0ca41858416)) (q (w 0xa542ca825e832b 0x82e353869707ce 0x1c42be8025020d 0x17ac2d5873b0ab6) (w 0x1a9c3308a0304fe 0x22405880a7089a 0x101c1e38537088e 0x280a250c131097a))) (q (q (w 0x155c2f180b701e6 0x1ab409185610aba 0x3ce098827d011e 0x48e11a80b104e9) (w 0x84c10a824f02b5 0x1e2c03584910d2e 0x1924158837b06b6 0xbfc22f83390f2a)) (q (w 0x101435e8307064a 0x1b9c053870b1036 0x39c33980f30cc2 0x40409884a10192) (w 0x1a9c25e84070dae 0x3ce1e388110246 0x1b5c07984d90d09 0x4c43dc868481e7)))))))) (q (q (q (q (q (q (q (w 0x802091c8cd150e 0x1adc127c697040a 0x1a2c00a86a7031a 0x100c19080090e06) (w 0xac609180f30002 0x35c10b83870211 0x21b434283e90a6a 0xe8c339856506ae)) (q (w 0x4f414981b31372 0xac420380010752 0x1af409180f30d9e 0xa41c5869681af) (w 0xe1433d80090e92 0x409182b101ae 0x9b4457402981e6 0x24330827d0416))) (q (q (w 0x405380130016 0x1a9c014808901e6 0x1192004c3850cf6 0x87c09181070dea) (w 0x185c149834f0aca 0xa404480f30002 0x29e0e786850d4e 0x11f433080a30d09)) (q (w 0x4367812300ce 0x1a9c014808901e6 0x2435e80a70d2e 0xf2a000c0290162) (w 0x103c34c40098856 0x29e15081ee8053 0x161408480d785ce 0x1e8414a85650b56)))) (q (q (q (w 0x26c3d685b481e7 0x4f630583828247 0x48e09183af0f29 0xe8c12381cb1131) (w 0xdd41fc83bb085e 0x111a10bc13108ea 0xb1423242a1878e 0xb9e27e82f88563)) (q (w 0x9fc28784e104b9 0xce6058893685f3 0x1982043c983010d 0x14d4342808d04d6) (w 0x136c163853b146a 0x217c0c9408d8d66 0x9a4359822904c6 0xfbc4b48a028327))) (q (q (w 0x168c2d485cd0eda 0xdee20b853084d7 0xab21c3c1310cf1 0x15142a5877305de) (w 0xab61148377052a 0xbbe186840f0759 0xe2e186889d0525 0xeb6330864d0519)) (q (w 0xf2e10c84711129 0x166a207c9070d4d 0xda41de42ab8556 0xa4c2e283a1071a) (w 0xe3656986ce86d3 0x15ba04ec5390139 0xfa451a829b082a 0x8421f4c2930aca))))) (q (q (q (q (w 0x21a416382c90306 0x1a5a108c4810d6e 0xb8c14a44718772 0x95412483f085c7) (w 0x128620d86968493 0xff40d381ad0441 0x69e14a854b055e 0x29636d80a50431)) (q (w 0x2ec0ad84b30151 0x71c4a183108153 0xdd4179832b048e 0x7bc13f815f07f2) (w 0x17142c2838f03e2 0xd437d87a1052a 0x9d405482728177 0x2ec35388010106))) (q (q (w 0xc09088091372 0x101c5388635001a 0x148c3dc87270d2a 0x1b843b78a710346) (w 0x1a5c05683eb11ce 0x3c02381211316 0x1a24202408380aa 0x50c32240a98806)) (q (w 0x484041811c8177 0x22243194083815a 0x1a5a041c0830242 0x20c3dd415f8fa6) (w 0x80c0cc8a7c8107 0x20b418241a38402 0x7be0288696838f 0x97a100c1471111)))) (q (q (q (w 0x2141e4422184fa 0xe9a042c0830242 0x18fa157c90d0646 0xc465608ac31302) (w 0xcae02c80050239 0x178c3af883d07d1 0x165412e438f86da 0xdbc1ea85c8874f)) (q (w 0xcdc1b7860e8793 0x167c288808100fe 0x2dc05c81251406 0x1df42ac876d0c2a) (w 0x144c10f825d0b26 0x1fe20e828100e6 0xae015802d04a1 0x1a5a040c1b50d2d))) (q (q (w 0x7fc34b40b78fee 0x181c1d285e28173 0xefc48e41b59056 0x65e0cb869683ff) (w 0x175219bc0f50bc9 0x37401843a5874e 0x34e06986968063 0x1a5c21a86e505b9)) (q (w 0xe9e301869685bb 0x15142e782f907dd 0x123c46d42f98dee 0x10d434b43bf884e) (w 0x15942d1807087fb 0x16b41ab40718ab2 0x174c2398329061e 0xc3e14981b30752)))))) (q (q (q (q (q (w 0x104084802d0715 0x18a41d187b701c2 0xea439d85cf0b86 0xa541bb83890366) (w 0x32421d402d861a 0x3862eb89fc8083 0xb6206802d0da5 0x6541f187a50811)) (q (w 0xefc3674195861e 0xa544338696861b 0xd5e2da864a861f 0x6da1c5c1a30b35) (w 0x26c35341b78426 0xf8e2e688328427 0x11da204ca2b02cd 0x15042f7441d9146))) (q (q (w 0xaac1c54427891a 0x424044803502f2 0xaae14985650726 0x13fc163847b02d1) (w 0x16dc49e85770962 0x150429a85390bf6 0x3ec363438b8412 0xa2421744358136)) (q (w 0x10c4164815288e7 0x54e29a853f0316 0x1dc1158a370b15 0xb9203bc75f047e) (w 0x374155418b8566 0x1e4a115c0dd08e2 0xaac34b423f8112 0x8ae11586bc8567)))) (q (q (q (w 0x1b3a159c3b90565 0x8ae35486b30456 0xa6e1c784190535 0x1aa4353861704c6) (w 0x1b3c11586b30d7a 0x1b6c0ca86c68457 0x1a5c0448035007e 0x98e26487a6832b)) (q (w 0x652172c0350875 0x125c11e875f0556 0x65635480dd070a 0x101c20682190d8d) (w 0x1acc0ca822a871f 0xd411e41958d9e 0x1a9c35986170326 0x4c436781950456))) (q (q (w 0x29420382e48327 0xa6c3af40a58432 0x1acc35e82b30d4e 0x65613486cf156a) (w 0x245a115c4170ec1 0x1dc0c5423d882e 0x289434b888d10ae 0x1acc134823d0daa)) (q (w 0x64c0608257092e 0xaba03bc6cf032a 0x3ec3a8405180a2 0x1a9c30b84350062) (w 0xc6359819300ee 0xc7c02880570f5d 0xb6c0c286970432 0x1abc03b81950326))))) (q (q (q (q (w 0x1b3c35980dd0062 0x1461bc85988063 0x382018c1310061 0xd4022869704c6) (w 0x754079869680ef 0x112403b833b0122 0x145c064898308c6 0x1de01881010d66)) (q (w 0x9dc1458a070cc1 0x41c2ae85a30482 0x1a5c0bc84f50112 0x1acc28b80770772) (w 0x250428083b480ef 0x17bc0ea848b0d2e 0xcec49d853f0122 0x3544c18aaf075e))) (q (q (w 0x12e424b80c901b2 0x13d2048c1010a2e 0xee434b81791266 0xc403b82050122) (w 0x9ea03bc6b30a2e 0x4f427540918a2e 0xebc49d85ef0916 0x4040648983155e)) (q (w 0x192206ec5170972 0x101c4dd82ff1292 0x5ec19288bf094e 0xb7c34b86c70112) (w 0x81406e83b910be 0x103c35386170122 0x1dc24b85170062 0x1d9a03bc6bd0d66)))) (q (q (q (w 0x82410382171452 0x103402283b901e6 0x142c1ea87228123 0x4f6276862281bb) (w 0x1bdc2f180dd0e39 0x15842ae83a30742 0x17e451481090876 0x125c142893d0ad2)) (q (w 0x4f4363840d008a 0x82420b88530d22 0x231427b40dd840e 0x5e620b88530192) (w 0x144417a82c71131 0x15741d186f70b46 0x5e4084843b0ac2 0x244151820701ba))) (q (q (w 0x1a4409e86c7081a 0xc420b849710a6 0x1dc1158697008a 0xebc0e140dd8d66) (w 0x1034353861706f6 0xc420b84f30d8e 0x1de35e807701ba 0x10601a839f0081)) (q (w 0x1ddc203842106fa 0xf2c10c831f079a 0x1040de40dd86ba 0x10341ae844b1202) (w 0x1dc20d80dd0d8e 0x26c17c40418062 0x157c0c2869681bb 0x1dc020835d112e))))))) (q (q (q (q (q (q (w 0x220c55240418062 0xc403b8041082e 0xe7c06480a48083 0xc7c3bb842106fa) (w 0xdea03bc35d0432 0x3d42d240a5878a 0x16d209ec48108ca 0x4f407a82a50ac2)) (q (w 0x1020bcc27f053a 0x178c39140418262 0x1b541c584848317 0x3cc1b480d901aa) (w 0x125c02282b310c6 0xdb42f181e30b0a 0x1a5c35986bd0a26 0x386020842301c2))) (q (q (w 0x59a0c9cad10d2d 0x14ec2ba8a290772 0x1f5416482c70306 0x185c20786b70902) (w 0xdb42d186bd0d4e 0x10428983770a8a 0x4c407086b3092e 0x9c2bc816881c3)) (q (w 0x9e07983dd146e 0xc1c06486650889 0x174c45c82ab0252 0x282409740f38526) (w 0x6bc1448285004e 0x108c48b80e0804f 0x37435341298082 0x1b1c0948377081a)))) (q (q (q (w 0x104289842311f2 0xf1c45e40dd81c2 0xf1c058884e81c3 0x10dc22e823e8253) (w 0xaac22680c9088e 0x103407f812f8366 0x59e3b080e10d8e 0x1b1c07f80910d79)) (q (w 0x125c0b3869701c2 0x1acc06e80410062 0x22641fc40918262 0x59e04d817881c3) (w 0xa720b4c5370d8d 0x5e613f83c70a06 0x22416f82a50279 0x5e4039812b043e))) (q (q (w 0x1a9a095c6a704fe 0x1acc09586c702ce 0x10404880dd0062 0x32421b40918262) (w 0x4bc079412b8726 0x3ce06081b3089a 0x9c21782d907f1 0xb1c16482950b0a)) (q (w 0x1a5c36a80270776 0x161404b86b301e6 0x103423a82950256 0x10424b81290d8e) (w 0x24406082570062 0x9e048802f01ba 0x3241b2839f00d9 0x1b60448219080e))))) (q (q (q (q (w 0x574501858f04bd 0xcf415087dd089a 0x9fc427808900da 0x86435383c7080e) (w 0x3ce01386a680db 0x1b1c07981670d65 0x374013809100da 0x24f2013c1310062)) (q (w 0xc608480d71452 0x1af2036c1fb0d2d 0x24635482690772 0x35e363840d0619) (w 0x1a8435340dd8d52 0x246048869701ba 0x4241d9803503f5 0x21a4102815d04d2))) (q (q (w 0x8a40c686970d6e 0xa4c2b2809104ae 0x9c35483770a8a 0x1aa413880d68123) (w 0xd40f4806c81bb 0x60c51981090766 0x81416382c902ba 0x8a435b848110d2)) (q (w 0xdb42d180dd0d4e 0xddc2a282930aca 0x1b635980910d52 0x272016c02d0d8d) (w 0xc406c80d50506 0x1a5c23e878b0772 0x168c08082570d42 0x161414985650c56)))) (q (q (q (w 0xfac35e8517052a 0xec06c808c8123 0x1f5410882c902c2 0x103c34b8481053a) (w 0x2440c686a70c2e 0x168c35e86d3005a 0x151414985650c56 0x1acc013851706ee)) (q (w 0x2363a886648077 0x159c3f287c10321 0x2402048c35d00ae 0x24455240dd873e) (w 0x145c14985d30076 0x9c03684930d66 0xe618380388123 0x724032847309a5))) (q (q (w 0x11241d780c90222 0x12fc1a5836b0886 0x2a0c244846304a2 0x152c36986d5010e) (w 0x144c12285fd052a 0x40451286970d66 0x24dc3634065804e 0xa7423f80570112)) (q (w 0x185c20786a70d2e 0x144c1bb8545030a 0x24401d80650d66 0x73425f403b80da) (w 0xa2c33040658356 0x21e2d9860080db 0x2461e38aaf0ce5 0xc434b87430c2d)))))) (q (q (q (q (q (w 0xf541ba8277050a 0xebc08983290b92 0xdbc0448105088e 0x11d43918437089a) (w 0x10ac04886c7081a 0xdb42f185a3019e 0x161414985d30aca 0x9a406486b3052a)) (q (w 0x2c429b40318076 0x127414481648123 0x170c2f982f51026 0x17542e8848d0b56) (w 0x14fc3db85ef0af2 0x364369864d1276 0xebc1a586bd01aa 0x19cc2318aaf0892))) (q (q (w 0x32404882670d8e 0xa9428d8257019e 0xc401d80270182 0x5a2048c6b304d2) (w 0x199c3fa80890136 0x120435340d59482 0x1754079c5ab01b3 0x1b52082c40d1066)) (q (w 0xebc363810506ba 0x118c55784490542 0xaa4152809101aa 0x9a4359851b019e) (w 0x9c08080c90062 0x8c40d140318076 0x2c40bb89a704e6 0xde01b81528123)))) (q (q (q (w 0x33e3a181770345 0x5dc067823104e9 0x2243ab8697019f 0x159408480350726) (w 0xc401d80d58526 0x1b3c14d86a6820b 0x1a9a088c3930d7a 0x41408841298b6a)) (q (w 0x28c2082c0310d66 0xf9410f84c3068e 0xc141d7849507e2 0xe6c18383170226) (w 0x11341cf890f072a 0x1b1c20687230f46 0x174c1b685e30672 0x22449b41118526))) (q (q (w 0x159408480350726 0x223436a412f8526 0x1a5c097857b043e 0xd40888491144a) (w 0x41414985650212 0xc4013803b0d66 0x54e11888ba8223 0x416018812f0209)) (q (w 0x414097c1290d8d 0x44414985650062 0xa7c16f4105956a 0x162c44f411186aa) (w 0x58651b888d10ae 0xd404887570d2d 0x5ac14985650212 0xc1c0464091878e))))) (q (q (q (q (w 0xd742b387e50f2a 0x1b1c01a82930ba6 0x1a5c0b086d482cb 0x25c06a8165144a) (w 0x159408480910d8e 0x1acc12b82930726 0x24608280310076 0xd6c26183f7038d)) (q (w 0x116c3ca82c5041e 0x1afc41684810922 0x3561e386a709e6 0xec0828101025e) (w 0x1594044836d0b46 0x9c04883930526 0x22406740918062 0x26e436980490486))) (q (q (w 0x15842e780c10f46 0x110a097c55d0bc6 0x193432d834b011a 0x1c36380c10e9a) (w 0x158c2e185610b9e 0x236084855d0bc6 0x4bc0678089020d 0x1af401a80450d2e)) (q (w 0x30400386c7011a 0xec0488031004e 0x293c3db408d820a 0x1aca067c2670e46) (w 0x35606a80890222 0x4242ae85a304fe 0x1c2a097c6a70202 0x168c06a4161910a)))) (q (q (q (w 0x356353827f0202 0x10143ca8015127d 0x15740838089105a 0xd4022869701aa) (w 0x3561e384f3025e 0x15842e782430da5 0x3543638213020e 0x2340488031004e)) (q (w 0x195a06ac03b020a 0x23c35f882d02c2 0x9fc35581110112 0x4be1e386a70626) (w 0x1aac53c82130221 0x9fc08841618d3a 0x1e8a088c6b30d4e 0x3ac39b40dd81ba))) (q (q (w 0xd401b83990c76 0x17ac2d5873b0212 0x26c04b869b01ba 0x4bc36381610222) (w 0x234048803101aa 0xde080803b020a 0x87c13f885f0d8d 0x12440398a8109e6)) (q (w 0x3ae2d585ec81ab 0x244046803701a9 0xec0138031020a 0xde02486968063) (w 0x43a01dca270d2d 0xc2024c1070192 0x5f44f940318262 0x153c22d88d8811b))))))))) (q (q (q (q (q (q (q (q (w 0x165a048c3070632 0x3561ff84030782 0x122080c40d0255 0x242c1fc40498dc6) (w 0x1034024410582ba 0x352024c35d01ba 0x244434840d58e16 0x29e08180a6820f)) (q (w 0x982081c44d1091 0xddc2a282f713a2 0x98403d825e821f 0xd02012c02502c6) (w 0x1ee1ae832b00b2 0x26e2088c39f0f8d 0x4ae23083bd14aa 0xd7402c80f11029))) (q (q (w 0x101c10c86ea81e3 0x58640a8696825f 0x596236865d0cad 0x1982097c12f138d) (w 0xd408d4167845e 0x5e60f2817e82d3 0x1a5a0bfc1bb0d2d 0x15c34b417782ee)) (q (w 0x5ee0bd869680af 0x1a5a0b6c16d0d2d 0x80c34b405380a6 0x13602686968323) (w 0x1a5a0cac1f90d2d 0x7dc34b405980b2 0x5be0b786968357 0x1a5a0ddc2150d2d)))) (q (q (q (w 0x1fe434b41bd8436 0x71e49386968387 0x1a5a0e4c59d0d2d 0x79430941cd8e96) (w 0x78e4ac869683ab 0x1a5a0f4c98b0d2d 0x255c34b41f7931e 0x7ee3cf869683f3)) (q (w 0x1a5a101c9d70d2d 0x254434b420f9266 0x84e42286968423 0x1a5a10ac1e51549) (w 0x2b3c34b42178c3e 0x86e3fd86968433 0x1a5a115c94b0d2d 0x179c34b423d9262))) (q (q (w 0x9163b28696847f 0x1a5a0fec1fd0d2d 0x277c34b4263899a 0x9ee4e5869684d3) (w 0x1a5a141c32d0d2d 0x252434b42898ed6 0xa6e40f86968517 0x1a5a0acc1e502b1)) (q (w 0x76c34b429d911e 0x7460e8869683b7 0x1a5a151ca430d2d 0xd0c34b426d84da) (w 0xaa64418696854b 0x1a5a155c72f0d2d 0x79410541cf839e 0x7960f2830e8417))))) (q (q (q (q (w 0x1a5a0d1c1a30d2d 0x1ec34b42af9312 0x4ae095869680f7 0x1a5a087c10f0d2d) (w 0x6dc34b42b38c72 0x3c60788696836f 0x109a16cc0830d8d 0x18ba16dca4b10d6)) (q (w 0x29ec20b42e58242 0xc1c08242f9890e 0xbfe0188684820b 0x1ec03180150545) (w 0x8540788161037a 0x1ee249885506ba 0x5740b180591489 0x1b4c2ca820510d2))) (q (q (w 0x3c611482950d6e 0x51c3f986ef0249 0x291408e8015028a 0x178c1208205041e) (w 0x3c435941618b46 0x1b3a078c6a905fe 0x694268834b120a 0x22438780c90766)) (q (w 0x124c149834f0bba 0x8a416c827f0d52 0x1ec07886b3037b 0x574127407b85fe) (w 0xa542ca87d5085e 0x95c0c6805301e3 0xaba10ac51704fe 0x394387430d8242)))) (q (q (q (w 0x85418681630276 0x21a413f834f0112 0x8a428b82950b2a 0x4ec0de82148277) (w 0x1ee03d82ff0d66 0x4ee09081e90ca9 0x6f61b681610085 0x199210ac05904fe)) (q (w 0x178c3ca83070b9a 0xd7406e85670fca 0x22408e40dd881a 0x1b1c06e86ce861b) (w 0x1acc10a851d0392 0x2a1a10ac2ff00b2 0xc66090830f83d2 0xc3210ac2ff042a))) (q (q (w 0x10c105804f028e 0x13e13f825702b2 0xc4c363805501b9 0xbfc03d804f156a) (w 0x394042430d842a 0x87c00d811507e2 0x82c32489f70112 0xdd42ca84fd119a)) (q (w 0x10340a18121052a 0x6e0a0866105b2 0x2ad4466835d1135 0xc3413f82570036) (w 0x6e03d82ff042a 0x1e52042c0530379 0x204441681910992 0x1acc41884f3015a)))))) (q (q (q (q (q (w 0x19ca0decab500a6 0x17342d581610bda 0x26e44c083ad0baa 0x99c0de86c705f6) (w 0x1af40298085156a 0x1ec13f86b30da6 0x58617f82570036 0x5820dec1e90cc1)) (q (w 0x17da0b0c2ff0632 0x3943f0867301d6 0x20b424385bd060e 0x13cc25e80ad080a) (w 0x2ad435982571062 0x59c3c283ac81d7 0xbec4dc89810da6 0x9fc13380eb0d8e))) (q (q (w 0x2ad435e86d30d66 0x6c03d818d05fe 0xb6a075c25702c2 0x1b4c1f386bd044e) (w 0xa541bb85950be2 0x4520b3c2570d66 0x233455a864901ca 0x50c0a0866102ce)) (q (w 0x3ac16c812105fe 0x12e403d801b02c2 0xa9c3f581168037 0x97c04481a70192) (w 0xa542ca816310d2 0x1ee13f82f30412 0x1c3a075c3af0885 0x10434241158112)))) (q (q (q (w 0x248c52241178036 0x23940bd80530432 0x11d20b0c01b022e 0x8544dc86b30a2e) (w 0x13413f80f082cf 0x1acc28b868502ce 0x584363801b0082 0xb1c0c18408809b)) (q (w 0x119421787d50592 0x145c11482950b2a 0x4841ac81bc81e3 0x58628b822905b2) (w 0x13602681170276 0x10a08bc8090045 0x1a1412b81170402 0x145c13f801b0082))) (q (q (w 0x12920b3c04d0d66 0x44c17c8a7502ba 0x173430486f710d2 0x60e2d185a50efa) (w 0x14fc06f81ad0765 0x120412082c71282 0xedc0ff80990306 0x37e13f85170452)) (q (w 0x1b1c2c68145003d 0x1d4406f86cf0086 0x95c13f81670d8e 0x6c020804d0d0a) (w 0x37e35985170452 0xecc17881eb10dd 0x1f5438780c91462 0xd3c2ca80890132))))) (q (q (q (q (w 0x145c11482d9052a 0x10402686850d66 0x13613f80df0036 0x6c04cc417032d) (w 0xb1c07040df809a 0x1adc2328751040e 0xf2428740e184fe 0x185409287230bda)) (q (w 0x164c3be876d0b46 0xa7c17383e0824b 0x1d440928869043e 0xc9c461815d01c2) (w 0x10ac0528853060a 0x3ec3638417092e 0x95c00d804d01be 0xfe2052c27f0d66))) (q (q (w 0x3843a884750662 0x2ad4070c27f0d8e 0x37c07d8497014a 0x296359801b009a) (w 0x37e20b81a11101 0x26b2092c09f0189 0x95c04f80c504a6 0x59c0cf812482cf)) (q (w 0x48420b81410cc2 0x41c020868501be 0x13400d80a50106 0x10c10086488037) (w 0x13609d83868083 0x32407287450e29 0x574130808903f6 0x1ac414a859502be)))) (q (q (q (w 0x29602c82290036 0xecc064801303f5 0x29414e81a5115e 0x29600d86b100b2) (w 0x49609587230d8d 0x140443180650e39 0xdcc35b86bd095e 0x17c41b685e3024a)) (q (w 0x13ac1e983830bfa 0x1834369848909ce 0x29436a822906ee 0x1acc17f801b0d62) (w 0x2964c08a8680cb 0x19617f831900c9 0x1b52092c14d0da5 0xbb43ea413b8036))) (q (q (w 0x8a437681630cfa 0x1614359813b0da6 0x6c35882950b2a 0x9fc078406580ca) (w 0x3c603286b3092e 0x9e03280270d09 0x136078804d02c2 0x1adc07082011011)) (q (w 0x95c0a582cb0ce6 0x1ac40268065092e 0x9e35980270036 0xbc405381150d09) (w 0x1c8437682ad0192 0x1acc11486d51506 0x1ac402682950b0a 0x1c72013c0270036))))))) (q (q (q (q (q (q (w 0x113c32488630862 0x80436786bd08a2 0x9c27981c90256 0x10c34285e30922) (w 0x1adc0e582570c2e 0xdb42d18481058e 0x9e35980310036 0xdd41b783d50c09)) (q (w 0x1d4439187a314ea 0x72c16380270d8e 0x1b4c30b86b70902 0x178c2d186b304ae) (w 0x632013c36d0c2a 0x95c0138685009e 0xc3c34240278062 0x10e01381210062))) (q (q (w 0x1b4c03d82f10cf9 0x48418880430d0a 0x1acc14a8585004e 0x6c547801b0062) (w 0x95c30b8084804f 0x382021c0310d0a 0x1a1402186190082 0xc435982570c2e)) (q (w 0x1922013c027092e 0x2a1c020c1431302 0x2a3c01880270d0a 0x414146401b8036) (w 0xa542ca82810382 0x1a9a013c2930ba6 0x76c10940438036 0x1a9c05581770076)))) (q (q (q (w 0xaa201dc01b05fe 0x374363404d8846 0x10c17f80ab087e 0x5140368158809f) (w 0x47402780ef0f96 0xec17f80ab1212 0xbfc02a80430182 0xea2027c043005e)) (q (w 0x101c2208817073e 0x9c441d816b0c8e 0x19605589090182 0xec4185808706e1) (w 0xb2436981250906 0xdbc35981af140a 0x194363872308ea 0xa4c3b6804f0daa))) (q (q (w 0xddc2f882950a96 0x2424064803b0182 0x19617f80430156 0x5c40a2856b052d) (w 0xb2c13a826f0ce6 0x1acc4468857043e 0x32405586d50922 0x19405589090fc6)) (q (w 0x304027803b05fe 0xbe021802f0086 0x10c06081110751 0xbe017838f05fe) (w 0xbc35381210e9d 0x24da017c01b05fe 0x2a9a01dc055015a 0xea43a289b9079e))))) (q (q (q (q (w 0x100c054840701ca 0x13e400a8759023a 0xbc31585a30abe 0x10c05784f50d66) (w 0x2024045404f85fe 0x11e0578035008e 0x26043a283cf0cc1 0x11d44dc80658f96)) (q (w 0x18ac2d1804f0d8e 0xbc17f86b30086 0x8c40d1404f8abe 0x2ac029820304ea) (w 0x13c02182ff02ee 0x1b620b81a88087 0x19440483df0115 0x2ac01786b30b56))) (q (q (w 0x15ba032c01b0d4e 0x1e41e8839102aa 0x1c8c089834b0c52 0x1d4432680cf0486) (w 0x218c0038ab50d8e 0x171c2ea85eb052a 0x1af417f86d300ca 0x10c027801b0d4e)) (q (w 0x1b4353402f805e 0x19414a406d8036 0x10c017806d151e 0x1a9c05582ff009e) (w 0x221a017c2ff0036 0x1a9c01886850242 0x192200dc01b005e 0x6e017801b0286)))) (q (q (q (w 0x6a017c5b31281 0x185c1fe40318532 0x10e00d836d0b46 0x1b1c10285f50935) (w 0x1a1c16e80c903ee 0x5fc35386850c2e 0xcd455580430036 0x1b1a021c01b02fe)) (q (w 0x4342861705ba 0x2aac027c01b0d4e 0x6c021817f066a 0x134a021c01b03fa) (w 0xb3c128836b059a 0x49425784830902 0x1a9c36986730daa 0xe242f9836d0b46))) (q (q (w 0x19b429540658a26 0x118c55787790b42 0x6c07382d70c7a 0x694021806500db) (w 0x2abc2e588fe80f3 0xb5c234863d08c6 0x19403dc01b01ce 0x1e60d2804300f2)) (q (w 0x1e4555806d00f5 0x185c069406d8086 0x2aac1b685a300f3 0x2aac03c40858a26) (w 0xdb42d1806d066a 0x1b600d80430a26 0x6a03cc2330035 0xb4400d408785a6)))))) (q (q (q (q (q (w 0x29e0dc801a8117 0x6a054c17f0035 0x3a400d40cf81ce 0x37615d801a81a7) (w 0x6a070c0e30035 0xb0400d40e3857a 0x39e15f801a81cb 0x6a074c2d70035)) (q (w 0x8d400d40ef8586 0x206040801a81e3 0x6a082c2b50035 0x12ec00d41118572) (w 0x4ae0e3801a822b 0x6a09dc1d50035 0x13ec00d414191e2 0x5360fc801a8287))) (q (q (w 0x6a05bc0b70035 0x1f1400d4155866a 0x5864ff801a82bf 0x6a0b3c5530035) (w 0x16fc00d4177842e 0x60e10d801a82ff 0x6a0d1c22b0035 0x1f6400d41a7847a)) (q (w 0x6be0fe801a835b 0x6a0dcc2630035 0x2e400d41bd84d2 0x71e1fe801a8173) (w 0x6a0e4c67b0035 0x1b7c00d41cb8c7a 0x76e4da801a83ab 0x6a068c03101a1)))) (q (q (q (w 0x1a1c00d41d383a6 0x16e02d801a83d3 0xf5a0f5c8410035 0x1a3400d41f98062) (w 0x7fe345801a83fb 0x6a100c68f0035 0x141c00d420390e2 0x85e14d801a842b)) (q (w 0x6a0e8c1d10035 0x17400d421b8d82 0x89e136801a80bb 0x6a114c2a50035) (w 0x2fc00d422b8496 0x8c650e801a817f 0x6a119c7ff0035 0x73c00d40fd81fa))) (q (q (w 0x8d63a0801a839f 0x6a11ec7990035 0xc400e4243874e 0x92e143801a803b) (w 0x6a128c2e10035 0x1d8c00d40018002 0x9601880248037 0x2dc018c1c302b5)) (q (w 0x12cc29541c38456 0x118c3bc8aaf03ae 0x72e06780e90396 0x75e28285210541) (w 0x185c33980d10d8d 0xa540e586a70002 0x346021806d0d0a 0x5c39988df0165))))) (q (q (q (q (w 0x13dc0a78301062e 0x75c0dd81990336 0x15c144816d0ef2 0x80c039815b01ba) (w 0x10c24881cb01a2 0xada059c08100da 0x402068c36301ba 0x1b1c35386850136)) (q (w 0x10341f185e282db 0x6ec14541998f46 0x66c4dc81988337 0x56c06e87bd075e) (w 0x2040b6820300e6 0x1b405980d10d8e 0x5b2059c0430922 0x642068c06d0002))) (q (q (w 0x1b41e386d71022 0xd2c075416d8166 0x66630b885e81d7 0x32407282c50f7d) (w 0x1a9c34281990136 0x5b43638073043e 0x2ce059804301a2 0x10c55581cb02a9)) (q (w 0x2aaa021c0b300da 0x10e02180b300f6 0x2cc02181551555 0x26c0874043835e) (w 0x68c29381b880db 0xa8a068c4930167 0x344087c05710f2 0x101c476416d8086)))) (q (q (q (w 0x8e4363824d04ca 0x9dc16280e70642 0x16ac214824107ba 0x1aa414a82930ba6) (w 0x6ac4578307040a 0x66602180d102da 0x2aac07488a501f9 0x6ac4e681990242)) (q (w 0x5b602180d102da 0x5b407280e90109 0x3a4032408581a2 0x1a9c036868480cb) (w 0x1a24408406d8d8e 0x2914068c0151206 0x39c10f806d0d2a 0x53435481a500ca))) (q (q (w 0x19602180850926 0x19410286170481 0x10c35482950b56 0x2ac40fa8abe80cb) (w 0x6940328311155a 0x53435483890bfe 0x7a40218493010a 0x40df86c680cb)) (q (w 0xa5434286a70c2e 0x5da036c0a914ee 0x2aac4e780e90336 0x214021806c810b) (w 0x3cc14a406d80ca 0x29da079c2c5010b 0x3a455580f3009e 0x19403680e50086)))))))) (q (q (q (q (q (q (w 0x1adc102810e80cb 0x2a406e80730d4e 0x1b1a036c0650086 0x1a1435380010b6a) (w 0x178401c810c81cb 0x1a1420680a90136 0x1cec03682d90d4e 0x2a406e8073052a)) (q (w 0xe603280c90086 0x4dc159844d00c1 0x4b412686cf002a 0x60c071817f0426) (w 0xa4c07985dd037a 0x32424984d10696 0x84c0ca8878802b 0x10c00a806183ee))) (q (q (w 0x8a00ac03900ca 0x1e402b8031036e 0x3cc0de80e3040a 0x10c0308039002a) (w 0x1e401840158072 0x54354804e8063 0xe402180610086 0x1a1404d8008802b)) (q (w 0x103435382d9157e 0xc4071405785b2 0x273c07481ef036e 0x10c03040319556) (w 0xe400a80570062 0x7d435e40158086 0x2a436a86d30d9e 0x1aa41c485ff034a)))) (q (q (q (w 0x642018c0150086 0x424363803501a2 0x177414a873b06ae 0x19da01cc6a90526) (w 0x7dc10280390d6e 0x53401880c90d52 0x10c03280150926 0x392018c04f002b)) (q (w 0x29dc00a82950e76 0x10c03280c90062 0x124c0a640158f76 0xe620683be8063) (w 0x2ca00ac1af0029 0x1d4421b404381a6 0x34c36381fb0112 0x124c0e780430a26))) (q (q (w 0x10c0698361002a 0x13e00a8493039e 0x13c090824506c1 0x73c24980d30086) (w 0x18c08e4043802a 0x2e41088227043a 0x8fc02c81dd042e 0x124c05481b90062)) (q (w 0x1b3c22981de8063 0x38433980c90d8e 0xc40e6801303f6 0xc600a81cf0086) (w 0x1b3c369839d0d79 0xc40e786c7081a 0x90a018c0150086 0x6ec403404380a6))))) (q (q (q (q (w 0x1e40ad820f0506 0x7ec05b800506fe 0x10c2488059048a 0x13e00a803101a6) (w 0x34c0e78283138d 0xebc326811280af 0x1c8c226844700ae 0x178c06981cf0d8e)) (q (w 0x13c1bb836d0b9e 0x2241d24061802a 0xa0c11e8a5302ca 0x1b1c3de83af00a6) (w 0x87c0698043039e 0x15c039804f0d4e 0x54069804300c2 0x484029811a8087))) (q (q (w 0x10e00a80d30086 0x17ac2d5827f038d 0x1a9c02181cf0eaa 0x8441cf82270fc6) (w 0x13e00a8059042e 0x135c51d835f0a55 0x38c03c842502b6 0x53402980b903aa)) (q (w 0x5405481f7009e 0x15ea027c0430062 0x4c0fd849101ba 0x13c14e81cd039e) (w 0xc600a80310086 0x11ac10f82b101cd 0x14c141811f14a6 0xeb202bc0150d4e)))) (q (q (q (w 0x174c20684591302 0x1a9c02b80e10526 0xc402181cf0d8e 0x7e41464031802a) (w 0x10c53b803080af 0xc600a8319009e 0x5601881d10029 0x56a018c07902c1)) (q (w 0x52021c0810336 0x128400a404d809a 0xf7401a824e809f 0xa4c2b2868508ee) (w 0x273c045804280b3 0x1cc35380591556 0xb140c986c702f6 0x540d3842301ce))) (q (q (w 0x1b1c02c86a680c3 0x6e00d8aaa80b3 0x69c039800100b1 0x56c0b780e7058a) (w 0x54040806102c2 0x13200dc0ef0036 0x65c00a404d8152 0x18605480598846)) (q (w 0x4fc192831d041d 0x26e423a86c680c7 0x1e8c13f833680cb 0x1942aa83810136) (w 0x54032c6c71372 0x11743de8063139e 0x5dc25081970086 0x2a4082806100f2)))))) (q (q (q (q (q (w 0x7a4030c01b002a 0x1b6030824a80c7 0x70c0f1800f0639 0x6c03c806d02b6) (w 0x6e030801500c6 0x1072030c97505e9 0x1594094406384fe 0x1b634286c70526)) (q (w 0x108c06480150326 0x2a400d80dd00e6 0x22e0678aaa80f3 0x32404581310cc5) (w 0x13414985dd05b2 0x6c06e807300f2 0xd400b404d8152 0xe4c2b280890212))) (q (q (w 0xc940d086850526 0x1cc064817b0432 0x54054801b01ba 0x37403980c900da) (w 0x15ea036c0a90036 0x2afc55686cd090e 0xe242ff80830622 0x37403981a5009e)) (q (w 0x134036801b0116 0xc7410e404d8152 0x3c11481f70402 0x54026817b0322) (w 0x9ec00a404f80b2 0x1c4c2884059809a 0x53c0638a53138e 0x26e4032846301ee)))) (q (q (q (w 0x38c21280990a56 0x248c0ec81dd0e06 0x129c0ad82910956 0x3c001812d063a) (w 0x65c0fb8191006e 0x13400d805902f6 0x31200dc015009e 0xc7425382911246)) (q (w 0x3c0018a8d025a 0x5ec0c880370016 0x5400d812103ee 0x642005c1af009a) (w 0x540bd80370086 0x4ac009831c801f 0x56c0298197023e 0xaac00580150102))) (q (q (w 0xc200dc00b002a 0x2c00a801b046a 0x5404082aa8037 0x26e423a40318016) (w 0xc7400982af0242 0x4ac363815b001e 0x1cc250819700a6 0x8d404c82ab01ba)) (q (w 0x73c00a801b0062 0xc64205400f8016 0x26041b685a3040a 0x26406e8073025a) (w 0xaac0cb80530256 0x6c00a8235001e 0x2e00581d10016 0x1c2436385f503e5))))) (q (q (w 0x36430b85a300c2 0x21434286a707ce 0x2c16280e91556 0x8e4073400f834a) (w 0x185c23c400f801e 0x3ba009c68507ce 0x29aa007c00f0472 0x9e412d401594f2)) (w 0x6140c6401b8446 0x902018c00b0d0a 0x7c438485a304fe 0x1bc00b02c6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761394),(2,14161666199),(3,14429905019),(4,517963990832963606),(5,46),(7,8486322028005226135667),(8,35364954499390130870427692),(9,93700237342149666872418351),(10,510086305520453918722076491807),(12,794794682604969048601052512273),(13,1396179110094872614),(14,302091827181477504651184308255),(15,55011733152151022206337071),(17,100065222803504),(18,767557282543071790372944527375),(19,8522945249592702591001),(20,37178269374285632734748697),(21,549497984988176395),(22,69521130383807106993356831),(23,3099395317540793491503),(24,1035927980457541664),(27,463901001410412558),(28,4501523517975895998495),(29,14430101663),(30,569514684466248488866837561391),(32,10671562785),(35,130874152897481455849300000),(36,71032472508556702566834198),(40,71032915316054894205812850),(43,37178675202650307079438361),(45,11946680477),(46,14362992823),(48,26296350438138847948963871),(49,3209981187697836023822),(51,36875595161482215253286934),(52,549464995210190865),(53,62870636585529175610343564),(55,515036254908655010448426500232),(56,8702173809157371976210217177366538),(57,15704932475),(59,581901642010853766051817324575),(61,120410349068445),(62,128654806835287),(63,70726698594213512907792406),(67,1548469),(70,127558852731063),(72,6774896802114429387439021291331615),(78,3173083188253604069386),(82,10671497249),(83,15772000427),(93,126453501706273),(95,129204898603122),(96,13893034107),(101,224852208492571),(105,14698143899),(106,8523382168583398432918),(107,8043744253535548866591),(110,12013887643),(111,129208119533682),(112,10671595675),(115,12617924762),(117,120960976576587),(118,170981843468344),(119,11946770586),(120,12282388594),(122,127247965464207204538572822),(124,12987543773460409483296),(125,129208120172658),(126,66497856874319423049252979),(127,15704973435),(128,8080223391270226354198),(129,235860075937824),(131,1058472920589451378),(132,1288047087694594062),(133,1288047087694561294),(136,12684976283),(138,100616455241842),(139,100065222803503),(145,4442347891425088145958004108550170),(146,128658296430691),(147,193528072994848),(151,113809654857817),(153,8634112174265387573287),(154,1585386926072070232),(156,118211728760977),(157,128654807089199),(158,69819672210640408276107286),(160,120409141100703),(161,846778446986297459),(165,819722206417641504),(169,824258247879999602),(170,14698234013),(172,648585420309127200),(175,12416622746),(179,15168086130),(180,87971601793039),(181,118211594543287),(188,1035927981128998959),(192,2914833287466688176153),(194,7637771768721299472415),(195,12617969311018801094687),(196,86743637538542289527496718),(197,226505570050080),(198,8486430115493377859616),(199,15503999127),(207,127008761127078),(212,127008761110678),(214,120960977617055),(217,67076384030752),(218,2495021135266731969546138660577302),(224,1396163716931960857),(228,12281856078),(229,8634062628625394671730),(233,100615649935474),(234,1548456),(237,15772434605),(239,517964540790104090),(240,945869731537051763),(242,648585419705016334),(243,1585386929964417176),(244,100066967896179),(245,120409141166239),(246,15053092653334614245401),(248,1360113478899384334),(249,1360112928808026126),(252,103669927444454774248046617),(254,12282093682),(255,13356163186),(261,8486321996112542949398),(262,101717107900569),(266,12349530226),(269,1017933376915955826),(272,1396146123604959254),(274,16624574865262352122691598),(278,8338761585115591278706),(279,11437445244293988343833),(280,10738720925),(281,120408470012063),(283,7489774454679053533198),(285,70428452365695938834120819),(286,120407194779790),(288,175925618933792),(292,115461137539186),(293,11611226266),(296,100616858058920),(297,7969808679346279465096),(302,1396146674501828630),(303,1396146674501730326),(309,97024377391581003019190294),(312,981902930159788147),(329,3506298),(330,3539066),(347,8634062633025789968498),(362,55010331059990383667961882),(364,704545),(367,16926990841650492131721238),(369,4501221752607915368462),(370,10671570977),(372,195611453197918226425913270294),(373,14206428078128464511811598),(375,31133049944347491539558414),(378,175925887434784),(379,549456748805799950),(382,216059672625224),(385,1058472919314014322),(388,391856603189739542),(393,1058466323385409650),(394,127008761307334),(407,968387730009694353),(422,517964540790038554),(424,19261243439),(425,1058472919313989746),(432,8634062632476034154611),(435,100065759387671),(436,549482590416142350),(438,3383418),(443,3440762),(448,1053962171786944566),(454,12323479003402854776846),(459,968388282987135121),(468,67076115529760),(476,4501361364196363853850),(481,24181431311148993462222862),(483,120410953375858),(485,8671010166568365187224),(486,1040449725315604622),(493,1540279456911376406),(495,113259361722383),(499,126456051392551),(500,2474679300611742897709138237972503),(502,1540278906820018198),(503,1540279456911474710),(505,123623216985036756825120782),(506,50033617788953),(508,67077189337144),(509,930965669923452034703048450092),(517,1441251946517626912),(523,129208120270962),(526,26296202859673312393682958),(527,127243980931452988698320918),(529,15705333875),(539,66194370770563188746616854),(540,118761685852343),(542,2066251526631850164238),(549,986405979695562867),(558,124808731189362),(563,16926990841650492131688462),(567,112711351361651),(571,10551929453568162258958),(574,4501361364196363853846),(575,11437373169657520209951),(585,15436898419),(588,26599578134303431016497166),(589,2066251526631850197006),(591,121510733004833),(606,120411020517490),(645,13873572903073956429896),(649,15704481907),(652,87421510402193),(662,1058466322848104590),(666,26105495562),(669,213308745809960),(671,27179237386),(672,27447672842),(674,3449143),(675,3481903),(679,12322780866295170981919),(686,3383583),(690,3514655),(691,1058466322848489614),(695,213310893555784),(696,195166803951656),(697,4538146767603067306016),(701,1017933376915914866),(703,118208171557009),(706,3547439),(711,2892087),(714,3547447),(725,3547457),(729,222656742391880),(730,10551929453568162258970),(737,3481935),(738,3514703),(742,3383639),(743,3449175),(745,3514711),(762,118205755318287),(774,3449203),(779,1491001),(784,103916064104563),(794,113259361976353),(806,126457662332999),(807,10551893420373096783894),(808,1058473471284396146),(812,963870386419859479),(821,1058470171944542378),(831,1040451924875460722),(852,14630740083),(858,963883580156223566),(860,8486430115490425069607),(868,977382834770772112),(872,3874275662226906292271),(878,14631010397),(883,14430052505),(887,1245273),(888,2941215),(891,3449209),(897,14497276047),(898,255041945181199821217651351566),(901,119311441690777),(907,14508844018487257410519054),(909,16926990787607296603275286),(913,193520221216800),(917,1058466873409683663),(923,116562259992721),(925,3547423),(934,193528878260256),(936,1753177),(939,113252852031503),(940,968374535870169230),(941,120410953392282),(950,3514721),(958,3383607),(960,2629943),(965,113260301246479),(973,13651540941144370987058),(977,193519885615136),(980,116560246309013),(981,23878056036510077672480790),(984,130870758228136502707355679),(987,12618036865563303231567),(989,1294369),(992,118211393175694),(993,4665484102188652763256395961466894),(998,1693416687716180024),(1008,13208332681418425950255),(1010,1058466322848465038),(1014,1441182120482701329),(1018,37176682814670511326625814),(1025,231463640039480),(1028,9664077871),(1033,100949106358957323512569887),(1043,129207314784410),(1053,118761685901495),(1063,1040449725517127830),(1064,176477790994464),(1065,129207784661197),(1069,15503999119),(1071,26296202859679909463449626),(1073,193519348686880),(1083,120960977158227),(1090,1058466323049849032),(1096,8670987648570362593487),(1113,972895730301067417),(1120,1400667868462891030),(1121,127008761258150),(1137,4317051569788533702696),(1141,127008090284215),(1148,127008761372879),(1152,129207314809039),(1156,113810125045910),(1163,127008761307319),(1168,824246703410585742),(1173,1058472920723611790),(1184,222104838873135),(1193,188573224206392),(1200,86441406191725022686732313),(1207,247724370334834713),(1216,10671562897),(1218,26296202859679909463449614),(1239,121510666354899),(1244,13825605713),(1251,14362542169),(1276,118209849516198),(1281,193520221224992),(1289,100616455241785),(1295,15503999159),(1321,12215058489),(1330,224306613780509),(1336,10470162465),(1337,128658095661223),(1338,206715166056503),(1339,15705260155),(1347,1245217),(1348,10604445729),(1354,1040455773166551190),(1356,1040455773166624918),(1360,113810192195737),(1361,6973639401789924311054),(1365,10604478497),(1374,118211392823450),(1381,127008090284185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x11429680150d8d 0x1aa401b80350bea 0x1a1400581630a26 0xd2200ac0310da6) (w 0x94c18d801700be 0x198404484210042 0x4e435e818105d2 0x18c363875b060a)) (q (w 0x55c0bc84b50c2e 0x202441386d302c6 0x14b435e40178016 0x144c00b8035008a) (w 0x2c00780310d52 0x563538685002a 0x54353801305b1 0x4e00583770a8a))) (q (q (w 0x1aa424f80fd1555 0x48400780870026 0xd743e0400f802a 0x1e2c0c2800a8027) (w 0x2c14985650212 0x3e200ac00f0192 0x12c0f9801302c6 0x157440485470bc6)) (q (w 0x32408487170ac6 0x19ac480839f034a 0xc1c09140138016 0x17d43f285670d8e) (w 0x124c1ae8013006a 0xfb2009c6a90192 0x58c11284e30c9a 0x54009800b0da6)))) (q (q (q (w 0x16d42b085cf0136 0x1e2c00780c90d8e 0x3c00a80130016 0x2243858400802f) (w 0x185c0c0871b0cc2 0x1af42a783070016 0x694268834b0882 0x170c369816303e6)) (q (w 0x17d408485630a8e 0x3240058853002e 0x3c00a86a90026 0x3e35386850926) (w 0x3e00785130061 0x1d5c00585130309 0x6c4a040138016 0x7cc0f881b10a7e))) (q (q (w 0x161417b80950b2a 0xe3200ac00b052a 0x5e00583070122 0x100c255840707f1) (w 0x96435e8017094e 0xa4c2e2801502ba 0x1cec08480c90112 0x26c36388f9052a)) (q (w 0x1b54211851305ee 0x1a9c342800f0026 0x1b3c41380d48027 0x19841b4886307d2) (w 0x26c1dc86c70192 0x1af42f18089011e 0x56005836d05ee 0x14ac20388030ac1))))) (q (q (q (q (w 0x3240888acb0212 0x135422f882708de 0x23c354866101aa 0xccc368401b8112) (w 0x88c37b841f0a1e 0x10f4233856109be 0x2c24b801b0216 0x4c34280150c2e)) (q (w 0x1044368401b801e 0x137c111850f0a1a 0x1bdc04d8985087a 0x185c010c4770ac2) (w 0x125c00a801b0d8e 0x2c342800f0026 0x5600586850eae 0x61200dc0770795))) (q (q (w 0x2c00d80318d52 0x54342800f0026 0x125c13f80208037 0x3c00d86c70d0a) (w 0x1b1c04d82f70016 0xc200dc6850036 0x2c00d80351256 0x54342800f0026)) (q (w 0xa04076400f8d4e 0x232009c1c10826 0x5f405888eb0476 0x55200dc6c7002b) (w 0x284c24d402180f6 0x140424c89410112 0x158437b850b09ba 0x16cc1f980cb0bf2)))) (q (q (q (w 0x115c22a8a6505fa 0x1af424b872310c6 0x834264824a8063 0x19840d482730896) (w 0x4244b080890192 0xc42f5873b0c9e 0x1e2c35e875102fa 0x19cc005801b07d6)) (q (w 0x2992018c00f0042 0x1af41f9872310c6 0x15943b6801b0f16 0x19cc00580310526) (w 0x3a00dc00f0042 0x6c35480d7002a 0x5cc053815a802b 0x9bc13a80ef02be))) (q (q (w 0x5600a86848037 0xcfc1a286e700dd 0x209c18280330872 0x272018c0210eb6) (w 0x1d406d854103da 0xc4053824a806f 0x81406480370d9e 0xbdc17183b903ca)) (q (w 0x95c3c586bd000e 0x1e1f5800b001e 0x204c3db874d01d5 0xc62e385d50bd6) (w 0xde14282cd05e9 0x14fc01b89410f61 0x193c0848097019a 0x19cc01885ab0e76)))))) (q (q (q (q (q (w 0x1af436387510da6 0x2c35480210f16 0x1af2018c007002a 0x540038031005a) (w 0x5c54a40078d0a 0xbdc04485c50846 0x2c14983b90192 0x1b3a00ac6bd0a26)) (q (w 0x54363803906c2 0x144c35e83b90192 0x10543e640158016 0x14d429d856f050a) (w 0x218c00a81250056 0x1854103820900ea 0xda417b83b90eda 0x1b54149836d05c6))) (q (q (w 0x144c005878b0d7a 0x1e6a003c685000e 0x6c4278487043e 0x32402e80c11532) (w 0x159430680890212 0x304149837705ee 0x17200ac007001e 0x3c00a8035079a)) (q (w 0x108c48b4015800e 0x560078007002a 0x20ec13883c11121 0x5e249805d02d6) (w 0xe5c10f84410275 0x1924092873709d6 0x9c41d783d900d2 0x5c02e816b1076)))) (q (q (q (w 0x2c00a83770c1a 0x1a1400780070182 0x8c2003c6850262 0x2a8c073400f828e) (w 0x77c36740158466 0xb9400340178dba 0x3840528a708037 0x1ea40a180c28057)) (q (w 0xc0a8870b0c42 0x84413875b002a 0x15fc2fa811f0232 0x144c003800b015a) (w 0x2c2bf88090046 0xdc0174003800e 0x9ac22b84550816 0x19841848437036a))) (q (q (w 0xf7c1e1401586ce 0x544c088091372 0x1d441a580210ce6 0x185c00186c70896) (w 0x2c0f481a50d7a 0x1d441fd4003800e 0x90432482070afe 0x1a9c24b88630fda)) (q (w 0x1db42d586150c2e 0xa541b6818d0d7a 0x2c00186a90526 0x87c0f54003800e) (w 0x52c00f82c50d9e 0x7842068a530012 0x224002809f0d8e 0x2c0018909157a))))) (q (q (q (q (w 0x1b741a64003800e 0x1bba004c6bd0d9e 0x56436381b3065e 0x2430b80170dba) (w 0x32406980e10d52 0xe003800b0006 0x1b2200ac0470eb1 0x3438189f90042)) (q (w 0x8dc225400d8d52 0xd4354800d0ea2 0x1d42006c6bd1372 0x3414a83a9002a) (w 0x47c08c85191372 0x1c00580ab1212 0x324004400d8006 0x1c00680e101a6))) (q (q (w 0x24138805c8013 0x1c001800d01a6 0xc015801a8007 0x88432b4003800e) (w 0xa432940078d72 0x2004c4670f86 0xf9c20e400d8006 0x294c342878b0d4e)) (q (w 0x254c1ed40159512 0x19441a984ab060e 0x59c0ed815b02ea 0x19644e38015082e) (w 0xc005800d0d8e 0x105c50f401594a6 0xbbc36940178006 0x1a143c586610d8e)))) (q (q (q (w 0x7240058a890002 0x3240e9401b8006 0x2c32781090112 0x2c02280030392) (w 0x6a00fc0030392 0x1a7200ac015002e 0x1a9a00bc65704fa 0x193c23e856101ea)) (q (w 0x1af400dc0030016 0x294c00d40298d0a 0x2a2400686590d7a 0x1f410f80088037) (w 0x2c022847d14a6 0x1c2004c6590d8e 0x10742c9877d007e 0x1ae400b86b5000e))) (q (q (w 0x196400486570d3a 0x2c00d800d0d8e 0x1e3428a89002a 0xa4c2b2801f0d09) (w 0x1c544801501fe 0x34c05581d2800f 0x29cc11640098006 0x2bc08a826f02e2)) (q (w 0x5e00180fa802b 0x47c2bd80dd00a1 0x105c42d818f047a 0x193402b401b8006) (w 0xc0c686a70cc2 0x1c00d8a870016 0x19ca015c00d0d8e 0x34c010843700fe))))))) (q (q (q (q (q (q (w 0x1b3c53b8066805b 0x1a9c3308367005a 0x1b1c54389c70d7a 0x1c005802b001a) (w 0x29dc06982b68057 0xbe460825c805b 0x1a018c3670415 0x14aa004c02b0012)) (q (w 0x95412484c5135e 0x5c414b825103aa 0x86c055811504de 0x3c400380bf001a) (w 0xde00480030056 0xac0788015000d 0x178c0f340158006 0xdc07f801506da))) (q (q (w 0xac078800700b6 0x1b2a003c0090006 0x113421681630e56 0x1a9c50183af04be) (w 0x1df42e6876d07de 0x2636385a30b52 0x19841fa80490d9d 0x5632c86c70d0a)) (q (w 0x76c0ad83230605 0xae001841702ce 0xc1c281c90029 0x49a00ac00d000e) (w 0x111c3b6839b089a 0xc8c0648593006a 0x117416f825d08ce 0xc00e807d043e)))) (q (q (q (w 0xc8c18a40358016 0x1a1400e8a77006a 0x2c32c86c70d4e 0x7240068a53002a) (w 0x560018007070a 0x61c1e9824711c5 0x7e400982070412 0xf9c4b780610826)) (q (w 0xc434286a70cc2 0x1b1c005801514a6 0x1c1c281c9001a 0xec009ca890006) (w 0x72c0a04015800e 0x1fc1628a770ce6 0x4bc049813d004e 0xac00686c7092e))) (q (q (w 0x72400986a714a6 0x19840018007070a 0xd60698908804f 0xde06980550a59) (w 0x4d201cc013000e 0x1b4c007822f0b1e 0x24c004840b1012 0x271c009803914a6)) (q (w 0x54363800b004e 0xc00383850392 0x436340098cc2 0x294c00580090062) (w 0x1c1c281c9004e 0xe140e486a70006 0x40a004c003000e 0x9740d68593138e))))) (q (q (q (q (w 0x87c01a8089000a 0x1b1c018807314ee 0x294c009800b001a 0x1c1c281c9004e) (w 0x72435380090006 0x2a1c0018007070a 0x11dc37887e0800b 0x1a143c5864d0da6)) (q (w 0x71413c8570800f 0xbac3d582e9091a 0x1c04d84770312 0x1a143c586bd07ce) (w 0x12f2003c00b0006 0x108444240098006 0xc1e380090e16 0xc1894009800a))) (q (q (w 0x1b1c04d8048801f 0x942da400f801e 0xc005855d0efa 0x1ac0a740138136) (w 0x67c0ce83ab018a 0x216c0ba86511186 0x59c019815b031e 0x37c08381db10a6)) (q (w 0x140018417002e 0x1c36340158042 0x12e400a80090d4e 0x1a1400786a6800f) (w 0x83410a4007800e 0x1400180bf0013 0x26c0144007800e 0x5c36386a70c2e)))) (q (q (q (w 0x62a007c6850056 0x7420e84330026 0x1b4c1f386c705aa 0x1a9c3a886cf0c2e) (w 0x2c00186850002 0x22000c007001e 0x405f80050006 0x972000c7bb0006)) (q (w 0x21da003c2410f02 0x174c3b681870e9a 0x11fc42f85930192 0x1cc10f827f081a) (w 0x34363809b0202 0x72004c6a70002 0x29dc00686c704fe 0x24000800b0006))) (q (q (w 0xca400840098d4e 0x18543d18a750a1e 0xbc3be82070bca 0x97400387f501ea) (w 0x103424b80030016 0x260048684800f 0x3fc0058351003d 0x1eec34280010012)) (q (w 0xac00b801a8003 0x28c33f40098002 0x902007c0050006 0x52440486490032) (w 0x1af400380890232 0x8435386170ce6 0x87c00280b50016 0x1b1c069800900e6)))))) (q (q (q (q (w 0xd2003c001001e 0x14003800f813e 0x1e0048a770002 0x2600089810009) (w 0x1e0058007022e 0x2a82007c00f0009 0x10400340118242 0x8c2003c001000a)) (q (w 0x1b1a009c005028a 0x26e40068015807a 0x1c00580091012 0x114c42887ec801b) (w 0x1a9c3a886490ce6 0x2401d80370d9e 0x4009800b001a 0x6340168014801b))) (q (q (w 0x1c00080031372 0x2c00680091012 0xe0410f85728027 0x3c01180730266) (w 0x3400488090026 0x36003800b0002 0x26e438280e102d1 0x2ec4048a710c6a)) (q (w 0xb6435380110012 0x14005800d0242 0x1242003c0070002 0x2f4459821b017e) (w 0x7f40ff817d1242 0x54c069828f02b6 0x28408a81d304de 0xc000800701e2)))) (w 0xa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h55 h56 h59 h67 h95 h97 h112 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R Z1180 u95 95) u119 119),(R Z2220 u123 123),Z3816⟩,⟨Z472,(R u60 Z1404 60),(R (R u48 Z2458 48) u64 64),Z3975⟩,⟨Z724,(R u98 Z1736 98),(R u60 Z2969 60),Z724⟩,⟨Z970,(R u98 Z1948 98),Z3540,Z970⟩⟩,⟨⟨Z185,Z1236,Z2258,Z3868⟩,⟨Z544,Z1455,(R (R Z2641 u119 119) u123 123),Z4040⟩,⟨Z777,(R u67 Z1790 67),(R u128 (R u126 Z3215 126) 128),Z777⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),Z3613,(R u82 Z1012 82)⟩⟩,⟨⟨Z315,(R u18 Z1297 18),Z2320,Z3907⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),(R Z2726 u55 55),Z4114⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1837 98),Z3327,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2091,Z3680,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z395,(R Z1367 u59 59),Z2364,(R (R Z3936 u56 56) u120 120)⟩,⟨Z638,(R u63 (R u32 Z1562 32) 63),Z2922,Z638⟩,⟨Z926,(R (R Z1901 u69 69) u97 97),Z3463,Z926⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z3756,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u32 Z1187 32),(R u48 Z2224 48),Z3833⟩,⟨Z512,(R u60 (R u32 Z1412 32) 60),Z2499,Z4017⟩,⟨Z748,Z1751,(R (R Z3015 u114 114) u124 124),Z748⟩,⟨(R u18 Z981 18),Z1965,Z3559,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1248,(R (R Z2275 u112 112) u124 124),Z3882⟩,⟨Z548,Z1466,(R (R Z2646 u119 119) u123 123),Z4047⟩,⟨(R u32 Z783 32),(R u34 Z1800 34),(R u126 Z3222 126),(R u32 Z783 32)⟩,⟨Z1027,Z2044,Z3618,Z1027⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),(R (R Z3914 u56 56) u120 120)⟩,⟨Z618,(R u32 Z1502 32),Z2745,Z4121⟩,⟨Z808,Z1850,Z3337,Z808⟩,⟨(R u18 Z1083 18),(R (R Z2112 u73 73) u97 97),Z3697,(R u18 Z1083 18)⟩⟩,⟨⟨Z402,Z1381,(R Z2377 u112 112),Z3949⟩,⟨Z660,(R u63 Z1572 63),(R Z2935 u59 59),Z660⟩,⟨(R (R Z941 u3 3) u17 17),(R u34 Z1910 34),Z3488,(R (R Z941 u3 3) u17 17)⟩,⟨Z1135,(R u98 Z2161 98),Z3763,Z1135⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1205 u56 56),(R u60 Z2231 60),Z3849⟩,⟨Z519,(R (R Z1442 u96 96) u124 124),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4024⟩,⟨Z752,(R (R Z1770 u3 3) u33 33),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z752⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),Z3575,(R u18 Z985 18)⟩⟩,⟨⟨Z288,Z1265,Z2284,Z3886⟩,⟨(R u67 Z558 67),Z1471,(R (R Z2670 u50 50) u56 56),Z4060⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1811 34),(R u63 Z3246 63),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1039,Z2067,Z3633,Z1039⟩⟩,⟨⟨Z336,(R u82 Z1325 82),(R u48 Z2331 48),Z3922⟩,⟨Z622,Z1532,(R (R Z2752 u119 119) u125 125),Z4153⟩,⟨(R (R Z829 u96 96) u112 112),Z1867,Z3395,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3721,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1391 u123 123),(R u63 (R u48 Z2392 48) 63),Z3956⟩,⟨Z671,(R u32 Z1620 32),Z2948,Z671⟩,⟨(R u67 Z951 67),(R u34 Z1917 34),Z3495,(R u67 Z951 67)⟩,⟨(R Z1154 u55 55),(R Z2195 u59 59),Z3787,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z1232 u96 96) u120 120),(R u60 (R u48 Z2240 48) 60),Z3861⟩,⟨Z528,Z1447,(R (R Z2615 u55 55) u59 59),Z4031⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,(R u63 Z3138 63),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3591,(R u82 Z1007 82)⟩⟩,⟨⟨Z308,(R (R Z1285 u73 73) u81 81),Z2299,Z3900⟩,⟨Z590,Z1481,Z2700,Z4108⟩,⟨(R u48 Z792 48),(R u98 Z1826 98),Z3319,(R u48 Z792 48)⟩,⟨Z1058,Z2080,Z3642,Z1058⟩⟩,⟨⟨Z346,Z1349,(R Z2354 u62 62),Z3929⟩,⟨Z632,(R u126 Z1546 126),(R (R Z2802 u114 114) u120 120),Z632⟩,⟨(R u82 Z910 82),Z1881,Z3437,(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3735,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1395 32),(R u63 Z2399 63),Z3965⟩,⟨Z706,(R (R u32 Z1631 32) u64 64),(R (R Z2961 u123 123) u125 125),Z706⟩,⟨Z961,(R u98 Z1937 98),Z3505,Z961⟩,⟨Z1161,Z2205,Z3794,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3817⟩,⟨Z497,(R u32 Z1406 32),(R (R u48 Z2459 48) u64 64),Z3976⟩,⟨Z726,(R u98 Z1739 98),(R (R Z2990 u50 50) u62 62),Z726⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z3542,(R u18 Z971 18)⟩⟩,⟨⟨Z186,Z1239,(R (R Z2270 u112 112) u124 124),Z3875⟩,⟨Z545,Z1456,(R (R Z2642 u119 119) u123 123),Z4044⟩,⟨Z778,(R u67 Z1791 67),(R u128 (R u126 Z3216 126) 128),Z778⟩,⟨Z1021,(R u48 Z2016 48),Z3614,Z1021⟩⟩,⟨⟨Z316,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3908⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),Z2732,Z4118⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1839 98),Z3328,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1076,Z2093,Z3684,Z1076⟩⟩,⟨⟨Z399,Z1369,(R u126 Z2365 126),Z3940⟩,⟨Z647,(R u63 (R u32 Z1563 32) 63),Z2931,Z647⟩,⟨Z935,(R (R Z1903 u69 69) u97 97),Z3464,Z935⟩,⟨Z1126,(R u98 Z2157 98),Z3758,Z1126⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u32 Z1190 32),(R u48 Z2228 48),Z3835⟩,⟨Z513,(R u60 (R u32 Z1413 32) 60),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4018⟩,⟨Z749,Z1754,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z749⟩,⟨(R u18 Z982 18),(R Z1979 u55 55),Z3560,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1259 u17 17),Z2276,Z3883⟩,⟨(R u67 Z555 67),Z1467,Z2647,Z4053⟩,⟨(R u48 Z784 48),(R u34 Z1802 34),(R u126 (R Z3228 u125 125) 126),(R u48 Z784 48)⟩,⟨Z1032,(R (R Z2058 u112 112) u120 120),Z3619,Z1032⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3915⟩,⟨Z619,(R u32 Z1503 32),(R (R Z2747 u119 119) u125 125),Z4127⟩,⟨Z814,Z1852,Z3339,Z814⟩,⟨(R u18 Z1087 18),(R (R Z2114 u73 73) u97 97),Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨Z403,(R Z1388 u95 95),(R u63 (R u48 Z2385 48) 63),Z3950⟩,⟨(R (R Z665 u69 69) u73 73),(R u63 Z1573 63),(R Z2938 u59 59),(R (R Z665 u69 69) u73 73)⟩,⟨Z948,(R u34 Z1911 34),Z3489,Z948⟩,⟨Z1141,Z2170,Z3764,Z1141⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1211,(R u60 Z2233 60),Z3854⟩,⟨Z522,(R (R Z1443 u96 96) u124 124),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4028⟩,⟨Z755,Z1777,(R u63 Z3135 63),Z755⟩,⟨(R u82 Z997 82),Z1997,Z3578,(R u82 Z997 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1268,Z2286,Z3895⟩,⟨(R Z561 u73 73),Z1473,(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u32 Z789 32),(R u34 Z1813 34),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64),(R u32 Z789 32)⟩,⟨(R Z1044 u17 17),Z2068,Z3635,(R Z1044 u17 17)⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1328 82),(R u48 Z2333 48),Z3923⟩,⟨Z628,(R u126 Z1533 126),(R (R (R Z2779 u50 50) u56 56) u62 62),(R (R Z4154 u56 56) u120 120)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1874 u33 33),Z3397,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3722,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),(R (R Z3957 u56 56) u120 120)⟩,⟨Z690,(R (R u32 Z1628 32) u64 64),Z2958,Z690⟩,⟨Z952,(R u34 Z1922 34),Z3496,Z952⟩,⟨(R Z1155 u55 55),(R Z2196 u59 59),Z3789,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1233 u96 96) u120 120),(R u48 Z2241 48),Z3863⟩,⟨Z531,Z1452,(R (R Z2616 u55 55) u59 59),Z4034⟩,⟨(R (R Z774 u95 95) u111 111),(R u67 Z1781 67),(R u63 Z3139 63),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z3593,(R u82 Z1008 82)⟩⟩,⟨⟨Z309,(R (R Z1286 u73 73) u81 81),Z2300,Z3901⟩,⟨Z607,Z1490,Z2719,Z4109⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1827 98),Z3323,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1064,Z2083,Z3651,Z1064⟩⟩,⟨⟨Z378,(R Z1363 u59 59),(R u126 Z2361 126),Z3930⟩,⟨Z633,(R Z1547 u96 96),Z2912,Z633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,Z3439,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3737,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1399 32),(R u63 Z2401 63),Z3969⟩,⟨Z715,(R u34 Z1723 34),(R (R Z2964 u123 123) u125 125),Z715⟩,⟨(R u67 Z962 67),(R u98 Z1938 98),Z3517,(R u67 Z962 67)⟩,⟨(R Z1176 u95 95),Z2211,Z3800,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1182,(R (R Z2222 u111 111) u123 123),Z3823⟩,⟨Z498,(R u60 (R u32 Z1407 32) 60),(R (R u48 Z2460 48) u64 64),(R (R Z3977 u56 56) u120 120)⟩,⟨Z735,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z2997 126),Z735⟩,⟨(R u18 Z972 18),Z1958,Z3543,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1242,(R (R Z2272 u112 112) u124 124),Z3880⟩,⟨(R u67 Z546 67),Z1457,(R Z2643 u119 119),Z4045⟩,⟨(R u32 Z780 32),(R u67 Z1792 67),(R u128 (R u126 Z3217 126) 128),(R u32 Z780 32)⟩,⟨Z1023,(R u48 Z2020 48),Z3616,Z1023⟩⟩,⟨⟨Z320,(R u18 Z1305 18),(R Z2324 u111 111),Z3912⟩,⟨Z616,Z1500,Z2733,Z4119⟩,⟨Z804,(R u98 Z1840 98),Z3333,Z804⟩,⟨(R u18 Z1077 18),Z2096,Z3686,(R u18 Z1077 18)⟩⟩,⟨⟨Z400,Z1370,(R u126 Z2374 126),Z3943⟩,⟨Z648,(R u63 Z1569 63),(R Z2933 u59 59),Z648⟩,⟨(R (R Z938 u3 3) u17 17),Z1905,Z3465,(R (R Z938 u3 3) u17 17)⟩,⟨Z1129,(R u98 Z2158 98),Z3760,Z1129⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u32 Z1196 32),(R u60 (R u48 Z2229 48) 60),Z3837⟩,⟨Z515,Z1423,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4022⟩,⟨Z750,Z1763,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z750⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z3561,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1260 u17 17),Z2282,Z3884⟩,⟨(R u67 Z556 67),Z1469,(R u60 Z2655 60),Z4054⟩,⟨(R u32 Z785 32),(R u34 Z1803 34),(R u63 Z3239 63),(R u32 Z785 32)⟩,⟨Z1037,(R (R Z2063 u112 112) u120 120),Z3620,Z1037⟩⟩,⟨⟨Z334,(R u82 Z1322 82),Z2329,Z3918⟩,⟨Z620,(R u32 Z1512 32),(R (R Z2748 u119 119) u125 125),Z4128⟩,⟨(R (R Z826 u96 96) u112 112),Z1854,Z3341,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1089 18),(R (R Z2115 u73 73) u97 97),Z3716,(R u18 Z1089 18)⟩⟩,⟨⟨Z404,(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z2388 48) 63),Z3951⟩,⟨(R (R Z666 u69 69) u73 73),(R u32 Z1617 32),Z2946,(R (R Z666 u69 69) u73 73)⟩,⟨(R u67 Z949 67),(R u34 Z1912 34),Z3491,(R u67 Z949 67)⟩,⟨(R Z1151 u55 55),(R Z2191 u59 59),Z3765,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1214,(R u60 (R u48 Z2235 48) 60),Z3858⟩,⟨Z524,(R (R Z1445 u96 96) u124 124),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4029⟩,⟨(R Z771 u95 95),Z1778,(R u63 Z3136 63),(R Z771 u95 95)⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3579,(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1274,Z2295,Z3896⟩,⟨Z565,Z1478,(R (R (R Z2695 u114 114) u120 120) u124 124),Z4103⟩,⟨(R u48 Z790 48),(R u34 Z1814 34),Z3317,(R u48 Z790 48)⟩,⟨Z1051,Z2070,Z3639,Z1051⟩⟩,⟨⟨(R u67 Z344 67),(R u82 Z1329 82),(R u48 Z2342 48),Z3924⟩,⟨Z630,(R u126 Z1535 126),(R u126 Z2787 126),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),Z3424,(R u82 Z906 82)⟩,⟨(R u82 Z1108 82),(R u34 Z2134 34),Z3724,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3963⟩,⟨Z701,(R (R u32 Z1629 32) u64 64),(R (R Z2959 u123 123) u125 125),Z701⟩,⟨(R u67 Z953 67),(R u98 Z1932 98),Z3498,(R u67 Z953 67)⟩,⟨Z1156,Z2198,Z3791,Z1156⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1234 u96 96) u120 120),(R u60 (R u48 Z2242 48) 60),Z3864⟩,⟨(R Z536 u3 3),Z1453,(R (R Z2620 u55 55) u59 59),Z4038⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1782 67),(R u63 Z3140 63),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3594,(R u82 Z1009 82)⟩⟩,⟨⟨Z310,(R u18 Z1290 18),Z2302,Z3902⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),(R Z2721 u55 55),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),Z3324,(R u32 Z794 32)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2088 u33 33),Z3665,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z379,(R Z1364 u59 59),Z2362,Z3934⟩,⟨Z634,(R u63 (R u32 Z1557 32) 63),Z2918,Z634⟩,⟨Z917,Z1892,Z3460,Z917⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3739,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1400 32),(R u63 Z2402 63),Z3970⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2965,Z720⟩,⟨(R u67 Z963 67),(R u98 Z1942 98),Z3536,(R u67 Z963 67)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3803,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u32 Z1184 32),Z2223,Z3830⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1411 32),Z2488,Z3978⟩,⟨Z747,Z1746,(R u126 Z2998 126),Z747⟩,⟨(R u18 Z973 18),Z1962,Z3546,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1247,(R (R Z2274 u112 112) u124 124),Z3881⟩,⟨(R u67 Z547 67),Z1464,(R (R Z2645 u119 119) u123 123),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u48 Z781 48),Z1799,(R u128 (R u126 Z3218 126) 128),(R u48 Z781 48)⟩,⟨Z1025,Z2041,Z3617,Z1025⟩⟩,⟨⟨(R u67 Z331 67),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3913⟩,⟨Z617,(R u32 Z1501 32),Z2736,(R (R Z4120 u56 56) u120 120)⟩,⟨Z805,(R u98 Z1841 98),Z3335,Z805⟩,⟨(R u18 Z1081 18),Z2102,Z3688,(R u18 Z1081 18)⟩⟩,⟨⟨Z401,Z1375,(R u126 Z2375 126),Z3944⟩,⟨Z654,(R u63 Z1571 63),(R Z2934 u59 59),Z654⟩,⟨(R (R Z940 u3 3) u17 17),(R u34 Z1906 34),Z3467,(R (R Z940 u3 3) u17 17)⟩,⟨Z1132,(R u98 Z2160 98),Z3762,Z1132⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u32 Z1199 32),(R u48 Z2230 48),Z3848⟩,⟨Z518,Z1428,Z2525,Z4023⟩,⟨Z751,(R (R Z1769 u3 3) u33 33),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z751⟩,⟨(R u18 Z984 18),(R Z1983 u55 55),Z3572,(R u18 Z984 18)⟩⟩,⟨⟨Z287,Z1262,Z2283,Z3885⟩,⟨Z557,Z1470,(R u60 Z2656 60),Z4055⟩,⟨(R u48 Z786 48),(R u34 Z1810 34),(R u63 Z3240 63),(R u48 Z786 48)⟩,⟨Z1038,Z2064,Z3632,Z1038⟩⟩,⟨⟨Z335,(R u82 Z1323 82),(R u48 Z2330 48),Z3919⟩,⟨Z621,(R u32 Z1514 32),(R (R Z2750 u119 119) u125 125),(R (R Z4129 u56 56) u120 120)⟩,⟨(R (R Z827 u96 96) u112 112),Z1866,Z3359,(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1094 18),Z2117,Z3719,(R u18 Z1094 18)⟩⟩,⟨⟨Z405,(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3955⟩,⟨(R (R Z669 u69 69) u73 73),(R u32 Z1618 32),Z2947,(R (R Z669 u69 69) u73 73)⟩,⟨Z950,(R u34 Z1916 34),Z3493,Z950⟩,⟨(R Z1153 u55 55),(R Z2193 u59 59),Z3774,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1230 u96 96) u120 120),(R u48 Z2236 48),Z3860⟩,⟨Z525,(R (R Z1446 u96 96) u124 124),Z2594,(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z772 u111 111),(R u67 Z1779 67),(R u63 Z3137 63),(R Z772 u111 111)⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3589,(R u82 Z1000 82)⟩⟩,⟨⟨Z302,(R (R Z1282 u73 73) u81 81),Z2297,Z3897⟩,⟨Z588,Z1479,(R (R (R Z2699 u114 114) u120 120) u124 124),Z4104⟩,⟨(R u32 Z791 32),(R u34 Z1815 34),Z3318,(R u32 Z791 32)⟩,⟨Z1053,Z2076,Z3641,Z1053⟩⟩,⟨⟨(R u67 Z345 67),Z1341,(R u48 Z2344 48),Z3928⟩,⟨Z631,(R u126 Z1536 126),(R u126 Z2788 126),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u82 Z907 82),Z1880,Z3434,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),Z3733,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1394,(R u63 Z2398 63),Z3964⟩,⟨Z704,(R (R u32 Z1630 32) u64 64),(R (R Z2960 u123 123) u125 125),Z704⟩,⟨(R u67 Z960 67),(R u98 Z1936 98),Z3500,(R u67 Z960 67)⟩,⟨Z1158,Z2200,Z3792,Z1158⟩⟩⟩,⟨⟨⟨Z184,Z1235,Z2253,Z3866⟩,⟨(R u67 Z543 67),Z1454,Z2636,Z4039⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,(R u128 (R u126 Z3214 126) 128),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2011,Z3596,(R u82 Z1011 82)⟩⟩,⟨⟨Z314,(R u18 Z1293 18),Z2309,Z3906⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),(R Z2722 u55 55),Z4111⟩,⟨(R u48 Z795 48),(R u98 Z1836 98),Z3325,(R u48 Z795 48)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2089 u33 33),Z3670,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z388,(R Z1366 u59 59),(R u126 Z2363 126),Z3935⟩,⟨Z637,(R u63 (R u32 Z1560 32) 63),Z2919,Z637⟩,⟨Z922,(R (R Z1900 u69 69) u97 97),Z3462,Z922⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3745,(R u82 Z1119 82)⟩⟩,⟨⟨Z471,(R u60 (R u32 Z1401 32) 60),(R (R u48 Z2456 48) u64 64),Z3971⟩,⟨Z723,(R u98 Z1735 98),(R u60 Z2968 60),Z723⟩,⟨(R Z965 u81 81),(R u98 Z1943 98),Z3539,(R Z965 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3806,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
