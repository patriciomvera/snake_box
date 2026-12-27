import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 90119) (lf 101167352135846) (lf 130307900137643) (lf 133051108442136)) (node (lf 114910844559501) (lf 581699) (lf 136904835801273) (lf 12214452278)) (node (lf 51131384569883) (lf 1504246261309030414) (lf 3260709) (lf 16912449632)) (node (lf 10994736873683535806474) (lf 1728667) (lf 3457383) (lf 10994736873683535806474))) (node (node (lf 11208302727) (lf 16711622839) (lf 138554573168844) (lf 131951865233436)) (node (lf 14161436819) (lf 98531217821732469624815622) (lf 8389500989) (lf 126456320278586)) (node (lf 18144022470681) (lf 1728595) (lf 3359035) (lf 138554572243056)) (node (lf 96768768688294) (lf 139103053652125) (lf 3309941) (lf 96768768688294))) (node (node (lf 1812062219) (lf 103366643826858) (lf 64329148424243) (lf 16241279006)) (node (lf 47830836371463) (lf 13490512009) (lf 3227907) (lf 138551351017536)) (node (lf 53330676293657) (lf 7852433429) (lf 3162439) (lf 53330676293657)) (node (lf 1466419) (lf 1892455) (lf 85771570872336) (lf 1466419))) (node (node (lf 1171471) (lf 12953559197) (lf 136905641320661) (lf 12483674170)) (node (lf 17044376608779) (lf 7315529805) (lf 3375385) (lf 16241279054)) (node (lf 10846928731713944436742) (lf 66526963769431) (lf 3490135) (lf 10846928731713944436742)) (node (lf 1548473) (lf 66528037642281) (lf 136349106503696) (lf 1548473)))) (node (node (node (lf 1204359) (lf 1515577) (lf 129207784521898) (lf 10469269532)) (node (lf 7674638256168252850316) (lf 696393) (lf 136904768684216) (lf 126456051843126)) (node (lf 121506840682651) (lf 62127843434573) (lf 3211559) (lf 16912449637)) (node (lf 129205167022219) (lf 68725987057749) (lf 3342697) (lf 129205167022219))) (node (node (lf 13355835527) (lf 12953526425) (lf 1657386792527921200) (lf 286750)) (node (lf 10537345173) (lf 1646665) (lf 68726792364093) (lf 136351925076026)) (node (lf 18144022437905) (lf 12470512450370236071954) (lf 3408193) (lf 18144022437905)) (node (lf 96218677297294) (lf 1585320401323032608) (lf 3424633) (lf 96218677297294))) (node (node (lf 80396297311661228071944203) (lf 1548349) (lf 134706483716275) (lf 12214255651)) (node (lf 83573018345606) (lf 14564270217) (lf 3350935) (lf 15435874371)) (node (lf 106113677893777) (lf 14832836821) (lf 3391821) (lf 106113677893777)) (node (lf 12550856883) (lf 1612345848116068390) (lf 100065222246416) (lf 12550856883))) (node (node (lf 43432789794827) (lf 1581121) (lf 16443662549) (lf 1425494)) (node (lf 10404224881745549475850) (lf 14027432139) (lf 3277083) (lf 827478)) (node (lf 127005338427527) (lf 66526963769417) (lf 3375457) (lf 127005338427527)) (node (lf 1098981675520901268) (lf 136905372803303) (lf 10200834072) (lf 1098981675520901268)))) (node (node (node (lf 1006706695) (lf 31339772715033) (lf 62129722466349) (lf 105563585773596)) (node (lf 3422773267) (lf 1745097) (lf 942187) (lf 136351656640566)) (node (lf 8117414157133615939724) (lf 62127843434513) (lf 3277107) (lf 136354877866086)) (node (lf 3020251149) (lf 68725987057693) (lf 3408241) (lf 3020251149))) (node (node (lf 9740205152083120300038) (lf 1531963) (lf 132507057856689) (lf 12885426206)) (node (lf 47830433718291) (lf 5973352521) (lf 139104127525053) (lf 12885606464)) (node (lf 53328528793617) (lf 1744981) (lf 3522881) (lf 53328528793617)) (node (lf 35737416572945) (lf 133606435250403) (lf 3187075) (lf 35737416572945))) (node (node (lf 13624270987) (lf 35738221912093) (lf 134156727894194) (lf 704547)) (node (lf 88520954929301) (lf 12175328511995280900106) (lf 3547567) (lf 16643981379)) (node (lf 319523) (lf 48934106488855) (lf 3490127) (lf 319523)) (node (lf 16308920467) (lf 127558852821190) (lf 9664315408) (lf 16308920467))) (node (node (lf 96216999387271) (lf 1441187618644951072) (lf 2039929) (lf 15704899690)) (node (lf 10537361547) (lf 15906513101) (lf 3408159) (lf 16241279062)) (node (lf 126456052375686) (lf 119311240331416) (lf 3490145) (lf 126456052375686)) (node (lf 1396146674501828646) (lf 136355549880550) (lf 105563317338136) (lf 1396146674501828646)))) (node (node (node (lf 2617368583) (lf 66524816023593) (lf 139104127639757) (lf 10469769244)) (node (lf 10403111059) (lf 47834058006599) (lf 2072701) (lf 12482887738)) (node (lf 1288047087694594070) (lf 53331750363153) (lf 3424567) (lf 136355146301546)) (node (lf 97318524510375) (lf 16980353229) (lf 3539313) (lf 97318524510375))) (node (node (lf 1138699) (lf 3959840795) (lf 132506722107568) (lf 786462)) (node (lf 47832447000599) (lf 7047028745) (lf 139104060407996) (lf 128655746220096)) (node (lf 35736342732817) (lf 7852466261) (lf 3227973) (lf 35736342732817)) (node (lf 132504104607919) (lf 827491) (lf 3391869) (lf 132504104607919))) (node (node (lf 42334217674763) (lf 139101174472891) (lf 68727597867123) (lf 16241279011)) (node (lf 7969822190145161576596) (lf 1679437) (lf 3293455) (lf 827470)) (node (lf 1315106069726691362) (lf 1540278906820018198) (lf 3342675) (lf 1315106069726691362)) (node (lf 1515699) (lf 1908841) (lf 126453501706256) (lf 1515699))) (node (node (lf 44531361898509) (lf 106115490054320) (lf 1693419988130267192) (lf 16912859260)) (node (lf 837755303000948874) (lf 43435743043599) (lf 3522847) (lf 15704342624)) (node (lf 3825606697) (lf 14832787659) (lf 3309923) (lf 3825606697)) (node (lf 101717107957927) (lf 1925227) (lf 10201333784) (lf 101717107957927))))) (node (node (node (node (lf 155655) (lf 101167352135830) (lf 129758144512202) (lf 136349643374616)) (node (lf 97317584773257) (lf 614467) (lf 136905574121688) (lf 12214517814)) (node (lf 85835946946058649289785356) (lf 1504245711217672206) (lf 3309861) (lf 15435874405)) (node (lf 102816082649227) (lf 1663131) (lf 3506535) (lf 102816082649227))) (node (node (lf 13355786375) (lf 106115288719513) (lf 1974385) (lf 133051376877596)) (node (lf 46731190542357) (lf 127007083520135) (lf 8389369917) (lf 128655343566906)) (node (lf 18144022470673) (lf 63227757764691) (lf 3391803) (lf 136355683172466)) (node (lf 792729753094504590) (lf 1135028616360984732) (lf 3342709) (lf 792729753094504590))) (node (node (lf 2885804043) (lf 103366643826842) (lf 7718199347) (lf 16643981342)) (node (lf 47832447049751) (lf 14564335817) (lf 3260675) (lf 639043)) (node (lf 53330676293649) (lf 14564368595) (lf 3162443) (lf 53330676293649)) (node (lf 32439284424723) (lf 57731273252903) (lf 9663922192) (lf 32439284424723))) (node (node (lf 17043571204107) (lf 16980123837) (lf 16712114419) (lf 12886327360)) (node (lf 32437673631771) (lf 7315628109) (lf 3490073) (lf 16643981390)) (node (lf 10847144904496058220550) (lf 53332287348761) (lf 3539287) (lf 10847144904496058220550)) (node (lf 2007225) (lf 108807456308923179341512744) (lf 138548129792016) (lf 2007225)))) (node (node (node (lf 1204363) (lf 35737953558569) (lf 1941613) (lf 11678220316)) (node (lf 1812111379) (lf 696397) (lf 1024115) (lf 128655075131446)) (node (lf 121506840682645) (lf 53331750412361) (lf 3309863) (lf 128658296356966)) (node (lf 102266259726474) (lf 53332555767837) (lf 3244397) (lf 102266259726474))) (node (node (lf 11208417415) (lf 16711688377) (lf 1657386792527724592) (lf 1425438)) (node (lf 117108525703317) (lf 5436416071) (lf 14020088509751603462204) (lf 138550948364346)) (node (lf 35736342749209) (lf 16309199059) (lf 3440961) (lf 35736342749209)) (node (lf 1450033) (lf 1585320401054597152) (lf 3449251) (lf 1450033))) (node (node (lf 11476770955) (lf 35738222026797) (lf 134706483585203) (lf 12482723875)) (node (lf 1253401) (lf 8560262142083443769480) (lf 3449251) (lf 15704342595)) (node (lf 106113677861009) (lf 16443449557) (lf 3359055) (lf 106113677861009)) (node (lf 12282388627) (lf 1612345298024710182) (lf 102264245534736) (lf 12282388627))) (node (node (lf 43432789794823) (lf 35738222010417) (lf 139104933028053) (lf 1425504)) (node (lf 102814874558611) (lf 14832738507) (lf 3326235) (lf 15435874390)) (node (lf 127005875298439) (lf 66526963769369) (lf 3408225) (lf 127005875298439)) (node (lf 1499191) (lf 132506789404873) (lf 11678187544) (lf 1499191)))) (node (node (node (lf 2617319431) (lf 66524279136297) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 5570256915) (lf 1745101) (lf 942139) (lf 138550679928886)) (node (lf 8117414155484147122316) (lf 62128917192781) (lf 3309875) (lf 138553901154406)) (node (lf 4094042157) (lf 12839492372788570325020) (lf 3457393) (lf 4094042157))) (node (node (lf 110511187370119) (lf 4094124083) (lf 132506990739664) (lf 548894)) (node (lf 17044108140551) (lf 7047094345) (lf 139104597410012) (lf 12885688384)) (node (lf 53330676293663) (lf 6241820755) (lf 3547567) (lf 53330676293663)) (node (lf 62126769446953) (lf 15705358563) (lf 3219847) (lf 62126769446953))) (node (node (lf 11476885643) (lf 68723839311901) (lf 134156727763122) (lf 15435874339)) (node (lf 119307817394327) (lf 15772262603) (lf 3383707) (lf 16912449603)) (node (lf 352291) (lf 1540279456911474758) (lf 3539279) (lf 352291)) (node (lf 102816619585683) (lf 127558852821158) (lf 9664380944) (lf 102816619585683))) (node (node (lf 79174434898054) (lf 106115557171377) (lf 66528306077753) (lf 16107552880)) (node (lf 12550643867) (lf 15906611405) (lf 3440927) (lf 16643981398)) (node (lf 3288670247) (lf 1810643) (lf 3514795) (lf 3288670247)) (node (lf 1396146674501828630) (lf 131957033582792) (lf 10201096216) (lf 1396146674501828630)))) (node (node (node (lf 4764852231) (lf 66524816023577) (lf 139104396091597) (lf 10469810204)) (node (lf 12013723795) (lf 56630151028807) (lf 8389566557) (lf 12482953274)) (node (lf 1288047087694594062) (lf 62128917192721) (lf 3473719) (lf 138554169589866)) (node (lf 97318524510351) (lf 14832738461) (lf 3359091) (lf 97318524510351))) (node (node (lf 1006739467) (lf 11584825526706189451290) (lf 1990771) (lf 15435874334)) (node (lf 30238650327059) (lf 14027399367) (lf 1139544861982818492) (lf 131954281152576)) (node (lf 53328528777233) (lf 5973385237) (lf 3260741) (lf 53328528777233)) (node (lf 132503030849681) (lf 860261) (lf 3416479) (lf 132503030849681))) (node (node (lf 42334217805837) (lf 12685107357) (lf 68727597867093) (lf 16643981347)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 3457297) (lf 15435874382)) (node (lf 1368103) (lf 1777753) (lf 3359063) (lf 1368103)) (node (lf 1548467) (lf 66528037642343) (lf 128652524994576) (lf 1548467))) (node (node (lf 26940249612303) (lf 106115490054304) (lf 1693419988130136120) (lf 102266795671606)) (node (lf 1286173) (lf 1504246261309063238) (lf 3178789) (lf 16107044960)) (node (lf 3288670217) (lf 14832787611) (lf 3342691) (lf 3288670217)) (node (lf 101717107859607) (lf 7181459531) (lf 126454038577176) (lf 101717107859607))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352037526) (lf 129758144512170) (lf 138548666662936)) (node (lf 6493974569610265067656) (lf 680003) (lf 136905574121656) (lf 12214599734)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3326245) (lf 15704342629)) (node (lf 129205167055019) (lf 120960373571738) (lf 3211625) (lf 129205167055019))) (node (node (lf 10134610055) (lf 136902151184567) (lf 62129454063665) (lf 136349911810076)) (node (lf 1243039678253408274) (lf 13423403142) (lf 68727329366109) (lf 131953878499386)) (node (lf 35736342749213) (lf 47834460741651) (lf 3350935) (lf 138554706460786)) (node (lf 96768768688270) (lf 1585320401323098192) (lf 3252619) (lf 96768768688270))) (node (node (lf 5033287691) (lf 103366643761306) (lf 13651113095330339110962) (lf 16912449566)) (node (lf 100615582834835) (lf 15638077641) (lf 3293443) (lf 704579)) (node (lf 88521223381137) (lf 14832804051) (lf 3293515) (lf 88521223381137)) (node (lf 63225878470707) (lf 1612345848116297798) (lf 9663963152) (lf 63225878470707))) (node (node (lf 17043571204103) (lf 139101174472861) (lf 139104664576213) (lf 1425475)) (node (lf 32437673615379) (lf 6241755149) (lf 3522841) (lf 16912449614)) (node (lf 100617059360903) (lf 66526426882073) (lf 3244381) (lf 100617059360903)) (node (lf 1548437) (lf 108807751456828358694338600) (lf 85772107743256) (lf 1548437)))) (node (node (node (lf 9799024774) (lf 35737953558553) (lf 68727060930637) (lf 100066027552796)) (node (lf 3422724115) (lf 11953940565911115726914) (lf 1024107) (lf 131953610063926)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 3326247) (lf 131956831289446)) (node (lf 128654538793098) (lf 68725987057741) (lf 3285391) (lf 128654538793098))) (node (node (lf 13355901063) (lf 16711622809) (lf 1657386792259289136) (lf 12214255646)) (node (lf 1237015) (lf 7047028807) (lf 139104664527069) (lf 12885450816)) (node (lf 53328528793625) (lf 16309182611) (lf 3473729) (lf 53328528793625)) (node (lf 35737416605713) (lf 1859683) (lf 3506553) (lf 35737416605713))) (node (node (lf 10403045515) (lf 35738222026781) (lf 133605898215603) (lf 12885426211)) (node (lf 84628054252200188107210772) (lf 1663051) (lf 3482023) (lf 16107044931)) (node (lf 88521156264080) (lf 16443482325) (lf 3440975) (lf 88521156264080)) (node (lf 16308953267) (lf 128108608643239) (lf 105562780467216) (lf 16308953267))) (node (node (lf 9961376916589078724614) (lf 1441187618913452064) (lf 16980582645) (lf 1425509)) (node (lf 10537361555) (lf 15906480331) (lf 3391773) (lf 15704342614)) (node (lf 100067236438150) (lf 136903762026649) (lf 3440993) (lf 100067236438150)) (node (lf 31339772796951) (lf 136904835915977) (lf 100065759117336) (lf 31339772796951)))) (node (node (node (lf 4764803079) (lf 66524279136281) (lf 139104396091627) (lf 10469621788)) (node (lf 5570453523) (lf 14228750536) (lf 876603) (lf 105565599039546)) (node (lf 17044242358287) (lf 53331750395921) (lf 3326259) (lf 131957099724906)) (node (lf 7315267629) (lf 16980353237) (lf 3482023) (lf 7315267629))) (node (node (lf 110511187435657) (lf 4094124075) (lf 132506990739632) (lf 639006)) (node (lf 30238650343447) (lf 5436416009) (lf 139104597409980) (lf 12885729344)) (node (lf 18143888220177) (lf 7852433491) (lf 3178821) (lf 18143888220177)) (node (lf 62126769446929) (lf 16242229475) (lf 3309947) (lf 62126769446929))) (node (node (lf 13624500363) (lf 12953559227) (lf 133605831098546) (lf 15704342563)) (node (lf 6789122479188201341064) (lf 15772246155) (lf 3326217) (lf 704590)) (node (lf 417827) (lf 1540279456911474710) (lf 3162451) (lf 417827)) (node (lf 133603213631667) (lf 127558852591782) (lf 9664462864) (lf 133603213631667))) (node (node (lf 95667109314694) (lf 106115557105825) (lf 66527500640313) (lf 16241770610)) (node (lf 12550627475) (lf 15906480269) (lf 3473695) (lf 16912449622)) (node (lf 3825541159) (lf 1810635) (lf 3539297) (lf 3825541159)) (node (lf 1396146674501730326) (lf 136355080093896) (lf 10201186328) (lf 1396146674501730326)))) (node (node (node (lf 4765048839) (lf 12953526455) (lf 131957302051020) (lf 126454307012636)) (node (lf 14161207443) (lf 56630687948871) (lf 8389566525) (lf 12483035194)) (node (lf 1288047087694561294) (lf 132505178579089) (lf 3506487) (lf 133057014022256)) (node (lf 97318524477583) (lf 16980353181) (lf 3178869) (lf 97318524477583))) (node (node (lf 1812045835) (lf 103916399648923) (lf 7852679251) (lf 15704342558)) (node (lf 47830836371475) (lf 14564270279) (lf 3162371) (lf 133053792796736)) (node (lf 53330676293661) (lf 7852499029) (lf 3293509) (lf 53330676293661)) (node (lf 132504104607889) (lf 893029) (lf 3383707) (lf 132504104607889))) (node (node (lf 86321394720907) (lf 16980091067) (lf 13724936101522781798484) (lf 16912449571)) (node (lf 1269787) (lf 7315497035) (lf 3178773) (lf 15704342606)) (node (lf 56628540153895) (lf 53332287348821) (lf 3424599) (lf 56628540153895)) (node (lf 1466517) (lf 62129454243913) (lf 131951059927056) (lf 1466517))) (node (node (lf 82209907429036952849072140) (lf 106115489988768) (lf 1693419987324829752) (lf 105565330604086)) (node (lf 33537051025429) (lf 12322785372643846045710) (lf 3195173) (lf 16241279072)) (node (lf 7046897705) (lf 14832722075) (lf 3359079) (lf 7046897705)) (node (lf 100617327796375) (lf 130307900334283) (lf 128653061865496) (lf 100617327796375))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 129758144315562) (lf 10469228572)) (node (lf 7674566190327676371080) (lf 811075) (lf 136905573990584) (lf 12214640694)) (node (lf 85837127663781805736280076) (lf 53331750412365) (lf 3162407) (lf 16241279077)) (node (lf 129204361715851) (lf 1810525) (lf 3309929) (lf 129204361715851))) (node (node (lf 11208351879) (lf 136901614297241) (lf 1657386792527921232) (lf 138548935098396)) (node (lf 86321931657363) (lf 15436669062) (lf 68727329235005) (lf 133053390143546)) (node (lf 53328528793629) (lf 63227757748243) (lf 3375425) (lf 138555109113976)) (node (lf 96768768655502) (lf 1585320401323098144) (lf 3375481) (lf 96768768655502))) (node (node (lf 5033385995) (lf 102816283967642) (lf 134706483716307) (lf 1425443)) (node (lf 100615582834823) (lf 15638143177) (lf 3326211) (lf 786499)) (node (lf 106113677893785) (lf 16443416787) (lf 3342667) (lf 106113677893785)) (node (lf 11289920815357025861650) (lf 1612345848116297766) (lf 11678122000) (lf 11289920815357025861650))) (node (node (lf 43432789811215) (lf 16980091037) (lf 16980549875) (lf 1425486)) (node (lf 32437673615371) (lf 100344827939109294114947084) (lf 3244315) (lf 786518)) (node (lf 127005875364007) (lf 66526963769429) (lf 3318163) (lf 127005875364007)) (node (lf 2007229) (lf 108807751488355205353373736) (lf 10200793112) (lf 2007229)))) (node (node (node (lf 1105927) (lf 66524816023607) (lf 68727060930605) (lf 102265050841116)) (node (lf 5570224147) (lf 1679561) (lf 1024059) (lf 133053121708086)) (node (lf 8117414157133615939732) (lf 53331750412305) (lf 3309867) (lf 133056342933606)) (node (lf 128655344099466) (lf 53332555702301) (lf 3375473) (lf 128655344099466))) (node (node (lf 13356032135) (lf 136902151184537) (lf 132507057856721) (lf 12482723870)) (node (lf 17044108140563) (lf 4899528713) (lf 139104664395965) (lf 12885540928)) (node (lf 35736342749201) (lf 133055135768722) (lf 3506497) (lf 35736342749201)) (node (lf 62126769446957) (lf 106994141370980030466244642) (lf 3539321) (lf 62126769446957))) (node (node (lf 11476787339) (lf 68723839311931) (lf 134156727894226) (lf 639011)) (node (lf 84628054252200188107210760) (lf 43435877294091) (lf 3514795) (lf 16241279043)) (node (lf 105563922071696) (lf 48934106587159) (lf 3457359) (lf 105563922071696)) (node (lf 16308986035) (lf 127008828350631) (lf 9664225296) (lf 16308986035))) (node (node (lf 96216999387275) (lf 1441187618913386528) (lf 16980549845) (lf 15436464230)) (node (lf 102814874558603) (lf 14832771277) (lf 3359007) (lf 16107044950)) (node (lf 126455515504774) (lf 136903761928345) (lf 3473761) (lf 126455515504774)) (node (lf 30239992635415) (lf 136905372803273) (lf 102264782405656) (lf 30239992635415)))) (node (node (node (lf 1543626759) (lf 35737953443865) (lf 132507057873101) (lf 10469687324)) (node (lf 10134659219) (lf 1630279) (lf 1702428836518248506) (lf 12482797626)) (node (lf 10551681742394114621454) (lf 62128917192777) (lf 3359031) (lf 133056611369066)) (node (lf 7315234829) (lf 14832803997) (lf 3506545) (lf 7315234829))) (node (node (lf 109960827576454) (lf 4094124059) (lf 132506990543024) (lf 704542)) (node (lf 47830836387863) (lf 7047159881) (lf 139104597278908) (lf 126456722931776)) (node (lf 53328528777241) (lf 6241853525) (lf 3195205) (lf 53328528777241)) (node (lf 106114751783057) (lf 16242262243) (lf 3342715) (lf 106114751783057))) (node (node (lf 7453250302387237781643) (lf 106115557187741) (lf 2007157) (lf 16107044899)) (node (lf 7969714099905612644488) (lf 128656552321162) (lf 3391755) (lf 786510)) (node (lf 811043) (lf 1540279456911376406) (lf 3277139) (lf 811043)) (node (lf 133603213598867) (lf 127008761233574) (lf 9664503824) (lf 133603213598867))) (node (node (lf 1187857) (lf 106115288670369) (lf 1693419988130267224) (lf 16644423800)) (node (lf 12550627467) (lf 44535523106831) (lf 3490079) (lf 15435874400)) (node (lf 7046766631) (lf 1810587) (lf 3162467) (lf 7046766631)) (node (lf 1396146124410372118) (lf 136355549880520) (lf 10201251864) (lf 1396146124410372118)))) (node (node (node (lf 9597689991) (lf 12416639129) (lf 138554371817676) (lf 128653330300956)) (node (lf 12013756563) (lf 47834057990151) (lf 8389501021) (lf 12483076154)) (node (lf 1318945) (lf 132505178546321) (lf 3522871) (lf 136355548954736)) (node (lf 96218744414351) (lf 139103053717661) (lf 3277173) (lf 96218744414351))) (node (node (lf 2885787659) (lf 102816351084699) (lf 7852679219) (lf 16107044894)) (node (lf 30238650327047) (lf 15638012103) (lf 3187075) (lf 136352327729216)) (node (lf 53328528744465) (lf 6241820693) (lf 3342661) (lf 53328528744465)) (node (lf 131954281685136) (lf 958565) (lf 83572547584016) (lf 131954281685136))) (node (node (lf 112159850864778) (lf 139100906021021) (lf 139104933028083) (lf 12215238710)) (node (lf 17044376608787) (lf 6241787981) (lf 3326229) (lf 16107044942)) (node (lf 56628540137479) (lf 53332287348809) (lf 3473751) (lf 56628540137479)) (node (lf 2007219) (lf 66527500754985) (lf 133050571571216) (lf 2007219))) (node (node (lf 97316510998665) (lf 106115221553312) (lf 136905641238745) (lf 12214362166)) (node (lf 51129237069845) (lf 1504246261309063182) (lf 3227941) (lf 16643981408)) (node (lf 1400875) (lf 1728715) (lf 3424615) (lf 1400875)) (node (lf 828762948696850582) (lf 130307900334251) (lf 131951596797976) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa52394c30d05f5 0x16f42be472b8586 0x13be2de84ee8e5b 0x1cc608c872f8a4e) (w 0x1cce37b83db0dfd 0x14c239ac72f04dd 0x1cde138853189a2 0x13dc13884cf0a5d)) (q (w 0x1cee06e82428e73 0x14ac39ec5ab0b51 0x1d061d883d08e7f 0x16a43a1c5ab0ad9) (w 0x11ec3a2c3ab0b53 0x1d2609983aa8e8f 0x15a23a5c3db08ed 0x16f42d3474d89de))) (q (q (w 0x1d462de85688e9f 0x1d2c1e2872d0b4d 0x16f4290475387b6 0x18fc18d85c28a43) (w 0x1d5e26685808eab 0x163a3a7c74f0a2d 0x134427c47598b7a 0x13e62d2858a89a3)) (q (w 0x13fe0ac841309fe 0xa3420984f90a71 0x13e60c281a88827 0x162e06381650409) (w 0x9123adc4470805 0x934310475d81ba 0x18ac0c2862e8ebf 0x4cc09785d48ec3)))) (q (q (q (w 0xeac23a842c8ec7 0x149c2b4858f04e2 0x75e0eb800c88eb 0x15f23b2c20f03e1) (w 0x1cea3acc4270eb2 0x2d408e473b8492 0x10542194767825a 0x44613281108ed3)) (q (w 0x100a3b5c45f08a5 0x1cbc08e476d882a 0xfbc241476f84de 0x1dce2b985708ee3) (w 0x1dde1d487758a5e 0x15423bcc5950a9d 0x132c28c45518ae6 0x14663a683a88997))) (q (q (w 0x1dee07680f10019 0x9ba291c5bb0a45 0x59c0d047778eee 0x1dfe2de85168efb) (w 0x149a3c0c73f08f5 0x133c28e47838efe 0x1e1e2d5855c8f0b 0x1e2e1ab878989e6)) (q (w 0x169c3c6c5bd0ab5 0x1e4626584f28f1f 0x1e4e27b878503ed 0x1bca3cac7870a99) (w 0x1e5e3588683041e 0xa523ccc167040d 0xd84348479b8732 0x15a23cec6850d06))))) (q (q (q (q (w 0x16ec2dc479f8f1a 0x133e26784f68b73 0x1a14359820f0dfd 0x1e8612a869a89ef) (w 0xa3208bc78b022d 0x132428247a38a6a 0x1340d444c982b2 0x1e9622f84868a0b)) (q (w 0x1e9e12180530481 0x101a3d4c77504dd 0x6e413c47ab830a 0x1ebe22f84508f5b) (w 0x15a42a5c5bd0a95 0x1c823d9c3010f63 0x120a3dac71307d2 0x1de427a47b788be))) (q (q (w 0x1bbc1f486ea8f73 0x1ef63ab855e8f77 0x4723dfc1db0401 0x59c3df47c18f16) (w 0x1f0e0b383d48f7f 0x1a9a3e2c1670351 0x9123e3c623049a 0x692282c1830a0a)) (q (w 0xb141fa47c98306 0x18723e5c437086a 0x1876350863b01c6 0x1f3606281d30405) (w 0x1f3e16182c70871 0x19da3e8c4cd0b25 0x2123e9c66906c2 0x166a042c04b009e)))) (q (q (q (w 0x704120459b8b7a 0x7640f082428fab 0x1f662d884bc8faf 0x1f6e0ac800509f6) (w 0x11ea3eec3d908f1 0xb2401b47df86d6 0x12fc25e80048fc3 0x134c28b81f2897b)) (q (w 0x7d43a7847c897f 0x1d3e0c781a889a7 0x1f8e106820f0c05 0x1f9632f820f0cc5) (w 0x100a3f3c21508f5 0x8543ef47e9875a 0x1fa63f483c48fbf 0x1fae02780510811))) (q (q (w 0x10123f6c3db08f9 0x133429647ef882a 0x1fc622b84b2899b 0x164a3f9c1850349) (w 0x92425b44cd899a 0x1054259459388ae 0x1fde10786308feb 0x7ca3cdc3950f35)) (q (w 0x1fee13687f98f06 0x1ff625c81e70965 0x15523ffc3eb0865 0x200629a85558b62) (w 0x150a401c3d90789 0xf6423e45438b62 0x201e12c84b6900b 0x1afa404c1ab0855)))))) (q (q (q (q (q (w 0x16ac2bf480b842a 0xfd61fa84328aff 0x120a406c36508f5 0x61c0d4480f87e6) (w 0x204e26581f29023 0x205613f81e104f9 0xa3400287d90a69 0x205e0ea82068fb3)) (q (w 0x91a40cc3d90909 0xd2c259481b83aa 0x207e15e82a4903b 0xeaa3d4c7a9074d) (w 0x15cc2cb48218636 0xd361a6844e9047 0x9c2412c363074d 0x19dc3f281f30f06))) (q (q (w 0xd523c1c65f0cc6 0x1072413c1190f12 0x12cc22782ed07fa 0x20ae3a683a69053) (w 0x1152416c0b70231 0x72c101482f83aa 0xb1415d83d49063 0x7cc3c8811c9067)) (q (w 0x20de0f08486906b 0x9b241cc25304d9 0x115c23b47818f02 0x20ee1e8844f07b2) (w 0xd5c41ec79f0755 0x21060a3827a907f 0x11f40d583d90871 0x902421c21b04e2)))) (q (q (q (w 0xeaa422c1df03ce 0x211e08d874d8e9a 0x462424c067061e 0x1d1423e484b81c6) (w 0x1e2a3a2c3db06d6 0x213641680b706c6 0x213e2df81230bc9 0x1142411c8230ae1)) (q (w 0xc5c213485183aa 0xb5420443dd87ba 0x2156234844e90a7 0x98c21048578762) (w 0x216613d827f037a 0x216e1d587b105f5 0x7cc3c2c7850ac1 0x217e3dc811c90bb))) (q (q (w 0x7ca430c2490489 0x1e440f948638382 0x121a432c1190f23 0x8240f9486783b2) (w 0x160c1e283d9090a 0xd5c2b085730a3a 0x21ae0e0865f10d3 0x21ac1b680b90bd5)) (q (w 0x219c1ad8669053a 0x11842278453075a 0xe9a435c66f0cbe 0xd5c093855d0e86) (w 0xa743e980c30c16 0x19ac3158387072e 0x199c43583850cd2 0x1d0e32f88570cde))))) (q (q (q (q (w 0x21b61aa87890239 0x109a3a6c74d0231 0x2e4434486f861a 0x219c1ad836d0bd6) (w 0x19bc23084530382 0x1e2c08c48698cbe 0x18ac439c0c310e3 0x4b4315487581ba)) (q (w 0x49c3bd860a90ef 0x1f4c43a88798c56 0xa74434866b0cd2 0x10241d6865f0cd2) (w 0x19bc333874300a6 0x17402b474390ae 0x21d60c4881a90d3 0x19e243dc30b0755))) (q (q (w 0xe141ca887d891e 0x49c305487f8cc2 0x1d0c43a887e9103 0x21dc426862a9107) (w 0x219c1b6866b0bd6 0xa7406e846108a6 0x58243bc8570cde 0x160c1e583c502ee)) (q (w 0xca41a985610ae6 0x159c292850b0ab2 0x2f400284c5098e 0x21c432386650182) (w 0xa7406e80390c56 0x19ac3e986690cce 0xeb40f583310876 0x215c33780530812)))) (q (q (q (w 0xe443c866a8073 0x19a4441866710ee 0x4b42f540398e86 0x21de089860a8e87) (w 0x91a01cc2d50071 0x21fc0eb845507fe 0x21fe247866090f3 0x114c232867901ea)) (q (w 0xe40068879013e 0x11540eb887e90f3 0xff422784650cf2 0x216201cc03910f2) (w 0x5042e38663044a 0x2132112c11f027e 0x8941c2862b01ba 0x19a4333829d0cd6))) (q (q (w 0xd242f5866710d6 0x1184229886706da 0x114a112c66f0526 0xa3242cc1d508d2) (w 0x119443e453f8a7e 0x21e60e6845290d7 0x197c42c866110d6 0x3cc440811890b3)) (q (w 0x22041d3486b81ba 0x210243ec387072e 0x198c33c822904ca 0x4b4099848f0bd6) (w 0x21ac08c866101f2 0x13cc43e838501ba 0x15742de85ab0ad2 0x18ac06183570ab6))))))) (q (q (q (q (q (q (w 0x2400387d310b2 0x19ac3338669053a 0xe63378039044a 0x215c01c83fd10a9) (w 0x3e63a885168073 0xc34112c7590789 0x15cc2b0451787b6 0x1d66114827e8ea3)) (q (w 0x215e2ba85311071 0x157a28fc5330a3d 0xe9242cc3570b2a 0x1d7243ec4271046) (w 0x8fc0c5475d8492 0x221628f81f69107 0x47c0d580890b8d 0x81203dc06100f6))) (q (q (w 0x5ba443c02f005a 0x21642c0416f8056 0x8040b7820290b3 0x1024029888282df) (w 0x3cc305488388aa 0x123c09386611113 0x222e06e80c30e9a 0x222c32f81d510fd)) (q (w 0x19ac224880f06b6 0x114a445c6690c56 0x19dc445888d88c6 0xc3444183ad0a2e) (w 0x19a43358667053a 0xbcc176840b070a 0x19bc20c86790ce6 0xe601c8295082e)))) (q (q (q (w 0x113c441c1df08a9 0xe4447c3b11117 0x10ac03d83008073 0x15a42c7854d0756) (w 0x156c2ae85bd0b56 0x203a03dc30d06a6 0x30c08c455b88c6 0x15dc2d885348abb)) (q (w 0x156c3e94535851a 0x199c14e807b06b6 0xc8420582f105ea 0x19a4339866f0072) (w 0x224619582948b57 0xf122d5c0390b56 0x16ac335489387b6 0x17ac0de87588b57))) (q (q (w 0x4c409686630b8e 0x224244ac11f0266 0xe42d58897882e 0xf5c01682068b57) (w 0x226e23184869133 0x227623181cd08a1 0xd1444fc837096d 0x106422f82950686)) (q (w 0x14e629c828c9143 0x11440ee81db10ed 0xf6443e84630722 0x102c03d829707a2) (w 0x19e42d583b10642 0x21de18680391142 0x226c450c22d0bd5 0xbd443b835b06c6))))) (q (q (q (q (w 0xa54335866705e2 0xe0419583730cd2 0xa9243bc6730072 0xf44017c3d3005e) (w 0x22961fb83d09147 0xbc417a807b0ccd 0xcac33487d3052a 0x19cc01c83210816)) (q (w 0xec443b88a5052e 0x120a03dc66b0b56 0x225c03d45ab87d2 0x117c25940398072) (w 0x21de231887880f7 0x21e61ab879f0749 0x156e43c835b0ab5 0xe1c1c888890709))) (q (q (w 0x30c24786610ab6 0x19bc14e8673061a 0x21fc0ea888c8ab7 0x199c315855b0cbe) (w 0x19a414a82d30cd6 0x22263cd807a8ab7 0x156e01c855b0cf2 0xa6c29ec53d0519)) (q (w 0xeb428183c50ace 0x116c0bc844f02b2 0x1d2c23e842d08ae 0x15cc2d685830b2e) (w 0x21f41d2840f0ae2 0x12ca207c30d07b6 0x16f42b483a5070e 0xf143a9857d08ae)))) (q (q (q (w 0x19cc186866f07b6 0x1d2c1c387f088b7 0x15c62b485a7074a 0xd9c0cac1950825) (w 0x15c4213842d06d2 0xf6c33686650b1e 0x16a423b45718cf2 0x223609383a68fe3)) (q (w 0x15a42b884a50749 0x145c3a9857d0b7a 0xeb414e830d078a 0x19ac20186670fa6) (w 0x19dc1ed866905a6 0xe41fc86730ab6 0x156e14a82d90cde 0xf9a2b8c31d086d))) (q (q (w 0x5de1e283cb02ee 0x114c1f3c1db0969 0x73c43f457d88be 0x46a2dec46308a6) (w 0x153e2a7859509ea 0x15f62be85bd0cf1 0x16f619488010519 0x4c403387b30755)) (q (w 0xc741b0829d0b8e 0x19ac333862b060a 0x15f433b83f50cd2 0x19bc01c82950ab6) (w 0x198c0de85c68ab7 0x1ea2bec1330262 0x4b441f47b3872a 0xdb42f58801816e)))))) (q (q (q (q (q (w 0x19cc407830d06b6 0x200a407c66f053a 0xc142b984330b06 0x4b41ab883f0ac2) (w 0xd6c1b685eb016e 0x200e06181f28ac3 0x123c33081d50cbe 0x16042ca851b0382)) (q (w 0x121c1ec8209078a 0xa7440785610906 0x19a433586670c56 0x114c1d687b30cf2) (w 0x19bc01c8461089e 0x103443e451b8ab6 0xe561ca84b28ac3 0x19ca2c0c857074d))) (q (q (w 0x15823d9c66f1126 0x103e1ed840f061a 0x103c28b84a50ea5 0x116c33c440f853a) (w 0x191c3328673081e 0xa7422783ad0cda 0x30c32f440f8cde 0x1f2c2be883f039a)) (q (w 0x103c1fa83050c56 0x199c14e866b0fa6 0x114c33486770cde 0x156c23480390a36) (w 0x103e12b824287eb 0xa5222dc29d0e51 0x223c1fa451785a6 0x146e10d878087eb)))) (q (q (q (w 0x8022adc0670235 0x6022b0c2030056 0xeec1f1415382a6 0xf8e1df845c8303) (w 0xb42150c2810541 0xeec1f242d18506 0x71e0aa81c687cb 0xca20b0c15102c1)) (q (w 0x5440b14329850a 0x55e0ab83ae82c7 0x12139c2730f7d 0x131c00243af898a) (w 0x1306260800488bb 0x122002c4c30009 0x13ec0ac404989ae 0x131627e81588987))) (q (q (w 0x562263c50102b1 0x14dc14641598a06 0xa3629d828c89af 0x125a173c54905cd) (w 0x16dc24b44fb8b6a 0x13b62dd84ec892f 0xb9a024c5bb0091 0x165426d42e78b76)) (q (w 0x138e2b984e289b7 0x15da272c53309c9 0x16c42a044fd8b62 0x140e2d885068a03) (w 0x135a262c5b30989 0x169426044d78b66 0x141e2d285388983 0x131a002c58d0009))))) (q (q (q (q (w 0x163414644c78b1a 0x13662b384d8851b 0xeba299c5670a89 0x159c29e43af8ace) (w 0x135629284d48a6f 0x13aa26fc52509bd 0x149428644eb8a4a 0x145629285148a1b)) (q (w 0x55a22ec52508b9 0x21220abc3b9050e 0x4b442643b98262 0x14e63de83c48a4b) (w 0x100a29dc89107e9 0x934136453d85a6 0x1516029818c8a83 0x10aa2a4c18d048d))) (q (q (w 0x144a266c26f099a 0x1e3c1aa4567875e 0x147c0f9457388f6 0x16363ca83028aef) (w 0x11521a2c3450699 0xc0a1a3c451068e 0x2f422e434d8a9e 0x10aa2cac11d0182)) (q (w 0x5ac10245a58fa2 0x9c439f847c8b63 0x10dc21981ab07b2 0x16d60ad83d48b67) (w 0x8022a7c54f05fd 0x5ac00645b7879a 0x75407b82010b77 0x1d4e12c84b88e7f)))) (q (q (q (w 0x15ca3c7c0b7104d 0x102c40445738172 0x1efe20584028f7b 0xd52404c8a50cdd) (w 0x102c213480f8172 0x9c00648498966 0x15ce10a8572909b 0x215e136859308f5)) (q (w 0x1e34298887f8b4e 0x19c08b48918ac6 0xa744044117853a 0x110423d4809852e) (w 0x149c421489783e6 0x229627984ef0e7a 0x11cc13f81ab0859 0x163c2d3847d0412))) (q (q (w 0x9ea239c5a708ee 0xf6421948a78492 0x994111827a9153 0x4cc09686630bd6) (w 0x22b618284329157 0xa82457c13d0f51 0x5f40c048b18036 0xe7c1d082948303)) (q (w 0x182c33182650972 0x20721cfc1270266 0x50413643a18692 0x10b40bc8478903b) (w 0x99413e417987c2 0x22ce1f583d087c3 0x18aa45ac1df0485 0x6f413e48b7912a)))))))) (q (q (q (q (q (q (q (w 0x171c30582651173 0x50409f81370cc6 0x22ac30548bb823e 0x10ca455c11f024e) (w 0x10d245ec2bf0576 0xbea162c437058a 0x10e2458c2ff1162 0xec420148bf837a)) (q (w 0x230e1f184769183 0xbea462c46708a1 0x1172463c2df05b6 0xc0417d8045002e) (w 0xd5c0478328802f 0x5c2ac48c986a6 0xd4c1ab808f0652 0xe41f58740811f))) (q (q (w 0x233620a87fc9197 0x155c1fa82a90519 0x19b41a988c90642 0x32154c6750cca) (w 0x233433c48cf8546 0x60423d48d1870e 0x52413e418188ee 0x135c2c2818091a7)) (q (w 0x109c252847689af 0x2356131827a894b 0x235e08f813d0cc6 0xe4e28385650725) (w 0x9fa283c4170a79 0x114168453d837a 0x6522b2c30105f6 0xf6c213842d05c6)))) (q (q (q (w 0x1ea41318662832b 0x14ea46cc1ab0492 0xfac46088db85a6 0x171a46ec7411196) (w 0x47c025804f010e 0xe941d3800d061e 0x15b416082bb0546 0x230420487870072)) (q (w 0xc84196837906a6 0xe9a043c2970762 0x16ea15dc26d0eea 0xf641ea85bb8f9a) (w 0x237e23d84770412 0x10fc1ec85b50ec9 0x197c3f2847b08fa 0x10f43a545b58cc6))) (q (q (w 0x15b43c6873d06a6 0x122c46848e18ad2 0x234633a84910ce2 0x236445ac8b50969) (w 0x1e6c1bb82c50afa 0x1f4c20a88d10ffa 0x124c330848b0cf2 0x18ac33a84910ce2)) (q (w 0x964114884091a3 0x1d2409386630c16 0x97425b48418756 0x122c33c845711b3) (w 0xe12471c4930cc2 0x237a472c0f705aa 0x239e249866111c6 0x12e41c284010489))))) (q (q (q (q (w 0x16d4061825910d6 0x122c33c88e70cbe 0x1984248867111ca 0x5c2a348e78926) (w 0xc9c475c56511d3 0xa5c1a98357118e 0x152c3c6873d11ce 0x15a42b684d10a3e)) (q (w 0x19941c388410aea 0x122c33c84910c8e 0x23b618684930cc2 0x11ec10485bb0409) (w 0x2b4061843d0cbe 0x239c14b887906a6 0x19c4249866111ca 0x15d428f84d10922))) (q (q (w 0x15b439e85690f1a 0xffc1e845bb874a 0x12c4213824507b2 0x97425a44b18816) (w 0x19e446f845711cf 0x124c33081890916 0x22d2477c4910ce2 0x101c47785b504b2)) (q (w 0x122c33c86770962 0x124433884930cc2 0x77406d44b18cea 0x197c23d82090406) (w 0xd4c05680c3087a 0xa5c15e82c110f2 0x1e6c1ba83770962 0x1e343e8873d0b76)))) (q (q (q (w 0x15a42b7856d0a3e 0x19dc47683a50aea 0x122c33c87d30cd2 0x19cc186862b0cea) (w 0x104417342c191a2 0x3a4261838f00b6 0x140bc87a309d2 0x10f41938323097a)) (q (w 0x4741aa82f90082 0x13443c687d10e7a 0x15a42b7856b0ada 0xeac14c829f0aea) (w 0x2dc096883f0e9a 0x1112002c30d0926 0x102412383ad0382 0x197c47188df0312))) (q (q (w 0xd541a980c3052e 0x15b43c6859b0e7a 0xdfc1c088410ad2 0x17ac160832106e6) (w 0x2344339830d000a 0x19dc32386650cda 0x122c33c87d30cd2 0x124433884930cc2)) (q (w 0x1ff202dc62b0cea 0x19cc20a840306ea 0x216a0bcc3b5061a 0x105444a8403059a) (w 0x238442085ea8583 0x5e41608673000a 0x16c33783b5053a 0x191c332866d0c56)))))) (q (q (q (q (q (w 0x19e43e986690cee 0x19c424986610916 0x58a002c6750922 0x10f41aa405b8a16) (w 0xb061be824282f3 0x102401c8189119d 0x14ea0c4c3b11182 0x62416982d5119e)) (q (w 0x223c247832d0cc2 0x62646e88cd0cf2 0x230401c828f0841 0x624447837f05cf) (w 0xf643a042f9800a 0x1f441a98427052e 0x11162b4856f0f1a 0x49c33181110c15))) (q (q (w 0x11141d58749023e 0x1024205818b0096 0xc841bf83811182 0xc341d8862b111e) (w 0x16bc0ad88848223 0xa8c061883b07ae 0x23940e081d70cbe 0xec41fa8455105e)) (q (w 0xeac42087428963 0xdfc460840b088a 0x44431584b10642 0x62433982f9061a) (w 0x143e986690cee 0x230446582e68223 0x19a44478379010e 0xf4a0c4c3870fa6)))) (q (q (q (w 0x230215fc3d7057e 0xec422784ad06ea 0x19cc186887c85f3 0x1d0446e840b07b2) (w 0xbe41bc80871182 0x19a408883870312 0x1522043c0050fa6 0x134408c41118706)) (q (w 0x11ec40b85af015a 0x1cfc006820902d6 0x4441c280dd01ea 0x754455845308ae) (w 0x6ac3c141898c56 0x7041cf843704b2 0x44414782e90972 0xba631582d705da))) (q (q (w 0x115c229823d096d 0xc2c183833309ae 0x15a4413874d074e 0x13cc27781270e7a) (w 0x374079886b0c16 0x197c06182e9070a 0xf04332866d0312 0x1254330848d0cf2)) (q (w 0x14043862b0ce2 0x108c33b86690fa6 0x1f9406187fa85d3 0x96432f88b70cc6) (w 0x9140e081d50492 0x3dc1c28055048e 0x1984246867905d2 0x21c3158671092a))))) (q (q (q (q (w 0xba633b8669000a 0x11241cf880910b5 0x444414828f05da 0x1f4c33482cd05ae) (w 0x446339830d0c56 0x37407988810e99 0x197c0618111070a 0x198424686790312)) (q (w 0x21c3158671092a 0x19dc33487d3000a 0x4461748673061a 0x3dc1c284671051) (w 0x19e400282e90222 0x19c424a8661091a 0x4cc4484111810e 0x9120c4c6630fca))) (q (q (w 0x97412142d784b2 0x90a17cc1d505d3 0x9641cfc4b70896 0x197c06183550312) (w 0xc841c0862b05f2 0x1f4c33486770222 0x19842468679000a 0x4460438671092a)) (q (w 0xbe622984af0485 0x84c03583af00b5 0x4740fb80e101be 0x197c061855d03e6) (w 0x147c17c81c103aa 0x49c1d3857509a2 0x191c33283770c56 0xf043e986690cee)))) (q (q (q (w 0xe1c24a8661000a 0x19e4088839d0c16 0xdcc0438671091a 0x119c3fa40878222) (w 0xb42088c30d0ce6 0x23c2a380690516 0x1e3400b80dd0236 0x2f41c284d10a96)) (q (w 0x20fc16685750ad2 0x11ca222c85b0756 0x22dc3c6867307b6 0x197c33180c306ae) (w 0x111408f88ab0266 0x19e4338862b0222 0x1994330848f092a 0x19bc14e843b0c8e))) (q (q (w 0x5be0f1816e8223 0x21c08881d508a6 0x19dc33487d3000a 0xff445483c4888b) (w 0x1234338888b075a 0x1540c643fd8cf2 0x96425c8245082a 0x19cc18283fd0312)) (q (w 0xe14166845b05f6 0x13443bc875710d6 0x30c1ab85630abe 0x44431584450cbe) (w 0xa7400287d30cee 0x44633480870cde 0x23c1a983350e95 0x15b42a5878d0e7a))))))) (q (q (q (q (q (q (w 0xa7418683a50ad2 0xff607982428313 0xa4422983a303ce 0x19841fa81d5051e) (w 0x19e4246848f0ce2 0x112612688ae888b 0x198c23382630969 0x105416281ab0892)) (q (w 0x10e2225c4950ce2 0xf141d383d90afa 0x222c3ab856d075a 0x21e42af8787060a) (w 0x111432f80c306ae 0x11161c387d30cd2 0x1e3432f80c306ad 0xe9c17c856903aa))) (q (q (w 0x182c22581270cc2 0x18ac222879b073a 0xe1c0c4867306ee 0x19dc32386650222) (w 0xa74002843b0fa6 0x44633480870cde 0x182c31583911119 0x22b41d542f981e6)) (q (w 0x1ecc1e2889507b2 0x91c22883ad07fe 0x19bc33b81d502de 0x1f941ec88be82df) (w 0xc3c23d84770b8e 0xe9c1d5849b060a 0x1e342d387870ada 0x622222c677116e)))) (q (q (q (w 0x19cc18683db094a 0xbe4315816f088a 0x123424786710cc2 0x19dc32386650cf2) (w 0x1f443ab80050876 0x169c3c3856d0abe 0x44419083530f1a 0x21c337829d0fa6)) (q (w 0x1d6c3fa416f8cd2 0x1efc2134189882a 0x1ecc18683db075a 0x62633781890ce6) (w 0x1254330825d073d 0xdfc1c081890ce2 0x1d5c002867702de 0xc841a9855f0fa2))) (q (q (w 0x19bc14e87d30222 0x4441b98669010e 0x91c0ed8244800b 0x44628c8118810f) (w 0x5be16182c70ed1 0x626184840d084d 0x1da2161c1d50401 0x164c13642f987d6)) (q (w 0x16002866a888b 0x112e1cd83970529 0x11ce20182f30841 0x1594252c5430f45) (w 0xd7c14e82db095f 0xcde19b830d08b6 0xc3433983ef0ed1 0x6f421b44b1860a))))) (q (q (q (q (w 0x81c0ec820489af 0x9c4104848489d3 0xc9c05e83588ad7 0xe241ae83a4864f) (w 0xf4415e88a28afb 0xdbc1b682948b27 0x166e117827e86db 0xbbe1a482ef0e55)) (q (w 0x21222dac24f04d9 0x121223fc3d908fe 0x23622ddc46d0442 0x78c241467788da) (w 0x19dc3cd83ed0912 0x19dc002472b800a 0x124c33c86610e7f 0x19ca3a1c6750916))) (q (q (w 0x1d6e1ec83ef084e 0x1d6c3c1c46d0905 0x11742a3856505ba 0xc04193806900d6) (w 0x191c332829d05f6 0x1e342a5872b0cde 0xea42b787d10ad2 0x12c41ce860b024e)) (q (w 0xe1c00286710f36 0x18ac33587430cd2 0x19e424884930cc2 0x197a193c6750916) (w 0xf540ad81f70b76 0xd5414e84430cde 0x2dc400851f0f1a 0x17ac33485750ad2)))) (q (q (q (w 0xaf41b782c7074a 0x1cfc1c3879b0962 0x1984338832706b6 0x122c24984910cf2) (w 0x19d4002866b0c56 0x1cae1108486864f 0x1caa39fc3b10b25 0x236c173472b88c6)) (q (w 0xcb422a42e787da 0x1d6e01c88888e87 0x12d23d9c8230751 0x2d408c47bf8816) (w 0xc34205887c8fa7 0xfa43cd867300f6 0x1f961ad83d9058e 0xeaa2d8c0c70b61))) (q (q (w 0x182c2cb88d70ee6 0x19cc133830d08fe 0x11fe1ad848107d2 0x19c2404c1d50485) (w 0x1d5c3f44829891a 0x19bc14e83530abe 0x14ec19082d31182 0x20a43f4c3f50072)) (q (w 0xc9c1ad83d9058e 0x2004315483b8cd2 0xd6c1fa836f0bd6 0x15941ee84a49083) (w 0xe942be82db093e 0x1de43e8856d08b6 0xc841a9855f0f0e 0x1994336830d1082)))))) (q (q (q (q (q (w 0xa741fc835b0cd6 0x1441d873f0cde 0x18aa1eec669064e 0x21061b785eb016e) (w 0xd4c1ab832107ea 0x22dc1d5484986b6 0x118c0e7845290d7 0x21ae1ad886a9103)) (q (w 0x17ac23181410ad5 0x6ac45f836f0cc6 0x10cc21c85c70072 0x15b44358305061e) (w 0x21242b187870a62 0x19bc14e83dd0ce6 0xc9c33580050e7e 0x23a01cc83b0cd2))) (q (q (w 0xe441443dd8afa 0xa2c2b240398cf2 0x1e3400b808f0a8e 0x21e42b480b10a96) (w 0x78425b40b1874a 0x2c42b5c3870867 0x121439f866f053a 0xdbc16384b10bd6)) (q (w 0x19941fc86690eb6 0xd6c335843b0c8e 0xc9c01c800508be 0x7cc061862a8163) (w 0x8240e081d50cbe 0x21043cd86768963 0x12c4229832106aa 0x15d42b4851f0f1a)))) (q (q (q (w 0x15f6334845f06b6 0xc3433988bb1141 0x19842be83a5074e 0x19ac3f28485092a) (w 0xc9c01c845f06b6 0x15f60588671000a 0x12dc23f81e10909 0x117c335857d070e)) (q (w 0x11fe00283270072 0x1ec20d87290ce5 0xf143cd829507f6 0x12c424283d9058e) (w 0x1de43ab84950cc2 0xd4c2b1855f0a3e 0x113c22883210686 0x11fc33783b3053a))) (q (q (w 0x117c05886710cd2 0x14193835b0072 0xc9447440398cd6 0x1e34154856506a6) (w 0x21f42b4840d0a96 0x191c33283a510f2 0x1b2058c30d0ce2 0x136400c81430266)) (q (w 0x1dcc2bc83c90752 0x163c2cb81570e5a 0x12bc2068189044a 0x19b422d8301008a) (w 0xd741af830d0cca 0x55a036c29d0162 0x163c1e281890a6a 0x8962a6854b0afe))))) (q (q (q (q (w 0x115c08f88a70955 0x1dcc2dc84870752 0x198c2cb8591045e 0x12bc036840d0312) (w 0xd741b185eb044a 0x19bc14e80b106be 0x19b4211830d05ce 0xf6433c843b0cca)) (q (w 0x121a036c6710cd2 0x111c2f580b1845a 0x1fa41fa850706c6 0x19a41ec83ef0a76) (w 0x1dcc19b83dc8313 0x163c2cb854b0f1a 0x19bc24f829d084e 0x19cc173830d00da))) (q (q (w 0x19b41ec86690312 0x19c421d86470cca 0x120a036c679091a 0x19ac036818988c6) (w 0x1b600283270072 0x102c112c1e10969 0x4f43d942a990fa 0xe74205860b084e)) (q (w 0x198c0f084b7096a 0xaa41b185eb045e 0x121c335830d0cd2 0xe422f848307b2) (w 0xaa6002806d064e 0x1ea173c4150449 0xcac3cd82950836 0xfbc17383b3089e)))) (q (q (q (w 0x120c154867307d2 0xe4036845f090e 0x121c2b58005064e 0xc9c01c806d08be) (w 0x13f42614005800a 0x105c14a403982ae 0xaa61b1880e80db 0xb9e08d80e10b29)) (q (w 0xea4193c8230855 0xe962d483a6866f 0xf760d781b30991 0xf7e1ef815d078d) (w 0x7ca1fac2590481 0x30c08e43fb8882 0x111e0a4827a881b 0xf5223fc39d096d))) (q (q (w 0x3dc43a449f87b2 0x5bc1d082948957 0x208c1d543a1882a 0xd841d544b1884e) (w 0x14d63f883aa89b3 0x10b220dc41b0ff9 0x14ee18d88211046 0x121a002c0050ccd)) (q (w 0xbbc241456b88da 0x15f605a88348af3 0x12d22cac467096d 0xc9c41045a988ce) (w 0xec422843278636 0xac04e800c8b73 0x17ae0c384068b8f 0x1602305c1830489))))))))) (q (q (q (q (q (q (q (q (w 0x86c34845818722 0x19860c282468c8f 0xaea333c48f0cf5 0x117215dc36b0436) (w 0x912335c0e501ce 0xd0c227466d81e6 0x1c40d3466f8696 0x19ce0dd81a48ce3)) (q (w 0x19ba39fc1850489 0x76c25b475b8762 0x1f0605b87c08f67 0x9023f2c1bb034d) (w 0x8a413d47e9839e 0x98413d47f184c2 0x20a621088c0901f 0x164c41dc2c70529))) (q (q (w 0x1d0a3adc3b10eb6 0x11423a1c00d03ae 0x902420c1cf08c6 0xe9a424c245013e) (w 0x123c1f1486b8ad2 0x144e28985a1038e 0xc2417d82dd084d 0x1cb42c785830aa2)) (q (w 0x154609d860685bb 0xf5c1ec815b09a5 0x26c006487587a2 0x21f60b3820490f3) (w 0x92412782430d35 0x5b60b683d6910b 0x4e6126813904dd 0xf5a446c39d0c2d)))) (q (q (q (w 0x1b244ac0270052 0x20ec242406d8f9e 0x10641f3483b83b2 0x22860ec848487cf) (w 0x117c22883e71075 0x117c22888670cde 0x1014176840887cf 0x229e188842c85db)) (q (w 0xfca454c1850009 0xc3425848ab858e 0x22b606183548963 0x1acc31881310b99) (w 0x114445588a0915f 0x1c40f816c916b 0x1f4421448b78316 0x38c30a48bb8ade))) (q (q (w 0x188245fc6990c6a 0x232e352863f01c6 0x1a7431c80e30c31 0x233e45f88cb0962) (w 0x234634e848f0e01 0x22ec46bc391074d 0x22ee25886e50c2a 0x18fc45687890ab9)) (q (w 0x233c46888bb0f76 0x12c434247bb87b2 0x47c3dd86810d1a 0x6ac016802301aa) (w 0x22540b481a707ae 0x44c45b8187001a 0xdc40ed81cf03ba 0xbd414783d90902))))) (q (q (q (q (w 0x20a420485930816 0xdfc1c083731182 0x28419083e70782 0x19bc1ad8451089e) (w 0x141c41d4023916a 0x219c228866f0046 0xc3417f402388a2 0x164e1d7850e8903)) (q (w 0x19be2ef81b70d79 0x6940d0804d1099 0x20ee12288490f77 0x107a426c1e308a1) (w 0xbc621a843905e2 0xa921d2c3a508f5 0xec41eb441f857e 0x1adc14e86b0916b))) (q (q (w 0x22ee1d883d2916f 0x236e0ec81e10481 0x2376187831b0dbd 0x10d246fc1650351) (w 0xa7434048e1882a 0x2396179841c91c7 0x23a625b84b5030a 0x902476c1e311b6)) (q (w 0x61420448ef84ba 0x12d447284b691e3 0x954476827a91cb 0x22540b481a691db) (w 0x9401581a691e7 0x81410088f590f2 0x23e63cd84b891ef 0x22ae24288ab090d)))) (q (q (q (w 0x79c42280530485 0xc341d448fb83be 0x23fe1ed842891fb 0x1e561a9879505f5) (w 0xa52336c25f0cd9 0x18bc28381cf068e 0x122c247863d0c82 0x119c46c4901891a)) (q (w 0x124424a86410c5e 0x240432288cd0c7a 0x239e23688e69203 0x15e2481c4910c81) (w 0x124c320442f885e 0x24163cd84b68af3 0xa52483c4150969 0xb1c1fb4909863e))) (q (q (w 0xb1c15e87409217 0x10240c3862a857b 0x21561958854921b 0xa8c169890f852a) (w 0x1541d881d1001a 0xa8c196800c9223 0x244422a83470a2e 0x3228bc3b100aa)) (q (w 0x222c488c32d05aa 0xbb448783b10546 0xec448683b10a2e 0xa5428383f68a2f) (w 0x21561d888a310aa 0x15ca451c32d1115 0x228c006457386ca 0xec442a82a30a2e)))))) (q (q (q (q (q (w 0x8a42ac4630a2f 0xec4451c451039a 0xf9a28bc51710aa 0xfac14a48558762) (w 0xa3c414490d882e 0x118c233890d07ee 0x5b40e68451068e 0x1c02a81871182)) (q (w 0x15628b87410762 0x73c00681690315 0x28622784510142 0x119c322848f0ec1) (w 0x145c1d883d70142 0xe1c25c405580aa 0x18ac0b489108143 0x145c1eb8467089e))) (q (q (w 0x5b61d880550812 0x62e17684210809 0x5b60b683b100aa 0xfac48683451201) (w 0x101428b874102da 0x191202ac3b100aa 0x98c0b6c62f091e 0xd942f742ed84aa)) (q (w 0xd942fc43458d52 0xd8c37f434786c2 0x17da28bc3470c06 0x1bcc315c6e706d6) (w 0x77c10045178a2e 0x1be41b185fc8ec3 0x18041b186fc9203 0x13e02781a0921b)))) (q (q (q (w 0x69a487c3610d7d 0xbd402f404f809e 0x244e02a86409223 0xbc4242834b00d9) (w 0x4843e9406d8912 0x9140c188788697 0x50c31c47d38486 0x21123b1c7630b86)) (q (w 0x4f43bb4915830a 0xa4c1b84777849a 0x1d8c4574917851e 0x1fc60a387f08ec7) (w 0xe521a3c3470c55 0x10fc289439588ca 0x18ae1b188008a27 0x189a15dc1410575))) (q (q (w 0xba400c701024e 0x582017c7410762 0x98c13c4161803a 0x178a48cc21d115f) (w 0x185248dc6e5061e 0x63a48ec5c1061e 0x1c4a48fc1a1009e 0x18e2490c6e5053a)) (q (w 0x59c3e549238756 0xf4c15f83f6924b 0xf4e14b87c2857f 0xfde38983db0e4d) (w 0x1b5a493c1e70909 0x1c8a494c5d50622 0xf5a495c70f07b6 0x61441d441f883e))))) (q (q (q (q (w 0x24be04c8242925b 0x10122a2c5450485 0x59c15f4931830a 0x177c18886e09267) (w 0x38406f845c926b 0x2ce059845c926f 0x6a249cc1c9048d 0x754120493b80e2)) (q (w 0xb0c0158202927b 0x724101493f83aa 0x11ac1a484869283 0x9c012820488d7) (w 0x25160b382009287 0x18d24a3c0f50f75 0xa740474949853a 0x190402a863c811f))) (q (q (w 0xd9405c84d280ab 0x7140f944d3842a 0x25360f082029297 0x1bf24a7c1cb0401) (w 0x124a8c491074e 0x12124a9c2630f5a 0xc7414a495588be 0x254e115895292af)) (q (w 0x1a8a4acc2590969 0x17da4adc4930922 0x1a6a4aec0c3016a 0x257e2f7862f016e) (w 0x25742f680b70d05 0x4a409685d492bb 0x258e06181f492c3 0x9b24b2c0e30695)))) (q (q (q (w 0x10824b3c20d0256 0x24bc00642f585ea 0x80c01581e711f6 0x23ee0ef81e30402) (w 0x9f228ac5150b45 0x7542294969836e 0x25b614e830092d7 0x207226bc41509ad)) (q (w 0x614336481d8436 0x124c125803892df 0xc4c0ca83a88073 0x25c61b383690a7e) (w 0x168a4b9c1b70cd1 0xda443d497587ba 0x21ee18686d486d3 0xf6c4498161078d))) (q (q (w 0xb8e171841282c3 0xeaa209c1870349 0x1cb43b9858f12e2 0x130c28181610b06) (w 0x140e0d981af07ba 0x107a2c1c06f0f91 0xfa424247c9912a 0x105c1698406912b)) (q (w 0x25de0da88a692e3 0x7da4bcc48f0d35 0x1840d3497b82b6 0x185c3f885f692fb) (w 0x2606093812d12ff 0x25fa4c1c7f10c2d 0x6dc2e981290246 0x118c115848692ff))))))) (q (q (q (q (q (q (w 0x8343fc8966930b 0x1fe634185f712ba 0x234a0d1c17f0345 0x99c37a48d3836e) (w 0x11fe233847e930f 0x10ac1d4840b0141 0x14b429787d10ee6 0x1bd44c3847e8143)) (q (w 0x115c3ee498992f2 0x262e24a86ec8fbb 0x99c23f498d882a 0xf6c2dc86ea88ff) (w 0x1f44376887b084e 0x1e5c136852d092a 0x53a2dcc6b10de6 0x21ec3a4498f8376))) (q (q (w 0x2b406d899186b6 0x14bc27787731096 0x20c13786e70a4e 0x7944c786ef037e) (w 0x185c358824d03c2 0x20e0d5869b0c6e 0xec18b833b0fb1 0xc4c3d480bb017e)) (q (w 0x1b9c425811b0142 0x13bc32886e90d8a 0x38c08281070a4e 0x934137852909da) (w 0xee3778595070e 0x1bd43418083131e 0x262430b86b112f2 0x20e0d5869b0c6e)))) (q (q (q (w 0x36406a80210fc1 0x1dda010c1e103ca 0x14a4276810700f2 0x63a03cc24d04de) (w 0xdc0d488cd000e 0x35401083870592 0x2b4030807901b2 0x149c277884b0236)) (q (w 0x38c12686e704de 0x7940f081ab0d36 0x8631b81bb0ba6 0x212c056899101b1) (w 0x1dcc29384ef0dce 0x1bbc126826f0a5e 0x6ac0f081e50042 0x18dc4c486170106))) (q (q (w 0x1a6c4bc86f50d62 0x119c4c684b48043 0x1a0c0d580210076 0x185c35889790dea) (w 0x8634d86371312 0x247a01bc2c50f35 0xb1c1f983b1079a 0x1ebc1168955090e)) (q (w 0x1bd4259840b0b72 0x1a6c30b824d12f2 0x1bd201dc6ef0d62 0x114a03cc97908ce) (w 0x3562ca808386e6 0xde20a80371199 0x25e437a84950dda 0x20c01d40d98d36))))) (q (q (q (q (w 0x262437380d900f2 0x8cc2bb40218042 0x117c37987df0b5e 0x1b9c2fb868308ae) (w 0x13bc11c81188077 0x9b429387f900f3 0x17dc106863712ba 0x8cc40940d98d06)) (q (w 0x36411b811909e6 0x18dc4ae8683041a 0x1a6c35880210bee 0x36613385948043) (w 0x1a6c082c4930de1 0x1a6c0108104831f 0x1bd44c385948593 0x29218bc1050627))) (q (q (w 0x6440838103067e 0xebc26e850f02a6 0x2ec05f8043097a 0x8ec24a884b0236) (w 0x13b418b861701c6 0x149c29484ef0a42 0x1a0c32886c504de 0x6ac06586370d62)) (q (w 0x25e418940438382 0x56c0d14313831e 0x46c3b2823b00c2 0x149c277877f0a42) (w 0x1a0c379879704da 0x1eca0d1c0e30d62 0x185c08281a308be 0x70431b86f50626)))) (q (q (q (w 0x1a6c4bc82c90086 0x9240ef84b68087 0x25e437a82c90086 0x71401086f08087) (w 0x86341869b0382 0x18dc4ae820d0ff5 0x12da0d1c5f70d06 0x18dc4ae86f50076)) (q (w 0x92434185f7041a 0x8402186b10346 0x1a6c082869b12f2 0x2ec05f85928077) (w 0x64401f884b02a6 0x13b411d8107092a 0x149c29484ef0a42 0xe641b6403f81c6))) (q (q (w 0x414021c45f090e 0x1ac413682090f2e 0x1b141ce8617007e 0xe1c31b86830ca2) (w 0xfc126888c807f 0x9343fd403f8d62 0x2574106839d0c2e 0x8401d803f0bee)) (q (w 0x25e437a86830d36 0x1b9a010c6370d62 0x1ac431b80210266 0xee22f84b68043) (w 0x98c25b84670209 0x2ee0f184b6807f 0x223205fc30d0e89 0xe9c2ba84d112ca)))))) (q (q (q (q (q (w 0xe1c34185f70a2e 0x98c37a41078dce 0x1bd401f802082a7 0x1b5201fc69b12f2) (w 0x13440c8c0e30ab6 0xea43f885750c2e 0xc6c1c3897f020e 0x174c0dc86ef0dce)) (q (w 0x9e20d1c637036e 0x41c13182c98452 0x8401f81a31302 0x1b9c34d89790dea) (w 0x25e40a941078c6e 0x64430b41538042 0xea42ba84d1073a 0xe1c0db85d30636))) (q (q (w 0x1b9c4c089530dde 0x21ec08841918c6e 0x25741ce861701c6 0x6440a98279045e) (w 0x1bbc34d86e71302 0xe1c010810712a6 0x25e437a803f0c6e 0x1f3c17982948043)) (q (w 0x84334403f886e 0x41e41987fe8043 0x10da088c59f07c5 0x257431b4153882a) (w 0xfe1a4803e8323 0x1bc20d1c9790de9 0xc7448443138916 0x80402788f4862f)))) (q (q (q (w 0x89218ec16710fa 0x119c041422583c6 0x1a6c4668105039a 0x13c47b433b8042) (w 0x1a6c19d898a89bb 0x8219dc1a30dde 0x262c34d450f8442 0x16e61d881048b27)) (q (w 0x5823b2c0c50019 0x92c26280390a12 0x14c4138826f0432 0x11d4216872d0b32) (w 0x1a6c32886e910f6 0xf6c1fc802103d6 0x55c1ee857a8073 0xe4249887b0a06))) (q (q (w 0x194437486c50dd6 0x1bcc01081eb0d36 0x16e4499403987f2 0x19a4373869b0072) (w 0x164c24c84230042 0xe619d81a30d62 0x143c211846d1155 0x76c1f6890482c3)) (q (w 0x5844a285bb08da 0xcec01c80210a1e 0x231201cc1a30cd2 0xcee1d88161839a) (w 0xf8a281c15b0791 0x143e23c847d0672 0xc7e1f5831f0871 0xe42bdc1330c6d))))) (q (q (q (q (w 0x80201cc6b10dce 0x10d22dcc1db03c2 0x1234393406d80da 0x83c13644358e32) (w 0x159e2b381c68f9f 0x1f7e349848d0d15 0x11ea3f0c49b0f01 0x129e2d3826d094e)) (q (w 0x13723fcc9110225 0x1843b747ff82ca 0xd8418786e29027 0x3a2419c3a70752) (w 0x1c8a260c4c109ce 0x123437c44e78916 0x3a4275855890f7 0xd62074c0930652))) (q (q (w 0x12275c281050a 0x6ac030815b034e 0x5540488566911b 0x55619783848123) (w 0xcbe06187910ab9 0x159e246848b0e2d 0x23d612488a90489 0x24ea47bc185010d)) (q (w 0x56c27c4909830a 0xd7c185883e9223 0x132c4bd42998532 0x184206493b89e6) (w 0x25e63da83d492cb 0x20cc1d383610bc1 0x189448e84d89067 0x1c9c48d84d892ff)))) (q (q (q (w 0x20ce419897f0722 0x23742e8830d0bb9 0x3e607c81f291bb 0x25fe39284910e35) (w 0x1fea273c4e70e4d 0xdc24c0c20d0172 0x12141a48987858e 0x191c2f64989890e)) (q (w 0x202c2f846478fc6 0x2e42f347e38fc6 0x85c0ac480b92ba 0x2c623680b0842f) (w 0x262e38f84150e31 0x263612e88fb0969 0x1b824c7c21f0405 0x9024c8c6dd0922))) (q (q (w 0xddc12145458a8a 0x169427a49938972 0x2656248871c8b4b 0x262a4cbc2d5080d) (w 0x21ba4c5c7230922 0x1c82411c8fd1046 0x14fa437c62104a6 0x263a4ccc38f0716)) (q (w 0x1cbc41c499b8392 0xefc1dd8476933b 0xefe1f484888777 0x32251c4a30fc1) (w 0x267e07b87e181ea 0x2686390848f0d49 0x4324d1c4930dc1 0x32055c3970156)))))))) (q (q (q (q (q (q (q (w 0x1584006410d81da 0x77c25a43978f4e 0x1e9e116889a8ac3 0x23a20bc4170ae1) (w 0x1c52047c54b0f1a 0x11f22b8c721091a 0x11424d2c20f06c2 0xe1c1c249a783b2)) (q (w 0x118c24249a9859a 0x26b609386109357 0x1a524d7c4930d29 0x125438b49b1891e) (w 0x1bb24adc95b0d4e 0x26d637889b38922 0x1c6c38a89530e31 0x1a6424a86dc936f))) (q (q (w 0x1aa424a87189373 0x18f424a862e9377 0x49c09885c0937b 0x270613188e4937f) (w 0x270e0ed81e708a1 0x1aaa4e2c48f0d45 0x19124e3c495091a 0x125434549c99002)) (q (w 0x123432249cb8cf6 0x52c29e49cd8c7a 0x26fc2a885c28a7b 0x124c24787248aa3) (w 0x1aac24586a6937f 0x51c13e49bf937e 0x48c30c49cf84ae 0x274623388e48247)))) (q (q (q (w 0x17c24e9c989096d 0x179a4eac133025a 0x17924ebc1330282 0x181a4ecc12d024e) (w 0x27664ec85e7026e 0x1b8a386c29d0e19 0x18f24edc5f506d6 0xdac2df49039206)) (q (w 0xea44ed830f0bc2 0x8842b549db874e 0x17dc09f85d293bb 0x17d445f882c93bf) (w 0x278e1c8862493c3 0x1bd2001c0030651 0x1c9a4f2c60506c6 0x4fc2f349e393c6))) (q (q (w 0x4b42df413f8262 0x271209fc13f0b86 0x52445c49c5938e 0x111e132844693cf) (w 0x1a924f4c2630075 0x25fa4f5c715092a 0x271438d497f8ace 0x125438549c5938e)) (q (w 0xc3c2ef49c78d42 0x123c39349ed8dc2 0x20c6062883093df 0x24724f8c48b0de9) (w 0x1bba4f9c91b0722 0x1bb24fac5ff06c6 0xd8c34d49019202 0x7ac40549f78bde))))) (q (q (q (q (w 0x26e04d892e83d7 0x912171c3bd05c5 0xec422743bd86fa 0x160609e85809017) (w 0x14ea497c30f05fd 0x87446a49f987b6 0x25264a4863a93f7 0x27f6350829d0d31)) (q (w 0x17ba4ffc4930b95 0x280e3008a018926 0x28162fe84950bdd 0x25b2503c0b71095) (w 0xd1434d4a098ef2 0x282e09485c0868b 0x282a427c84f0bcd 0x25b2505c84f0242))) (q (q (w 0x13ac3624a0d8622 0x1bb41b285fc941f 0x284e0e9800c9423 0x1a6e34d83610d39) (w 0x18e250ac31d0009 0x48e2a885d50246 0x285e00281b91029 0x286638083610de9)) (q (w 0x13443b9811d1245 0x1862491c5af0b5a 0x123c3544a1b8242 0x203e10e880e943b) (w 0x213c30381350b85 0x268c34c41359416 0x1a7424986fc909f 0x27864f086349347)))) (q (q (q (w 0x1a822bcc5790c5d 0x287e3878a0b8926 0x1c7c37783610df5 0x288e24986a89443) (w 0x41434d4a258e46 0x4164d18a2506c2 0x2842513c69b0d51 0xd161a289bb092a)) (q (w 0x1a74508c4950df1 0x28ae09888209453 0x28b606480990fa5 0x72410081990481) (w 0x104e0378412945f 0x28c64ea89d70c61 0x28ce34a81410bdd 0x18c2509ca130485))) (q (q (w 0x25d428749ad935a 0x214e0c3885292eb 0x28d60c281d3048d 0x28de35c84910d79) (w 0x28e62fe84910c01 0x181a51dc4930d31 0x26b64d6813d0266 0x19ca51ec25f1425)) (q (w 0x28d40064a3f80de 0x290633985de946b 0x1eca305c60b1425 0x22dc35747b383be) (w 0xc4e18986f4916f 0x284e38784910e15 0x290e490848f13f9 0x255a522c48f0dc9)))))) (q (q (q (q (q (w 0x2140558089006a 0x6ec51f805d00de 0x1760f081fe806b 0x642042c183048d) (w 0xbd4203408983d6 0x6463f1867c8157 0x18e20f5c0670bc5 0x4fe09f85f912c2)) (q (w 0x7fe37c81330d71 0x19c3b342f58c7a 0x255e10a88748fc7 0x156a2d5c4630b55) (w 0x18e251fc30f0a32 0x26b43598619024a 0xc7e0dd831e935b 0x18fa162c4150589))) (q (q (w 0x12523c635061a 0x25a409f4a498376 0x1e42bb4a4b823e 0x293e2ba8569149b) (w 0x90a3afc75f0d75 0x5a43384a51839e 0x6ac124883a8ce3 0xbac3d54a5384da)) (q (w 0x294c13842eb85e6 0x1a14099862c94a7 0x96411487ac94ab 0x23e620a88f894af) (w 0x14e40480531279 0x29660e488db0405 0x7f400680250351 0x9446f4a5b83a6)))) (q (q (q (w 0x1840d2800491bf 0x2574044862c94bb 0x14e629c83528113 0x5c24aec78906b1) (w 0x25b252fc1a5004e 0x1c3c49a806710be 0x177c378871d0dc2 0x19c08e485f8c82)) (q (w 0x8240d58a14926b 0x121a50ac26f04da 0x46a3b0c2210ec2 0x4e607181390e5e) (w 0x46a050c0a104e1 0x3cc49c4a6181c6 0x1c00580c89273 0xccc04987d894c7))) (q (q (w 0xcfc04587d894cb 0x12a425c8724867f 0x12a61c382490816 0x2bc066808b0231) (w 0x1f66107868e8117 0x1cf429384451019 0x111610d84f309de 0x13bc39e852710ad)) (q (w 0x149c43f485789e6 0x11be23784b290ff 0xf8e1f18515038d 0x12ce29f82b31185) (w 0x24341b080b10e45 0x1bc428ac6fd06b6 0x3cc39f48c38e9a 0xa743e2870e94cf))))) (q (q (q (q (w 0x1e3408e835700c2 0x29a62ba856909a2 0x29ae46b89390c45 0x180448680b714d2) (w 0x29aa536c1850dfa 0x159c24c89bf030a 0x29be422848694d7 0xd6c1b08723044e)) (q (w 0x214a538c6f1030a 0x21f40068a73876a 0x1af253ac58b0f9a 0x29d410482231072) (w 0x14c405689390c46 0x29c4535857514d2 0x1b84378864114da 0x12642b389bf030a))) (q (q (w 0x29ae0c288da9273 0x92435e81ab1025 0x91416b831d0f8a 0x2b442980f7076a) (w 0x162c3e68a75001a 0xb5e320818514d6 0x20941c7838b0a6d 0x243405b8a690532)) (q (w 0x190431182d70c02 0x1c1c33684fb0de2 0x8c449c87250d9e 0x23ba16bc18507f2) (w 0x19b60c284fb8392 0x80412183770175 0x13ec0cc81c90b72 0x276448687c09027)))) (q (q (q (w 0x31414e8a3d0c02 0x1f24006870f01ea 0x69c1038061004a 0x1bf432086f10dc2) (w 0x3407a82e891df 0x204c0e488ef02ca 0x19b427d83b70306 0x1af433789ce89f7)) (q (w 0x4cc09886010c46 0x1bf416b812d024e 0x13ec4bf86e10c82 0x188c1f086bc85af) (w 0xf8608f81270266 0x11b4258831d1255 0x12dc38e840b03c6 0x99c28a88cd0972))) (q (q (w 0x1b844ad839d0dfa 0x190437e83e10de2 0xaea1f0c2d7137e 0x180439184b7070e) (w 0x87c11081e303c2 0xa74292860089f7 0xc74006870f1062 0x177c20984fb0ffe)) (q (w 0x1af43e385150772 0x1bc4370895b1232 0x188c07189bf0dfa 0xb5c32086a707c2) (w 0x11241dc866e87c3 0xe1c1ce862301c6 0x28ac33744498356 0x10ac2cb87730e92))))))) (q (q (q (q (q (q (w 0x1ff438e840b061a 0x6ac28a8449119a 0x1bc432086fd07c2 0x1a9c4ad89bf0dc2) (w 0xf8633a82d785ae 0x112649f81e312d5 0x25aa27dc78d06a9 0x26412345978642)) (q (w 0x237c06441d383a6 0x1ffe3cf83568cdb 0x22622cbc4570b2d 0x38c197481382d6) (w 0x227e236889e9133 0x23be2368225090d 0x1249cca5f0341 0xb1c24249cf82ce))) (q (q (w 0x64632381909457 0x1acc34e85410c31 0xdf61be8408947b 0x297e23688db090d) (w 0xd52529c18514a5 0x20b2534c365016e 0x1344136873b0256 0x114a39dc12b0a62)) (q (w 0x9e2536c1e703b6 0x24d2517c255145e 0x12538c5e5016e 0x25cc40a4a7594a6) (w 0x15ec3734973823e 0x260a2bdc9730d62 0x174c0a186b10276 0x4ee2bd86e713be)))) (q (q (q (w 0xeaa0a1c7390235 0x15a423e8271084a 0x13cc277873d0a4e 0x15ee0f08926884b) (w 0x1bd239cc22b1355 0x25ce3768927891a 0x8412e842313a1 0xe0422a497392e6)) (q (w 0x260e0e789c30486 0x25ce01089730762 0x114a4d5c9830041 0x73c42286610702) (w 0xecc4efc021030a 0xea24b9c9731356 0xc341d5431b8636 0x19a44b986f09357))) (q (q (w 0x106416987aa94ef 0x29e41b68a5e94f3 0x19a44da8a5f830a 0x8342fb87970876) (w 0xc4c01086b10d06 0x27c453b4a798876 0x29e653c8a7693e3 0x1f524bbc3d912ed)) (q (w 0x1dfc4da81f1030a 0x149c52989b483e3 0x29dc21d8a790276 0x1f5601086690d62) (w 0x1a0c3ea825d03e1 0x29dc21d80210cd2 0x29dc21d831314f2 0x1a0e4d98a7683e3))))) (q (q (q (q (w 0x18da3eac9730cd1 0x3dc00649b38236 0x212427c8a7782d2 0x1b9a53cc1850e7e) (w 0x46c27785690636 0xe1c06e813b00c2 0x6dc2e98a790c6e 0x29e60c2873f1076)) (q (w 0x1ecc53c83b506f9 0x95439f824113e2 0x7c434181850faa 0x25620f8c0210cd2) (w 0xc4421583130816 0x46c27a86d50fa2 0x211406e81cf0c6e 0x6dc39f82410ba6))) (q (q (w 0x68403081ab0f42 0x8c409d818509f2 0x7c40ad80210cd2 0xdf63348973136a) (w 0x23922e9c1df11c9 0x25cc4da468388da 0x823d0c66907f2 0xa8c40f47d58cee)) (q (w 0xa541f683d50912 0x6141da88db08d6 0x1f5417581f102b6 0x19a43d086ed13e2) (w 0xdd420442a38042 0x1e8437681850546 0x27c43ea86690042 0x6fa151c66912e6)))) (q (q (q (w 0x2124026800d1212 0x13e41be84230e7e 0x56c01081850342 0x19a43d086ed03e2) (w 0x4ec06e89b285d7 0x11ac0ed866088d7 0x56c27c806105d6 0x294c29384ef03e2)) (q (w 0x1e8437682a30f2e 0x4ec334837d0d62 0x211425a413b8042 0x6143f741f184ba) (w 0x1bbc01089b50547 0x7c2175c3130276 0xedc0c28313082a 0x4ec377802105d6))) (q (q (w 0xdec229413b8cd2 0x119c174880703e3 0x73c0f88a5085d7 0xe7c1c241f1896e) (w 0x4ec23381f08627 0x249c010825d0042 0x1bb44ef813a8043 0x2102010c0050042)) (q (w 0xd7c29f413b8766 0x169c42141f186ba 0x10f4464435f8a4e 0xdf62ac8353066a) (w 0x23aa1cfc4930cf5 0x23c1a9828b064a 0x15a424a854b0f1a 0x1f6a192c29d0756)))))) (q (q (q (q (q (w 0x22c0bd80110326 0x5ee08e80cf04e2 0x9bc0d681b10985 0xc5418c87a2835b) (w 0xc5609285408363 0x182a18cc1c91299 0x3218cc31902ca 0xc62075c0eb01de)) (q (w 0x81a077c165133e 0x9b2077c0ef0392 0x1bc0df417b82f6 0x28b2103c04f0352) (w 0xc660f080ef004a 0x37422483210f1d 0x12443eb8a2d0e3a 0x1bbc31f83650256))) (q (q (w 0x1aec18c84f90e2a 0x7ec38f81e1043a 0x88410f85ff01de 0xc66398826c83f7) (w 0x6a446f804d0019 0x1cc4137444981de 0x6ac12a86bb024a 0x37431f82490f76)) (q (w 0x11240b280eb0c42 0x3bc0e980ad048e 0x13452d40eb8392 0x9140fec1fd0352) (w 0x3ae07780eb0482 0x59c2e383b3105d 0xb0e0c181850586 0x1c5407781fb132a)))) (q (q (q (w 0x1aca075c0eb030a 0xe740a640ef93aa 0x11ec220835483f7 0xd2c279873d0f0e) (w 0x11061b280b5065e 0x188a224c21d145d 0x78c13d446b81c6 0x15060c286728987)) (q (w 0x36a305c83d06a9 0x1ec41d540338066 0x19a606387648c43 0x15ca339c92b0859) (w 0xaa22b9c43f0886 0x257420647318f1a 0xbbc01f47658186 0x3be09580ee807f))) (q (q (w 0xbbe51885f90c72 0x18023cbc3630b7d 0x1bea3d0c6050916 0x21bc13747b193ea) (w 0x1f4429384290d76 0x1bea3eac4f509de 0x123f7c8dd1252 0x10144ad44498892)) (q (w 0x8044a28199076a 0x119c112891903be 0x113a0ccc449096a 0x98c0cc440586e6) (w 0x7ee06381fa8333 0x102c19bc8dd066d 0x24640db81ab023e 0x66413187ad13f6))))) (w 0x87410087b3070e 0x89f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1522279351851835399),(2,174),(11,8296332496021207130562548075782162),(16,1491030),(17,9187577560622870315190),(23,1094503917638443208),(25,65289410679054060817121415),(26,596739995343826685928989139083),(27,139104396075184),(28,12886425686),(29,1139547611231649980),(31,132505983983792),(33,9335174031209743712409),(36,126033247002113479417102347),(39,96768768655499),(41,1094478076094898315),(42,127001244287006),(45,1819510327235371014),(46,851280946833703062),(54,9298280541963551178928),(60,15237276345301798739990),(61,1139547611231781084),(65,134156727853234),(66,842270998598467723),(67,12550750362),(68,12215058455),(69,708186330525489717430808944659),(71,68623707732133345900019043124610875426),(72,34456821090471478885957638),(77,103366643605651),(80,5131915129334377353029298560565280),(85,9298240006266356580493),(88,139104932790425),(89,1012654900665982928595003260938),(93,139102986404025),(95,299615645461932311582263738393),(106,1139544862452318386),(108,139104530170013),(116,34457485285851971472023562),(117,1080966727188471920),(119,864774693553692697),(124,1589801458478759958),(130,136355683713113),(131,1085497268072161446),(134,86322065784966),(136,1801508028521791572),(139,2089306092920087586909012038434833),(145,10470162465),(154,85772108693537),(156,160950038533970314825782403086),(157,1121529913583386811),(159,10201727009),(161,19647110820264355939172366),(169,1139543212648169648),(170,8929215040155234287762),(171,194621209395299),(172,1819509227992186914),(176,139104530219191),(177,1324114368224616454),(182,16912957470),(183,1139543212648243401),(187,7302553858654636807934968194465862),(188,12618099930801560543254),(189,239478555724302879372056982676053456799775627191435274),(192,931039717331005828323848421448),(196,136905507012824),(197,1135039063265132714),(199,16241868886),(200,1116998272919207993),(202,4103505916690493054526937070523963172245274690),(204,1139540461050323119),(209,16912957526),(214,960738188240665845361017094161),(216,117269494288329120636485649),(227,1378164162030886930),(233,842273747041968275),(235,1094477525801844870),(245,9297807599670978142223),(248,123314123386405015691821122),(253,76472712375753127551434887),(254,56524034381555443589931159),(255,1053947873034772511),(259,8855301942727717208203),(267,122105197422657603369189401),(274,16980476089),(313,8523265060698026549423),(326,14794739153262386675778),(332,3579060206902842753046),(336,12027736550504451858438),(337,9335137998015013806255),(340,12618009843415447429145),(349,4464548965583463874585),(350,1094503917571219657),(351,1117024664487215270),(352,995407130697097394),(353,73449143452635238231269527),(354,1139543212648112304),(356,106115489988761),(360,1486246156249423882),(363,133053189316722),(366,13245271208861257801798),(369,307042076882487431396084695084),(371,8296213655892576140887563882962958),(372,139100771729562),(373,1139544309341053106),(374,12953559070),(375,12886147105),(376,1135039612953886896),(378,128655746220065),(380,9335137998015349522633),(393,76473524199148099456163994),(394,11806208973589243486237),(395,132505379938449),(396,19647258430245742634549270),(397,12987016787981905428497),(398,1040432681274704047),(399,1085494517279613073),(402,1271282688770091462077457424766480533688680471),(403,34156139337730741036646417),(404,1522279351851835410),(407,26296202859679909463449626),(411,594254744355939261352472084512),(413,1139544312159985847),(415,16617236399593237087901235419493253126),(418,1117021362931826777),(419,10201538649),(421,10551785325185745502233),(422,23879015370781403396653070),(431,1020135437826175646525613670425),(436,12987052816778052313120),(438,136903761952921),(446,15054083459546891345990),(457,307039356319737415769300418588),(458,139104530301141),(459,6936818046012461826194),(463,102266796138550),(464,1139543212648243404),(466,36574286124867380446691360),(471,14942159955973048975366),(476,3579064710499651502097),(477,206716307021912),(478,995407130697097386),(479,1121528813870317752),(489,1044962119425318983),(494,15089945614032249954338),(495,13208413748962376736809),(496,16241844338),(497,37481017459623293352304658),(498,13282196222757367775272),(499,1139547611231772898),(506,1139516821147631786),(507,9298276032309361516649),(509,93696068076206599713513494),(510,103366643826845),(514,134156727894237),(518,10551929453568162258958),(519,869297544366366874),(521,1058442681200550027),(523,1085496716571312273),(525,139104395952333),(527,127008760971398),(530,710614156725252678529719926816),(535,9187577559523492864209),(537,139104597278905),(538,138555110015096),(544,20106906128769766346185588702034739225),(546,710654055225011278907630157849),(547,1139516820946133137),(548,12953542839),(549,14832697501),(551,76471679358092697404317793),(557,100949475365906288218857546),(558,15089733908562725388294),(565,8928926755893415239707),(567,139104060408021),(569,9298240006267967611082),(570,1020099166546597742856454406176),(575,16980533405),(576,12322934001327489499150),(587,1837536825339363386),(591,127006881923177),(593,37783396393906147640672288),(594,12212194982943049449538),(595,8357145076113027251948350610014240),(596,1089933789302071357),(597,1094503914618151051),(599,55497419007051623021921723318199173186),(600,34156139369260888915304480),(601,4549863866991713334727723922855662039916445762),(606,14351864145614343323654),(607,1860017436120989718),(608,163425615864559321056148537350),(609,134703127953568),(610,1769969632091111458),(611,1805998429110075426),(612,1842027226129039394),(613,3449143),(614,34156139261156903793066016),(615,3514655),(616,3547423),(617,4464580488031405129753),(618,3350793),(619,9335137998013805895825),(620,12987052816778589241376),(621,3481873),(622,828762948562706598),(623,3350805),(625,3514649),(626,3547417),(627,138555110080632),(628,12282282134),(629,188022327369750),(630,3416349),(631,3383583),(635,1116998272918749241),(636,1058448728514674830),(637,1860035030454779926),(638,3187043),(639,307042076882518952193550516258),(640,3187015),(641,1612380482799722566),(642,846779546028261515),(643,132506923581645),(646,3350823),(647,113652751979878864227467320),(649,1819518576525467666),(650,1139543754282836055),(651,16644243545),(652,1292586425543950368),(653,36574286084320138514137113),(655,3547447),(656,3383611),(657,3416379),(658,3579060201952221806617),(664,3547457),(665,3318091),(666,36574286156395326617550880),(667,14942313105852063088706),(668,31435871780660690543067206),(669,34155991763778151360233489),(670,1085473625417654417),(671,15052993570294320398402),(672,8892389092256518381710),(673,3187019),(674,1053945679448522926),(676,8633918497494601515146),(677,3383631),(679,24181431311140196295327758),(680,85771571437601),(682,3187027),(685,10551893412126692425745),(686,10551929453568162258970),(688,139104060145843),(690,100957481266335730660638790),(691,16242262141),(693,139104932790456),(696,138554573144176),(697,4464630027627306311705),(699,1950089428668399638),(700,16241868830),(701,16712007869),(702,16926990841650492131713038),(703,3449191),(704,4612122915974116999197),(705,842269899086766219),(709,828762948495417479),(710,1544778107864006670),(713,15704997974),(714,139104530170044),(715,1094477526070108243),(717,1121502421899804825),(722,1292595222710714416),(724,139104530301116),(725,1121529914053157080),(728,1040432681274515591),(729,596758433233301074223644999712),(730,11806479192865622130720),(731,8597223194669492920498),(732,12685074598),(733,139104932921527),(734,282280555201983913344918634514),(739,116009685147786),(745,1139542662825083059),(757,1062978718233125003),(773,29319698144469983294652438),(782,1035930179346415643),(784,1508759207389298720),(789,3579060207452397232153),(803,1116992773347090489),(816,1058448728716075162),(819,102266796220470),(820,100615582834826),(821,123615100291544634567647238),(822,6752296554381175873682),(823,8929021365024385925136),(824,1040428282691068039),(825,911198831244116011604052148272),(827,139104932823227),(833,1139547611030438076),(845,102262702284858),(902,8855473044873370263623),(916,12322934001327489499206),(917,136905506881719),(918,3383655),(919,2629919),(920,15237447501882203758617),(921,1117019159009239136),(922,1292568831210160160),(923,1950094376537817120),(924,136905507012801),(925,1072112597870639041122626953241),(926,3449209),(927,1058449279075868826),(928,1094503917638443206),(929,1094498966815457414),(930,299615645461932312132019552281),(931,36574286124865180886564896),(932,12986944725439260139551),(933,13872496542763753201752),(934,29319698112917294823981078),(935,8633913992245169733770),(936,3514711),(937,1139540462862344379),(938,1080943081916342302),(939,3481959),(940,106114684551321),(941,1094503917571219660),(942,102815746203675),(943,8855301932278463569979),(944,136903694672038),(945,12886081569),(946,26297162157928485549760526),(947,10551974489564368805902),(948,1139543212648366288),(949,1139547611231568050),(950,1139543212648317130),(951,19647258394216945615552526),(952,1121530463808848073),(953,3514721),(954,2892097),(955,29319845686888028321480733),(956,3481935),(957,10537361542),(958,1040432131049119914),(959,3383607),(960,36574286084320138514333728),(961,139104932921560),(962,2810167),(963,3449175),(964,2810143),(965,1292581477405999126),(966,3383639),(967,26599578134303431016529945),(968,1292563883072307222),(969,1292563332980850710),(970,26599578134329822517215302),(971,5608458770086332391440),(972,1040432131183337622),(973,16980353224),(974,136351656386614),(975,2892119),(976,138554706690072),(977,14315123807345938333762),(978,1139547611231617208),(979,136905506881689),(980,29319845722916825407553568),(981,1062978718233223343),(982,1085473625686343855),(983,1139547611231699122),(984,131951596798041),(985,16980345011),(986,9298280537558256320614),(987,1139547611231748312),(988,2744607),(989,792729753094414482),(990,1657454966879428688),(991,139104597016685),(992,26599578080260235488075790),(993,1044962120432017583),(994,1040432130981970062),(995,8929061886975671803965),(996,127008760971407),(997,1117025214578606256),(998,842274297670213779),(999,11806461178467179749408),(1000,3481969),(1001,6936818041062713122950),(1002,5821675550570462672554387705298976),(1003,12550873242),(1004,8929043853335708835897),(1005,247607956756593337525648572422),(1006,1693488165703065656),(1007,138554170064950),(1008,102814740201606),(1009,86441775126610894857117713),(1010,1085463728604979342),(1011,13872496542762075086873),(1012,133603280773290),(1013,129207784038539),(1014,13872496541113814548536),(1015,16107307089),(1016,12953297049),(1017,1058448728581857422),(1018,1139544862318485724),(1019,864757652734271518),(1020,586850076478031976435410927754),(1021,19647258430258388293386262),(1022,16980476124),(1023,1589819052812451862),(1024,1134992876326101023),(1025,11437373169657520209951),(1026,1693481561116835896),(1027,1139544860908855483),(1028,1094478076094898330),(1029,1099011915513651410),(1030,13872496542762007986201),(1031,106115154313373),(1032,1058442130840731787),(1033,1040455771018903687),(1034,12953452704),(1035,1094477526070509718),(1036,136905573728361),(1037,1094477526070542490),(1038,11806461196059701379097),(1040,12987016787981636993041),(1041,34156139369260889183739936),(1042,12986944727638752886809),(1043,26599578134303431016529942),(1044,76171292834334579537576138),(1045,1292586425544015904),(1046,10551929440923711389721),(1048,101167351931027),(1049,871585959133831136440144814112),(1050,16926990841650492131688462),(1051,136905573990589),(1052,11806479192865420607517),(1053,846779546095444138),(1055,29319698144468883111936022),(1056,136905506963643),(1058,16443203754),(1059,29319698112917294823981070),(1060,103366643761299),(1061,10551803340134145040406),(1062,133605830893746),(1063,16241868878),(1064,1099011914909311159),(1065,129207784300683),(1066,1139547611231772903),(1067,710654055225011279457386168352),(1068,1616840650576674838),(1069,29319698112943136233275424),(1070,1544765462205054998),(1071,73148867559747532437585942),(1072,102815746965565),(1073,1396214294534086678),(1074,16926990841650492131721238),(1075,136905573990579),(1076,61057026490673648194666635),(1077,1855536378965327904),(1078,26599578134303431016497166),(1080,26599578080260235488083990),(1081,26599578080272879938953242),(1082,571996609764109550677930729494),(1083,136905506832567),(1084,98416425255046),(1085,15704498272),(1086,1040432681274695830),(1087,1020139065046356348182167224352),(1088,136905506832571),(1089,134706483708114),(1090,6567734513308464062525),(1091,109413756493959),(1092,1139547611231781064),(1093,16309305554),(1094,3288653839),(1095,133606435250386),(1096,849303339624973870246088081440),(1097,13208413754460270772294),(1098,1121530463808970936),(1099,7626953570371634206016490371997718),(1100,215419400557778545337688121373),(1101,136905506881720),(1102,136905506963639),(1103,139104932823256),(1104,136905574121651),(1105,1121530463943221474),(1106,710650428004830577800832614425),(1107,13577312602188029493265),(1108,15772115115),(1109,1121530463741853880),(1110,12617969311018801094687),(1111,139101174431920),(1112,827042477460455760500823244872),(1113,1085494518957547718),(1114,1094503917571063974),(1115,126456722677824),(1116,1085473625686147217),(1117,1094503917638443174),(1118,132506990485703),(1119,102265051004955),(1120,1094504467595583690),(1121,5132048827160851628984501339897878),(1122,139104530219186),(1123,1504253408134668358),(1124,103375628089503363965288518),(1125,1080966175620202523),(1126,139104396075228),(1127,594267439663465209145850069019),(1128,16912957536),(1129,869298093920854161),(1130,139101174431904),(1131,12987070831177165439005),(1132,139104597278907),(1133,12550873258),(1134,131951059804241),(1136,1139543212648366256),(1137,819711762869313590),(1138,1139544862251368636),(1139,139104932954299),(1140,76473561182700542774075563),(1142,9335133471323024908448),(1143,139104932954328),(1144,1058470170803527855),(1145,1040455770549117063),(1146,129205166882877),(1147,129205167055002),(1148,1139543212648104124),(1149,16443203767),(1150,12987016787981905813536),(1151,13577348635934797389872),(1152,128653061865561),(1153,16242262046),(1154,139104597115068),(1155,1139544862318485692),(1156,8670811983992216232071),(1157,136355549880537),(1158,1089954680358510679),(1159,9150449805020680085568),(1160,1058448728514478119),(1161,129208119345182),(1162,134705946517679),(1163,14564303000),(1164,139101174423728),(1165,1134986279256858705),(1166,702640713217220636),(1167,1053944579198673062),(1168,1135033558256771143),(1169,13909241392326823297038),(1170,74962293209700666021634215),(1172,79172421288017),(1173,9150675058121249792105),(1174,1058449279075877039),(1175,12322861933837510909966),(1176,1062978719843836079),(1177,9150666051479267631279),(1178,10551893412126692392977),(1179,123615100178952994481725446),(1180,1035927981665935530),(1181,1292624905967648790),(1182,1094478076094898346),(1183,1094477526137757831),(1184,102816686727318),(1185,101167351849095),(1186,1040432681274720431),(1187,842269899086971035),(1188,126449676247070),(1189,11437499272096421175318),(1191,101167352037523),(1192,12987597757831394820128),(1193,139104932995265),(1194,1139547611231748280),(1195,571996609764109550677863374870),(1196,1139544861982597307),(1197,16242262202),(1199,102264782405655),(1200,79167052046361),(1201,11437373169657520111647),(1202,10552181672741024563231),(1203,11806208974138932191257),(1204,869298093920878737),(1205,1099011913835569335),(1206,12322888959833724805134),(1207,1139539910891790493),(1208,132506923409578),(1210,511805285337479961771746383863414536937506),(1211,13577853039091116417041),(1212,623997043955390235263103795302),(1213,1396207697397170198),(1214,96768768655375),(1215,16913416426),(1216,26296534923593984359268377),(1217,16309305531),(1218,136905506881729),(1219,128107668996248),(1220,1121530462466408600),(1221,9335169527061433745520),(1222,139104060137655),(1223,100617260572822),(1224,16242262094),(1225,1139540460714811570),(1227,129758144053387),(1228,123314123386407213708361757),(1229,102816619372694),(1230,10588994084000590200861),(1232,138554572750960),(1233,16241868896),(1234,113643491624268673533354039),(1235,134156727894201),(1236,115459056443467),(1237,12987016787981637378080),(1238,12886179873),(1239,105565599457344),(1240,105565599539264),(1242,16242262102),(1243,8633945489401927565418),(1244,15704997966),(1245,136355146842232),(1246,15704997918),(1247,16913416378),(1248,1139544862251368641),(1249,16309305533),(1250,16913350842),(1251,128658297012326),(1252,138548935098401),(1253,128655344189494),(1254,16913350686),(1255,15503646887),(1256,1139544312495554748),(1257,9335174031757284933784),(1259,83569393803297),(1260,85772108308513),(1261,106394622395774242019573792),(1262,139104932790455),(1264,86445058993886516537311264),(1265,9298275991627162722397),(1266,1134990677303369817),(1267,1085473625686122641),(1268,1139547611231649985),(1269,131957100331120),(1270,1089950282312065105),(1271,138555109081147),(1273,9297861653862831333457),(1275,837753100084912186),(1276,299615645461932316529529192465),(1277,139101174423712),(1278,1035930174715650106),(1279,102264246001680),(1280,102264782872600),(1281,133053390454808),(1282,128655343943704),(1283,86441406101644783734988825),(1284,15680196381248863199246),(1285,126456320385126),(1286,100949475365900790123339790),(1287,22951780374),(1288,15704260667),(1289,133056612319334),(1290,11806956639297712128032),(1291,16174817440),(1292,138546787590233),(1293,702614320642777113),(1294,136351925117048),(1295,133056343523430),(1296,136355548889177),(1297,136351925076083),(1298,136355683713144),(1299,136351924822074),(1300,15704997984),(1301,1121530462198112440),(1305,7084387477404552478753),(1306,71031291808897980798419078),(1307,133056612008000),(1308,133056611680280),(1309,12483190862),(1310,96721149956649937485103136),(1311,29319845682366284873023505),(1312,73148904205551995882192912),(1313,1135033562417520711),(1314,16912072763),(1315,131947905556510),(1316,16174686353),(1317,869298093920813089),(1318,1072180897788982561040507330582),(1319,106689880549023540245159958),(1320,133603280773274),(1321,96722736381154319414001696),(1322,100059920646177),(1323,9335137974922652278937),(1324,102816619511958),(1326,11812552719),(1327,9335174026809415426201),(1328,10551803340134145040398),(1329,10201784459),(1330,16617236416925606785221221818539524102),(1331,1058449279075868829),(1332,12618117929806504124441),(1333,129205167136943),(1334,16309174461),(1335,1121515067021918378),(1336,5801155429879026014521381324292113),(1337,1090000317876396171),(1338,11806974655895244832800),(1339,8523238031402607009938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18446e85190239 0x7ec006481f9022 0x47c227863f103e 0x2b44a78919036e) (w 0x77c4e089fb040a 0x1ecc1c382630f5a 0x1fe20fdc21d0402 0x26404b81e9095a)) (q (w 0x72c4188203029a 0x27444ad4097801a 0x8743d684190133 0x72e0cc844904c6) (w 0x113e25b846714e5 0x7a408580d10299 0x346101844f095a 0x3443d98387066d))) (q (q (w 0x6ac08f81cb083a 0x5943d6809702ce 0x87448c81b703f6 0x664131840b13f6) (w 0x734249871c8217 0x42c352809901a2 0x7ec0b28167012e 0x87448c87ad036e)) (q (w 0x11240cc826313f6 0x112435489ef012f 0x9fc0db85508133 0x3464ec811f0446) (w 0x352085c1cd131d 0x1c044d18467039a 0x98c224869d091e 0x112434e848f0e02)))) (q (q (q (w 0xdfc2f585c681ab 0x6664e18a6d0766 0x20440e683b71265 0x8740b389450ec2) (w 0x73404b89be8397 0x87406a84490406 0x1a84247871283d3 0x1c844fc85e283f7)) (q (w 0x289c4fc42239432 0x88c24786a50b96 0x112404b809903f6 0x6dc0dc81ab01aa) (w 0xcac06989868133 0x26fc43b872b0e72 0x34c4e942238892 0x26411189dd08da))) (q (q (w 0x47c0f4821d04ea 0x15a441981a2866f 0x104c030811d09de 0x6641ff85c7034a) (w 0x26fc4e289c314da 0x16e406a844905da 0xcdc48c827904c2 0x87408f81e9015a)) (q (w 0xcdc48c81e90446 0xa4c17981548333 0x1441db84070842 0x13404b89330336) (w 0x34c00687610396 0x253c0f480d50b16 0x7340b3831d0372 0x14610e8199128a))))) (q (q (q (q (w 0xf5c1ff84b5137d 0x19b44a1802d0e9e 0x9cc22480c914c6 0x25140e681df129e) (w 0x59c18e81e900a2 0x262028c21d0332 0x3440f382731156 0x203c50b827f04f6)) (q (w 0x1406a821d00a2 0x25e188830080a3 0xd5a04cc1b704fd 0x34e1b180d18172) (w 0x9641fa83bd0f65 0x55622f88e481ab 0x320ccca450d31 0x784404409b8136))) (q (q (w 0x120cdc1d50406 0x63442241a38306 0x63612c81bd11ca 0x256c473846d085d) (w 0xfbc3c141bd92fe 0x1cda0e5c97f0f36 0x254451c8575041a 0x6ac0e5835b06da)) (q (w 0x16ec34781bd0872 0xfbc1cc83870e2e 0xe74311813d0f36 0x25fc4a98a370dfa) (w 0x4f64bf895b0cee 0xd8410788570ab9 0x26b43478a37037b 0xb5c3d689b50dfa)))) (q (q (q (w 0x37407981e31206 0x1ecc12e82e9096e 0x4f4391895b12fe 0xa7418f8a128397) (w 0x1e3449a83570bbe 0xe9c2ba856909a2 0x1a3c1b080c3024e 0x264416b89b51206)) (q (w 0x1e6c1c3813d0e46 0x72c1ce86230dfa 0x1d2a09ec00512fe 0x174c12141cb86c2) (w 0x37446141e984b2 0x2394261811f03d2 0x1c744c886fd061a 0x30c4bf8259027a))) (q (q (w 0x240c4ad84490d1e 0x24c3ed41e9936a 0x1e3420688ad00d2 0x15d42b4829f09a2) (w 0x19641d5883f0e9a 0x30c09987070d9e 0x223404881f6843b 0x87428a897e8447)) (q (w 0xb5c34781b3035e 0xc340f48a37000a 0x2644481813d0e3a 0x1c8a0d7c6fd136a) (w 0x9bc10782490d06 0x4f44bf853104e2 0x1bf40f48a370266 0x240c00282d70d1e)))))) (q (q (q (q (q (w 0x14541d541af835e 0x28dc09981af0aea 0x240c37e830d03d2 0x4f438e8991136a) (w 0xd841d3413d92fe 0x12dc37c8387035f 0x6ce09e849112fe 0x140f4c1bb0871)) (q (w 0xc3c1ec87150bb6 0xeac23b8305061a 0x1c642d7857506c2 0x1be422b813d0922) (w 0x124438c85750366 0x1a0c4bf421d827a 0xa4e0e4820084e7 0x25fa174c78d02f1))) (q (q (w 0x12176c95b04ba 0x15844c9431180e2 0xbb44ad897f063b 0x1d341b08718866f) (w 0x3cc30f812704e6 0xe643d9824301ba 0x25fc38a841d061a 0x1be44c882ed12b6)) (q (w 0x4f4248868b0186 0x187a139c9b51206 0x82451c8a4b0882 0x1eb452b80dd01e6) (w 0xbb44ad85450486 0x26dc4bf8903136a 0x4f424885670846 0x1410487ac877b)))) (q (q (q (w 0x6cc2ba851f03e6 0xe74256861f024e 0x26dc1de81c10f66 0x25fc19b82730846) (w 0x30c37c82ed0ace 0x240c09e84910d16 0x15dc10e41b3936a 0x26441768471041e)) (q (w 0x28dc4da868b0186 0x4f424881b303fe 0xfbc450421d9206 0x1e6c256821d0e32) (w 0x4f424881c10f66 0x1c6210ec97f04e6 0x3741bb81bd0cee 0x256c4bf821d0486))) (q (q (w 0x1a2c37c89b505da 0x12440d981ff146e 0x25fc18e8903027a 0xe5a09ec2ed12b6) (w 0x90c07a83770176 0x256c176813d0392 0xe044b540bb92fe 0x4f605d880903c6)) (q (w 0x151409e82c30405 0xeca09ec0bb127a 0x79c2dc8851139e 0x26a09ec0bb027a) (w 0xcb4064405380a6 0x1a5424a86b88137 0xd845088a268193 0x13020d9c4710072))))) (q (q (q (q (w 0x4407e864b0d2e 0x33c06682370082 0x1394136811d0116 0xd542b1853109a2) (w 0x6f605b812b104e 0x4407e864b0981 0x33c06682370082 0x139408c811d0116)) (q (w 0x11ec3c085af09a2 0x114c22b845f1376 0x2dc0de8321050a 0x26f409589c50176) (w 0x32401c821d827a 0x9ce104813d140a 0xd12176c3ed0f35 0x4f402882730442))) (q (q (w 0x1ebc2db83b284e7 0x4f44e280bb12aa 0x86c10e427384e6 0x26ec5028593068a) (w 0x4f413980510192 0x11941958452843b 0xc764a2800484e7 0x7fc09984950d39)) (q (w 0x12542ed43378192 0xe1c1d343458b96 0x87c18e83b2872f 0x271405d8161043a) (w 0x6cc305413d827a 0x187a10ec5931452 0x25a21dec60f092a 0xef41a2800504ca)))) (q (q (q (w 0x26f419b81270262 0xcde4e2811f1452 0x9f212fc25f07f9 0x48c4d68969031a) (w 0x96408f824301ee 0x63619b825f135a 0x8a42a289690269 0x47c13d824301e6)) (q (w 0x4d412a8336826b 0x4cc3804135866e 0x4d40c686c1139a 0x6340ff89cc84f7) (w 0x4d609a827b091a 0x139a065c0cb01dd 0x48450340ef9316 0x63610f88308243))) (q (q (w 0x28fa0ffc3990835 0x49409c427b8262 0x7f611f81fc8273 0xd21fac28514c9) (w 0x46a01ac0f1028a 0x157401040f18e6a 0x1be21fec135027a 0x106e1ad840791ae)) (q (w 0x6d400286710bb5 0x10760d583bf0ae2 0xc841ac829d0db9 0x10741d9870b08aa) (w 0x1c6401080c30836 0x9bc1368209041e 0x13bc3c385270ad2 0x1a2c12983fd09e6))))))) (q (q (q (q (q (q (w 0x2ec35c871b0c3e 0x3cc06e8135027a 0x271407b80f5001a 0xc84490835884a7) (w 0x1e1c05d83b308aa 0x30c06e83fd09e6 0x94c246841b8d26 0xa44bc441d827a)) (q (w 0x19c42f181a7036a 0x141e081ab02d2 0x3dc07a800d083a 0x94c24686c1138a) (w 0xab415b88c8883b 0x1c02144c3e50512 0x71c04a88ad03e2 0x1f54170816303ee))) (q (q (w 0xefc2b88289085a 0x8c405d843b0782 0x3dc07a800d001e 0x13cc3c384cb0da6) (w 0x30c23884f50fa2 0x155c28884c90412 0x13142c28509098e 0x3cc313826f04a2)) (q (w 0x82c32e8709138a 0x1b04277852704e2 0x4f420d4289891a 0x1d341558998856f) (w 0xd6c4388701074e 0x82c26482b70512 0x1074137827104a2 0x1b0409a80210186)))) (q (q (q (w 0x197407986270da6 0x13bc2b485270e12 0x94c246869307fa 0x94606e89c5027a) (w 0xd64144c3c302c5 0x14240e3850f012a 0x131c26285110b3e 0x30c4b1832f02e6)) (q (w 0x9c413681930042 0x149c1288727041e 0x13bc39e84cb0f0e 0x197438483fd09e6) (w 0x94c24686c10d26 0x4d405d843b027a 0x3400780dd0462 0x71e4e280f701ea))) (q (q (w 0x7da128ca190e4d 0x155c19480950512 0xccc4cc828d0a1a 0x25615683a7071e) (w 0x11dc23d817d0e02 0x21c4190845308ae 0x10ec393825106aa 0x1cf400781350176)) (q (w 0x283c27785690996 0x341fe84f30f0e 0x30c06e80f701ea 0x1c244e280f30c4e) (w 0x2ec44089c484a7 0x22b41ad8984855b 0x13cc3c382ad0642 0xade05d80dd07fa))))) (q (q (q (q (w 0x71a129c1c704a6 0xd8437c41c7856e 0x187c0e384070e32 0x13bc2b48253091a) (w 0x3cc06e813507fa 0x95412141c7938a 0x92450c878084a7 0x83c12184570e4e)) (q (w 0x2ec22982530d82 0x4f43ef89c5026a 0x286445642b78e4e 0x200c00c8090877f) (w 0x19e21f2c04112c6 0x2714007800d0306 0x11742d084b287fb 0x37c1c583fd075e))) (q (q (w 0x1b0420782470c4e 0xeac16f83e5041e 0x10450c8701074e 0x15a42d3855d081a) (w 0x158c3c684d10a3e 0xadc190832d077e 0x4d405d843b0e4e 0x1f7c0e389c50462)) (q (w 0x1c2432e86d3027a 0x1b04111826e856f 0x30c118843b04a6 0x157420680410da6) (w 0x4d428f82430492 0x1f7c0e380bb091a 0x226a111c9c5027a 0x88c2b188ad06b6)))) (q (q (q (w 0xc8424682b70412 0x88e09e87df0176 0x88c13682550d81 0x90c1248135091a) (w 0x271409e87df038e 0x1304020840c8447 0x1524338800c84a7 0x134411143bf938a)) (q (w 0x118c41b42238a62 0x88c2b188ad06b6 0x2ec00782ad0642 0x71c12182b70e36) (w 0x88e4e2813d0fbe 0x2ec19681a30019 0x91c1118881138a 0x4f43ef81c7138a))) (q (q (w 0x1b20d1c0bb056e 0xfa409d422387d2 0x824107871900da 0x6d4293857104da) (w 0x4743b784ef0356 0x1572036c9c50176 0x1fec293809109de 0x1c6430f820f1072)) (q (w 0x2ec21d884104b6 0x123436580c30462 0x19c36e413b8492 0x924061813500da) (w 0x4f43ef81c70486 0x68c24686b9138a 0x142c105816280db 0x2441d787fb03ee)))))) (q (q (q (q (q (w 0x1dfc2ae804101be 0x1dbc137852709de 0x341df800f0356 0x96c229861f065a) (w 0x8c409a843b03ce 0x92436586550186 0x71c12381830486 0x144e2813d0fbe)) (q (w 0x123403685db0d72 0x1b605d83c10346 0x1c642ae820f1339 0x4ec420861f01c2) (w 0xcb4006800f04b6 0x1ae403683b308aa 0x68c24681350176 0x71c12381830486))) (q (q (w 0x144e2813d0fbe 0x27140e3824304aa 0x4f4010813d0fbe 0x4ee43d870080db) (w 0xf8a036c06d1399 0x3340f98341011a 0xd9405c82150fce 0x169c2b1851f09ca)) (q (w 0xe5c51441838f1a 0xd6c27d41a3896e 0x1a5c29b41c78a4e 0xb7c19e82b302b2) (w 0x11f40a881730466 0x7cc1d383bb08f6 0x147c2b485a703ea 0x8741aa85630f1a)))) (q (q (q (w 0x1a7a0acc19306c2 0x9c2105c705092a 0x158c298826d02b2 0xd84107826906aa) (w 0x1b2c24a869682b3 0x1b44f480ba843b 0xabc04685bc8487 0x33c06681f301a6)) (q (w 0x169c272851f0f1a 0x11ec16f83330b5e 0x85422b8747074a 0x2ec21d89bb08a6) (w 0x2e410e820b026a 0xc841b1813d1396 0x8bc0218242848f 0x200a021c06d0176))) (q (q (w 0x158c0c182390a3e 0x10ec12388ad0f1e 0x1b424c81350176 0x11c44de813d1396) (w 0x8bc1148a04845f 0x552123c2091452 0x55605d895304c6 0x5544dd8361048d)) (q (w 0x26220aaca2900da 0x2ec22f82430086 0x854117404380da 0x1b40aa88d4845f) (w 0x119c0dc89c082ab 0x55412c827d0a8a 0xe920aac06d0176 0xbac05d424786c2))))) (q (q (q (q (w 0x115c041427d80da 0x4d405d89bb048e 0x82413e8a29070e 0xab422f8082855b) (w 0x11da041c06d0176 0x115c28581f70512 0x84c22983af0122 0xf9432583210036)) (q (w 0x22b41ab80e101be 0x1cf42ae840d1096 0x15b4268851f0f1a 0xd841d385750ad2) (w 0xef404180431376 0x10ec1c3839d1452 0x87403681350176 0x9f44e589bd0186))) (q (q (w 0x24d44dc4043827a 0xc04a40838186 0x6c42aa847b02fa 0xd5c1d383ab0716) (w 0x1e1c2b48477115a 0x13cc277873d0996 0x51c1a283bd0106 0x82c05d843b0296)) (q (w 0xe1b080c3043a 0xd8409e822f1395 0x9f402182431376 0xe2c25e81b08107) (w 0x10341d383ab00ca 0x1e3432584d10ad2 0x38c07080df0ac6 0x256061882706aa)))) (q (q (q (w 0xc8422984570005 0x51c1a283bd012a 0xd840418a050296 0x272c0aa81350176) (w 0x26f410e820b027a 0x9f402182431376 0x6f2001c27d1452 0x564514404386ca)) (q (w 0x26f406181350642 0xc064813d1396 0x25600181b28107 0x10400d81510fb5) (w 0xd5c0c981730126 0x157420681f5115a 0x134428f878d04e2 0x11ec2d785a70a62))) (q (q (w 0x114c22b80950f02 0x4d405d820f0106 0xc064821d0416 0x4f44e589bd0186) (w 0x27ac4d589b88037 0x9b410488951452 0x14c42b481a30492 0x30c1aa85630f1a)) (q (w 0x2412041c0bb08be 0x1e943db83ed03c2 0xecc190808306b6 0x26ec3d7845f08a6) (w 0x272c4de80c90036 0x1b409a813d0176 0x3dc04240038006 0xe0412e83128037)))))))) (q (q (q (q (q (q (q (w 0x1b405d837306fe 0x119c22940038006 0xe05d800300da 0x6ba036c7f70c59) (w 0x10404840838eea 0x2460d5897c810b 0xe09e80030041 0x1912049c2630b29)) (q (w 0x290c1e2409583d6 0x28cc34e40df8e5a 0x276450d85f8826b 0x17bc10d86a8827b) (w 0x240058072828f 0x1b6036864282a3 0x1a3435d820f0e3d 0x56610d874482ab))) (q (q (w 0x24a20b9c20f0b69 0x2fa0bec2ff0902 0x24d42ea4193842a 0xa741a941a392c2) (w 0x6ce10787fa8363 0x227a0dec77f10fd 0x7ae236848305da 0xd62109c48f0d81)) (q (w 0x32117c1f70f0a 0x90e10f818d0b16 0x18ea13ec70d0dbd 0x15e2144c6890186) (w 0x268c501830d0c56 0xe643fe42ad86da 0xab4159c419055f 0x26fa156c9bf0176)))) (q (q (q (w 0x16a15bc0bb0566 0x200c0fb83af0422 0x8e407280e70a3e 0x4b44d5874d0aea) (w 0xc3415b836d1406 0xa7c2bc89a30186 0x1b3c1ad82ad053a 0xaba02dc6a70cb2)) (q (w 0x2ec4df83a1082a 0xab61f0868e8423 0x8440c7871d00b6 0x6dc11588ae80b7) (w 0x19ec3d989448423 0x5ec104820d1312 0x172c23682110d2a 0x139408e893500d2))) (q (q (w 0x15d4002853109a2 0x4b414e89ab0d42 0x280c4af830d0c56 0x2ec1d0836d0d4a) (w 0x1a5c325835b137e 0x16c249862f0d3e 0x2ec15989a3031e 0x58a02dc84f137e)) (q (w 0x200c0fb850b02ea 0xa7414f851f075e 0x15d4073823901ca 0x30c1d5874d107e) (w 0x58e24986590d9e 0x5d602d889f137d 0xf6414e88cf0a49 0x4f42418a1f06c6))))) (q (q (q (q (w 0x7ac20584151406 0xe7447780b108da 0x15e40c789a302ea 0x16c4df80bb109e) (w 0x5d6221835480b7 0x63e34a84930d79 0x14c413881ab007d 0x164c0a088250aea)) (q (w 0xdbc0648a29140a 0x254c3db82090742 0xa3c1c3805b12aa 0x199c349403f87de) (w 0x836231805a83d7 0x8460fd8a430a71 0xe601c80510041 0x8ae2bd885507e5))) (q (q (w 0x17ba157c1d90ed5 0x1a7a159c605091e 0x7ea15bc709091e 0x27141d683b1078a) (w 0x4d40a0821285d7 0xc3435741358566 0x290c01c41418d76 0x16c14b874105db)) (q (w 0x4cc0b64313938a 0x9bc250842a867b 0x11cc1d683cb111a 0x1cb43e88729059a) (w 0x15a42b785310a96 0xc3419e88fd0aea 0xe1c35586a50d2a 0x70444c433d938a)))) (q (q (q (w 0x30402384c086b3 0x46c08e82ff017a 0x15d42b484d10a96 0xfbc0c443978752) (w 0x261402d43a180b6 0xcf40998396877b 0x7ec17683bd0d2a 0xe843528829061a)) (q (w 0xe8c07d8375138a 0x5b4468828f0522 0xe432586970332 0x209207dc38700b6) (w 0x290c096828f8ffe 0xdbc15e82b312be 0xe41c380fb06b6 0x23440b689c500b6))) (q (q (w 0x30c10281ea81f7 0xf2c1ab815b015a 0xeb40fd8a43045a 0x1e3439684031182) (w 0xe9c14a856905e6 0xe1c1ad834906e2 0xdd44e2805b0072 0x3ec225860f024e)) (q (w 0x7aa148c16d11a2 0x16c01c80c310ee 0x83424342bd82da 0x27dc147420d8522) (w 0x83411680390566 0x112c3078127070e 0xaf40b688d101f6 0xfa4239420d86e6)))))) (q (q (q (q (q (w 0x834521802f0762 0xe44e2837501f6 0x15dc33d402f80b6 0xdbc0fc857512be) (w 0x1edc1ea88fd0412 0xfb44dc86a512aa 0x1e6c0e0869d007e 0xe1c1d883370006)) (q (w 0x16c017845f080a 0x3ee01c829713fa 0x18ac2f7836f0161 0x1a6431786a5061a) (w 0x3ec3cd869d007e 0x1e92017c02f0072 0xabc4c4403f855e 0xe6422f803f06da))) (q (q (w 0x262201fc05b06e6 0x16c1b9845303b2 0x272406f886a8163 0xdb4242839b07b2) (w 0xe1c1ad80b1045a 0x2344017848f0072 0x202c0fd8405075a 0xfc1b989c500b6)) (q (w 0x37c096886a8163 0x8b41ec82b313ca 0x7ec05884870906 0xe1c202880b075a) (w 0xbc247805b0072 0x23440b68373138a 0xbe02d8463007e 0xbaa01fc8190421)))) (q (q (q (w 0x30c1d88a4310b2 0x271402d81eb0046 0xeb41d882108047 0x8c43b889d0642) (w 0x2714242816d07b2 0x141a011c05b08c6 0x27141ec83f305d6 0xe411680228163)) (q (w 0x118c451402386b6 0x3ee011891681bf 0xc40bb84d50b11 0xeac0678299061e) (w 0x1ce410481351356 0xf640ae815f090a 0x1d5c2b482eb0796 0x158c2af878d09ca))) (q (q (w 0xadc23880b901a6 0x66423182b306b6 0x8c3ad8a4303f6 0x37c1d680fb11a2) (w 0xfa011c05b138a 0x7ac43b82210642 0xd6c06f83ad0046 0x271407d875b08c6)) (q (w 0x123c2f1402380b6 0x8c01c40318b96 0x290c1f683128047 0xf64281403f8072) (w 0x8c0c4805a81f7 0x15fc17580de826b 0xfbc4d087290a9a 0x16c01f813507b2))))) (q (q (q (q (w 0x23444e28199059a 0x11844338452807f 0xb4c1bf803f052a 0xfe02d89c50046) (w 0xfa419580b10529 0x157c4d083850eae 0x14941ab830d01ba 0x6640b680b70c56)) (q (w 0xbc01c8363007e 0xfe15988d100b6 0x664186862b02d9 0x234401f83ef1342) (w 0xfe09a82b30072 0x290c058c3b101bd 0x16c4e28039007e 0x8e02d80230f4e))) (q (q (w 0xc16384150455 0x1ec44f87b30af6 0xbc02d80230076 0x22b447182888047) (w 0xd4c4a4835506a6 0x1b6c47f86e2805f 0x6c201dc42b061a 0x81a01fc9ab0f3e)) (q (w 0x934357405b830e 0xd941af407b8c2a 0x4d611f800281bf 0x28920aec1e30865) (w 0x1bcc09086030216 0x1aa40718119015a 0x157401c41778c4a 0x1aa407181770d22)))) (q (q (q (w 0xfec1aa41778c4a 0xa0c4c78d0efe 0x1a720fcc0bb039e 0x186431c86b30272) (w 0x19c50484f48273 0x1a52103c935061e 0x1302106c0611222 0x7d44a580190082)) (q (w 0x147c3b381190116 0x11ec2d784d109ca 0x1da4360845911ae 0x193435683ab060a) (w 0x6605a80cb06d6 0x1d9c0fa894b0419 0x83605a84d10a3e 0x11f41ec80190281))) (q (q (w 0x8342ba85af0756 0x64433e86bf06d6 0xcfa00cc5f10196 0x6400240cb856a) (w 0x1de44b686b08033 0x1732106c11b09ea 0x184106830f0622 0x22d435786b70c62)) (q (w 0x6c2108c0270052 0x151c0f882d10b1a 0x6c4011890e83e3 0xc1c4b6854d0f0e) (w 0x1a5433580e703e2 0x1ad43b2867d102e 0x17320f8c64d0d5a 0x81c01180051212))))))) (q (q (q (q (q (q (w 0x8ae1b0834f0d7e 0x1734187862112d9 0x7c4115800500e2 0x3c1fc80610422) (w 0x1adc3588631004a 0xa445a88b70d5e 0x1d8a007c6b3004e 0x432007c00f0622)) (q (w 0x75c3304027809a 0x1a540a98212821b 0xc140a080f50376 0x834006807500e6) (w 0x18c403080dd009a 0x1d600786af0d66 0x123c0dd81530d81 0xc3c0a080050b9a))) (q (q (w 0x1acc071820d060a 0x1bc08641f18d5e 0x25b418785cd000a 0x3c03084f50ef2) (w 0x2b40cd420d8d66 0x834206811d0cfa 0x1d40f8820d8d2a 0x18c40308611135a)) (q (w 0x18410640758d5e 0x11fc36041f18d5e 0x18c40f8820d891e 0x7c60078075004e) (w 0x1bc086820d0d29 0x9c0f88763000a 0x202a013c00f00ea 0x1fac006832d1106)))) (q (q (q (w 0x3c01386b70762 0x9543f4400f8d62 0x1d63f981f8804f 0x1bda086c36106a5) (w 0x7c6375871109b2 0xd4a106c3470a35 0xa5c06942118f1a 0x8ae0b482be8427)) (q (w 0x158c3c68531094d 0x8fe0c2818a845b 0x6e40c580270769 0x235a0c5c1850fe6) (w 0x8543c8424d86c2 0x1bc2144c0b50696 0x130c25b428f8186 0x5261ce82650292))) (q (q (w 0xa4614e836106ad 0xabe2c784a90855 0x23c215ac73f0d4d 0x25d215ec18501aa) (w 0x9ae383865904d6 0x10b410c82e109fd 0x92c13582710852 0x198210cc7070cb2)) (q (w 0x9bc35e426b90f2 0xac01284f8858f 0xb8610a81f485a7 0x61446d88450909) (w 0x6ac0dc82c685d7 0x3461b280d0858f 0x1bc2176c29d0de1 0xb1c33a42f38aba))))) (q (q (q (q (w 0xb1616288f8858f 0x1dda01bc0370175 0xe7437e862313da 0x6ec35e88cd070e) (w 0x2ec01b81ab0372 0xc4624787250cea 0x99c16b87d90141 0x28601187230cea)) (q (w 0x137c081808d0149 0xb8c4cc836b032e 0x13b43b983691356 0x8ec1c585290a5e) (w 0x1f1c3bb826f099a 0x11d429080a10c46 0xc4438e87070d9e 0x123c39283f90d7a))) (q (q (w 0x1bf411880230e46 0x23418686fc811b 0x2ec188871d0dc2 0xb5c347408d8356) (w 0xc9c1b086f08143 0x19bc188871d0356 0x1c8c3fe840b04d2 0x23413184b708da)) (q (w 0x29624787250cea 0x1344370855b0c81 0x2941c3831b0aea 0x19bc188871d0dfa) (w 0x23633a808d04d2 0x80a052c0230e45 0x8c40114103844e 0x1b840c986fc832f)))) (q (q (q (w 0x1c7438781970e46 0xbcc32041938622 0x92416486bc84d3 0x1f44293823b0432) (w 0x13d427785230e7a 0x180413484f109e6 0x1254495808d0326 0xc4438e81970e46)) (q (w 0x28633a80a1091e 0x224c18482ab0519 0x13f41ee81570ce6 0xce42ce859f0b46) (w 0x1f4423e84790a1e 0x14ac296872d0e7a 0x1964107826d0a4e 0x24ac38787070d9e))) (q (q (w 0x1242c841938e46 0xc2420882cf084e 0x12f429b806100b2 0x57c14d84c7034e) (w 0xf1c44983df02b6 0x16742cf84fd02ae 0x11e428783390a26 0x1b3c32c873d0afe)) (q (w 0x1592024c6750e0e 0x224c16e828d0562 0x14cc27e815705da 0xce4289859d0b3e) (w 0x1c1c36784790a1e 0x46432040598a9a 0x1cb417683c903de 0x12427980590b4e)))))) (q (q (q (q (q (w 0x1b84387808d091e 0x1c740cb892b0e46 0x2840e184950622 0x1dcc4d586fc8093) (w 0x24ac024847d0b5a 0x1c7437081970e46 0x52c42f40498622 0x8540f6827f0c02)) (q (w 0x64c35e80490412 0x234188871d091e 0x12540cb87230dc2 0x12615680a10466) (w 0x19d416b828f0d1d 0x69c0b3804880b3 0x46c2ae80610d1e 0x1b82024c08d0cea))) (q (q (w 0x15a401181051356 0x1c7437e804909de 0x12637886a70622 0x124046c1850175) (w 0x23da050c67502fe 0x92433a82c7128e 0x1c8c48a848682af 0x19d44d5835b06c2)) (q (w 0x1ecc44a883282bf 0x24540dd80f306ee 0x55c49682450482 0x1b8433a815f0e3a) (w 0x2974218871c82af 0xd6c1a6845b0912 0x24c43918873059a 0xed4148829d0812)))) (q (q (q (w 0x15a446d81570e1e 0x13bc3c387790a4e 0x46437084f309ea 0x2ec16b80590d1e) (w 0x1bc405086fd0cea 0x26ac1b080a482af 0x156c0308a40814b 0xda0afc6750236)) (q (w 0x149c4df8235058e 0xde353815f09de 0x15d426880590231 0xdc052871c82bf) (w 0x124378815f0dc2 0xde37e80a102ae 0x180435e866f0eb1 0x47c09681330262))) (q (q (w 0x198435340498cea 0x132c0fb81c10472 0x2ec16b84f30d1e 0x1840ad8059023a) (w 0x37433a81a50342 0x28637e8049006e 0x8c11b87cf0e45 0x1a3c0c285270d4e)) (q (w 0x47426e80bb09de 0xdc33a8061033e 0x1c8a052c6fd0092 0x8c11b82390366) (w 0xb5c03a868f0d4e 0x1af405080a50cea 0x12401b81450eb2 0x26fa050c0590dfa))))) (q (q (q (q (w 0x2a43eb810f073a 0x51405080dd03c2 0x177c37e8049006e 0x23604688da8143) (w 0x6840e0893b0239 0x1d40c2866100c2 0x90c34780c30176 0x38c35385830de2)) (q (w 0x19d42ef80a10c46 0x1bf4024803701ba 0xb441ae84a48143 0xeac02382db014b) (w 0x1de42b482ff0752 0x19c49a84f509de 0x1bc437089ed0532 0x1dc05d805907f2))) (q (q (w 0xdc38386cf0142 0x292023c6fd0092 0xea41d5803d05ca 0x1de42b4807d05fe) (w 0x24d427a84ef09b6 0xea201ec30f00ce 0x149c2b4826f055e 0x13e41e683b480ef)) (q (w 0x1c8c4df823f05d6 0x1bf433a83610a2a 0x1a9a03ec6f10176 0x18403e816311ee) (w 0xc3403b84ef023a 0x177c33781bb0e3a 0x1bc43708299007a 0xb5c02c83f90d1e)))) (q (q (q (w 0x19d438386cf0176 0x1bf4024803701ba 0x11e023803d8356 0x19d405d82370569) (w 0x3a202cc24901ba 0x16401b40778082 0x24b202cc6fd0092 0x2ec4df866103b6)) (q (w 0x12401b80dd0cea 0x1a9a01ec03d0dfa 0x1f612e826708d6 0x26044f681490d79) (w 0x38c11c81630c46 0x1b84486873f0d4e 0x2ec16b868f0de2 0x12401b80dd0cea))) (q (q (w 0xf403e86010dfa 0x1bf4024803700b2 0xb4201bc641008e 0x150c15088b10002) (w 0x6543d184af0a02 0xea41b48367071e 0x152c3e887730756 0xc34293852d0a5e)) (q (w 0xf612a81be8003 0x6140e488db1289 0x1e6410f8a62808f 0x63a024c00d128a) (w 0x12404e81e308a6 0x1e644a28051008e 0xb445a818e8093 0x59c02887990092))))))))) (q (q (q (q (q (q (q (q (w 0x11c0c781cd008e 0x24d2016c0510cc6 0xb405d40498252 0x1f60e6894480b3) (w 0x1640e6802d0005 0x276129811880b3 0x286302848d0bf9 0x2961d885070eb5)) (q (w 0xda094c8b5006d 0x275c2fc415787ce 0x24b409a883a82bf 0x4d612c8a5104b2) (w 0x58e2e480670d01 0x5fe2f080670dc5 0x6e4013846711d1 0x1cfa013c259026a))) (q (q (w 0x211a07bc25901ee 0x16942ae413586b6 0x4d609a86850df6 0x170c31f83270c71) (w 0x1fbc06d835b026a 0x13e4030801f029a 0x3dc00682d302d2 0x21240ee82bd076a)) (q (w 0x61406e81090482 0x201c472840b0e7e 0x964028802112b2 0x47c0db81ab004e) (w 0x3de0dc88ed04ee 0x3dc0ef89150005 0x3dc046827881ef 0x14013c259004e)))) (q (q (q (w 0x178409886fe811b 0xc3c41f40f78c86 0x100406a4109853a 0x12d40ef82c081ab) (w 0x35612c80d50ea6 0x24d208fc77f09c1 0x2d402441358f26 0x36c2cc860309a2)) (q (w 0xf6438f890b114e 0x36e48384e68093 0x1b8c06d804907a9 0x1784169892d0356) (w 0x22d40ee869111b6 0x190c0e481df030a 0x24540e780da8093 0x6fa06dc8f7047a))) (q (q (w 0xed4478823f01aa 0x8f449680db039e 0xa400f804911ee 0x24b4006819d00e2) (w 0x23dc026823d013e 0x1afc09780f08053 0x54401e87ba8093 0x614014824111ee)) (q (w 0xf403887e0807b 0x251a01ec8f7009a 0x27e47b81850376 0x6e402440d5807a) (w 0x17840a887bb0356 0x374030803d01aa 0x61401482410492 0x10d2014c8f70c86))))) (q (q (q (q (w 0x75c05d403d811a 0xa400580090006 0x1c4037800c8013 0xf6014803c8017) (w 0x26a2024c0290175 0x1f2449783a9089a 0x1c440ad87790ad2 0x81c09a84f509de)) (q (w 0x75434880c3081a 0x1bcc03080030382 0x35637186ff061e 0x9400f81dd01ad) (w 0x340a7835b0a2e 0x37402680f3108e 0x1bfc18780d50006 0x1784371864300c2))) (q (q (w 0x2c01e804901ee 0x322004c0290012 0xa644cc400b83f2 0x7e0358115126e) (w 0x2b405b810b0be1 0x150434a40258d62 0x20fc07185cd0282 0x3c0128871040e)) (q (w 0x1ac430886af116e 0x144d686310d66 0x3e005802d0d6e 0xd6c1b0872b0d7d) (w 0x9635986b1001e 0xd8c35f87a70be1 0x1acc014c35b06c2 0x23dc34a402d8d62)))) (q (q (q (w 0xa5201ec0dd01c6 0xc8418f880b08d2 0x209c2e688b70282 0xf41dc88710e9a) (w 0xb400286b10d5e 0x2c012867d0186 0x184431889ad0d66 0x6ec20b40258d62)) (q (w 0xee43a685cd0282 0x30c3578005007a 0x1ac4308800f0cfa 0x18c400586b3004a) (w 0x1ac43598029135a 0x3e07f80e88017 0x15d40d384d112c9 0x8a012c9ab000a))) (q (q (w 0x6dc2cd402983f2 0x29a42cb880c805b 0x75439d85630b5e 0x146449a403d806e) (w 0x1bc4344049861e 0x35e0e6803681ab 0xda06dc1cf006d 0x118c01b40e983a2)) (q (w 0x3de233803681e3 0xda07fc451006d 0xec401b411588a6 0x4d621d83b6825f) (w 0xda0a6c45f006d 0xcb401b414f8656 0x63e0ea803682a3 0xda0c9c43b0769)))))) (q (q (q (q (q (w 0x1d0401b41959116 0x67e1ca8036833b 0xda0d2c8c1006d 0x20a401b41b38e56) (w 0x7363a180368387 0xda0e7c84d006d 0x231401b41d1927e 0x75e4b5803683ab)) (q (w 0xda0efc881006d 0xcec01b41ed9112 0x5860b0803683df 0x3ba10cc855006d) (w 0x269c01b40ef8876 0x8d64e180368467 0xda11dc9d1006d 0x10ec4df423d9016))) (q (q (w 0x94e21d89a2848b 0x41212cc43b0af1 0x294401b41058876 0x9b62d5803684d3) (w 0xda13bc81b006d 0xb0c01b427f9306 0xa6e45d8036851f 0xda150ca6d006d)) (q (w 0x66c01b42ad880a 0x14e02980368337 0x1e8205dc43b0175 0x9cc01b42af8876) (w 0x26e04d803684e7 0xda049c093006d 0x12ac01b40d981b2 0x1f603e80368563)))) (q (q (q (w 0xda052c0a5006d 0x1e9c01b42b58b52 0x42e0858036857b 0xda005c00b006d) (w 0x2c401b42c1911e 0x2c63af86a4806f 0x26208fc11f0199 0x49c31e40998296)) (q (w 0x49c34242c38c3e 0x1a12163c60d0c5a 0xb1a164c62d025a 0x295433e42c78fe2) (w 0xb242f642c7858e 0x4bc11f42c7858e 0x95e12b82688593 0x241a167c8bd1165))) (q (q (w 0x292c002426384c6 0x4f417782d784ca 0xb8e4ec863885bb 0x6c216ec2dd073a) (w 0x1e34186808f066a 0xb96011879c811f 0xb1c33f8649064a 0xbb6186867b0042)) (q (w 0x55c2b4879d0421 0xb6c0e1832911fa 0x156416882d90516 0x5c16680450a8e) (w 0x19fc32487290602 0x108c1fc8021058e 0x26aa00bc12f061a 0x5c2a5856905ca))))) (q (q (q (q (w 0x5e16382ed0d12 0x1a446487890235 0x1e8c335845d0aaa 0x11605e80c10a7e) (w 0xe2414a82f90d25 0xb7c18280450662 0x1a1c0d783690756 0x84163867f0c92)) (q (w 0xa52022c12f0a0e 0x141c20a819f059e 0xc840ca4157825e 0x1142b4878d06a6) (w 0x29413686910f3a 0x1dc2022c021025e 0x10540f6814d02de 0x17240dd865e814b))) (q (q (w 0xc94182830f02a6 0x1a240f580a50f3a 0x192400b868d008a 0x2f433d82c70cfe) (w 0x12ea00bc6850042 0x8f407f837903b6 0x14d42058457034a 0x1a44342830d0962)) (q (w 0xb1c34681eb0432 0x6741ec812f06a2 0xa5c010829d0d12 0x53c0ca4045802e) (w 0x53628383eb052a 0x1a24097819d008a 0x8400b8297053a 0x4bc0a6819c802f)))) (q (q (q (w 0x8414b829d0d12 0x1ed40f48720808b 0x4d20a6c3051236 0x4d20b7c3d105d6) (w 0x676006841f030e 0xeaa0e1c7970ba9 0x20c3e741ed861e 0x18bc09685ee8107)) (q (w 0x8bc0e080fe8423 0x8660ad8297079e 0x2712025c04b0155 0x2e417040ab83f2) (w 0x28a4013813a845f 0x4ee22b8114804f 0x30c18a872f1095 0x32c0674125824a))) (q (q (w 0x2332065c2df019a 0x19143aa826d870e 0xd8412683ab074e 0x1b140618a0e8517) (w 0xfe40fc821c858f 0x1ab43f885f2859f 0xbf2168c133025a 0x19c18787e30f72)) (q (w 0x279a16cc2830502 0x17cc16c85cf04c2 0x24b2130c6c30fe2 0x1e34507425b84b6) (w 0xb6e05a89670a4e 0x92412782c50da5 0x6ec12d869705b6 0xb3c36582d90b9e))))))) (q (q (q (q (q (q (w 0x96e13086ad0d86 0xb6620a839d0971 0x19c187854b05f9 0x6ec13785cf0a4e) (w 0xb6e14182810356 0xa1414087650d89 0x112c076810e85c3 0x51418f800d014e)) (q (w 0x69c2e7818702d2 0xb84030806714ba 0xb44361824f05b6 0x96c2f982610d5a) (w 0xb3c36582d90da6 0x29c5338696814f 0x1b42053c2cf0d96 0x7840dd87cf0446))) (q (q (w 0x158c2e7853104ce 0x30c3b284eb00ce 0x1ab405382490d8a 0xa1414082d104c2) (w 0x1a5a053c6c70d86 0x13440dd884b0fe6 0x18403385630b9e 0xa04061876509d6)) (q (w 0x184c09386c5050a 0x1b0c16786cb014e 0xb12053c6650d8e 0x9c43e781ab0492) (w 0x29c31940ed841e 0x6e413886ac814f 0xc141ec84390356 0x15a42d383ab08fa)))) (q (q (q (w 0xd4c2b1878d0a62 0x43e142828106c2 0xc141ec81e90b9d 0xc0c17d83c500ce) (w 0x283c2af87790eae 0xa1c14182810186 0x29e05386c90d8a 0x1da434b848f0da5)) (q (w 0x18418283d909f2 0xbec1e583c502b6 0x157c3bc87570606 0x49e14382830502) (w 0x29e36180a70c65 0x19920a2c0230da1 0xa0408640a7814e 0x1ca4363410d850a))) (q (q (w 0x18cc163855f0ef2 0x29c36682830502 0x63c00140a78d86 0x1b44056810282d3) (w 0xd8c1b08a0f0be6 0xc342a687950f0e 0xa1414182810e52 0x1b0c36280a70cfe)) (q (w 0x1b1c053867f031e 0x1e541b081448207 0xa141418281061a 0x1b1436381030d86) (w 0x49c0d841038d9a 0x6cc01b835b0d92 0x1b14053867f050a 0xa433286c30206))))) (q (q (q (q (w 0x1b2409386c2806f 0x5140b4821c828b 0x40c087820900fa 0x18cc362810d0266) (w 0x19fc02886ad0d8e 0x1b42081c665014e 0x283a01bc103006e 0x1b2436180bb024e)) (q (w 0x1e1c5074103806e 0x40c36687290a9a 0x1b1c14182810d86 0x1a5c0c28a588207) (w 0x29c33f84930176 0x199408180ad006e 0x9c4048811c8207 0x173a048c53109a2))) (q (q (w 0xc3c03086cd0fca 0xa0417d83030e52 0x1d74137410d8506 0x1840d58531069a) (w 0x43427c81a10aa6 0xa0c1408167030a 0x14435686330266 0x40c05d86c30d8e)) (q (w 0x19fc01b84930d2e 0x28d201bc665014e 0x594053c8530fc2 0xfc21e85348207) (w 0xc3412c8133007f 0x14434a8253020a 0x8c51183db0926 0xfa086ca3b0072)))) (q (q (q (w 0x296201fc30d07b6 0x4340c280a705a6 0x2ca086c3c10326 0x1a92057c037015e) (w 0x7f443040b381d6 0x149c100820504de 0x46c0a184ef0412 0x13e40d080610356)) (q (w 0x3ae0b38059030a 0x724169805d0481 0x61427c885300e6 0x29a02ec0bb0206) (w 0x2ec081805d1212 0x2ec08680b280bb 0x153a039ca0b0926 0x69c21b8061060a))) (q (q (w 0x19c1a640a7924a 0xe40dd829d13fe 0x1db420a82cd014e 0x28ec1228a0b00e6) (w 0x2ec0c9805d0046 0xa543cd846e80bb 0x59c20a81ff020e 0x2b427440a78176)) (q (w 0x94c513830d0e9a 0x124c0598a3b02ce 0x3ac0118245014e 0x176002805d0176) (w 0x2ea083c12d0e01 0x10fc07c410d91ee 0x2d409683a5074e 0x7da07cc36b042a)))))) (q (q (q (q (q (w 0x147c2ae840d010a 0x1912042c03709a2 0x1f7407f4107820e 0x56c001812f0536) (w 0x1cf40f981f50382 0xd6c15e40ff8996 0x9d407b87be821f 0x1bec3f788d50856)) (q (w 0x6ac09c81b90452 0x13d43e88067000a 0x38c2ad825311a2 0x1b5c31c86190d3a) (w 0x1f2a08dc1230baa 0x32093c41502ae 0x8ac42981d501d2 0x1fbc50681f1025e))) (q (q (w 0x94c08d81270df6 0x1de42b488d11452 0x19c2ad84f509de 0x18642ea802301c6) (w 0xe436b86390d3a 0x65208dc0050246 0x8ac429800d02a2 0xd844234139825e)) (q (w 0x5da0a1c7110c3a 0x152c268856909b2 0x25b40a141458aa6 0x38c19288708287) (w 0x17142e08361053a 0x19c0bf85d90b96 0x1aba0b2c0370286 0x30c0da868100a2)))) (q (q (q (w 0xd841ed874d0a76 0x22fc2e886e30dbe 0xe40a281650db6 0x4220bbc7ef0246) (w 0x170c1b08195864a 0x18d431786430c52 0x48c01c81770c76 0x4e40bbc0370fde)) (q (w 0x27fa0d3c11b000a 0x96451d814300ce 0x232c1dc85dc8367 0x1f0c4bb8058836b) (w 0x103414b839f03ab 0x6d44ff8067012e 0x15d42b784d10fa2 0x6cc12c81050756))) (q (q (w 0x6d601c81230fde 0x14402c807b0359 0x2f429884bd0d02 0x15d403280630186) (w 0xd8441088470e9a 0x22fc2e886e30dbe 0x6d436c864f0d32 0xe412c81450366)) (q (w 0x1fbc08d80050246 0x7544e54063806e 0x1f4404b840d052e 0x15bc033814509a2) (w 0xd144de89eb0aea 0x5dc00283610756 0x1fbc03181a71372 0x26ec01c81230236))))) (q (q (q (q (w 0x692031c063034e 0xb344dd8a23082a 0x5144f181430a9e 0x5fc071830f04f6) (w 0x1aa432186250bc2 0x18c08d81230072 0x1140b3812880cb 0x29c1cf4045852e)) (q (w 0x824402407b848a 0x1144e5807d0f86 0x50c180829700f6 0x152c2ba84d1081a) (w 0xeac2b6873d0ad2 0x55c0b2404586c2 0x19c4ff8031068a 0xeac2b4854b008a))) (q (q (w 0x65431d404586c2 0x18bc31485c31226 0xd840228259137a 0x140918045806e) (w 0xe4032811b00c6 0xc40ab834480f7 0x27fc085407d93fe 0x21cc43885c9015a)) (q (w 0x38c03e85d9053a 0x247418785cb0b86 0xe4032836100f6 0x196031811b0246) (w 0x30c3408a3b0215 0x1ee31a8039015a 0x1f61c388cd1371 0x13bc2b48833035e)))) (q (q (q (w 0x18c091807b0232 0x19437188bf0c6a 0x18e01180390236 0x257a032ca710c0d) (w 0x1ee033893514c2 0xc3c04bc3630755 0x46e31c86350bce 0x4a6359821b1479)) (q (w 0x7040e2813b1019 0x1443428289042a 0x248c29383210252 0x19c07184ef10da) (w 0x1a7430c81a30dfe 0x8c28b80970dae 0x48c031811b016e 0x94c0ab41298072))) (q (q (w 0x45c37b88d11452 0x1b5c34e861901c6 0x45e3f78039016e 0xc3c4ed807d1065) (w 0x46c09487ef022e 0x8c28b81230072 0x125402a407d80c6 0x11400240558926)) (q (w 0xc3c249805502ee 0x1ec31c862f0c86 0x15d426889e100ca 0x18c01181230072) (w 0x17e40f685f4808b 0x8c28b804500fa 0xd12022c0630246 0xa440c084570fea)))))))) (q (q (q (q (q (w 0xc2c18680390bc2 0x14dc2c380230e9a 0xe9c1c389f30716 0xc1c39e87870ad2) (w 0x13cc27787ef0616 0x38c05b81210e9a 0x172c2e185d70b82 0x17542e881c30b7e)) (q (w 0xe40918063008a 0xebc10b4045806e 0x39c0bd824b00d6 0x16450a811d01ca) (w 0x182430680b70e9a 0xe4303861b0c1e 0x15d427284d10a62 0xb202ac0370756))) (q (q (w 0x37447b402d8296 0x1aea03dc55d00cb 0x9f4292407d836e 0x45e01b845c81cb) (w 0xa3208dc0370725 0xdc29f4121806e 0x4a601b84c08247 0x5ea09dc03705cd)) (q (w 0xdc1924143806e 0x601b8000828b 0x7a04ec0370139 0xdc047401f806e) (w 0xde01b80ca811f 0xe2065c0f304ed 0x4f417141658462 0x1260988048827b)))) (q (q (q (w 0x42a052c0a5024d 0x124c4388127815a 0xe4322862701c6 0x124c09341778462) (w 0x268401a8242824f 0x1c04093883f061a 0xd611880050072 0x178c48d81450211)) (q (w 0x1b9432e8493006a 0x5dc38082310072 0x1b0410d8a190c0a 0xbdc1ab403580a2) (w 0x229406f811d0f1a 0x37e18280b70e4e 0x1b9418687210046 0x279402886c10266))) (q (q (w 0x1c9a093c0390c0a 0x13940a1821b0046 0x15d4073853109a2 0x2dc09387490e9a) (w 0x1974384860513ca 0x1b0409982310072 0x72400d412780a2 0x89c2c587cd001a)) (q (w 0x65c355401b800a 0xb4360401b8036 0x4b409985e30c0a 0x5bc04241318262) (w 0x25c14b829f0aea 0x1b943da814d0c56 0xf0409882310186 0x1ec05d8084828b))))) (q (q (q (q (w 0x15d431584d1053e 0x1b940a289ab061a 0x21609882310186 0x1f4414b849f0859) (w 0x942b7862b0356 0x18aa012c9ab061a 0x1ed40a683d5052e 0xf04042815b004a)) (q (w 0x2aa042c1310dca 0x248429280dd11ee 0x1bd430289e5010a 0x1ec01440858c8a) (w 0x30c1ab856309a2 0x6140dd89388157 0x43c0c980bb047e 0x248410385e30156))) (q (q (w 0x30c37281310e26 0x82453740ab8d26 0x61401686c114a6 0x1eec3de87aa805b) (w 0x5f408682cd01ea 0x1de4293802d012a 0x61427a84ef0fa2 0x4c4042807b0592)) (q (w 0x1bd43228693000a 0x1b943808721061a 0xb41f482ea805b 0x1c82016c0050052) (w 0x13bc4b885691356 0x191437a807b030a 0xdb401487010dca 0x214055802d06b6)))) (q (w 0x1a4c01180050262 0xb638086450dea 0x2160b382210525 0x248429280650051) (w 0x1aac00286f5010a 0xb400d8605024e 0xdc7010c8a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436943164614871021813957627690432533364765),(1,1917106),(2,174),(4,1116995523670302840),(5,105563586183232),(7,282278439581799577845237981194),(11,581888040229869106081342677015),(12,5030619471559233034823523358998559),(13,16913473660),(15,136129065544303796074289267346410903396367),(16,1491030),(17,2039994),(18,314448490808012149424359133748101055242265),(19,128655813894240),(20,2040042),(23,12618608874393092939858),(24,138550948528144),(25,65289410679054060817121415),(26,5111620343655764380043911016947744),(27,25577393817150391245278141298661327990851740188678),(28,1523798),(29,111230326025496487961305136),(30,3793263718511453111298992850067481),(31,2454456322406842629050850762940448),(33,460550267830307604527801688089),(34,12483526800),(35,1058472918575931567),(36,3579082724898160951313),(37,9298240006266356342923),(39,96768768655499),(40,1581239),(41,6936818045460558168178),(42,314451814750145224670804967077901871841305),(44,15503646784),(45,8855495606857878519947),(46,824221955875135514),(49,102265051619472),(50,129205167054875),(54,1116998272918429726),(57,8855473085561743728755),(58,102816149790862),(59,34457485285851971472023567),(60,15237276345301798739990),(61,708172733763010338040922243103),(62,8855234388731628486720),(65,299610809352780439751368302624),(67,12550750362),(68,12215058455),(69,708186330525489717430808944659),(70,16980123835),(71,68623768606604394096035633998932336674),(72,1072108970650359255324858507286),(73,139102986444914),(74,1134986279256711183),(75,12986944724889504055321),(76,869295894897565841),(77,950343094393421938),(78,389297484288523703855386854194951345029126),(79,1085496715363344529),(80,138554169819160),(82,1139543212647907442),(83,9335137995813104771187),(87,15089589791725851959306),(88,8855301948774091194429),(89,1080964527627829306),(93,1917043),(95,299615645461932311582263738393),(100,128655746875456),(101,842273747042017394),(104,12618117929805699014681),(105,12618009843414642122777),(106,61057211016662830317445259),(107,12282388594),(108,139102986150002),(109,12550824050),(111,2810231495168352696504443687855929628505137177),(114,594280736224117942634756128793),(116,12013690994),(117,581901640830118012546023940122),(118,792358098593123057195991621664),(119,1117023007769780336),(120,16712114290),(123,16980549746),(124,36574249231379230812790809),(125,1612416770911297606),(127,127247965455200005283831830),(129,8670987630975894544551),(130,136351925035097),(131,138546786869273),(132,255044967790932804960025493521),(133,100615582826610),(136,1801508028521791572),(138,134154512908402),(139,1841990940500246534),(141,37480390175749196260900892),(143,93997229354213564211183636),(144,1805998431794724936),(145,1837523629186318408),(146,26296534919090934823247901),(147,76169078828667935293661215),(148,17530678889124769464139782),(151,129208120270962),(154,15705333875),(156,9150666053678626365554),(157,1012721393541430119660534341646),(158,10470228001),(159,10201727009),(160,1080969470195408960),(161,29233222134314316329594321042099601097795785900042),(163,9150422813657874776121),(164,139101174210705),(167,14295916658),(168,14161174642),(169,1139543212648169648),(170,9150666030035837517881),(171,1139543212648358002),(172,299615645461932312132623532057),(174,16980345017),(175,83567246057496),(176,139103389016178),(177,819734300642762767),(178,704571),(180,128655411306610),(182,16912957470),(185,96718677800160054364004384),(186,12618090908758831423510),(188,12618099930801560543254),(191,1116971880478400527),(193,6957173539756478022558477596229657),(196,1022573837773095336522956595222),(197,76170997641370311213834382),(198,12282175635),(199,102816619585650),(200,1116998272919207993),(201,15436898419),(204,16912957518),(205,842273745968218226),(206,69821923213377438726799475),(207,139104060350578),(215,12987052816778924843040),(216,12618036865563303231567),(222,770075177110709532652544131104),(227,1445774783236685846),(229,113643491678320666228826199),(230,1017916329385050226),(231,124257230536818),(232,842274297670066290),(233,842273747041968275),(235,1098993770350174322),(239,136903292051570),(245,138550948839478),(247,1139539913844646002),(252,1917115),(253,138553901662310),(259,255044967754003262176997064721),(261,15704997989),(262,45943645779875041280000025),(264,837753100084658209),(265,12618469216075332902937),(268,4949479931739378680936744920473622),(274,16980476089),(277,9150666051479267565703),(278,849264650346164774728439889952),(279,11437526309087280939033),(281,134155586707570),(282,15168151666),(285,1139542662825082994),(286,1099007517198532722),(289,100617059246218),(290,16912957555),(291,36574286124867380379582496),(294,106390084357094681826557981),(296,138555109113945),(297,12483190880),(299,869297542957056114),(300,12483190814),(303,139100771729565),(305,1139544862318485697),(308,103366643630194),(309,71031291772857638706036870),(310,139104396075101),(313,139102516559986),(315,842273747041992818),(318,1080990361923018823),(319,15168135282),(325,7139990055829646173048117800452125),(327,56524071293057989585592434),(328,103367622153040725921095702),(332,3579060206902842753046),(333,1058473471284396146),(336,14094409842),(337,9335137998015013806255),(340,12618009843415447429145),(342,134155587002482),(343,138548666589208),(344,1058448729051324530),(345,138550948593688),(346,139104060145778),(347,16912957541),(349,4464548965583463874585),(351,1117024664487215270),(352,129208120131698),(353,1053928081825996833),(361,1058448728514551943),(363,1139516819134152737),(366,139103053217825),(372,15237537589268316872726),(375,12886147105),(376,1135039612953886896),(378,128655746220065),(395,132505379938449),(396,19647258430245742634549270),(398,127005942538418),(399,1085494517279613073),(407,26296202859679909463449626),(411,15704997921),(428,443208830377710789114013671453),(446,15054083459546891345990),(463,102266796138550),(466,36574286124867380446691360),(477,206716307021912),(489,1044962119425318983),(494,15089945614032249954338),(506,2028471242300489109506482273075206),(507,9298276032309361516649),(518,10551929453568162258958),(521,1058442681200550027),(530,710614156725252678529719926816),(538,138555110015096),(546,710654055225011278907630157849),(547,1139516820946133137),(587,1837536825339363386),(593,37783396393906147640672288),(607,1860017436120989718),(613,3449143),(615,3514655),(616,3547423),(617,4464580488031405129753),(619,9335137998013805895825),(625,3514649),(626,3547417),(631,3383583),(635,1116998272918749241),(636,1058448728514674830),(642,846779546028261515),(643,132506923581645),(651,16644243545),(655,3547447),(664,3547457),(670,1085473625417654417),(677,3383631),(686,10551929453568162258970),(693,139104932790456),(697,4464630027627306311705),(702,16926990841650492131713038),(704,4612122915974116999197),(705,842269899086766219),(709,828762948495417479),(728,1040432681274515591),(729,596758433233301074223644999712),(739,116009685147786),(789,3579060207452397232153),(803,1116992773347090489),(820,100615582834826),(824,1040428282691068039),(827,139104932823227),(845,102262702284858),(920,15237447501882203758617),(921,1117019159009239136),(926,3449209),(927,1058449279075868826),(931,36574286124865180886564896),(934,29319698112917294823981078),(936,3514711),(939,3481959),(945,12886081569),(950,1139543212648317130),(951,19647258394216945615552526),(953,3514721),(957,10537361542),(958,1040432131049119914),(959,3383607),(963,3449175),(965,1292581477405999126),(966,3383639),(972,1040432131183337622),(973,16980353224),(974,136351656386614),(975,2892119),(980,29319845722916825407553568),(984,131951596798041),(985,16980345011),(992,26599578080260235488075790),(994,1040432130981970062),(997,1117025214578606256),(1000,3481969),(1001,6936818041062713122950),(1003,12550873242),(1010,1085463728604979342),(1011,13872496542762075086873),(1014,13872496541113814548536),(1016,12953297049),(1017,1058448728581857422),(1018,1139544862318485724),(1021,19647258430258388293386262),(1022,16980476124),(1024,1134992876326101023),(1025,11437373169657520209951),(1030,13872496542762007986201),(1033,1040455771018903687),(1034,12953452704),(1038,11806461196059701379097),(1041,34156139369260889183739936),(1042,12986944727638752886809),(1045,1292586425544015904),(1046,10551929440923711389721),(1050,16926990841650492131688462),(1055,29319698144468883111936022),(1059,29319698112917294823981070),(1065,129207784300683),(1067,710654055225011279457386168352),(1069,29319698112943136233275424),(1070,1544765462205054998),(1073,1396214294534086678),(1074,16926990841650492131721238),(1080,26599578080260235488083990),(1081,26599578080272879938953242),(1082,571996609764109550677930729494),(1084,98416425255046),(1086,1040432681274695830),(1087,1020139065046356348182167224352),(1090,6567734513308464062525),(1091,109413756493959),(1096,849303339624973870246088081440),(1099,7626953570371634206016490371997718),(1100,215419400557778545337688121373),(1103,139104932823256),(1108,15772115115),(1110,12617969311018801094687),(1115,126456722677824),(1116,1085473625686147217),(1123,1504253408134668358),(1125,1080966175620202523),(1128,16912957536),(1129,869298093920854161),(1131,12987070831177165439005),(1132,139104597278907),(1136,1139543212648366256),(1144,1058470170803527855),(1145,1040455770549117063),(1146,129205166882877),(1147,129205167055002),(1149,16443203767),(1152,128653061865561),(1156,8670811983992216232071),(1161,129208119345182),(1162,134705946517679),(1165,1134986279256858705),(1167,1053944579198673062),(1168,1135033558256771143),(1178,10551893412126692392977),(1180,1035927981665935530),(1184,102816686727318),(1186,1040432681274720431),(1188,126449676247070),(1195,571996609764109550677863374870),(1199,102264782405655),(1202,10552181672741024563231),(1207,1139539910891790493),(1213,1396207697397170198),(1216,26296534923593984359268377),(1220,1121530462466408600),(1222,139104060137655),(1225,1139540460714811570),(1227,129758144053387),(1229,102816619372694),(1234,113643491624268673533354039),(1237,12987016787981637378080),(1238,12886179873),(1239,105565599457344),(1240,105565599539264),(1244,15704997966),(1245,136355146842232),(1246,15704997918),(1250,16913350842),(1251,128658297012326),(1252,138548935098401),(1253,128655344189494),(1254,16913350686),(1264,86445058993886516537311264),(1265,9298275991627162722397),(1266,1134990677303369817),(1280,102264782872600),(1282,128655343943704),(1285,126456320385126),(1290,11806956639297712128032),(1294,136351925117048),(1296,136355548889177),(1297,136351925076083),(1299,136351924822074),(1300,15704997984),(1301,1121530462198112440),(1309,12483190862),(1313,1135033562417520711),(1315,131947905556510),(1316,16174686353),(1318,1072180897788982561040507330582),(1319,106689880549023540245159958),(1321,96722736381154319414001696),(1324,102816619511958),(1327,9335174026809415426201),(1329,10201784459),(1333,129205167136943),(1338,11806974655895244832800),(1339,8523238031402607009938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x24842ba81670121 0x1b04099862b012e 0x2ca016c0b700a2 0x86c016830d01be) (w 0x1b9437a8605024e 0x14436081330e4e 0xfdc1e9837c805b 0x9c423e83dd07b2)) (q (w 0x1c9c32e87090e8e 0x1aaa042c0510d82 0x21e43a68505046e 0x21f418e8249015a) (w 0x8242c58167142a 0x1e342b6873d010a 0x26ac2ba85310ad2 0xb437a8133061a))) (q (q (w 0x1b9402886c1000a 0x1914380801b04a2 0x72c01f808e810b 0x15b439e80850e26) (w 0x1bd432e89ab0ad2 0x6c12887270dca 0x191402886c10266 0x35c08a40858e02)) (q (w 0x2ae1908457087a 0xd410181c90d55 0x1c4c09987270412 0x1b0438086f51242) (w 0x37e322801b00a2 0x46c09d8069022d 0x231c199830b0246 0x2ac06f82470e8e)))) (q (q (q (w 0x6c405680c1017a 0x13bc2a5878d0522 0x4cc393865d0e12 0x94437280510d82) (w 0x1c4c32287010036 0x32055c6f51242 0x162c35580c50b06 0x11f4104803501be)) (q (w 0x246c0dd843907b2 0x15a42d383ab060a 0x1401681330e4e 0x6c12880510d82) (w 0x21439086450e02 0x2ac37a89210e26 0x178c0dd804e806b 0x3140638935001a))) (q (q (w 0x76443e40ab815a 0x246c1d540bd8f32 0x13bc02785690376 0x31406380ab001a) (w 0x14436081330dca 0x1c8401a8167017a 0x1914002802d010a 0xb600d82510e02)) (q (w 0x26941e680910b5d 0x10e415283d910ea 0x246c0dd831f0ce2 0x1bd40618251060a) (w 0x83c38086450266 0x6c393802d0d26 0x15b40c480fe806b 0x13e1d587470ad2))))) (q (q (q (q (w 0x1c04099820f006a 0x30c00d82510e4e 0x1bd4322802d0d26 0x1a4c061804e806b) (w 0x78445c404f8dea 0x21648d853d0296 0x824355825504f1 0x2143a6804f01c6)) (q (w 0x1c043f886271002 0x6e437a86930186 0x13444b287e4810b 0x11f426985af02b6) (w 0xc1448d843907b2 0x18140968215009e 0xd436081b9010a 0x1c9c38086450dea))) (q (q (w 0xb4349801b04a2 0x18143f886c0806b 0x191409681331392 0x26404a40858e02) (w 0x13443608605081a 0x15d4104820f042a 0x1c8418689ab009e 0x191437a8005006a)) (q (w 0x94439387010dca 0x21401686930036 0x1f9407d8438806b 0x103400280610376) (w 0xc3426887570e42 0x158c2af85e3060a 0x24841488207107e 0x30c04280350e26)))) (q (q (q (w 0x1c9c128802d0d26 0x191437287010036 0x85401b401b8dea 0xd6182885a805b) (w 0x63c101828f0009 0x26b4302821f0196 0x13e02886c10256 0x12042c1690d55)) (q (w 0x214355809594d6 0x7440298202810b 0x1fcc0014053831e 0x13bc293826f0356) (w 0x3740068119009a 0xa3c124827703a6 0x7441018053015a 0x1402886c1031e))) (q (q (w 0x1363228231010a 0x136026804f0c89 0x225a027c0c3040d 0x4d41eb4085841e) (w 0x5ac43e888705a6 0x61c06a81be8133 0xd5c00a809c8157 0x133c3a880cf0116)) (q (w 0x2d4401851d09c6 0x22c0088128802b 0x73a008c041019e 0x6ec03e408b825e) (w 0x1a54099862e80fb 0x3060dd88e0813b 0x31e14e83630f81 0x3562ff827d01a1)))))) (q (q (q (q (q (w 0x219206fc187132d 0x211a05ac215016a 0x9243b740fb860a 0x43e0798256821b) (w 0x76408a411782da 0xb0c37c412383c6 0x27604e869c824f 0x49c09687f10bf9)) (q (w 0x2712093c2f50c7a 0x12641c8861f021e 0x2ec04941298176 0x4a61c381290e36) (w 0x4ae0a581b71029 0x30c36e80490bb6 0x18f4028868b0dda 0x25a024c0050252))) (q (q (w 0x452094c3050ee6 0x15d422b851f10c6 0x1f9a098c3a7048e 0x169c0d781338936) (w 0x7cc28e877f0ee6 0x1bb404680b90e36 0x1242fe8215024e 0xc0e080510d16)) (q (w 0x1c6209ac0491202 0x176a09ac1350052 0x187c033826511a6 0x27140e0857d1132) (w 0xa438c82150006 0x18f436e81350d46 0x14434581270dda 0x19e00280490bfa)))) (q (q (q (w 0x442049c39d0125 0x28c15c82df0242 0xe9c46b87e708fa 0x169c06680cf0756) (w 0x14743bf84e30ee6 0xc05d81c103e6 0x121a051c36b042a 0x8401c822111f6)) (q (w 0x279423685168223 0x100c01441218bf2 0x1ec40c988230816 0x1e6c2fa83ef07da) (w 0x120c1ec82dd06ea 0x2794090889f070e 0x49e1ad85170bf2 0x77a09ac0230a2d))) (q (q (w 0x49c09a87d706f6 0x4841ad8487113e 0x48628b85f913ca 0x4860908499055d) (w 0x3c41c087d7090d 0x4d609a812783be 0x486090851706b6 0x145c09083630221)) (q (w 0x122c00d411186b6 0x4ee1bb87d68243 0xd6c380889f0ad6 0x44428b80230916) (w 0x4461ad8517026a 0xe1c1bb88f50575 0x1960328004826b 0xe409a88570232))))) (q (q (q (q (w 0x5720a2c21b0c6e 0xe409dc9410276 0x1ac437a8145015a 0x122c05d86f300a2) (w 0x23dc002414b8dce 0x3bc3fe414d86ee 0x3be27785691356 0x3bc032c0651059)) (q (w 0x1b8c32186a9029a 0x124c05d81110dfe 0x46a077c48b0036 0xe943a382df0202) (w 0x10c191843d041a 0x96434f829900ba 0x124c24582531476 0xba42b4405d8436))) (q (q (w 0x203208dc825048e 0x53639e878702f2 0x5342958a750175 0x1740b4c1110436) (w 0x176088805901de 0x1c44032829d0f15 0x3be37186430d52 0xa4408d83871121)) (q (w 0x28ec4d78a0b028e 0x46e249811104a6 0x86c0a6852b14e9 0x2ec088849301de) (w 0x18ac1518140828f 0x1acc31888b7000a 0x64c077811b028e 0x2ec028811100ba)))) (q (q (q (w 0x176245801b0926 0x257a08dc4151319 0x6c02e80ad0276 0x4440a5848b0926) (w 0x1e1c0ba81f280bb 0x23427981910996 0x190c354869100ca 0x124c05d80890042)) (q (w 0x2d400f88348277 0x15cc07c8215002a 0xe7c12c864b0d3e 0x7e24982531476) (w 0x5a435980190c61 0x6c09d801f011a 0x8404480bb0916 0x94a00cc11100ba))) (q (q (w 0x124c083808d0422 0x6600c82ef0916 0x14c426884e50285 0x25c3a6857501ce) (w 0xde01b83a6803f 0x3b42d981290a5d 0x14c440e405d882a 0x25e04b82490aea)) (q (w 0x29201ec21b0079 0xc3438f80a58376 0x31c315817f000a 0x1b8c0f78711053a) (w 0x26ec07cc6f30c86 0x123c00d41078032 0xa083c6a9020e 0x32a07cc18f01f2))))))) (q (q (q (q (q (q (w 0x15a41d389e31152 0x1bcc321806509de 0x44408380f9086a 0x204c0e640658032) (w 0xe4158818f025e 0x1a407080fa8197 0x51420a80af0b66 0x126412f8617092e)) (q (w 0x18dc32881650072 0x2be1fc821b0daa 0x2214106849b0575 0x6c2c0861701e6) (w 0x1bac05f86ef015e 0x63c36a81110196 0x1ac410d80190072 0x63c001806500a2))) (q (q (w 0x1da057c0190072 0x20b408e82370202 0xe942d7833309a2 0x8f422b847b041a) (w 0x2dc10d80430642 0x44402c89130087 0x115c1ce87f480ef 0xc1418b8747008a)) (q (w 0x32e20a819f0b66 0x1a843818653003d 0x2dc10d80bf061a 0xd5c1ce889081c3) (w 0x86c13e80e51196 0xe7406c40e5816e 0x109407089e101b3 0x86c065807701ca)))) (q (q (q (w 0x44400c8065015e 0x291c0ac863a81f3 0x86c06580f90c7e 0x19405780770222) (w 0x36400540778032 0x1de00c805100ee 0x128c15d849d048d 0x6c4d880f98436)) (q (w 0x194028811100ee 0xc1404b4077815e 0x18fc20a85b31326 0x18d4489863b017e) (w 0x86c07c803d009a 0x3cc47b404d831e 0x13404bc00b000a 0x14400c811100ee))) (q (q (w 0xa026c0af00ca 0x13600c804d01ae 0x2244071839d0c31 0x18e4373835710e2) (w 0xa740f786f680cb 0x1a7446880651452 0x1b5c31c80b7007a 0x86c37380190222)) (q (w 0x14402686b30dfe 0xf402882ee807b 0x34c11c885c807b 0x255c27982970aba) (w 0x85405c812f01fe 0x16bc52685a6809b 0x2be097887480ef 0x4c42b483210e61))))) (q (q (q (q (w 0x4c01640b7874e 0x15a406781f5074e 0x1e3407384e50a3e 0x34c439862b0ac6) (w 0xb603d80048027 0x12fc43f40b9884a 0x2fe00183870382 0x10c065830d01c9)) (q (w 0x44432381eb003e 0x192404480210032 0x18b433d86910d0e 0x58a00fc03d0d02) (w 0x38c08e8055088e 0xc342ba874d09a2 0x19ec0ab868d1356 0x1a3202ac6810c5a))) (q (q (w 0x1724182830d09ae 0x33e14e81090c56 0x4bc02a81e30465 0x7c33e80cf0d12) (w 0x7ac340862d0032 0x44401e80210112 0x6a00fc03d1396 0x494247862501b2)) (q (w 0x1fb202ac6a90c86 0x38434c86db00ee 0x6c02e804301ca 0x20fa021c11101f2) (w 0x10c4898949148e 0x15407c801b00ba 0x8400c81110c8e 0x10e00f803d0112)))) (q (q (q (w 0x56c28f807903ed 0x26ac01285750ad2 0x6c37181570e3e 0x1c7a012c643091e) (w 0x1784182830d09ae 0x1c4414e81090c56 0x190c247801b004a 0x9635f86a90dc6)) (q (w 0x13405781830425 0x22dc009404d842a 0x85432686b50d2a 0x60c14886a080ab) (w 0x195c00940cf8d32 0x1b6a009c21504fa 0x4c52783db1356 0xeec23e845704c6))) (q (q (w 0x15406780770fce 0x4e24c8215009a 0xc1452384d70b85 0x18c431d883f0212) (w 0x4c31a89131292 0x158c27280108027 0x34c43987c1049a 0x3fc14b84f30ada)) (q (w 0x462478215015e 0x1ac2728569006d 0x18ac2b1878d00d2 0x290c06988730f82) (w 0xadc247864b0022 0x4c00d816d0332 0x4440218025042a 0xf400c80890042)))))) (q (q (q (q (q (w 0x2fc00d4011803e 0x6432380f9016e 0x7c00889bb0112 0x4e088803d0042) (w 0x70424a864b0029 0xc10580a300ce 0x4c10a80c9137a 0x44400f80111376)) (q (w 0x4601e80890042 0x374002825d0e7d 0x3e400d8445105a 0x1a440108111026a) (w 0x4bc13f40138c5a 0xc3403e8074803f 0x18ac2e48061000a 0x1a2414e8109018e))) (q (q (w 0x4400c8013003e 0x84044862d0d02 0x440fc8111007a 0x17405c80d48027) (w 0x3bc07c801b0306 0x640888647003e 0x8c401e80890042 0x7a012c0130022)) (q (w 0x34a01bc0110032 0x12640468183116e 0x132c11740438462 0x1ec0d084f302b6) (w 0x9f2026c1850372 0x13bc3e085691356 0x62c03d804d00c2 0x840218097000a)))) (q (q (q (w 0x1b7c39e87ec8087 0x1403d804d09e6 0x85402186af0db6 0x444012803701de) (w 0xf404480210032 0x9600980110462 0x15a42d38133074d 0x2524069878d0306)) (q (w 0x44401286431226 0x8c401e80210032 0x47a012c0130022 0xcbc0f9801501fa) (w 0x7040c886bf1302 0x196c21a8003011a 0x3a00ac2310042 0x33415487e70682))) (q (q (w 0x1dfc27187510b4e 0x20d40f980410a3a 0x2dc00181c1016a 0x640888015042a) (w 0x8c401e80890042 0x3e01280130022 0x2340f981bd0c61 0xc4e683870382)) (q (w 0x3c3218215016e 0x4440088013004a 0xf404480210032 0xa6c1908218801f) (w 0x1aca008c0af047a 0xa7437d806504c6 0xf6400886f70e66 0x1dc3f3847d08ae))))) (q (q (q (q (w 0x18e436b869d11a2 0x1bda008c6ff042a 0x11f411780d10786 0x1cf4265878701fe) (w 0xb40084013842a 0x1bfc00984f30c72 0x440fc8a288023 0x444044800f0d0a)) (q (w 0x3e01e80210032 0xbbc09f8149022d 0x4dc09680190c0e 0x43c4684011801e) (w 0x64177813d0126 0x21e2007c00f0022 0x298c00289450132 0x17fa008ca011282))) (q (q (w 0x4442fd803f0236 0x3c50085f70c06 0x4c04a80108027 0x57c2fc85f51402) (w 0x2141aa4011801e 0x4e39e84cb0f0e 0x2804016801589e6 0x17b400882ae8033)) (q (w 0x180c2fb81110032 0x46007815f0bce 0xc342ff8a4902a5 0x42441f85bf060a) (w 0x7bc2fd4019853a 0x17d42fb81110032 0x75a012c00f0bf2 0x14c101809b03ce)))) (q (q (q (w 0xa4201bc18f03a2 0x128c2fd83a70f3e 0x63c01b82090116 0x444012801b0566) (w 0x17e42fa85f70c06 0x96008800f02be 0x55c2b689ab0bfd 0xf600c85fb01fe)) (q (w 0xacc251882b0059 0x17b40c8803d0036 0x180c0888011004a 0x17e42fa85e70bee) (w 0x4600785f102be 0x25404480ad1281 0x9600780111402 0x2b410480d70405))) (q (q (w 0xf601280110112 0x10540658225006d 0x57c2fc86030222 0x44044800f0be2) (w 0x1d1a020c03d004a 0x26ac1868569011e 0x7bc2fd80410bfe 0x17a40888025007a)) (q (w 0x17e42fa85f70c06 0x22400785f102be 0x3c15740258022 0x82401b82b2807b) (w 0xde0078089007a 0x179415980f30335 0x6c01e80370b02 0x440568089004a)))))))) (q (q (q (q (q (q (w 0x3c2f881110bf2 0x1e44bd82be8023 0x26ac2ba85690a3e 0x280409781570bfe) (w 0x179c04480190bf6 0x1442f685f70222 0x4404685ef0bf2 0x6600785f5001e)) (q (w 0x4400c82d70279 0x9600782af0033 0x15a4126810f0bc9 0x180c159802d09de) (w 0x179c30280510bda 0x4f408782b2805b 0x17dc2fc8025005a 0x4600780190022))) (q (q (w 0x92413440198176 0x22419787fb01ba 0x7040c785ed0322 0x17dc2f38a050006) (w 0x17c40af80190022 0x2345024019801e 0x3c00880190142 0x2622008c023001f)) (q (w 0x19dc23683770fae 0x460908011001e 0xe041b887d71455 0x3c409381df0686) (w 0x3c0118011001e 0x2440ad81f4801f 0x122c046801a8023 0x21f4062819c8033)))) (q (q (q (w 0x18410487c50b62 0x59c007811d0122 0x41248a14804b 0x288406e85b10fa6) (w 0x29c0758a6b14b2 0x1ac437386d50c2e 0x8437986e90c6e 0x9444b781850922)) (q (w 0x1408280bb0916 0x6ac0864001801e 0x16c403080ad0fa6 0x1f1452c877d01ba) (w 0x61402c80eb14d6 0xb605d800f000a 0x23dc27c80f514ed 0x13dc52940098012))) (q (q (w 0xde03d84ef0a4e 0x2ec002802d0f3a 0xd8431c86b3020a 0x2ec08280010012) (w 0xb431b4001800a 0x2f201ec0210072 0x15d42688025015a 0x2cc1298a3b1356)) (q (w 0x1402c80a7005a 0x96245801b0926 0x15b407689ab0d49 0x288c4d780130a56) (w 0xb624980bb073e 0x26ac0d7826d02a9 0x106293856914a6 0x61408c80dd010d))))) (q (q (q (q (w 0x6bc13681408087 0x13bc2b480410756 0x2ec01680090086 0x1ea004c48b0036) (w 0x1abc3408a3b002a 0x2605d80090dc6 0x2454043837711b1 0x24061839f030a)) (q (w 0x26245801b0176 0x294c06180130a55 0x1acc27b86850d3a 0x1401280090dfe) (w 0xf424980bb0002 0x2ec02382588013 0xf64060863e8027 0x1dcc4d289ab0516))) (q (q (w 0x294c295852f0e7a 0x181c009806d0c5a 0x18e431a825912de 0xf400486430c62) (w 0x405d848b0036 0x297c00d4001800a 0x401480230916 0x272000c00f000a)) (q (w 0x122c249801b12de 0x4004c9ad0176 0x10643fe4001800a 0xe4334899a8027) (w 0x3a00ac021001e 0xa642980258486 0x1a8433d804f0b95 0x23c41c188f6805b)))) (q (q (q (w 0xf40168698807b 0x214c00a80290326 0x424980050326 0x1401e869c8053) (w 0x401481930926 0x54c16680348053 0x1a6c14e82450eda 0x5435086a90d32)) (q (w 0x1a74002819310a6 0x40dd809f0926 0x9aa00ac029000a 0x40c4cd83831212) (w 0x1cc429800f11e2 0x1a92016c193000a 0x1aa434c869b007e 0x64c002803d0d42))) (q (q (w 0xa400a802d0042 0xdc34240358002 0x8401a86b30d3a 0xa40008005005a) (w 0xf200ac493002a 0x1400a80230326 0x1401e82590002 0x605d80010326)) (q (w 0x600080090009 0x3c004c12b00c5 0x1fc400740158002 0x43f880148043) (w 0x400c800f000a 0x4628f80108003 0xeac155801d07e9 0x1dcc1ab88ad03ea)))))) (q (q (q (q (q (w 0x8b41c680e70efe 0x20c18c85270a5e 0x56107824f02e6 0x8d407b82ad096d) (w 0x6ec47940198002 0x214c0a8800d0456 0x14000812f0582 0x1ecc0a78114803b)) (q (w 0x10e43cd80f7062e 0x2712014c00105e2 0x247c01483cd0032 0x74002831f0376) (w 0xa014c00f00c6 0x8ec4e2400383b6 0x400e80290006 0xe011800f00c6))) (q (q (w 0x4e4089850700bd 0x8d4429838106e6 0x409782c1003a 0x7600780a9000a) (w 0xc4e2800101b1 0xe0118003003a 0x7620a81bb0f95 0x92416581c704dd)) (q (w 0x12dc14a808100fe 0xdcc20c81ab00ae 0x104c0c383210702 0xa9c16a80df00de) (w 0x340568273022a 0x42c06b80f70b16 0x14000821f031a 0x2c00e83f1001e)))) (q (q (q (w 0x140008063135a 0x3640018039001e 0x104c012401d8002 0x289c43840258376) (w 0x123c06e816d1486 0x1bc025818700ae 0x42c12180ad05aa 0x4012801b0072)) (q (w 0x18c4d6800f000a 0xa600e8003001e 0x7ec0cc82070061 0x1d8c001803902da) (w 0x3c08580ad11a2 0x104a00ec001003a 0x162c3bd82d50156 0x3c002821f0486))) (q (q (w 0x14014801d004a 0x406c8044803b 0x30c00b8680804b 0x1400080a4802f) (w 0x54407481148053 0x407b805b001a 0xea006c171000a 0x1ea42b780b10fa2)) (q (w 0xac019835b074e 0xffc49c81a90356 0x45415a81dd0816 0xdcc3cd82a10246) (w 0x1c400c80f7070e 0x26b40078005001a 0x7401280290016 0xba015c0030002))))) (q (q (q (q (w 0x9bc1ad85270f1a 0xc842e381ab0066 0x79449c81a9052a 0xffc13981150492) (w 0x4c0ae87b3096e 0x3dc00780050ffa 0x1e00380190002 0x186434284f706b1)) (q (w 0xac08a869d0c72 0x26b4005800706e6 0x3403880f70072 0xc00e80010052) (w 0x406c8025000a 0x1b8c1b08014800f 0x2e36c864f0d32 0x442b1829103f5))) (q (q (w 0xe40028a1d041e 0x6c01c800b0036 0x400b81eb1362 0x6c00e80030072) (w 0x2e003816d000e 0x6c005848f0139 0x8c00388d1000e 0x40b089c4800f)) (q (w 0x2e00180070766 0x30c00885630521 0x26e44e389cb041e 0xe400280c91376) (w 0x26f40058003000e 0xcdc0038a29000e 0x7a001c023000e 0x1e00181f90002)))) (q (q (w 0x245404383810229 0x140c2800101b6 0x2c1d9827e8017 0x600380030002) (w 0x400780090009 0x1e24680488007 0xe00180210001 0x1c01340098016)) (w 0x6c00780050012 0x8003011a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h90 h95 h97 h109 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1389 u95 95) u123 123),Z2736,Z3937⟩,⟨Z395,(R u34 (R u1 Z1663 1) 34),Z3117,(R Z4038 u103 103)⟩,⟨Z681,(R (R Z1983 u47 47) u55 55),Z3493,(R Z4140 u112 112)⟩,⟨(R Z1046 u23 23),(R u111 (R u109 Z2315 109) 111),Z3789,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z117 65),(R u90 Z1424 90),(R (R Z2805 u86 86) u114 114),Z3957⟩,⟨(R u65 Z452 65),Z1770,(R u61 Z3186 61),Z4059⟩,⟨Z778,Z2064,Z3589,Z4164⟩,⟨(R (R Z1177 u95 95) u119 119),Z2375,Z3848,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),Z2922,(R Z3978 u79 79)⟩,⟨Z530,(R u98 Z1829 98),Z3321,Z4078⟩,⟨Z796,(R u34 Z2137 34),Z3642,Z796⟩,⟨Z1235,Z2594,Z3896,Z1235⟩⟩,⟨⟨Z300,(R u90 Z1538 90),Z2994,(R Z4018 u23 23)⟩,⟨Z620,(R u34 Z1917 34),Z3432,(R Z4111 u103 103)⟩,⟨(R Z938 u23 23),Z2229,Z3722,(R Z938 u23 23)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2665,Z3916,(R u90 (R u82 Z1325 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1394,(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨Z403,(R u34 Z1720 34),(R (R Z3122 u123 123) u128 128),Z4044⟩,⟨Z701,Z2014,Z3500,Z4151⟩,⟨Z1069,Z2341,Z3800,Z1069⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1432 90),(R (R Z2881 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨(R u90 Z497 90),Z1799,Z3197,Z4063⟩,⟨Z782,(R Z2089 u45 45),Z3615,Z782⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2459 u47 47) u64 64),Z3860,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z218,Z1500,Z2947,Z3983⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1840 98),Z3328,Z4091⟩,⟨Z817,(R u98 Z2154 98),Z3672,Z817⟩,⟨(R u90 Z1262 90),(R (R Z2619 u55 55) u59 59),Z3901,(R u90 Z1262 90)⟩⟩,⟨⟨Z315,Z1606,(R u90 Z3001 90),(R (R Z4023 u23 23) u107 107)⟩,⟨(R Z643 u45 45),(R u98 Z1932 98),Z3446,(R Z4116 u107 107)⟩,⟨Z962,Z2240,Z3758,Z962⟩,⟨(R u90 Z1337 90),Z2678,Z3920,(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1402,Z2769,Z3946⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),(R u63 (R u61 Z3135 61) 63),Z4048⟩,⟨Z721,Z2021,Z3559,Z4156⟩,⟨(R u18 Z1082 18),Z2345,Z3827,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1447,Z2898,(R Z3966 u79 79)⟩,⟨Z516,(R u34 Z1810 34),Z3223,(R Z4068 u107 107)⟩,⟨Z786,Z2117,Z3619,Z786⟩,⟨Z1199,Z2525,Z3866,Z1199⟩⟩,⟨⟨(R u65 Z233 65),Z1514,(R (R Z2960 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z592,(R Z1877 u45 45),Z3339,Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),Z2179,Z3686,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 Z1271 90),(R (R Z2641 u119 119) u123 123),(R Z3906 u103 103),(R u90 Z1271 90)⟩⟩,⟨⟨Z332,(R (R Z1631 u31 31) u64 64),Z3071,(R Z4029 u23 23)⟩,⟨(R u109 Z653 109),(R u98 Z1943 98),Z3462,(R Z4121 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2271 u107 107) u112 112),Z3762,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2695 u84 84) u114 114),Z3925,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1412,Z2787,(R Z3952 u112 112)⟩,⟨(R u65 Z443 65),Z1751,Z3177,(R Z4053 u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),Z2029,Z3575,Z4160⟩,⟨Z1156,(R u109 Z2363 109),Z3832,Z1156⟩⟩,⟨⟨Z194,(R u61 Z1466 61),(R (R Z2910 u119 119) u128 128),(R (R Z3972 u79 79) u112 112)⟩,⟨Z522,(R u34 Z1815 34),(R (R Z3227 u125 125) u128 128),Z4074⟩,⟨Z791,(R u34 Z2131 34),Z3635,Z791⟩,⟨Z1217,(R u34 (R u18 Z2551 18) 34),Z3874,Z1217⟩⟩,⟨⟨Z257,Z1530,Z2966,Z4011⟩,⟨Z614,Z1905,Z3388,(R Z4106 u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R Z2196 u47 47) u59 59),Z3706,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2647,Z3912,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z357,(R (R Z1654 u95 95) u128 128),(R (R Z3093 u59 59) u64 64),(R Z4033 u23 23)⟩,⟨(R Z665 u79 79),Z1971,Z3467,(R Z4136 u112 112)⟩,⟨(R u18 Z981 18),(R u109 Z2307 109),Z3773,(R u18 Z981 18)⟩,⟨Z1369,Z2700,(R Z3931 u112 112),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1390 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨Z396,(R u34 (R u1 Z1666 1) 34),(R (R Z3118 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨Z692,(R (R Z1984 u47 47) u55 55),Z3495,Z4141⟩,⟨Z1063,(R u111 (R u109 Z2317 109) 111),Z3791,Z1063⟩⟩,⟨⟨(R u65 Z118 65),Z1426,Z2859,Z3958⟩,⟨Z472,Z1782,(R u61 Z3187 61),Z4060⟩,⟨Z779,Z2067,Z3591,Z4165⟩,⟨(R Z1178 u119 119),(R Z2381 u112 112),Z3849,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1496 u95 95) u125 125),(R u61 Z2931 61),(R Z3979 u79 79)⟩,⟨Z531,(R u98 Z1836 98),Z3323,(R Z4079 u103 103)⟩,⟨Z797,(R u98 Z2145 98),Z3661,Z797⟩,⟨Z1247,Z2604,(R Z3897 u79 79),Z1247⟩⟩,⟨⟨Z302,(R u90 Z1539 90),(R u90 Z2995 90),(R Z4019 u23 23)⟩,⟨Z621,(R u34 Z1922 34),Z3437,(R Z4112 u103 103)⟩,⟨(R Z940 u23 23),Z2230,Z3724,(R Z940 u23 23)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2670,Z3917,(R u90 (R u82 Z1329 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1399,Z2753,(R Z3943 u23 23)⟩,⟨(R u1 Z411 1),(R u34 Z1723 34),(R u63 (R u61 Z3125 61) 63),Z4045⟩,⟨Z710,Z2016,Z3505,Z4153⟩,⟨(R (R Z1070 u81 81) u86 86),Z2342,Z3813,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1433 90),(R (R Z2883 u55 55) u64 64),(R (R Z3963 u23 23) u79 79)⟩,⟨Z498,(R u34 Z1800 34),(R Z3203 u64 64),Z4064⟩,⟨Z783,(R u109 Z2096 109),Z3616,Z783⟩,⟨Z1182,(R (R Z2460 u47 47) u64 64),Z3861,Z1182⟩⟩,⟨⟨(R u65 Z226 65),Z1502,Z2948,Z3985⟩,⟨Z565,Z1850,Z3333,Z4093⟩,⟨Z820,(R u98 Z2157 98),Z3680,Z820⟩,⟨(R u90 Z1264 90),(R (R Z2620 u55 55) u59 59),Z3902,(R u90 Z1264 90)⟩⟩,⟨⟨Z318,Z1617,Z3003,(R (R Z4025 u23 23) u112 112)⟩,⟨Z650,(R u98 Z1936 98),Z3449,(R Z4118 u107 107)⟩,⟨Z963,Z2242,Z3759,Z963⟩,⟨Z1341,Z2679,(R Z3922 u23 23),Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1403,Z2778,Z3947⟩,⟨(R u1 Z424 1),(R u98 Z1739 98),(R u63 (R u61 Z3137 61) 63),Z4049⟩,⟨Z722,Z2025,Z3560,Z4157⟩,⟨(R u18 Z1087 18),(R Z2354 u45 45),Z3829,(R u18 Z1087 18)⟩⟩,⟨⟨Z176,(R u61 Z1454 61),(R (R Z2906 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨Z517,(R u34 Z1811 34),(R (R Z3224 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨Z787,(R u34 Z2122 34),Z3620,Z787⟩,⟨Z1200,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3868,Z1200⟩⟩,⟨⟨(R u65 Z237 65),Z1516,(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨Z598,(R u109 Z1886 109),Z3341,Z4101⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2191 u47 47) u59 59),Z3688,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1273,(R (R Z2642 u119 119) u123 123),(R Z3907 u107 107),Z1273⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1643,Z3086,(R Z4030 u23 23)⟩,⟨(R u109 Z654 109),(R u98 Z1948 98),Z3463,(R Z4122 u107 107)⟩,⟨(R u18 Z971 18),(R u111 (R u109 Z2303 109) 111),Z3763,(R u18 Z971 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2696 u84 84) u114 114),Z3926,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1413,Z2793,Z3953⟩,⟨(R u65 Z446 65),Z1752,(R u61 Z3183 61),(R Z4054 u107 107)⟩,⟨(R (R Z748 u31 31) u47 47),Z2031,Z3577,Z4161⟩,⟨Z1158,(R u109 Z2364 109),Z3833,Z1158⟩⟩,⟨⟨(R u1 Z195 1),(R Z1468 u31 31),Z2912,(R Z3975 u79 79)⟩,⟨Z524,(R u98 Z1826 98),(R Z3229 u128 128),Z4075⟩,⟨Z792,(R u34 Z2132 34),Z3637,Z792⟩,⟨Z1218,(R u34 (R u18 Z2557 18) 34),Z3875,Z1218⟩⟩,⟨⟨Z267,(R u90 Z1532 90),Z2977,Z4013⟩,⟨Z615,(R u34 Z1910 34),Z3395,(R Z4108 u103 103)⟩,⟨Z917,Z2223,Z3716,Z917⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2652,Z3913,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z361,(R (R Z1655 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z4034⟩,⟨Z671,(R (R Z1979 u47 47) u55 55),Z3488,(R Z4137 u112 112)⟩,⟨(R u18 Z982 18),(R u109 Z2309 109),Z3774,(R u18 Z982 18)⟩,⟨Z1375,(R u61 Z2717 61),Z3934,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1392 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨Z400,(R u34 (R u1 Z1668 1) 34),(R (R Z3119 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨Z694,Z2011,Z3496,Z4143⟩,⟨Z1064,(R (R u109 Z2327 109) u125 125),Z3794,Z1064⟩⟩,⟨⟨(R u65 Z125 65),Z1427,Z2878,Z3959⟩,⟨(R (R Z483 u2 2) u26 26),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3194,Z4061⟩,⟨Z780,Z2068,Z3613,Z4166⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2456 u47 47) u64 64),Z3854,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),(R Z2936 u59 59),(R Z3980 u79 79)⟩,⟨Z541,(R u98 Z1837 98),Z3325,(R Z4081 u107 107)⟩,⟨Z814,(R u98 Z2148 98),Z3668,Z814⟩,⟨Z1248,(R (R Z2615 u55 55) u59 59),Z3898,Z1248⟩⟩,⟨⟨Z305,Z1542,Z2997,(R Z4020 u23 23)⟩,⟨Z630,(R u34 Z1923 34),Z3439,(R Z4113 u103 103)⟩,⟨Z960,Z2233,Z3745,Z960⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2671,Z3918,(R u90 (R u82 Z1331 82) 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1400,Z2767,Z3944⟩,⟨(R u1 Z414 1),(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3126 61) 63),Z4046⟩,⟨Z719,Z2019,Z3506,Z4154⟩,⟨(R (R Z1072 u81 81) u86 86),Z2343,Z3823,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 Z1436 90),(R (R Z2884 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z512,(R u34 Z1802 34),Z3220,Z4065⟩,⟨Z784,(R u109 Z2109 109),Z3617,Z784⟩,⟨Z1196,Z2488,Z3863,Z1196⟩⟩,⟨⟨(R u65 Z231 65),Z1503,Z2958,Z3987⟩,⟨Z588,Z1852,Z3335,Z4095⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2160 98),Z3683,(R (R Z825 u79 79) u112 112)⟩,⟨(R u90 Z1265 90),Z2624,Z3903,(R u90 Z1265 90)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z1629 u31 31) u64 64),(R u90 Z3004 90),(R Z4026 u23 23)⟩,⟨(R u109 Z651 109),(R u98 Z1937 98),Z3452,(R Z4119 u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2265,Z3760,(R (R Z964 u81 81) u84 84)⟩,⟨Z1344,Z2681,Z3923,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1404,Z2781,(R Z3949 u103 103)⟩,⟨(R u1 Z426 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u61 Z3139 61) 63),Z4050⟩,⟨Z735,Z2026,Z3561,Z4158⟩,⟨(R u18 Z1089 18),(R u109 Z2361 109),Z3830,(R u18 Z1089 18)⟩⟩,⟨⟨Z185,(R u61 Z1456 61),(R (R Z2907 u119 119) u128 128),(R (R Z3969 u79 79) u103 103)⟩,⟨Z518,(R u34 Z1812 34),(R (R Z3225 u125 125) u128 128),Z4071⟩,⟨Z788,(R u34 Z2125 34),Z3632,Z788⟩,⟨Z1202,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3871,Z1202⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1527 90),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨Z612,(R u109 Z1898 109),Z3359,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2193 u47 47) u59 59),Z3697,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1274,(R (R Z2645 u119 119) u123 123),(R Z3909 u112 112),Z1274⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1646,Z3091,(R Z4031 u23 23)⟩,⟨(R u109 Z663 109),(R u98 Z1950 98),Z3464,(R Z4123 u107 107)⟩,⟨(R u18 Z972 18),(R u111 (R u109 Z2304 109) 111),Z3764,(R u18 Z972 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2697 u84 84) u114 114),(R Z3928 u103 103),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 Z1421 90),(R (R Z2802 u86 86) u114 114),Z3955⟩,⟨(R u65 Z447 65),Z1763,(R u61 Z3184 61),(R Z4056 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),Z2053,Z3578,Z4162⟩,⟨Z1161,(R u109 Z2365 109),Z3842,Z1161⟩⟩,⟨⟨(R u1 Z199 1),Z1479,(R u61 Z2918 61),(R Z3976 u79 79)⟩,⟨Z525,(R u98 Z1827 98),Z3317,Z4076⟩,⟨Z793,(R u34 Z2134 34),Z3639,Z793⟩,⟨Z1228,(R u34 (R u18 Z2560 18) 34),Z3881,Z1228⟩⟩,⟨⟨Z275,(R u90 Z1533 90),(R Z2990 u26 26),Z4015⟩,⟨Z618,(R u34 Z1911 34),Z3412,(R Z4109 u103 103)⟩,⟨Z926,Z2224,Z3719,Z926⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2653,Z3914,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z377,(R (R Z1656 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z4035⟩,⟨Z677,(R Z1980 u47 47),Z3489,(R Z4138 u112 112)⟩,⟨(R u18 Z985 18),(R u109 Z2311 109),Z3784,(R u18 Z985 18)⟩,⟨Z1381,Z2732,Z3935,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z401,(R u34 (R u1 Z1669 1) 34),(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨Z695,Z2013,Z3498,Z4147⟩,⟨Z1065,Z2329,Z3799,Z1065⟩⟩,⟨⟨(R u65 Z126 65),Z1430,(R (R Z2880 u55 55) u64 64),Z3960⟩,⟨Z486,(R (R (R Z1798 u97 97) u103 103) u107 107),Z3196,Z4062⟩,⟨Z781,Z2080,Z3614,Z4167⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2458 u47 47) u64 64),Z3858,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),Z2946,(R Z3981 u23 23)⟩,⟨Z546,(R u98 Z1839 98),Z3327,(R Z4085 u112 112)⟩,⟨Z815,(R u98 Z2151 98),Z3670,Z815⟩,⟨(R Z1260 u26 26),(R (R Z2616 u55 55) u59 59),(R Z3900 u23 23),(R Z1260 u26 26)⟩⟩,⟨⟨Z309,(R u90 Z1545 90),(R u90 Z2998 90),(R (R Z4022 u23 23) u103 103)⟩,⟨Z632,Z1929,Z3445,(R (R Z4115 u107 107) u112 112)⟩,⟨Z961,Z2235,Z3756,Z961⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2673,(R Z3919 u79 79),(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨Z88,Z1401,Z2768,Z3945⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),(R u63 (R u61 Z3128 61) 63),Z4047⟩,⟨Z720,Z2020,Z3524,Z4155⟩,⟨(R (R Z1074 u81 81) u86 86),Z2344,Z3826,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1439,Z2897,(R Z3965 u79 79)⟩,⟨Z513,(R u34 Z1803 34),Z3222,(R Z4067 u103 103)⟩,⟨Z785,(R (R Z2114 u97 97) u107 107),Z3618,Z785⟩,⟨Z1197,Z2513,Z3864,Z1197⟩⟩,⟨⟨(R u65 Z232 65),Z1504,(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨Z590,Z1856,Z3337,Z4097⟩,⟨(R (R Z827 u79 79) u112 112),Z2174,Z3684,(R (R Z827 u79 79) u112 112)⟩,⟨(R u90 Z1268 90),Z2636,Z3904,(R u90 Z1268 90)⟩⟩,⟨⟨Z329,(R (R Z1630 u31 31) u64 64),(R u90 Z3010 90),(R Z4028 u23 23)⟩,⟨Z652,(R u98 Z1942 98),Z3460,(R Z4120 u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),Z2269,Z3761,(R (R Z966 u81 81) u84 84)⟩,⟨Z1355,Z2690,Z3924,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1411,Z2782,(R Z3950 u107 107)⟩,⟨(R u65 Z434 65),Z1746,(R u61 (R Z3149 u45 45) 61),Z4051⟩,⟨(R Z746 u47 47),Z2028,Z3572,Z4159⟩,⟨(R u18 Z1095 18),(R u109 Z2362 109),Z3831,(R u18 Z1095 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u61 Z1457 61),(R (R Z2909 u119 119) u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨Z519,(R u34 Z1813 34),(R (R Z3226 u125 125) u128 128),Z4073⟩,⟨Z790,(R u34 Z2128 34),Z3633,Z790⟩,⟨Z1216,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3872,Z1216⟩⟩,⟨⟨Z244,Z1529,Z2965,Z4009⟩,⟨Z613,(R (R Z1901 u97 97) u103 103),Z3363,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2195 u47 47) u59 59),Z3703,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1280,(R (R Z2646 u119 119) u123 123),Z3910,Z1280⟩⟩,⟨⟨Z353,Z1649,(R (R Z3092 u59 59) u64 64),(R Z4032 u23 23)⟩,⟨(R u109 Z664 109),Z1965,Z3465,(R Z4135 u112 112)⟩,⟨(R u18 Z974 18),(R u111 (R u109 Z2306 109) 111),Z3765,(R u18 Z974 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2699 u84 84) u114 114),(R Z3929 u107 107),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 Z1423 90),(R (R Z2804 u86 86) u114 114),Z3956⟩,⟨(R u65 Z449 65),Z1764,(R u61 Z3185 61),Z4057⟩,⟨Z777,Z2056,Z3579,Z4163⟩,⟨Z1167,Z2374,Z3847,Z1167⟩⟩,⟨⟨(R u1 Z200 1),Z1490,(R u61 Z2919 61),(R Z3977 u79 79)⟩,⟨Z529,(R u98 Z1828 98),Z3318,Z4077⟩,⟨Z795,(R u34 Z2135 34),Z3641,Z795⟩,⟨(R (R Z1234 u84 84) u86 86),(R u34 (R u18 Z2561 18) 34),Z3895,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1536,Z2992,(R Z4017 u23 23)⟩,⟨Z619,(R u34 Z1916 34),Z3420,(R Z4110 u103 103)⟩,⟨Z937,Z2228,Z3721,Z937⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2656,Z3915,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z391,(R (R Z1657 u95 95) u128 128),Z3111,Z4036⟩,⟨Z678,(R (R Z1982 u47 47) u55 55),Z3491,(R Z4139 u112 112)⟩,⟨Z1023,(R u111 (R u109 Z2313 109) 111),Z3787,Z1023⟩,⟨(R Z1388 u95 95),Z2733,Z3936,(R Z1388 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
