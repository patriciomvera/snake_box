import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2397761 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435907174) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 16309215443) (lf 3293449)) (node (lf 113810124955787) (lf 12416622741) (lf 15101305045) (lf 3440993)) (node (lf 32437673615379) (lf 1581121) (lf 131407143297191) (lf 868376)) (node (lf 106113677893777) (lf 7315497035) (lf 134706483585203) (lf 117659958689846))) (node (node (lf 10134610055) (lf 1071952929991475342) (lf 14564368533) (lf 3260709)) (node (lf 1812111379) (lf 101167352037526) (lf 15101321431) (lf 3482023)) (node (lf 121508719730843) (lf 680003) (lf 136904835915977) (lf 133051376877596)) (node (lf 1417379) (lf 1504246261309063182) (lf 9150688575524852891828) (lf 16107044922))) (node (node (lf 10403029131) (lf 106114751783057) (lf 1777753) (lf 3506487)) (node (lf 29139004497941) (lf 136902151184565) (lf 123710025179297) (lf 9663873040)) (node (lf 8191075032088930599054) (lf 127008023109831) (lf 139104396091565) (lf 136350046027806)) (node (lf 127005875314855) (lf 53331750412305) (lf 1024107) (lf 123159127523406))) (node (node (lf 1171471) (lf 133602945179827) (lf 1117015867454554312) (lf 3342667)) (node (lf 118208171532435) (lf 35738222026797) (lf 1876195) (lf 136349106503696)) (node (lf 18143888220177) (lf 15638012103) (lf 1657386792259289136) (lf 16107044899)) (node (lf 15637815465) (lf 132505178579089) (lf 139104060407996) (lf 15033213024)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 1089988771796639890) (lf 3490073)) (node (lf 113811198697607) (lf 9002857885867424759956) (lf 16980353237) (lf 3539297)) (node (lf 87421711769739) (lf 1441187618913386528) (lf 1071984270166769830) (lf 16912449560)) (node (lf 1008894837821505680) (lf 14027432139) (lf 134156727763122) (lf 133053121708086))) (node (node (lf 13355901063) (lf 35737416622097) (lf 1540279456911474758) (lf 3211559)) (node (lf 3422773267) (lf 35737953558553) (lf 1827023) (lf 3309941)) (node (lf 8117414157133615939732) (lf 1679561) (lf 132506789159081) (lf 95668115193886)) (node (lf 1876137) (lf 131405532717255) (lf 1693419988130267224) (lf 113262583201856))) (node (node (lf 13624270987) (lf 132504104607917) (lf 66526963769369) (lf 3375425)) (node (lf 1237015) (lf 1116994424628740264) (lf 1013431976714764496) (lf 95667175669776)) (node (lf 999886538786652302) (lf 963883583378350214) (lf 1135037413527748780) (lf 1335354)) (node (lf 127005875298439) (lf 62128917192721) (lf 876603) (lf 131955220676686))) (node (node (lf 25840603750407) (lf 3825639475) (lf 14161633435) (lf 3457359)) (node (lf 118209782210711) (lf 35738221977629) (lf 1892455) (lf 286744)) (node (lf 53328528777233) (lf 15638143177) (lf 132507057856689) (lf 16644333688)) (node (lf 58827831894059) (lf 132506252353681) (lf 3187075) (lf 131956428636256)))) (node (node (node (node (lf 1105927) (lf 16912449642) (lf 1105927) (lf 1105927)) (lf 1360113478899417102) (lf 6241820693) (lf 3408159)) (node (lf 7600842263877932630150) (lf 1396146674501730326) (lf 139103322218709) (lf 3457383)) (node (lf 10671579283) (lf 106115557105825) (lf 66527500755017) (lf 10469457948)) (node (lf 417827) (lf 14832771277) (lf 139104933028083) (lf 548922))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 119311441748119) (lf 3506479)) (node (lf 14161191059) (lf 66524816023605) (lf 14966972575) (lf 3424633)) (node (lf 17044242358287) (lf 1876181) (lf 9150666052578913616040) (lf 113260301500446)) (node (lf 1026919682631073954) (lf 8781587041621250719886) (lf 136905641238745) (lf 12885770304))) (node (node (lf 7453250302387237781643) (lf 132504104607889) (lf 136904298930391) (lf 3522881)) (node (lf 47830836387863) (lf 4094124075) (lf 1013430876934635680) (lf 113259361976336)) (node (lf 35736342749213) (lf 1646665) (lf 16040911055) (lf 14362001443)) (node (lf 3825541159) (lf 123709085573321) (lf 8389369917) (lf 123159664394326))) (node (node (lf 113809185431691) (lf 4094074901) (lf 122060556288154) (lf 3359063)) (node (lf 963870386419851410) (lf 139101174472885) (lf 1612345298024710182) (lf 12885426200)) (node (lf 53330676293657) (lf 1663051) (lf 1085498367919390896) (lf 105564793733166)) (node (lf 4094009387) (lf 8855446076609906966672) (lf 3293443) (lf 15436914790)))) (node (node (node (node (lf 1543626759) (lf 138554706460786) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 16443416787) (lf 3522847)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 139103322218653) (lf 3285391)) (node (lf 33537051025429) (lf 106115489988768) (lf 108807456308923179341512744) (lf 123155772080156)) (node (lf 1466531) (lf 14832738445) (lf 139104664576181) (lf 827450))) (node (node (lf 1812062219) (lf 97318524526737) (lf 999917878962176198) (lf 3326259)) (node (lf 12013756563) (lf 136901614297269) (lf 1585320401323098144) (lf 3187075)) (node (lf 88521357615255) (lf 47834057990151) (lf 7181262891) (lf 126454441230366)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 136905574121656) (lf 14362001475))) (node (node (lf 95118293049483) (lf 8855301943827497287824) (lf 1008925627905638600) (lf 3260741)) (node (lf 30238650327047) (lf 3959775259) (lf 133056209641634) (lf 126453501706256)) (node (lf 53328528793625) (lf 5436416009) (lf 1974385) (lf 1876131)) (node (lf 12416524455) (lf 123709085573265) (lf 139104127525053) (lf 131955757547606))) (node (node (lf 96217938927759) (lf 12685058227) (lf 53332555767837) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 139100905971869) (lf 131407277777063) (lf 15033171992)) (node (lf 123705863954589) (lf 113813212455051) (lf 7852679267) (lf 131953073193006)) (node (lf 12684992683) (lf 12470512450370236071954) (lf 3482023) (lf 16242221170))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 14430134419) (lf 3522833)) (node (lf 113811198697611) (lf 16443187381) (lf 15101305037) (lf 3473761)) (node (lf 32437673615371) (lf 35738222010417) (lf 1071984270166999238) (lf 16107044888)) (node (lf 123705863938193) (lf 6241787981) (lf 133605898215603) (lf 123157516910646))) (node (node (lf 11208351879) (lf 1450033) (lf 16443482325) (lf 3309861)) (node (lf 3422724115) (lf 100617260679318) (lf 15101321423) (lf 3506545)) (node (lf 121508719763613) (lf 811075) (lf 136904835915945) (lf 136349911810076)) (node (lf 1482915) (lf 1504246261309030414) (lf 9298276040562678857908) (lf 16241279034))) (node (node (lf 13624254603) (lf 132504104607919) (lf 66526963769431) (lf 3522871)) (node (lf 46731190542357) (lf 136902151184553) (lf 123709890961617) (lf 85771570872336)) (node (lf 999887088878043286) (lf 118211393151111) (lf 132507057627309) (lf 138549069316126)) (node (lf 100617059360903) (lf 62127843434513) (lf 1024059) (lf 15369617486))) (node (node (lf 25840603766799) (lf 133602945163411) (lf 14967087315) (lf 3375437)) (node (lf 118209782145171) (lf 35738222026781) (lf 1908965) (lf 138548129792016)) (node (lf 35736342732825) (lf 13490512009) (lf 132507192107217) (lf 16107462768)) (node (lf 15637881001) (lf 132506252353737) (lf 1958111) (lf 15369764960)))) (node (node (node (node (lf 1335435) (lf 16107044970) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 6241820755) (lf 3522841)) (node (lf 113811198828687) (lf 1499191) (lf 16980353229) (lf 3342691)) (node (lf 10671595675) (lf 1441187618644951072) (lf 1071983720075411622) (lf 86871887822876)) (node (lf 1008911880453062800) (lf 14832738507) (lf 133605831098546) (lf 136351656640566))) (node (node (lf 13356032135) (lf 62126769446959) (lf 1540279456911474710) (lf 3309863)) (node (lf 5570256915) (lf 66524816023607) (lf 1826975) (lf 3342709)) (node (lf 8117414157133615939724) (lf 1745097) (lf 136904835670185) (lf 100066161770526)) (node (lf 1482925) (lf 131405532684431) (lf 1693419988130267192) (lf 123158187999296))) (node (node (lf 11476885643) (lf 132503030833297) (lf 123709622509781) (lf 3440961)) (node (lf 17044108140563) (lf 1116998273120780456) (lf 1013431976714764448) (lf 100065222246416)) (node (lf 1318945) (lf 1035941177416278150) (lf 16175194343) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 123709085573325) (lf 2072701) (lf 133054732320846))) (node (node (lf 43433863667727) (lf 4094074931) (lf 122060556353738) (lf 3490127)) (node (lf 118209782145159) (lf 35738221912093) (lf 1612345848116297798) (lf 1335320)) (node (lf 53330676293661) (lf 14564270217) (lf 132507057660081) (lf 16912449571)) (node (lf 95669055742114) (lf 8855446076609906966728) (lf 3195139) (lf 133055940280416)))) (node (node (node (node (lf 1006706695) (lf 133057014022256) (lf 1006706695) (lf 1006706695)) (lf 1360113478899384334) (lf 7852433429) (lf 3440927)) (node (lf 44533509398537) (lf 1396146124410372118) (lf 123709890928797) (lf 3506535)) (node (lf 10671579275) (lf 106115288670369) (lf 66527500754985) (lf 105563585773596)) (node (lf 811043) (lf 15906513101) (lf 136905641320661) (lf 13825065018))) (node (node (lf 92368641532038) (lf 62126769446953) (lf 122610110881943) (lf 3522863)) (node (lf 10403111059) (lf 66524816023593) (lf 1843297) (lf 3449251)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 7315742819) (lf 117658348077086)) (node (lf 1368103) (lf 8781650092566125297806) (lf 136905641238713) (lf 131954281152576))) (node (node (lf 42333143965709) (lf 7084346957107568115856) (lf 136903762043081) (lf 3547567)) (node (lf 47832447000599) (lf 4094124059) (lf 1859683) (lf 117657408552976)) (node (lf 53328528793629) (lf 5436416071) (lf 16040911023) (lf 14362632278)) (node (lf 3288670217) (lf 132505178595529) (lf 139104664527069) (lf 15369683030))) (node (node (lf 87420906365063) (lf 7852236853) (lf 120960373571738) (lf 3424599)) (node (lf 963870385950048390) (lf 106115557073053) (lf 131407277777123) (lf 548888)) (node (lf 53330676293649) (lf 58829174300683) (lf 1085498367650955440) (lf 113261375242286)) (node (lf 4094042157) (lf 8855446076609906933904) (lf 3326211) (lf 868453)))) (node (node (node (node (lf 2617368583) (lf 138555109113976) (lf 2617368583) (lf 2617368583)) (lf 1071953480082866342) (lf 14295916693) (lf 3178789)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 139103053652125) (lf 3375473)) (node (lf 51131384569877) (lf 106115221553312) (lf 136905372803303) (lf 126454307012636)) (node (lf 1859747) (lf 1695823) (lf 139104933028053) (lf 1876026))) (node (node (lf 5033287691) (lf 132503030849709) (lf 999917878962176150) (lf 3359031)) (node (lf 14161240211) (lf 106115288719529) (lf 1585320401323032608) (lf 3219847)) (node (lf 88521357582479) (lf 118211393167559) (lf 1941613) (lf 10604068894)) (node (lf 88859811120682653817520134) (lf 53331750412365) (lf 136905573990584) (lf 15033172035))) (node (node (lf 918820095555379338) (lf 1466419) (lf 1117015867454570708) (lf 3293509)) (node (lf 47830836371463) (lf 11584825526706189451290) (lf 827491) (lf 9664544784)) (node (lf 35736342749201) (lf 7047028745) (lf 1657386792527921232) (lf 15436374118)) (node (lf 11342766217) (lf 132505178595473) (lf 139104597410012) (lf 133055269191766))) (node (node (lf 113810124972175) (lf 12148170901) (lf 53332555702301) (lf 3244381)) (node (lf 84628054252200188107194376) (lf 139100905906333) (lf 131407143526599) (lf 827416)) (node (lf 106113677910161) (lf 13758980235) (lf 7852679251) (lf 136351119769646)) (node (lf 15906218155) (lf 14430150867) (lf 3514795) (lf 16644874360))))) (node (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 133605092909203) (lf 3277077)) (node (lf 96217938911367) (lf 12685058197) (lf 16980386013) (lf 3490145)) (node (lf 10404224881745549475850) (lf 35737953509409) (lf 1071984270166999206) (lf 16241279000)) (node (lf 123708011454621) (lf 7315529805) (lf 134156727894226) (lf 15369420854))) (node (node (lf 13355835527) (lf 35737416622125) (lf 14832803989) (lf 3326245)) (node (lf 1812127763) (lf 1515577) (lf 15101321375) (lf 3539313)) (node (lf 6936696433977169445004) (lf 696397) (lf 136905372803273) (lf 138548935098396)) (node (lf 1417385) (lf 1504245711217672206) (lf 2039929) (lf 16643981370))) (node (node (lf 10403045515) (lf 132503030849681) (lf 53332287348761) (lf 3391803)) (node (lf 10182981059645553156114) (lf 864792845495992488) (lf 123709890961569) (lf 86871082516496)) (node (lf 999887088878043278) (lf 127007486173319) (lf 139104127393965) (lf 12215148598)) (node (lf 127005875364007) (lf 62128917192781) (lf 942187) (lf 126457662455886))) (node (node (lf 43432789811215) (lf 819754100241744018) (lf 14832787659) (lf 3359055)) (node (lf 100615985488007) (lf 68723839311931) (lf 1941733) (lf 10469212184)) (node (lf 53328528777241) (lf 14564335817) (lf 132507191877809) (lf 16241680498)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 1949918) (lf 126458870415456)))) (node (node (node (node (lf 1335443) (lf 16241279082) (lf 1335443) (lf 1335443)) (lf 26941189316623) (lf 7852433491) (lf 3244315)) (node (lf 6420178585566483398790) (lf 1396146674501828646) (lf 14832738461) (lf 3359079)) (node (lf 10537361555) (lf 106115557171377) (lf 1908841) (lf 10940022812)) (node (lf 319523) (lf 15906480331) (lf 2007157) (lf 138550679928886))) (node (node (lf 1122313) (lf 62125695688721) (lf 1540279456911376406) (lf 3359023)) (node (lf 5570453523) (lf 66524279136281) (lf 14967038159) (lf 3252619)) (node (lf 8117414155484147122316) (lf 1876169) (lf 8855486620552901755048) (lf 10603675678)) (node (lf 1876141) (lf 8781650092566125297862) (lf 1693419988130136120) (lf 15369502784))) (node (node (lf 13624369291) (lf 106114751733905) (lf 136903762043093) (lf 3473729)) (node (lf 17044108140551) (lf 1116998273120764072) (lf 1013431976714698912) (lf 9664151568)) (node (lf 18144022470681) (lf 1035945575462789254) (lf 16175194319) (lf 12886237248)) (node (lf 8486322021408760414342) (lf 132505178595533) (lf 8389566557) (lf 136353267253326))) (node (node (lf 87420906365067) (lf 7852171315) (lf 999920077649821850) (lf 3162451)) (node (lf 819742003734659206) (lf 68723839311901) (lf 1612345848116297766) (lf 12214255640)) (node (lf 35736342700049) (lf 15638012041) (lf 1085498367919587536) (lf 16912769148)) (node (lf 94569476931722) (lf 8265082710607389065360) (lf 3227907) (lf 136354475212896)))) (node (node (node (node (lf 2617319431) (lf 136355548954736) (lf 2617319431) (lf 2617319431)) (lf 1360112928808026126) (lf 14564368595) (lf 3473695)) (node (lf 82209907429036952849072136) (lf 101717107957927) (lf 139103322218701) (lf 3211625)) (node (lf 711654513434574986) (lf 106115490054320) (lf 66528037642313) (lf 113260167282716)) (node (lf 1368227) (lf 14027432077) (lf 136905641320629) (lf 14362001466))) (node (node (lf 109962438189190) (lf 62126769446929) (lf 119311441649815) (lf 3277107)) (node (lf 12013723795) (lf 66524816023577) (lf 53332555800657) (lf 3506553)) (node (lf 1288047087694594062) (lf 1630279) (lf 7315742795) (lf 123155906297886)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 136905641107641) (lf 136352327729216))) (node (node (lf 86321394720907) (lf 8855234388183685070992) (lf 136904298930389) (lf 3178821)) (node (lf 30238650327059) (lf 3959840811) (lf 106994141370980030466244642) (lf 123154966773776)) (node (lf 18144022437905) (lf 4899528713) (lf 16040714415) (lf 15033172003)) (node (lf 7046832169) (lf 114912858284177) (lf 139104664527037) (lf 126458199326806))) (node (node (lf 96216999387271) (lf 7852171285) (lf 122059885199514) (lf 3473751)) (node (lf 963870386419851398) (lf 139101174472877) (lf 128108608643239) (lf 13825064984)) (node (lf 88521357631633) (lf 12175328511995280900106) (lf 1085497268139327664) (lf 123156980039726)) (node (lf 7315365933) (lf 1728595) (lf 3350935) (lf 1876074)))) (node (node (node (lf 4764852231) (lf 1071953480082866318) (lf 14832836821) (lf 3195173)) (node (lf 7674638256168252833928) (lf 101167352135830) (lf 9298167940976408625308) (lf 3441009)) (node (lf 103914654638235) (lf 581699) (lf 132506789404873) (lf 10469851164)) (node (lf 10773348927599370633250) (lf 44535523106831) (lf 139104933028021) (lf 15435874362))) (node (node (lf 2885902347) (lf 106114751783081) (lf 999917878962077846) (lf 3424567)) (node (lf 14161436819) (lf 136902151184567) (lf 1585320401054597152) (lf 3416479)) (node (lf 122606352326807) (lf 127007486189767) (lf 110016824868412175078228012) (lf 131951999451166)) (node (lf 100617059377319) (lf 53331750412361) (lf 136904768684216) (lf 868419))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 1117012018962530504) (lf 3342661)) (node (lf 47832447049751) (lf 1548349) (lf 860261) (lf 131951059927056)) (node (lf 53328528793617) (lf 14027399367) (lf 1657386792527921200) (lf 868387)) (node (lf 15637749927) (lf 132506252353741) (lf 139104597409980) (lf 136353804124246))) (node (node (lf 113811198713999) (lf 16443154611) (lf 68725987057693) (lf 3318163)) (node (lf 1269787) (lf 864795044384964764) (lf 131407143526567) (lf 1875992)) (node (lf 123705863954577) (lf 13893197963) (lf 7852679219) (lf 12214288438)) (node (lf 12685025453) (lf 133605092925651) (lf 3547567) (lf 16912449637))))) (node (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 16309182611) (lf 3424537)) (node (lf 113810124955783) (lf 16443220149) (lf 15101304989) (lf 3514795)) (node (lf 87421711769747) (lf 1441187618913452064) (lf 1044962122311188646) (lf 16643981336)) (node (lf 123708011454609) (lf 100344827939109294114947084) (lf 134156727894194) (lf 12214681654))) (node (node (lf 11208417415) (lf 35737416622121) (lf 1761367) (lf 3162407)) (node (lf 5570224147) (lf 35737953558569) (lf 1827031) (lf 3277173)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 136905372803241) (lf 10940039198)) (node (lf 1482921) (lf 114912858300559) (lf 66527500640313) (lf 16912449594))) (node (node (lf 11476787339) (lf 106114751766673) (lf 66526426882073) (lf 3350935)) (node (lf 116560313360530) (lf 1116998273120780468) (lf 123709890896033) (lf 10939924496)) (node (lf 999887088878010510) (lf 127008023044231) (lf 1080994217999302828) (lf 475171)) (node (lf 127005338427527) (lf 62128917192777) (lf 942139) (lf 13825294414))) (node (node (lf 43433863553039) (lf 1089970077883973778) (lf 14832787611) (lf 3440975)) (node (lf 118208171532423) (lf 68723570860061) (lf 2007269) (lf 10603446296)) (node (lf 35736342732817) (lf 15638077641) (lf 132507057856721) (lf 16643981347)) (node (lf 32438747488267) (lf 132505178546321) (lf 3162371) (lf 15033253984)))) (node (node (node (node (lf 89070240874630) (lf 16643981418) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417126) (lf 7852499029) (lf 3359007)) (node (lf 7600770206283894702214) (lf 1396146674501828630) (lf 16980353181) (lf 3424615)) (node (lf 10537361547) (lf 106115557171361) (lf 66528037642343) (lf 100066027552796)) (node (lf 352291) (lf 13758980237) (lf 112434676543674628493180980) (lf 12885426234))) (node (node (lf 9740205152083120300038) (lf 62126769446957) (lf 1540278906820018198) (lf 3457327)) (node (lf 10134659219) (lf 35737953542169) (lf 14967038111) (lf 3375481)) (node (lf 1302559) (lf 1745101) (lf 9150634525732254580904) (lf 105563719991326)) (node (lf 1876149) (lf 8191291231262545068174) (lf 1693419987324829752) (lf 126456722931776))) (node (node (lf 13624500363) (lf 132504104607913) (lf 123709622509769) (lf 3506497)) (node (lf 30238650343447) (lf 4094124083) (lf 1013431976446263456) (lf 105562780467216)) (node (lf 18144022470673) (lf 1035945575865442438) (lf 16175194287) (lf 13825761358)) (node (lf 3288670247) (lf 114912858316945) (lf 8389566525) (lf 138552290541646))) (node (node (lf 96216999387275) (lf 4094107701) (lf 122060556353690) (lf 3342675)) (node (lf 963857191810515078) (lf 106115557138589) (lf 1612345848116068390) (lf 475160)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 1085498367919587504) (lf 11677417518)) (node (lf 95668988559498) (lf 8855378520966094717072) (lf 3285391) (lf 138553498501216)))) (node (node (node (node (lf 4764803079) (lf 138554572243056) (lf 4764803079) (lf 4764803079)) (lf 131403519221903) (lf 14832804051) (lf 3490079)) (node (lf 114908697059469) (lf 101717107957911) (lf 123709890863261) (lf 3244397)) (node (lf 1286173) (lf 106115490054304) (lf 66528037642281) (lf 117658213859356)) (node (lf 1400995) (lf 15906611405) (lf 139104664576213) (lf 15033172026))) (node (node (lf 1138699) (lf 106114751783085) (lf 118211661586583) (lf 3309875)) (node (lf 14161207443) (lf 106115288719541) (lf 1585320401323098192) (lf 3539321)) (node (lf 1288047087694561294) (lf 56630687948871) (lf 7181459531) (lf 15369224222)) (node (lf 88858040197222780681601030) (lf 8781650092016033906830) (lf 136905574121688) (lf 138551351017536))) (node (node (lf 95117487743115) (lf 8855301943827497320592) (lf 136904298930377) (lf 3227973)) (node (lf 47830836371475) (lf 3959840795) (lf 126459139874978) (lf 15369109520)) (node (lf 35736342749209) (lf 7047094345) (lf 1080995317645164718) (lf 15033720928)) (node (lf 11879653543) (lf 132506252353743) (lf 139104664395965) (lf 14362165334))) (node (node (lf 113809185431687) (lf 12416622771) (lf 1810525) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 139101174472861) (lf 131407277777095) (lf 14362001432)) (node (lf 106113677910173) (lf 13893214411) (lf 1990771) (lf 11677810734)) (node (lf 11879686315) (lf 47834460741651) (lf 3449251) (lf 16108003440)))) (node (node (node (lf 2617434119) (lf 1071953480082833550) (lf 16443449557) (lf 3227941)) (node (lf 1204243) (lf 828762948696850582) (lf 1843423) (lf 3457393)) (node (lf 121506840682651) (lf 614467) (lf 132506789404841) (lf 131951865233436)) (node (lf 1384611) (lf 1504246261309063238) (lf 9298276040563618513076) (lf 868410))) (node (node (lf 9597722763) (lf 132503030849705) (lf 999917328870719638) (lf 3473719)) (node (lf 1220629) (lf 136901614297257) (lf 123710025212113) (lf 3383707)) (node (lf 122606352326799) (lf 127008023060679) (lf 139104396091597) (lf 133051511095326)) (node (lf 100616656707719) (lf 62128917192783) (lf 1024115) (lf 117661569302606))) (node (node (lf 918828892453732493) (lf 100617462112403) (lf 1117015867454570696) (lf 3195211)) (node (lf 100615985488019) (lf 35738222026805) (lf 958565) (lf 133050571571216)) (node (lf 53330676293663) (lf 14564270279) (lf 1657386792527724592) (lf 1335402)) (node (lf 12416589993) (lf 123709085556881) (lf 139104597278908) (lf 138552827412566))) (node (node (lf 96217938911371) (lf 12685090997) (lf 12839492372788570325020) (lf 3375457)) (node (lf 32437673631771) (lf 1135011022027194524) (lf 127008828350631) (lf 15435874328)) (node (lf 123708011454623) (lf 113263389532298) (lf 134706483716275) (lf 105565330604086)) (node (lf 11879686285) (lf 16309199059) (lf 3211529) (lf 16913309820))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd636a822d0ee9 0x1dc611682350ee1 0x1dc4364822b0d9d 0xc7419184ea8d93) (w 0x6340c984ec863b 0x20761b283328ee3 0x207e1db835d0765 0x1a32410c6c90ac1)) (q (w 0x1afc307468d8d7e 0x1922411c6490c1f 0x112438148258d7e 0x1942413c8150fd2) (w 0x17ec32746518bfa 0x1ac2414c6170616 0x20b6325882b8d66 0x1a7635886b30d39))) (q (q (w 0x1a02417c6bf0c59 0x12f4418c6b10d66 0x12f241ac5ad1067 0x143c2d4483782be) (w 0x20ee307867e9073 0x1afc357483d826e 0x17dc35885ac907f 0x210634686ae8d63)) (q (w 0x18b2348c5f90d21 0x20fc31d462d904a 0x20fe22486f6904b 0x2072298c1dd0a61) (w 0x1afc34d48438712 0xf3c1ea8332908b 0x211e2fd86b4879f 0x1862424c67f0979)))) (q (q (q (w 0x1ab434b46198bfa 0x14f60ce853d0c3e 0x1be230fc1b5041d 0x8ac1854697888e) (w 0x18bc35086149097 0x20862878820909b 0x1ca439681e90421 0x12f42d38560909f)) (q (w 0x192433f869b0616 0x21460be81468b4f 0xa32429c0e90291 0xa0c2d148558556) (w 0xd741b2843c90af 0x16bc34e855c90b3 0x216e42681348d3b 0x21760ac80cf026d))) (q (q (w 0x4aa42fc27704c9 0x1054421486185ee 0x11c423784cb099a 0x16442c44863893e) (w 0x219e29285b690cb 0x1a12434c753001d 0x21b6327886b8d0e 0x1a84334486f8976)) (q (w 0x21ce127831a90e3 0x19ae31886870cd5 0x12ea2fbc5f70c79 0x1af4322463d9076) (w 0x1af643783088c8b 0x3a3a6c74d001d 0x1d2400747578eae 0x21be1e883328e93))))) (q (q (q (q (w 0x132c26784950922 0x21be241886e90eb 0x21de24a84910665 0xbd42f082010631) (w 0x122c1bb847090f3 0x21f6200843890f7 0x1772317c5f90c5d 0x6bc27284e705fa)) (q (w 0xf2c199487f835a 0xccc3ac800e9103 0x18ee35f863a8eb3 0x16b2423c8470b59) (w 0x18ec3244883905a 0x176a443c291110b 0x19ca444c4e509ce 0x222e30986738d66))) (q (q (w 0x1afc338488d885a 0x184a447c6af0ce3 0x1d1400748918bee 0x17f62fe86328e8b) (w 0x199a319c8470ced 0x8dc18c48478ce6 0x714151489385ea 0x225e2458332912b)) (q (w 0x1e0c3c084430f15 0x226e338867e9133 0x1fb22fdc5fb0c2d 0x185e3c187ab0556) (w 0x18d244ec2370361 0x17be310825d0bde 0x1d4e3e987530361 0x17723e9c655064d)))) (q (q (q (w 0x6c244fc4e509ce 0x18923b6c7ff0eda 0x5122fac19d0bea 0x16442dd462580fe) (w 0x227611e889c8fff 0x228627084e70b0d 0x10ea451c86d0611 0x66415148a58806)) (q (w 0x15542f248a7832a 0x22ae12183149153 0x1c0a456c5910b0d 0x128c2f248af8ac2) (w 0x22ce08881429163 0x1afc33248b581be 0xe8c45bc67f0d7f 0x22ee2c885b69173))) (q (q (w 0x15c245ec8710c29 0x1a4433a48bf8a7e 0xbd412483189183 0x6540cc829a9187) (w 0xeb4024808c918b 0x9e414d408d876a 0x23264468136918f 0x23140e288c71139)) (q (w 0x23161be846a913b 0x1c92463c1c50441 0x1c6a172c2e505c6 0x4da465c79d05c6) (w 0x229c00748299052 0x1d3e3a7800e914f 0x233627084e70b09 0x2136109884d026d)))))) (q (q (q (q (q (w 0x14ba0e5c1950395 0x233e2b8856f06ce 0x1e7439c80ff0e35 0x138c27385b88e37) (w 0xd941b4857291a3 0x23562fc869e91a7 0xb1a46bc3450769 0xb22163c2cb034e)) (q (w 0xc2a165c1a50356 0xe2c1bf48d98452 0xbfa46dc46f08ea 0xee41da48dd84fe) (w 0x1526272854891bf 0x186c470c6b90bcd 0x1be2471c19d0002 0xc22472c7ed055a))) (q (q (w 0x2316c2110c5a 0xd322f3c5e90bce 0xa41da45e986ba 0xa4441285ae91cf) (w 0xedc2f483b2904b 0x23a60fb81ec8bd3 0xc1a475c4170939 0xaac38348ed85ba)) (q (w 0x13c23a48ef8552 0x23ce1e9833291e3 0x13c247ac2ad0b59 0x21c0a348f7836a) (w 0x15c41b383ec91f3 0xaac18548fb8ade 0x1996422866491fb 0x17e634f85f90c99)))) (q (q (q (w 0x1a7e2c682dd0bbd 0x11ac422c489112d 0x2216442828e912f 0xa1c2ed48ff860e) (w 0x7f410e49018bc2 0x75c10e41f983f2 0x15ae2b585469207 0x19b2482c4230bc1)) (q (w 0x241e32a866d8d72 0x1b72437c48110dd 0x8ac3bcc7790452 0x1b243bc49098412) (w 0x242e15687b48ef3 0x10ec19d844b0665 0xd7c1a5490d887e 0x10f2487c43f0876))) (q (q (w 0x11d219dc44f0676 0x1acc34749118802 0x15441a083b68d1f 0x245624183329227) (w 0xcca173c2e70e25 0xddc1994917883a 0x15c40f0852e9233 0x107c199491b8ada)) (q (w 0x107c1b58332923b 0x112c2278332923f 0x248e2a685e49243 0xb32492c4570665) (w 0x120448a4927834a 0x24ae22385ac9253 0x95e12c81a504ad 0xb1212cc1df0589))))) (q (q (q (q (w 0x78c296492d84ee 0x2202497c5b70b76 0xf5c1d643d187a2 0x7640e548818a9a) (w 0x3a498c2a3053a 0x9fc18c46eb8dd6 0x238432a49338636 0xc5a32ac3270002)) (q (w 0x238642f826504f2 0x168a49ac55309ad 0x3a49bc5d7050e 0x77c164419f833e) (w 0xcca49cc319062e 0x1b40a243e387c6 0x24f626985869277 0x24fe26783910995))) (q (q (w 0x2506194832f08ba 0x250e26688430995 0x251618d81fd062d 0x251e26683650995) (w 0xcca26bc4e109ad 0x3ca018c1a90062 0xd7c1a44949816e 0x228e45184b89297)) (q (w 0x1a8a4a6c3c90979 0x100421d46a38d0e 0x25462118584929f 0x12e24a9c3ff08de) (w 0x12142ef4955888a 0x16dc0f185ba92af 0x10fc1af843a92b3 0x17be2f7819c92b7)))) (q (q (q (w 0x2576099888b0855 0x4cc4afc83b0971 0x258623580fd08ee 0xe2e23a838b08dd) (w 0x4ca4b1c0b90229 0xf7c266496581a2 0xd742844967830e 0x1341bf496986ce)) (q (w 0x4da4b5c46f08d6 0xc1a4b6c28f1122 0x16042d0496f85da 0x220c183497184fa) (w 0x132c0c183ee9107 0x25ce197832b0992 0x15ca440c4a31101 0x226c25e49758a36))) (q (q (w 0x250a4bcc42d12ef 0x14342b949438bc6 0xad418585af0446 0x115622a892492f7) (w 0x12f21eec3dd07c5 0x249609a83e39076 0x16ba4bec0ff0265 0x20ce28784491066)) (q (w 0x53e360814f0dc9 0x25fe2568341087d 0x240e2aa89030441 0x512342c6a30d09) (w 0x22dc1cf46a38216 0x96c1474981897a 0x2246448828e9307 0x222c09b49858266))))))) (q (q (q (q (q (q (w 0xf8c09949878856 0x223644681329313 0x75c0e5498b81ba 0x263e17b8316931b) (w 0x52232ec65d064d 0xee425d49918102 0x26562b385b69327 0x190a33bc6870ced)) (q (w 0xa421d46438ca6 0x21dc2ef49978872 0x266e12783149333 0x26764cb834b0871) (w 0x72a4cfc2bf0b79 0x268614d829d004e 0x4ca4d1c45d0991 0xffc19949a581ba))) (q (q (w 0x196c33e86a8934f 0x10aa4d4c3270b1e 0xa6a4d5c6810ce6 0x7642de49ad8576) (w 0xc9a4d7c5230a0a 0x14c428546578cae 0x146c2db45318a06 0x26ce2c885da9363)) (q (w 0x16224dac1dd0a59 0x26ca4dbc59504c2 0x196c19349b9908a 0x162c13e85a28cb7) (w 0x5fc49f49bb8b0a 0x26f623b85da927f 0x12ea4dfc8310b51 0x4d24e0c3a1116e)))) (q (q (q (w 0x19a633486a10c2a 0x1a861fc8907064d 0x11aa45cc8b90979 0x5644bc4907883a) (w 0x37414749c381a2 0x271e24485da938b 0x27262d7882d060d 0x165c4e5c4910bb5)) (q (w 0x133420e84ce939b 0x274605a8142939f 0x268a4e9c8770bb5 0xd0421c49a38712) (w 0x275e28d856c93ab 0xc2a4ecc2b51105 0x9c14d49db8552 0xaf42dd49dd853a))) (q (q (w 0x135e0cd84d693bf 0x1682133c19904cd 0x66c26c45a189ce 0x7ae0cb81ea89b3) (w 0x7320f6c19703d9 0x139c2cf41cd832a 0x9960cc82648b3f 0x168a42bc4e710ad)) (q (w 0x65c0f745a389ce 0x151e272854683df 0x14ba296c4e30a59 0x12a443d452f89c6) (w 0x217e0cc885e90f7 0x1de2488c4a71221 0x139c48f47798602 0x23a60cb88e8923f))))) (q (q (q (q (w 0x25c249ac19b1269 0x108c49b497189ce 0x24fe252893e926f 0x163a28cc4dd0a31) (w 0xc7c1ba458f89be 0x9760c8825c863f 0xfe20dbc18d036d 0x6340dd43758642)) (q (w 0x6e60c681b88377 0x23120c9c19309a9 0x128419d43f98952 0x1356272856a8677) (w 0x23822b5c4a310e9 0xc3444e48758332 0x23162498972913b 0x22f8c5f10001))) (q (q (w 0x17ac00045f38be6 0x62f680008bd7 0x6722f6c61b0339 0x18840ce461b8c3a) (w 0x676311819c8c3b 0xe1a193c659064d 0x1acc30343878cc6 0x182634386088c0f)) (q (w 0x182a301c6530c05 0x1ae4313460b8ca6 0x188e35d865e8c43 0x186a2f5c6bb0bd5) (w 0x1ab4000461b8d76 0x189e35686568003 0xc9a30ec6990c39 0x19f430043278d32)))) (q (q (q (w 0x17c633e85f08c03 0x18e2329c67d0cb5 0x191c2f946398c8e 0x6560ca800e8be7) (w 0x3a0d1c1a3001d 0x65c007419b8336 0x6660cc800e832f 0x3a0d0c1a1001d)) (q (w 0x1d6c00746478e4e 0x19663b2800e8caf 0x3a32dc763001d 0x1da4007465f8e1a) (w 0x19f63af800e8cc7 0x6c2007c6c7001d 0x2c0d84007800e 0x3600681b08017))) (q (q (w 0x64e26d83230325 0x24d20d8c4e109b1 0x10644b8432389c2 0x136e273893689b3) (w 0x243226ac39309a9 0x230427546878942 0x694297857289d7 0x217a34cc5490402)) (q (w 0x1c0cc46ad852e 0xb8c18346b38016 0x1405b89308d73 0x1b1e2f886368d77) (w 0x10aa386c37b08e1 0x1dba393c5ad111e 0xa3a3adc7770b92 0x105c4a8475f8c86)))))) (q (q (q (q (q (w 0x161c20c858a8ec7 0x1da633483a48ecb 0x17923b7c5510bc9 0x8042a447778a96) (w 0x151a460c56d0ae6 0x272c470c5df040a 0x24c61798318921b 0x4ac0578285018d)) (q (w 0x1332057c143024e 0x125c1ef82858306 0xc2c41685ae926b 0x19a633483a0905b) (w 0xa7249bc25b1279 0xa6a49ec26301be 0xfd4237495189ea 0x25c64b2842b01fa))) (q (q (w 0x10fa4b9c0d112b9 0x34c39349cb868e 0x156c332839e8e4f 0x278620c85de8ccb) (w 0x156a4f1c0d30855 0x8c0ca49e58a76 0x1c9e156872693cf 0x111c0688155130d)) (q (w 0xc1c34f85ac93d3 0x19444f6c6af13d7 0x14624f7c6790ce2 0x1ac228cc61b0d2a) (w 0x1cc0a34695888e 0x20ac324897a80e7 0x952358c6130c1e 0x27c618d831703fa)))) (q (q (q (w 0x176a4f9c49f0995 0x27d62cd88e191c2 0x15824fbc59b0bb5 0x1aea4fcc30b0bf2) (w 0x9421f46bb817a 0x27f60b588a293f7 0x11824ffc89b0851 0x5c41834a01865e)) (q (w 0x281612883189407 0x281e2b883670add 0x28262cb83fd0b09 0x13c2505c5990b0d) (w 0x642f94a0d836e 0x661d1839f0076 0x10a421680a706e9 0xdd400c866e941f))) (q (q (w 0x29e214842d014e 0x11fa1bac1810631 0x179223fc6270cf6 0xec18f4627894e) (w 0x272a01dc3a3073e 0xd7c230467b81d6 0xc1c43684b89397 0x6600c86609423)) (q (w 0x1412330c3710741 0x12e2282c50b06c2 0xb8c4fe49ab9356 0x284e14385a293fb) (w 0x4ca500c3291401 0x190c4c1463d8c7a 0x285605c829c9307 0x10a250bc3dd0999))))) (q (q (q (q (w 0xfd42144a19866e 0x285c22584ca9437 0xdfc2384a1d8942 0x28862428946943f) (w 0x179234fc69f060d 0xaf418a4a238956 0x289e29f85da944b 0xa8c150827704cd)) (q (w 0x28ae07281c91453 0xcca516c5250665 0x140a226c453089a 0xe4440e4a2f8a42) (w 0x434237481d883a 0x167415c85b89463 0x28d615c85ba9467 0x15c251bc2fb0bc1))) (q (q (w 0x165451a4a398772 0x28ee203858a946b 0x28f62a1824b0ae9 0x177a51fc5570bc9) (w 0x146c26b4a41840a 0x29163bb84d69487 0x291e1cb838d08d5 0x11ca524c48b1365)) (q (w 0x291c226437f86fe 0xcca525c401094e 0x292c5244a4d8722 0x15042ee444d889a) (w 0xccc29f89b29493 0x293e1ff88451497 0x1ee03d81750289 0x140a528c1e10a59)))) (q (q (q (w 0xcca529c5510682 0x11144f14a558832 0x27d64fa833293c7 0x27de42289f70665) (w 0x12e252bc6850abd 0x8cc2fa48319062 0x37409b4233845e 0x296e0c0831694b3)) (q (w 0x161252ec2bd062d 0x2e42374a5f8802 0x1014071843a94c3 0xff42c9858494c7) (w 0x23ce1e688f294cb 0x99234cc38d0d31 0x1a6448d4a6784f2 0x246e34284bc8d33))) (q (q (w 0x110c25e455b8ab6 0x237e19a88de94d3 0x101c5184a6b80c2 0x7241a285089463) (w 0x10f405b89d4868b 0x17824eac341095a 0x2cc4bf4a6d871a 0xda42984a6f8176)) (q (w 0x26fc25e45318a06 0x154419e8a2e937f 0x29c6254876e945f 0x1582539c4a90bc9) (w 0x1a161e4894d0d0a 0x4da53ac0df0285 0x16742dd4a7781a2 0x176c40e85b694f3)))))))) (q (q (q (q (q (q (q (w 0x25b6067896c94f7 0x115253ec5990bbd 0x4542374a7f8796 0x2a0e10085dc9503) (w 0x295e1e48a571299 0x6521c7c38f00b9 0x10f2542c027016e 0x14cc0c943438686)) (q (w 0x5b437645338af2 0x1e2e15a878a8af3 0x284622482b51421 0x2a1e08081030be5) (w 0xabe16f82af060d 0x67216fc3e1117d 0x1d12112c225044e 0x1c3c2800d0016))) (q (q (w 0x107c20a8584917f 0x1d603a821e9513 0xeda545c0d10dd9 0x9e42ef4a8d8106) (w 0x226e44d8836951f 0x88248ac41d1229 0x2322474c21f11d2 0x91410f48c981a2)) (q (w 0x2a4e23b84b89523 0xe8254ac94708b9 0xcac22f4a97916e 0x1e1445f445b88b6) (w 0x22fe1ec84cc88bf 0xc5a498c2471261 0x143c4164a9985de 0x2104277482d8456)))) (q (q (q (w 0x7740e648418b5e 0x2a6e0bd831a839b 0x3ca54ec1fd0ae1 0x80c02e4a9f8012) (w 0x163a02ec1270252 0x18dc354825d0b86 0x2114237463784da 0x2a861e983ac8d53)) (q (w 0x10f2551c53b0abd 0x2092542c439150a 0x140c285850d0366 0xfb61c483ec8a07) (w 0x2a96199841d08dd 0x1d5a443c8870615 0x2d40cc4aa781ce 0x11c420b8a4c9553))) (q (q (w 0x9f4132441788ea 0x22ca526c58b0b0a 0x100c48748b381c2 0x2aae200858a8807) (w 0x10042c2827d0b15 0x7c60f888e2955b 0x100455682650b15 0x2a961c58aa4955f)) (q (w 0x882558c1c50541 0x221a559c197032a 0x59c18448878552 0x154446b4ab585c6) (w 0x2ade070814291af 0x2ae637b80e10dd5 0x1baa55dc3410a15 0xd7420b4abd8552))))) (q (q (q (q (w 0x51255fc3b70766 0x123c0954ac18226 0x2b1619f83329587 0x69c0ec82670539) (w 0x1b32563ca290396 0x23443fd4ac9845a 0x138c52987f09597 0x8ac4ed4a5389c2)) (q (w 0xda41b0843c93b7 0x192431d828c959b 0x2b1c0118a28959f 0x2b4e02381ee95a3) (w 0x9601180250a15 0x2b56085848f08e1 0x21a607280df10d1 0x2aa254fc003153d))) (q (q (w 0x2b5e150829b01ca 0x1f9256cc1b10a15 0xffc3544adb836a 0x27843544add8666) (w 0xf424f0c32b0912 0x235a249c4cf0926 0x15142f048d7810e 0x2b7e1b0834c8a8b)) (q (w 0x15b2570c35f0699 0x1b12571c54d0a4a 0x1b42572c06700d6 0x2b96572873100c6) (w 0x1582573c3370745 0xefc2ad4ae98786 0x2b6e56d87828ab7 0x2a5e1df8a970979)))) (q (q (q (w 0x10aa575c3371191 0x6d44434aed81ba 0x1c52577c22b110f 0x2bc63c9873101fe) (w 0x1e8439e80ff0e3d 0x2bd623e84b895e7 0x2bde3d4806b0e5d 0x196257cc4450dcd)) (q (w 0x2bee3fc800b000e 0x2bf611e82370d65 0x1e6c00580070e91 0x65c0ca821a95ff) (w 0x279a580c00b000e 0x279e10e821b008a 0x23e257fc00d15fd 0x3458048f98962))) (q (q (w 0x1c00586469603 0x1cde39b800d0e6e 0x1522581c54f0435 0x15262b785730726) (w 0xd22582c8310b59 0x76410d45058a0a 0x22dc25e4b0783be 0x168648285a0916f)) (q (w 0xa8a482ca410bb5 0x16842cf4a418172 0xf041e487c88b43 0x14be566852e9613) (w 0x20ca566c3dd0ae5 0x152c4694b0b8792 0x2c2e0b78b0a961b 0x2ada587c553121d)))))) (q (q (q (q (q (w 0x1fc0074ab7820e 0x1a03fc08500f2 0x12f2042c2c10586 0x2440a44b118782) (w 0x152c26b4b139552 0x2c5e2c885dc962b 0x177c2ee83970a8d 0x2c6e161831a9633)) (q (w 0x2c76224816f14ad 0x3b621d899701d9 0xf7e1ef83e50665 0x2c7e0108027043d) (w 0xa8414d8aa90bc6 0x16ec1b489b49643 0x2be439949b58b72 0xfc419483f295f3))) (q (q (w 0xfce2538af887e3 0x178c0fd82010435 0x2c8e1df84ba95f3 0x2c1c10f804703d9) (w 0x2c1e0ef81d9034a 0x1782592c50f0ab9 0x152c2b74b27908a 0x127c4b54b298a36)) (q (w 0x2cb62e4873a9657 0x2112597c04d0229 0x171439d4b318a4a 0x5c43734b338e7e) (w 0x2cde1ee84c8966b 0x2b3659b85e31599 0x9fc59cc8450bbd 0x2cb6596872c9677)))) (q (q (q (w 0x177a59ec3e70665 0x59437342f985f2 0x19ac1094b3f8e16 0x2d062e187428cd7) (w 0x1782393c4470e4d 0x2d043964b4388ee 0xebc2f183b09683 0xec62a68572875f)) (q (w 0x14b25a2c2bd0535 0x1bba5a3c54d0aa2 0x16f25a4c7a5088e 0x110c34b4b4b857a) (w 0x1c1c22287ec8d2f 0x20fc3e84b4d8d2e 0x20fe15d831a8fa3 0x290453a4b4f847a))) (q (q (w 0x2f41334a4181be 0xfba2c0c27d0b02 0x6525a8c32b065e 0x1f725a9c1110226) (w 0x1efa5aacb4d0fa2 0x231a5abc6f5088a 0xdec23648c78aa6 0x11143804b598906)) (q (w 0xbd418a4b5b8fce 0x11c10d4b5d846e 0xa6c05a8266808f 0xbbc39b421b8542) (w 0x11c10f4b5f85e6 0x2b94427873a808f 0xb0439b47298e52 0x34c373484f8586))))) (q (q (q (q (w 0x1526293854896c3 0x214005800d0cf9 0x21616182c10fea 0x2d8e21c83610b79) (w 0x2d9622085bd16a9 0xcc427184590b6d 0x17925b3c32d09ce 0x11dc2374b698aa6)) (q (w 0x91c126845e96d7 0x218e243886288bf 0x133a5b6c1550dd9 0x2a2c3c04b6f9242) (w 0x1ac1df89248f03 0x2dc61df84bc9517 0x2b0a5b6cb6d0e55 0x113c48a4ac38216))) (q (q (w 0x135610084d4922b 0x21f21c7c043071d 0x152c4eb487d894e 0x21a6074886893af) (w 0x244a429c4af10a5 0x12ac56a4913895a 0x235e25888d695ab 0x271a3e8c6970fa1)) (q (w 0xf8451e49c78b2e 0x1ee258807a947b 0x22ca351c4ab0d45 0x3435948b3895e) (w 0x15f62be86368d67 0x2d6231bc3d315c5 0x154455d4ae3893e 0x2c3e2f18b0e9577)))) (q (q (q (w 0x26ea5acc45316c5 0x1451549bb919a 0x270e22289c29457 0x26d24f0c33113c1) (w 0x12a455f49b591a2 0x2d8e2a785e4957f 0x3c6078800501e9 0x284207ac555161d)) (q (w 0x7ec2a34a1182e2 0xf0403383a2961f 0x1e6c57f4b73866e 0x27ee01089fa95ff) (w 0x2dd600180050229 0xc525bbc04f03d9 0x1b8a5bcc2b705e2 0xc525bdc7cf0782))) (q (q (w 0xcdc2774b7d856e 0x2e062e187de96ff 0x2e0e13380050395 0x2e1627184e50add) (w 0x2e1e3e783371011 0x26d25c4c10714e9 0x13c2f44b8b838a 0x2e2e5c582a0971b)) (q (w 0x279a5c7c1650e25 0x285453a4b918096 0x21143864a1581be 0x5dc4c7470d95ba) (w 0x2e4e27e8586931f 0x2e5656b81c30329 0x2e5e36a83c30f81 0x239a428c07910a1))))))) (q (q (q (q (q (q (w 0x1b9a5ccc5550112 0x2d7c18b4b9b82de 0x2e7e130829a973b 0x2e86400850f101d) (w 0x1c005800d0cc5 0x141428546638ff6 0x11b41cc805e8a0b 0x127c238405180a2)) (q (w 0x16e02d820680bf 0x1c005800d0335 0x340ca439989c2 0x1f2a5d1c00b0a17) (w 0xc525d2c6df0786 0x143c2d54ba7847a 0x22c62aa88b09753 0x265a5d5c4a908e9))) (q (q (w 0x114407749978802 0x16862d085dc975b 0x10ec21f835f122d 0x2ebe5238546922f) (w 0x2ec601180210541 0xa6a5d9c22d0d89 0xfd45b54bb5838a 0x29e19b80a696d7)) (q (w 0xab422380d31049 0x2ede16185b8904b 0x16e45db82c10731 0xae415f8398976f) (w 0x129c25483489773 0x12c02789108693 0x109c0738ab89777 0x2c00686ea9573)))) (q (q (q (w 0x2ef637e80070dfa 0x3400580070cf9 0x1c0cb47f58fea 0x1c3a74197801a) (w 0x2efe3e1800d0016 0x2f063c985c90f8d 0xa6a5e1c5c90f25 0x17243fa425f84be)) (q (w 0x17143d14bc595fe 0x17742b485b8978f 0x17143fa4569862a 0x345e5cafb1793) (w 0x139c2c8859d179b 0xc54124899b0ad2 0x1acc4568bca8ad3 0x2b2c4cdc00d0732))) (q (q (w 0x15a417882f50b4a 0x2f2e2c885b88ad3 0x2f3e2e485c71019 0x2f1e5e78bc70f3d) (w 0x15a62b485271796 0x2f3e2db84c30bb5 0x2f3c273859b07b9 0x14944e94bcf8aea)) (q (w 0xc345e784e30b66 0x14944cc49d38ad2 0x17925e7c4e30b66 0x133a25fc56d097e) (w 0x15962f183130aca 0x159418c84c70ae9 0x17742da85e1097e 0x12fe2b489d3179e))))) (q (q (q (q (w 0xf74566831309a1 0x11542db859b0ba6 0x15a425f84e50a7e 0x21dc18784d08627) (w 0x16cc29285671332 0x139429f84550626 0x2f32189c569097e 0xe6427286b3115a)) (q (w 0x15a416082c30a82 0x2bec2e28084897f 0xe6415e885f115a 0x2162b482c10586) (w 0x1fd42e28a5f0ff1 0x16dc19884590732 0x139c189832d09c6 0xb041618085001a))) (q (q (w 0x2e1458040858ad2 0x15bc2d98a48898f 0x21417a82490ad2 0x153c3ad44d1897e) (w 0xf9c42244d189a2 0x16e0f7805a8acb 0x7a410a80670f95 0x7be40687a30dbe)) (q (w 0x159e2e385c50f3d 0xa4431f862f03de 0x171c40241ef836a 0x7be0f7879d0c5f) (w 0x7bc3be85c70f11 0xfc0f7c1490192 0x81c56981ee8f13 0x152c2f182090f12)))) (q (q (q (w 0x16c089856f0a9a 0xe44104817b02ee 0x16e12483190aea 0x7be06e80cf0ded) (w 0x16c2b2848f0311 0x17742d985750632 0xc4c2b482bd054a 0xbd458b8249035a)) (q (w 0x178426884bf010a 0x16e25f808505ea 0x2c00680070ead 0x5a40b286c0810b) (w 0x1cb4068879482d3 0x7bc3c042078dde 0x5540ac86d483df 0x3e005800e8627))) (q (q (w 0xc5a042c7e30109 0x3457d439185e2 0x13460da884c897f 0x10041c5891708dd) (w 0xda443e4565894e 0xd9443e45b386c2 0x1ac1d2435d86ba 0xc6237bc337074b)) (q (w 0x163449b478182f6 0x1a3c2d5885509da 0x50a3c4c82b0bee 0x8ac18447f58042) (w 0x24de0ab86f8901b 0x26661548157060d 0x1f024e9c06b1099 0x24dc3d54acd8952)))))) (q (q (q (q (q (w 0x2bee2e187ee95a7 0x20a611480631051 0x16da31cc6390d55 0x1eca5e6c4e709c6) (w 0xc62484c9090d92 0x22144ed4bcf8482 0x91c18c48858552 0x249e0d5892693b7)) (q (w 0x5125e8c1c515f1 0x280a5e9c4a502fe 0x8cc3554a03856a 0x1aae4a983328467) (w 0x83c108801b0375 0x2f560f787328037 0x6e2f686210035 0x1412310c0790289))) (q (q (w 0x11f438b4025804a 0x2f5e03581348a0b 0x2f6604481c3043d 0xeca5edc1091275) (w 0x16e25eec07106fa 0x3fc38b4bdf8a36 0x128c1ec84ce97c3 0x2ba611a8ae897c7)) (q (w 0x23725f2c061043d 0x9041ba41f983f2 0x9e413b88aa86eb 0x12ec29d8b4291bb) (w 0x193c46a886b0abe 0x17243eb4b438c9a 0x8e01181cc97cf 0x1f6a0e6c4630b11)))) (q (q (q (w 0x127c2374be98b8e 0x2f9e5f3879497d7 0x177a5f6c5910bbd 0x264c2b84bef8506) (w 0x2fc61df88329327 0x13242ed83b913c9 0x1d4a4f2c4410b1a 0xe5c1994bf385ea)) (q (w 0x11521cbc57111a6 0x125e26684cf092e 0x23ca5c0cb810f29 0xbc45f94bf58b36) (w 0x1a9e353858e97e7 0x9925fbc523176d 0xfa42664bf9817a 0xfa41424bfb82fa))) (q (q (w 0xe5e20e8396850b 0x2ff62c2840704c9 0x15c42b985431459 0x28b61f08b3c8a87) (w 0x2c7c55445438a86 0x714558829b008e 0xa0c13f85dc963f 0x9842cc81cc967b)) (q (w 0x11e0238b2097ff 0x2942590ca07164d 0x29463ff8bcb06d2 0x16ea600c5211671) (w 0x28cc2ce852d06d2 0x30161308a0a9807 0x15ca603c1b309dd 0xa6a28ec51d07ce))))) (q (q (q (q (w 0x28ea604c27904fe 0x6f410d4a3b84c6 0x303606482a09817 0x2682607c1370366) (w 0x304615e851b0486 0x972609c2ab0e1d 0xf0442446c78d8e 0x20f641e84bc9093)) (q (w 0x6000860d0209 0x2a60c880a90d8d 0xc2a082c5270ae5 0x11ca0c8c2a70462) (w 0x19fc1b886711436 0x2692118c4bd1302 0x23da153c0dd1122 0x19c4576460d866e))) (q (q (w 0x2246255870a8d8f 0x7f459448f788fa 0x18452c4c15840a 0x15261278548982f) (w 0x2c2436883bf0db9 0xf2422188149613 0x1e3260cc4bb0972 0x34c47f4c1b8b82)) (q (w 0xda422c4c1d8552 0x16ec2dc841d183f 0x1f1c54b880a9843 0x23bc3c586ec9847) (w 0x23bc48586f08f17 0x109c0f78b6091df 0x2d862df87049217 0x2ac01c801d0001)))) (q (q (q (w 0x259409b842b085a 0x1a2433f86190ce2 0x1ac09b4c2581a2 0x1c22614c0d1184f) (w 0x2c0cb4b6196c2 0xac4175819c832f 0x8ac42583090566 0x163423b8b049857)) (q (w 0x17143e54c2d8bc2 0x1fe425f45c58f8e 0x8a4033862c897f 0x135c4d385848ff3) (w 0xa6a4d3c5290a3e 0x1c0058c2f832a 0x2c862f18b209863 0x30ce23d84790cb9))) (q (q (w 0x2b9a61ac4770975 0x86a335c1b50cd6 0x13742d44c378382 0x146c2de44df89be) (w 0x16f428685608a37 0x220a25ac441096a 0x3a2e8c5d10b9a 0x1c82007c007001a)) (q (w 0x170c3d047218b7e 0x126c2a24c39902e 0x77410d449b85f6 0x30c22a2c5bd0ffe) (w 0x6646174c318d66 0xb7e2f182de985f 0x1cc204cc0550131 0xe8261dc4a90956))))))))) (q (q (q (q (q (q (q (q (w 0x7240cd45398a72 0x19c40534c3d89ae 0x17342d64c3f8d7e 0x2dfe0da8b7e9883) (w 0x310e15584430b5d 0x1c8a622c81d024d 0x148c2dc47239826 0x311e24785e09827)) (q (w 0x2c003800d0cb5 0x16145fc85869893 0x16562ca85b897f3 0x1e3a625c57f0b71) (w 0x7dc0cb4c4d8b86 0x1cc45738738832f 0x313e07f813483ef 0xbd45e24c5182a6))) (q (q (w 0x1c740358c5098a7 0x31463cf87c70e76 0x31564008b730db5 0x2dce3ce8b730d99) (w 0xe6262acc550b92 0x2f1262bc2f505e2 0x203a62cc2f505e2 0x198a62dc7a50b92)) (q (w 0x84262ec2f505e2 0x19fc2fe86bf0a72 0x7dc39945398d12 0x19fc30c86bf026a) (w 0x2ecc39e41f78d12 0x1e942e1881a9767 0x31862e1879e98bf 0x318e2e485c10f4d)))) (q (q (q (w 0x31963be85c90f0d 0x177a618c00d1861 0x9525ffc59917fe 0x1782633c1a70356) (w 0x1ac3964c69986a 0x2b243d04c6b8f26 0x2bfc2e1876c9593 0x171c2e188188edb)) (q (w 0x1e9c2df87a29033 0x11f459145bf9032 0x1b3407f86c28f47 0x31b62e187ce95ff) (w 0x1e5a5f0cbe10f29 0x166458c4afb95f6 0xbc46184c6f8356 0x92418a4c7185ea))) (q (q (w 0x31d661085de98e7 0x5643784c778b3a 0x57c59a4c7982be 0x304e15f8c12966b) (w 0x91c12682b70cc5 0x31ee0c08319062e 0x56436082471779 0x2f2c10d4c7d82ba)) (q (w 0x30c263fc1c10a46 0x624126824718ee 0x157263bca25062e 0x54c372420b8416) (w 0x6222aecb3f02b2 0x2cfe18b831504a2 0x3122640c89f1861 0xefc1f147f78fee))))) (q (q (q (q (w 0x320e5e18c499852 0x1e82642c5c90ddd 0x2d546428c830b92 0x31243e34c838966) (w 0x2492644c80b190f 0x1bbc03583bf01fe 0x249637287030dea 0x2d544928c831911)) (q (w 0x2f845454c838966 0x2d5464187bf0fb2 0x147c2b94a8b8966 0x12f419b83b90f3a) (w 0x1724339867f085a 0x2f0c61486130c1e 0x2d542f18c8501a2 0x86a641c24f0966))) (q (q (w 0x15cc2ea81dd134e 0x6a417885e30ae2 0x2f845eb45d5849e 0x314464187bf134f) (w 0xee425e86890c32 0xc6c0c482df0baa 0x12cc5aa8a8b049e 0xb7e17a82f1178a)) (q (w 0x6cc06489d31785 0x30c413e829b053a 0xc541118b1909ce 0x1e842e388128bab) (w 0x1e524e9c925190e 0x32045ff89d317d2 0x624123824d0baa 0xb7c59f8317062a)))) (q (q (q (w 0x82a16fc4b316aa 0xb6c4d984ed0a76 0x96c23b850d09a6 0x12e45e585910b0a) (w 0x235433f87cb10ca 0x171c1fa86450d1e 0x184430986150c1e 0x2bc43e2897d12e6)) (q (w 0x3443c987c90e2a 0xcdc401420b924a 0x1ac62488c905b7 0x12f2105c9250416) (w 0x2f8403583bf03ee 0x110410587bf0fb2 0xbc4638854518fe 0xb7c5b3856905ba))) (q (q (w 0xb7c5b38c770966 0x2f0c64341f78966 0x1724405420b8f92 0x82c62482df8f42) (w 0x2c82269c9250417 0x2f140d682490a82 0x314c2598b5509a6 0x7dc15b82bd0576)) (q (w 0x17842a087d889a7 0x12e425e8477077e 0x2f8409a860f0cfe 0x134c3df875300d6) (w 0xaf415d8b5518a6 0x7de25981f7056e 0x134e37a84490f99 0x157459684a703ed)))))) (q (q (q (q (q (w 0x1516116855e83ef 0x2f122eacb091069 0x16342ea818110f2 0x20522eac2f70bbe) (w 0x2d5438387dd1892 0x12cc5aa85d50966 0x15045e245d59782 0xbdc24785e10baa)) (q (w 0x18460c089da8bab 0x18442a0824911f5 0x126e17b85e30936 0x1752322c4490f49) (w 0xadc15e82bb094e 0x84a2eac1f7054a 0x1a3e2fe8619181e 0x126c1008b0918d1))) (q (q (w 0x320224dc2f70966 0x1124360481585ee 0x12ec26983c10dc2 0x16645e348fb8972) (w 0x23ec23b85df12fb 0x82412a805b102a 0xc5c0c086890936 0x209a24dc2f7062a)) (q (w 0x11dc2de85e11546 0x2c2425e84bb0882 0x1a9424d824f03c2 0x88c572868f0d12) (w 0x175418b83150302 0x126e0fb82f70966 0xc6415b82bb18f9 0xbdc24d814b062e)))) (q (q (q (w 0x1a120fbcb2d03ee 0x17243d8449b8a1e 0x12a40fb85d58f1e 0x205615c8a7883ef) (w 0x12f247dc2470f01 0x1b5c00749d39612 0x1b940b786c2801f 0xbd447d416982d2)) (q (w 0x7de25581f69517 0x1cde39b86110d89 0x2a8e5de86110d81 0x1efa322c6450ddd) (w 0x129c5c04b21894e 0x1c2461487429787 0x1d1c3c88c2497af 0x2f5c2e1872d0dde))) (q (q (w 0x4da5f0c6890c32 0x2efc068861115ca 0x18645f08c3b0dea 0x1b825f0c1170d12) (w 0x31045bd4be998f6 0x184c3b6882b0c22 0x1cdc5f48aa31852 0x12e425e82a50782)) (q (w 0xadc15e8bc317c2 0x2a8e2e187928c23 0x12a43088bc38f9e 0x12cc2538b548c23) (w 0x129c4d3873297c3 0x14143ef49a79642 0x12a44d34505894e 0x12e43448619134f))))) (q (q (q (q (w 0x30a43774be98a0a 0x18645eb85c30e5a 0x2bc44b24bd78d12 0x30ec2548c0f8dea) (w 0x2fa4344861917ae 0x170c3884c2597c2 0x3106631881108fa 0x1c5638a847d0f9d)) (q (w 0x3094620cc410971 0x184615e8be10c22 0x5940b787370e15 0x52c18c8c7d0dce) (w 0x4da308c2b70c22 0x9f4618473780c6 0x2d2c46882491822 0x129c3994c1193be))) (q (q (w 0x29dc37a47338d1e 0x2b943998bd71876 0x88c25486890c32 0xf0425386d294ef) (w 0x170c36646d39642 0x2a8c61dc3c117af 0x12f45bd83170302 0xc5c0c0814b17c2)) (q (w 0x304425387d89547 0x12f425d84b50882 0x88c39986d30d4a 0x6cc5cf44b595ca) (w 0x3442e3884d0f96 0x30c461d86f50f26 0x12f45848b7b0492 0x22ba399c22311a2)))) (q (q (q (w 0x2d94608850d1612 0x1a943998441088a 0x109c11184b30d1e 0x1cc42228b108d4b) (w 0x12d435286e70d8a 0x60453b8ae51546 0x184418a83170296 0x11f438f44b58952)) (q (w 0x249438a8c49102e 0x171c38246a58972 0x11042228a350dde 0x23dc59147058d4a) (w 0x1cce3a187310e7a 0x2d5422287051779 0x1c1625984270d4a 0x14145908b231871))) (q (q (w 0x1c1625487330e0a 0x1864347806b181d 0x269c25482231682 0x91c38286890c32) (w 0x52c25a8b3f0312 0x12cc3088317062a 0x11045a58be0896b 0x12f42548b088c23)) (q (w 0x2b9434787288e0b 0x12a4347c5fd0412 0x78430887050d12 0x52c111824d049e) (w 0x12d415d8317062a 0x1c2422287de896b 0x1ca606887368c23 0x1ac37a80d11641))))))) (q (q (q (q (q (q (w 0xdfa457c1350266 0xcbc20a80090166 0x10cc22c80ef1842 0x27744ef85b90a42) (w 0x9e4143829d1342 0x2d5c38a84b886ff 0x12f451c86a48e2b 0x1c0a352c5e317d2)) (q (w 0x2c8a3d1c6e50f46 0x1e8c22287d90a0a 0x164c39045058c22 0xf8425d833308fa) (w 0x14142b88a070772 0x178c25387150c22 0x2344352844113be 0xf86259831b0312))) (q (q (w 0x1d0c39988f71325 0x1bba1f0c5e307c2 0x303c61486e501fe 0x18644d38b41115e) (w 0x7f417983e10d12 0xdfc61884b5040a 0x12d4259820911a2 0x1e9c23e871086ff)) (q (w 0x3bc05b85891032 0x2f845f484b9084e 0xa1c14e89dd184a 0x9e625a82ef04f2) (w 0xbcc6128be11881 0xdfc13c83e1978a 0xf8213cc4a9096a 0x12d413c82b7057a)))) (q (q (q (w 0xbcc0ac8bbc84f3 0x9e42ae82ef16be 0x93c0824279896a 0x9340c08b1a820b) (w 0x1c141dc810486ff 0x308a082c5e3097a 0x11641b888d318c6 0x178c25984a708e6)) (q (w 0x2c6c20f85810246 0x7740eb8b4b0b72 0x3f406482a1053a 0x2b9415d88af026e) (w 0x2ecc34743e186fe 0x1a2430c83e10a92 0xaec0d285e3020a 0x41613c837f096a))) (q (q (w 0x129c239866116ad 0xfca1f0cb0910e2 0x16041f08615026e 0xa6c091811d0192) (w 0x7742938b1b0542 0x11044ef8b4b03c2 0x2b9425a82bb020a 0x11ca082c27906fe)) (q (w 0x19cc21583f50d32 0x1b4c06481370c26 0x4740c082a115ca 0xc6c0ee851f0a52) (w 0x6a42f1824f0ae6 0xee425a82790576 0x2f8425c8477097a 0x60418d43e1820a))))) (q (q (q (q (w 0xf8438243f3849a 0x2f8413c82bb07e6 0xb6410a4105820a 0x32410382a10366) (w 0x17f430c8137026a 0xfcc57281050d12 0x2d0425382790576 0x6940d382ff0952)) (q (w 0x209a082c4b504f2 0x12e425d84d3077e 0x5745cd43e18966 0x1b140ac86c082bb) (w 0x15741f9815d82ba 0x41613c82bb020a 0x41213cc2bb10e5 0x302410d41058956))) (q (q (w 0x11f662687b688e7 0x31a25ac1cf0375 0x4ae092812b084a 0x4160fb810508f9) (w 0x31820fbcacb0d65 0x318c408442598c6 0x2c2441e4505884a 0xbdc52d451f95ca)) (q (w 0x15c635988ac8a93 0x2fb448282f118ae 0x312440945938b22 0x16e622281590f96) (w 0x2f2c3ff8369168d 0x14ac22c46618bca 0x14ae5e587ff1512 0x2fb422c8c571511)))) (q (q (q (w 0x2f2c3ff8c2106d2 0x31243d044598b22 0x11642dc85c70f26 0x56425985050ad2) (w 0x15a615e8445084e 0xc0408286610a09 0x15a65e38569057a 0x11140ac87770415)) (q (w 0x2f12105c301020a 0x155c2dccc5918e6 0x82410589a104c2 0x141418081050bca) (w 0x24ac23b88308cc3 0x29242a0858d0bc2 0x111462d8c59178a 0xa9415b820b0aae))) (q (q (w 0x15a40ac82090cc2 0x141418081050bca 0x80462381888cc3 0x1a3e18b8315048e) (w 0x1abc30c867112e1 0x177c2c6892b0d6e 0x143c38d469981a2 0x20ac4b285af15e6)) (q (w 0x12e434486810c32 0xa9434c8477091e 0x316c62c8bc50d1e 0x301422281590966) (w 0x1984491855109ae 0xc0408285050bca 0x2baa2b4cbc70ad2 0x101c077466180d6)))))) (q (q (q (q (q (w 0x26b414e858b037e 0x172440046a58576 0x232419b86d38f3a 0x1c162a58bc100d6) (w 0x824382820b0aad 0x4142f2844502b2 0x2ebc2f0420b8602 0x9342c08189091e)) (q (w 0x69418b83151632 0x151c4de84b88e0b 0x3f4338887b0cfe 0xfd426c895d0856) (w 0x175c1fc8a808e2b 0x1c1417b87150b0a 0x135c35282630a56 0x12cc10585510a9a))) (q (q (w 0x344222842702b2 0x17942b482bb034a 0x2f1c2828301020a 0xccc2d88a3c8417) (w 0x139c5ac8a65133a 0x136c197896a8ad3 0xbcc0c485690b46 0x1acc1248945062a)) (q (w 0x2e0452f840109ce 0x135c25989a104c2 0xac48745698eee 0xf822d1c2a1087e) (w 0x3f423b81331076 0x13f42c546a588d6 0x312a390cb450e2b 0x13dc43e473389e6)))) (q (q (q (w 0x140421f44f79696 0x141a3d1c2a10a03 0x13dc2d88299086a 0x1004390873314be) (w 0x141e38a829a89ef 0x12722d8c6a508e9 0x110428f8181083a 0x13ec35546a58966)) (q (w 0x25ac352887d067e 0x25142d8837b009a 0x141c13086b31552 0x23343d180c909ee) (w 0x155c5c084010cf6 0xc0408282090bca 0x4cc0358af08d4b 0x108c4b546ab826e))) (q (q (w 0x1a92211c857065e 0x4140ac820b0ad2 0x11822b4c2090602 0x229c19f804d120e) (w 0x19ec2b2843f0876 0x162426b8263052e 0x100446684230b0a 0x12cc2b482bd1702)) (q (w 0x108e1058301020a 0x48c23784011701 0xc6c18a82ff023a 0xaec0d281a7049e) (w 0x15a61058b808247 0x1ac57283f315e1 0x1a2430c81370266 0x134237847707c2))))) (q (q (q (q (w 0x32427b85b11552 0x155c33d87a30a0e 0x100415d82090bca 0x48c2b48301020a) (w 0x56418081050846 0x91c04d41238416 0x20740208045006a 0x47c08a8b750312)) (q (w 0x2464200891108d6 0x2d645328b471696 0x2aac359894504c6 0x17945568401119a) (w 0x21f41d4846a806b 0xea62008a890ec6 0xea44dd82bd0069 0x10042f2876f09ae))) (q (q (w 0x9340c440358966 0x69c17f8317062a 0x48452e42ff834a 0x1004488846b023e) (w 0x26ec5ac82ff1232 0x17943b784d70752 0x47e15d8401119a 0xd2090c3f91551)) (q (w 0x12cc0918b81023e 0xd61058301020a 0x10f208fc4ff087d 0xd0452985830a62) (w 0x4b2091c4e912fe 0x24c202cc2f300b2 0x13f426b42ff8302 0x38c075819a8753)))) (q (q (q (w 0xe2c1bd896087e7 0x13fe27c85e48847 0x229a298c06b152d 0x2b1a2b4ca290392) (w 0xae35d8a290056 0x16fa352c1a7186d 0xefc41e4035806a 0x1efc390c06b0e2b)) (q (w 0x41451f47338fb2 0x31ca408c2090602 0x2aac5f3481985ea 0x30142dc8297104f) (w 0xc0408285e5162a 0x15d442c8b269063 0x198c29785410492 0x16c62e87fb0fba))) (q (q (w 0x15046168a488a5f 0x16e45e28c59054a 0x30142a588310a5e 0xc0408285e5162a) (w 0x664211896a8a5f 0x3ac07184011556 0x19fc25c847717ce 0x16e606486ab0c1e)) (q (w 0x16e45f384010b45 0xaec127831505ee 0x2c542a6854b0a5e 0x93e18081050bca) (w 0x142e00580070a15 0x82c01a824f178d 0x16c62d424f82b2 0x93e01a824f0892)))))))) (q (q (q (q (q (q (q (w 0x13e422c84f70541 0x2aa227bcbcb0a46 0x141c2d8846f009a 0x11dc07580c90802) (w 0x1aac307867f0972 0x324399851f0a92 0x4142f284f70ede 0x1d4a283c4b30602)) (q (w 0x1e8a297cbf30d1e 0x9842f2852f0802 0x141c15081c1053a 0x141e18081050966) (w 0x2b7448f835d0135 0x91c02b804d0092 0x16c421184390b12 0x138427d83f30732))) (q (q (w 0x1dbc2f28aab0802 0xefc5e040578192 0x1ccc02b851e8847 0x4143b780c9052e) (w 0xaec15e82b70602 0x12d410840578a0e 0x17c42fe862b042a 0x14c425e83730d12)) (q (w 0x3340f4806b077e 0x1e543eb87bf0196 0x1d443dc87d90e66 0x282423040cd82b2) (w 0x10ec21f835f09f6 0x33410ac40103d3 0x1dbc28382bd00ae 0x564259828b09d2)))) (q (q (q (w 0x4142f2824f0416 0x1a3a02bc0350602 0x136c09040cd85ea 0x164406686b30e0a) (w 0x10045558a5f119a 0x4865418b18819b 0x30145f380eb0199 0x414259881109ae)) (q (w 0x8242ab40cd8602 0xa5c26b882686bf 0xd4127820b019a 0x272c21f40cd80ae) (w 0x28242c8824f8876 0x135c5f38a5f0802 0x11862c889b486e7 0x41410584b306e5))) (q (q (w 0x33402b80350602 0x1e8458586cc80af 0x93a066c7a50f3a 0xdce504820b8802) (w 0x316a25ac2bd18b5 0x112425a84410ffe 0xd65e3803500ae 0x4a202bcbc9097d)) (q (w 0x13dc2f241298302 0xd459644b5857a 0x1bbc2e18708806b 0xa421a894a897f) (w 0x141e1008254886b 0x143c1e4822d0ac1 0x26845c1821a8a3f 0x1bbc2e487008a5f))))) (q (q (q (q (w 0x22da01ac0350b73 0x1a12331cc550886 0x216c1084685845a 0x1c161be8c2e8d1f) (w 0x1e4a399cb5b0fad 0x288a3a8c79516e6 0x1b456047539726 0x30bc0e48ad68f47)) (q (w 0x1efe07280728f73 0x1592066c0cd0ddd 0x1f662008113119a 0x1140488a6f114d) (w 0x140e58a408fbb 0x1fec56881468ff7 0x19c3e6481181d2 0x172c21248278dc2))) (q (q (w 0x20c62538996884b 0x242a41dc2091211 0x152c28e483d8516 0x215e2528bfa8a3b) (w 0x1e8a42dc17517b5 0x154c58f47a38956 0x11e2f1804690e7 0x233a43dcc7d18f1)) (q (w 0x124448648af970a 0x20a60ad88288923 0x20422a1c1ad0a85 0x5dc3514811895e) (w 0x21462528850916f 0xe5a248c5970921 0x92c2a14397970a 0x48e25681228a87)))) (q (q (q (w 0x1b32467c3c10741 0x126a47bc7a114ae 0x1e943668907845a 0x2122484c7a10f3a) (w 0x1d463a887930d7e 0x21261788c6716f9 0x1b6c40589071001 0x241e48485c918b6)) (q (w 0xd45aa817b0296 0x19c467490b8966 0x308a467c6cd0f26 0x172436d87c700ce) (w 0xfd40288371119e 0x19c45f3842b185e 0x39425e867f0d7e 0x2c24064813b0272))) (q (q (w 0x242c0e0876f0542 0x52c10481a503d6 0xc04082817b02ee 0xd449e84b316aa) (w 0xcd41b74051978e 0x14341d180330383 0x19c00181130e1a 0x1e843c987b90d0a)) (q (w 0xfc449e879b0d9a 0x12f433f86bf0966 0x70438640339612 0x14341d1802d0226) (w 0x1a1403380950f72 0x1b6c40587c70446 0x2f142e48315035a 0x180c35f803318b2)))))) (q (q (q (q (q (w 0xfc425e86890cfe 0x144485876f1612 0x4140bd814b127a 0x116c2828bc70602) (w 0xb6259803516aa 0x202c3808b0b1001 0xce62d85c90db6 0x1462598b551212)) (q (w 0x1b343d0822d11ed 0x1b6c2a2880a812b 0x177429d80950b92 0x235462d88350b1a) (w 0x1dbc58484bd0d06 0xb4152830f00a2 0xc04082817b0296 0x12cc01a8b550a0a))) (q (q (w 0x1463a886cc805b 0x1b6c3e383c10cc5 0x1442e48c5b17ce 0x5ec0a587771246) (w 0xd45aa8301020a 0x212401640518966 0x5ec282820900a2 0x135c295402d806a)) (q (w 0x13dc0e0c45900a3 0x1794259802d057a 0xc040828505178e 0x25429a88ce805b) (w 0x188c31440958f3e 0xce40dd81e7063e 0xe8c10982110702 0x145c52b80670742)))) (q (q (q (w 0x202c3e38685045a 0x2f9c04a85c90db6 0x19fc2fe86bf18b6 0x1dbc58484bd0d12) (w 0x414145890709d2 0x93441f40958602 0x79e15b83908377 0x2b0a18fc98f02d1)) (q (w 0xbdc18c825503fe 0x25418f82bb02d2 0x141401684b316aa 0x2f1204ac209006a) (w 0x79c04a88c304f2 0x2f1204ac505005a 0xd404a8a8b0376 0x256282802d03ce))) (q (q (w 0x16c18d84f714a1 0x17940168095057a 0xc0408284b3178e 0x135c1b9402d8a0a) (w 0x2f1c259803501d2 0x14140168301020a 0x12cc01a80e9042a 0xc040828bc70bca)) (q (w 0x179204ac505005a 0x214c589843f0756 0x1400480b9017a 0x3a415e829d04ce) (w 0x7fe0bd805b1092 0x7fc2f284f708c1 0x25415e805b0542 0xc0408284b30412))))) (q (q (q (q (w 0xd401680e90a0a 0x2b4415d8a14812b 0x7fe07481471022 0x6ec12783310019) (w 0x15a43ee80bb1516 0x1140f381ff1456 0x7fe0748143028e 0x11450a8bb1114d)) (q (w 0x8560748143028e 0x114453840113f5 0x51e0748143028e 0x51c20281e90ff5) (w 0xaec07481ff0bca 0x25410a82bd042a 0x41401a8505005a 0xb618082090966))) (q (q (w 0x171c3cb403595f6 0x17243f340958fd6 0x5fc0f4c797020b 0xcdc3c941ff805a) (w 0x2f5c37142678f3a 0xcc60ff8b2c863f 0x7a219cc02d0129 0x2bfc4b94373805a)) (q (w 0x98c597438193d2 0xe462c5846f08d6 0x25cc1c0806315fd 0x2cc15143a1888e) (w 0x135c27e819b0172 0x11ac1c88b75009a 0x16e41d083f508de 0x17945f38c5b090a)))) (q (q (q (w 0x2f1c1b98185030e 0x14140ff814b0662 0xd425a81c083ff 0xd60ff82bd0672) (w 0x25ca0e0c87115cd 0x291c23883f501fa 0xe3459685b917ce 0x176c5f682050a8e)) (q (w 0x1ffc2c88441098a 0x52c5e3850500b6 0xd40bf81ff057a 0x7fe42d8756806b) (w 0xcc626789cf08b9 0x23e219cc94107de 0x2d243ca43a181ca 0xfc624083dc8747))) (q (q (w 0x1b9a22cc1550d85 0x53422c414f829e 0x111c3804459829e 0x288419944818fae) (w 0x155c2b589411512 0xce225ac20909ae 0x12d43b781bb1442 0x17940d4802d03d2)) (q (w 0xce65e38505006a 0x7a45e2848510f1 0x141401681e70672 0x12142664339806a) (w 0x13de2428888896b 0x1acc3b28485142d 0x9e458a808509ee 0x17940f383391186))))))) (q (q (q (q (q (q (w 0x2f1c01a802d0a0a 0x1e542218796806b 0x153c49984c68673 0x131e13c875b0486) (w 0x13de3f784430fbd 0x1b0228bc14d0e31 0x302a2a2c4490792 0xaec3524569834e)) (q (w 0x188e200846a8c07 0x2a62331c5c90db5 0x1d8c4dd46a5856e 0x15a23a8c4010722) (w 0x12141c845698576 0x3a40bf820a8ec7 0x21da105c4d71412 0x177c14b81ad0676))) (q (q (w 0x1d8a3cac5871632 0x61426b87638802 0xd4016820b03d2 0x82e2828bc70eb6) (w 0xc5c17b876303d1 0x1d6c01a802d042a 0x133210ac4d70a0a 0x15ac1e8844f10ee)) (q (w 0x1e523cdca0909ce 0xaec0f4879b18a6 0xb426b8557042a 0x2f1c2f2875b006a) (w 0x856282820b03ce 0x53c38581610d89 0xfd4478414f88b2 0x3942158219185e)))) (q (q (q (w 0xa8406481390276 0x19fc11e81bd0ce2 0x2c2425e8be7178a 0x2d540f4817b0296) (w 0x155449e8b5d02fe 0x85426b8c050bca 0x2e5209cc505178e 0xc6c10b81450226)) (q (w 0x2f1c2f2893d0272 0xcc0664139842a 0xa940bf817b03d2 0x224c5e240338272) (w 0x4e415b82bb0066 0x1a62019c2150a0a 0x3360a582a5061e 0x4e619b83bf12f1))) (q (q (w 0x1f9a10bc7970f26 0x85c2e487c70272 0x85e06885b88273 0x2f9c59686d30272) (w 0x1e9222cc2df0296 0x2d5422c46998672 0x17c5bb821888b3 0x8f40de80fd00c2)) (q (w 0xfd45e2895d0702 0x334068839116ba 0x2f9c59685b9090a 0x1414602814b18b6) (w 0x116426b8187030a 0xcc5e385e50aaa 0x17242404033842a 0xcc02fc3a318b6))))) (q (q (q (q (w 0x224c5a78bc48067 0xcc0f38215019b 0x5ec1c840338a0a 0x12e458484770302) (w 0x21ac0f4814b097a 0x143c2c685a90d6a 0x316c369840114be 0x17942aa803309ae)) (q (w 0xe0616f8215178e 0xe04066c1e70199 0x1aca1c0c505042a 0x16cc1b18afd03ca) (w 0xa5c14c834b16ba 0x20c443e88cd0876 0x298c60284011556 0x135c5e385e50aaa))) (q (q (w 0x110428282150066 0x1d8c5e341e58702 0x5fc282803309ae 0x85406681e5030a) (w 0xdcc3ad40338a0a 0x79c4618bc4819b 0xcc282820b04f2 0x10fa019c03316c6)) (q (w 0x11ac27d804d07e6 0x1004242876308de 0xd45e385e503cb 0xcc0bf81850eb6) (w 0x276a105c0cd0a0a 0x1404520421585ea 0x7940748147080a 0x82c3ad80350bca)))) (q (q (q (w 0x14145e380cd0066 0xc6426a85e0806b 0xd424c82f7099a 0x2da428280cd0416) (w 0x38c45240338066 0x51e15a882c806b 0x79663c8b350e5d 0x1b3a0e5c1db0395)) (q (w 0x5c437541db82de 0x1e3c0b886ee8417 0xd2e26b858a84f3 0x228a1c0c17514e9) (w 0xeba1c8c5cf0b9a 0x11c421b884507aa 0xe8e038837d1756 0x20b434282b50d81))) (q (q (w 0xad441443d58a1e 0xf5437f86d90e72 0x1016307813687ab 0x8ac1df806b0b4e) (w 0x11641d186f488b3 0x20b415a86fd0dce 0xe8c3e245018192 0x14043f8873908b2)) (q (w 0x18c20243d587aa 0x8ac2a286c10b4e 0x1bf41d144058892 0x1b9c202845909a6) (w 0x12e42078652880b 0x192433f88391856 0x183c1e283c71056 0xf1e09989890c26)))))) (q (q (q (q (q (w 0x20b422cc2b50b71 0x2d542ea86d30a03 0x1d6c259803301d2 0x1ea457b87148a8b) (w 0x112434286cf0746 0x1ebc378872f0a1e 0x10121d1c0c90f5a 0xe8c1ea80c90892)) (q (w 0x1414019854501de 0xe8e06480090eb6 0x11dc24789fd0d85 0x1b34368837d08e2) (w 0xfd423b89aa87ab 0x212a202c47508e2 0x232c18445458ca2 0x194446a88210f5e))) (q (q (w 0x11dc25d86890d06 0x1b245848ad508e2 0x52403680810092 0x246c2b045a78066) (w 0x12e44ff8be68b53 0xfd423b83351222 0x2eac23883af178e 0xf545e0837d00e2)) (q (w 0x1a142d483b9077e 0xaa1eac50f0456 0x2f9c21d843d0802 0x1d6c1ea84410886) (w 0x123c46588a28057 0x14c43e243d588ee 0xf54238837106fa 0x1004317443d8456)))) (q (q (q (w 0x11042218be70876 0xac3ce8739087a 0xcc1d185a70baa 0x1b02015c75b0a0a) (w 0x5cc0b881e51276 0x76e0ed86f08747 0x79421ec14b1276 0xcc015814b0746)) (q (w 0xe8e01985d48057 0x6560cc8195053d 0x1baa280c5010eb5 0x110c2248be7006a) (w 0x2f9a01ac5010882 0xf54220844314c6 0x171c402840708de 0x141401a879d0cae))) (q (q (w 0x1d6c1d1822b0056 0x2ccc2478a30806b 0x1bac53a870b14ea 0x52c0b5815f02e2) (w 0x141401583a3006a 0x1c4c0b286f08057 0xf1c37240358212 0x1bec37486f30dce)) (q (w 0xe8e064882d056a 0x26a1e3c6631211 0xa840e5c98d0396 0xa941dc83a3078e) (w 0x143c41686850b52 0x44c020822b01fa 0x1d6c2ea8045021e 0x106369802b0066))))) (q (q (q (q (w 0x1041d1c4490b71 0x110c21d8be68083 0x2cc37543c78882 0x140608886ea87ab) (w 0x2e405d834b178d 0x4340ca434b822a 0xad41ea85010696 0x1d6c369882d054a)) (q (w 0x44443488a6832b 0x1d242e386588697 0xf541e380bb0802 0x654221844917ce) (w 0xcc01585d50082 0x65608486e48083 0x6560ca810f0e15 0xf1e08581110cbd))) (q (q (w 0xf1c323810d0e15 0x5ac0af8171032a 0xcc01585d50082 0x14cc592402b85be) (w 0x1a2c0db822f09da 0xacc15885ed0c52 0x16bc2f385eb0be6 0xc743b884df1072)) (q (w 0x1a0434688d51056 0x106287867f0d06 0x11dc238837d1781 0x43625e84b9077e) (w 0x20ac28784590b5d 0x1754369810d0d02 0x1622086c0330746 0x155409c419587fa)))) (q (q (q (w 0x10421184bc845f 0x8bc59680db01ae 0x8be10484b30aaa 0x2f14020823913a5) (w 0x4e460280db01ae 0xa2c26b8b2d178e 0x17a40de82090966 0x2f9c11789e70442)) (q (w 0x3242d840418516 0x2cb45e3840101ea 0x44c02685e50aaa 0x10206bc10d0056) (w 0x44c06b8be70886 0xdc00480330baa 0x4340258045009a 0x10636985050056))) (q (q (w 0x12e3a485c90cf9 0x30bc0cf81a30599 0x36e51d8bc681af 0x10402580f589ae) (w 0x436247846e8083 0x1b9209cc20b0e99 0xd4084816b02e2 0x29d4312804a806b)) (q (w 0xd408881388347 0x1040f2814b0346 0xae16f802b0066 0x316a020c27b0259) (w 0xee42ba402b8056 0x68e35d8ac6825b 0x10b2105c27d151d 0xcdc1f381cb181a)))))))))) (q (q (q (q (q (w 0x20ac2d682a518aa 0x19fc34086bf0ce2 0x1b4c3ad84430972 0x1aac224895e8397) (w 0x214c0648b2d0b72 0x2f040e58be70aca 0x1634024804306fa 0x11dc2478add0332)) (q (w 0x233423a858b0b0a 0x1d6c26b846f0716 0x94c5c2404381ea 0x2b741ed81a9035a) (w 0x2f042a68aa1075a 0x19c42148335066e 0x11dc24584b90cfe 0xc41b741cb88e2))) (q (q (w 0x13642ed40318a52 0x2f1416689a10a82 0x21c462a845b0062 0x8c421483b90cea) (w 0x1c345e0834f066e 0x3014259837d06f6 0x72c23288890eb6 0x1b4c1fa840117ce)) (q (w 0x254c282802b0066 0x67c5e2403189ae 0x110c018819f8342 0x3d4021840117ce) (w 0x2f1c2828c050056 0xc60158b6309ae 0x99a021c8f30759 0xd2a0d0cb870b86)))) (q (q (q (w 0x162a0e5c4270226 0x11aa05dc0b90176 0x10a425c83f508ee 0x184c30786730cfe) (w 0x44c596806b026a 0xcdc02580fd009a 0xac2a686d31782 0x2f9c2f284430062)) (q (w 0x4cc596422f8eb6 0xe8c25c86890c32 0x11dc24589170192 0x134087846b0ea2) (w 0x2aac0e588cd0332 0x2ec07e822f0802 0x2d8c0188bc709ae 0x5c436040318056))) (q (q (w 0x10f449d81cb82e6 0x52c53a81390296 0x42c0b5865e8273 0x22d409c80350e9a) (w 0xcc01881e50296 0x15341ed8bdc8063 0x241417e85de806b 0x8be1bb84548273)) (q (w 0x70c044855511d1 0x8e60ab86f48463 0x2aca129c1131321 0x652045c5550116) (w 0xff434341958b2e 0x11aa133c3cb07a2 0x13942b6427b86f6 0x38c201431d89c6))))) (q (q (w 0x2a140cd8aba8697 0x25aa1a7c34113aa 0x8d44fc427b84f6 0xe8e41e8bd486df) (w 0xf5c1e5849107a1 0xf5623283ae878f 0x1ca0b3c1670d81 0xffc4b5407381ce)) (w 0x5b43614403865e 0x59c372442382c6 0x135c46b819a82cf 0x87b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(12,6775144348107096136484854834585618),(13,411078048925814595148352666896638757109794),(17,1049465169229701263),(18,71939609680763667063554191),(21,74962256289212361784475745),(22,106115153797167),(24,74961887318280646809296993),(25,136354341593271),(26,1085489569879695499),(29,100957481266335730660638790),(32,66497856869826268782346380),(33,596759038434535576228230414534),(35,8228076619823022727334),(37,9799024774),(40,626472924476827000661884731561),(43,133052987965608),(44,66498041301226114029617291),(45,139104932995265),(46,544755278406032920444406988938),(47,16644751449),(57,8191322730618527293575),(58,8781442908838572466311),(61,932332544577454225),(63,788217355763310608),(66,1008905284121591904),(69,7637740263871517638790),(70,4827763193918320733557128191672454),(74,16242180192),(76,62870046285209169762017416),(83,465561775529117575319551556915063255744546),(84,282270278373146871828672757766),(87,549711876184927797274760921228),(93,133605830647955),(102,123158255820974),(107,9150449852303505703046),(109,15168102547),(118,67103352950441142543171730),(120,117659959279767),(122,15436538003),(130,15033172027),(134,1139532765609566362),(143,69823841904471627846181014),(144,1139544862250991793),(145,5030639293109037827459080837816470),(148,66498041368780108440174737),(149,56826155070416369027793036),(150,1085497268139065425),(156,9335151500565276950684),(163,299615645461891771488432029721),(167,86871888756769),(174,86871083065377),(179,702640711069343768),(180,85771571437601),(200,11806208971389213605905),(201,194621209395299),(202,1139544310817661106),(203,1026919682966642856),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,98965845524614),(208,1135033563759697991),(209,73148498539319109830754438),(216,1982691),(219,10846928735012546469894),(220,10847144907794660253702),(221,869295344739156113),(224,15680196381248863199246),(229,79171347292193),(230,1099011914708263090),(237,864770299802419233),(242,105563720261665),(243,1139516820879220896),(244,1835104),(245,11678351531),(246,11544125578),(247,117659958239255),(248,16616688737389691836617105506075492358),(251,6789212565475876470904),(252,76171108137182769896980622),(255,554664238849610735929219137632),(259,117658347847703),(261,139102986346675),(266,1139516820207960209),(267,5838725143),(269,1089972277175812262),(274,122105197422654854925770786),(279,9187505493132019622091),(280,932345739924816007),(281,112736502093620529255030818),(284,927784408554151967),(295,74961665957369359715942550),(297,999912927401263243),(299,1080969475564880016),(300,864792845495992497),(302,11289920815357093109778),(303,828762948898177171),(306,100067639189650),(307,73450656270314461604733078),(316,105559626301473),(317,999920077649854603),(322,8892344075504718160017),(339,26296202859679909463449626),(343,11806208973589042167833),(355,136352328261814),(357,136351858475181),(365,8855473044873370263623),(367,1966192),(370,1134992872366907451),(371,7084252354570109820987),(380,1139544860908757149),(383,106114483200145),(393,1008885483583037465),(398,132507124932816),(399,16912613392),(401,16040878255),(403,14794739153262386675778),(408,74961702850856957110714528),(412,1008923972396064826),(413,1013428127551529110),(417,8191327264457945694343),(418,8781695141206782566535),(420,122608969900166),(421,69521425950597086450966662),(423,69823657410009292784877702),(430,133605092892873),(431,1080995317645164591),(439,34155991687204313848086545),(441,123158255820847),(442,869298093920854161),(447,1121502421430018193),(448,67102135213101559642742929),(451,124523344331401877609070604),(453,122059885224090),(455,111611974123661),(456,37783248837967956473675808),(459,8892402621749917253808),(460,124806650757288),(464,932345738918355079),(465,963870386419064855),(466,12322780866295170981919),(468,16040878247),(471,936862535504150670),(472,1085495067505451184),(483,9335147001365910921423),(487,1026937277300465809),(488,1026944424327389391),(490,8154411254464099434638),(494,1085492869623087313),(495,1026944424327389329),(496,106394622792125094088638496),(497,1292586425275514912),(502,8265082710607321956496),(504,1085492869623161041),(505,1022435325195247754),(508,120960373612683),(513,1094496770007408846),(514,549706433878633453079281008662),(523,8412715211641354518682),(529,702640711069343769),(530,125),(538,119310837670039),(542,8375758671996754477194),(550,9335174031210213744855),(554,1121521666642092236),(556,8120705081),(559,7121262966551994310710),(560,76473745663680668939780263),(569,1089975026022015142),(574,16913006656),(575,307039356319737415769300418588),(576,117655865213017),(584,9335147007962980720844),(585,564568668182836511250916311197),(587,75264044999740253589995677),(589,299615645461932316529529192465),(602,1139534415682732192),(607,2064408),(611,8892199938872944361518),(616,255032272593907155633241767950),(617,1117005963795832910),(618,15906513073),(619,1884387),(620,136355885244595),(621,136355885326525),(623,206716307021912),(629,1544791853705740358),(635,9298167937122211668057),(639,128108608602279),(641,4827785482278861670450123736801302),(642,252),(643,8855504605810728960144),(645,1026919682631073959),(651,8264843959342521901081),(652,2271889873848535090615370251567138),(653,1121528813870317752),(654,1085494517279621265),(655,111225640025575111036100625),(661,626472924476808986263375249577),(662,1080992019110232232),(663,73148498417721920294600872),(668,106691651544554202632413198),(670,2515288693821595256373964144181282),(673,9187564047073665196177),(674,15975389310328250949664),(675,131957301805228),(676,1139516820946133137),(685,34156139369260888915304480),(686,86871888371745),(690,1094500068206264470),(691,115),(692,1089977224978096297),(693,9335079445721628926112),(696,626472924476817994559859818664),(700,819690869933482001),(702,1819518576525467666),(704,16443400371),(711,13724936101522781667380),(713,76473745663674071198998696),(714,1121529913448792245),(719,1135043461982863540),(720,9335169527061367193780),(721,569519521387309359251695526038),(724,34155991763778153507848224),(729,133606300901577),(732,24),(735,2064626),(738,16242032718),(744,37783396393906147640672288),(746,1572928),(759,2312442300355490579888528234397714),(760,14942159955973048975366),(762,15089887040847405711394),(763,3449143),(764,3023169),(765,3514655),(766,3547439),(768,3318025),(769,1089998116370178217),(771,3449113),(772,3514649),(773,3547417),(774,108202661326189092844003375),(775,3383583),(776,1135024762163830873),(779,9150593972441799458873),(780,3547423),(781,14499591230488700059682),(782,14794739135668052885538),(783,11142297321521979711530),(784,8191142586633432547473),(785,1094496770007425226),(786,8191142586633432547467),(787,1949911),(790,19647258394225192691040270),(793,1544801200426909752),(795,1121528814205788361),(796,3055923),(797,3383607),(798,29319845686869884500394006),(801,3547447),(802,136345952133178),(808,3547457),(809,14942313105852063088706),(810,2028448957264014187361744988487686),(811,1035908187906162790),(813,1080944184179867760),(814,15052993570294320398402),(815,702641815480746012),(816,255042247670909137507758366745),(817,9664159760),(818,34156139369251542462447686),(820,24181431311140196295327758),(821,255041945181199821217651351566),(822,3187027),(824,3383639),(825,3449175),(827,3514711),(829,8523395679382683443335),(839,14508844018487257410519054),(840,3481959),(842,15532703509395867631641),(843,123153423212631),(844,1117015867252219962),(846,36574175493949131160223792),(847,96723400612527874823880736),(848,282280555201983913344918634514),(849,87971601817742),(850,869295345544462493),(851,14757953769650516557876),(852,9335079444071958773914),(854,101716839293074),(856,5821648315285725622554399351242777),(857,1026919683100868776),(860,11806208973589243494429),(862,29319845686888028388589600),(863,3383631),(867,15237406969485557424159),(873,1884262),(885,80273610948632),(891,100949106358957323512569887),(898,7637866378407462453382),(902,76473524235187892396441739),(909,1035914786183626779),(912,279803768576604364068803043350),(913,9150404801458388541468),(915,4464634531228745654297),(916,86441406047601588206510097),(921,123159664476249),(923,10551749296938616537105),(930,819735405792378934),(932,80273610948666),(934,864771402066083904),(935,927821796849270862),(937,9003105609685251973279),(939,1008886590141939808),(940,7822338331537795268742),(941,1425454),(943,1950089428668399638),(946,133605831123122),(948,23879015370781403396653070),(950,138550546104488),(951,15503966415),(954,8264925050529462878257),(955,16175128798),(956,1080959577744744497),(960,869298093987979409),(964,8539496118570289373311757392994342),(965,136351656190009),(977,87971601719435),(988,8523224525001234464906),(991,8191178615430451437703),(1000,123159664599129),(1001,14315123807345938333762),(1004,1094492917622554763),(1018,8191075032088930541703),(1019,1080962878159519856),(1020,23878683284360327426474001),(1023,1139547611231617208),(1030,11806425149670160719904),(1034,1139547609419407541),(1036,1139543209829400749),(1038,125359158403281),(1039,8781650092016033931406),(1041,2629919),(1042,4464580488031405129753),(1043,9150512881256066572303),(1045,3449209),(1046,299615645461891771489036132384),(1047,3383599),(1048,133605160050823),(1049,299615645461932312132019552281),(1050,36574286124865180886564896),(1051,12986944725439260139551),(1052,13872496542763753201752),(1053,1080969473349263407),(1056,36573843430029008950460454),(1057,1026940026280878283),(1058,139103523545288),(1059,2810191),(1061,11806425149669892284448),(1062,14508844000472858901004302),(1063,9187347845151808798750),(1064,1013406134097330321),(1066,11437526296992653131814),(1067,1085491220019667089),(1068,999917328803635350),(1069,999886538987937931),(1070,10551974489564368805902),(1071,101717040849042),(1072,76472675527300427052957836),(1073,1026944420837302426),(1074,1139547611231568050),(1075,1121530463808848073),(1077,3514721),(1078,2892097),(1079,1026944424931369167),(1080,3481935),(1081,1040432681274704047),(1082,869294795654430866),(1084,1139531664957218976),(1085,6641625096034969722911),(1086,133605160050886),(1087,139103590416540),(1088,1085491219147604166),(1089,36574286084320138514333728),(1090,279794095952431733781381193750),(1091,255035295166715121084143968278),(1092,16980418780),(1093,2810143),(1094,26599578080260235488083990),(1095,3088727),(1096,122606015725596),(1097,1139516820342284448),(1098,1040432131183337622),(1099,9335079444071958790344),(1100,9150593984536427307062),(1101,12654903332112488210463),(1102,69823878667341090608521391),(1103,16980418748),(1104,16309330098),(1105,29319845722916825407553568),(1108,14899863727),(1109,1085473625686343855),(1110,1139547611231699122),(1111,74962293218737005958398120),(1112,15101190319),(1113,118208238706835),(1114,999899733328912531),(1115,106113543676046),(1116,29319698112943135964528654),(1117,1139547611231748312),(1118,2744607),(1119,8302034753246746378385),(1120,9298244511517264969932),(1122,72543851211628798608523421),(1123,1040432130981970062),(1124,26599578080260235488075790),(1128,16711983288),(1129,1085498366644265136),(1130,3481969),(1132,11806208971939372072977),(1133,999914579822854282),(1134,1085473625216540847),(1135,8781650092012006416455),(1136,1139544862251253964),(1137,2028404384168011861222355525255174),(1138,1117015859333111863),(1139,71939277558301695017074823),(1140,1071952929722843274),(1141,9298167940976341516444),(1142,1441255788969918496),(1143,136352327213111),(1145,1085492868750647503),(1146,13872496542762075086873),(1149,869298093786652817),(1150,11806461178466844147744),(1151,19647258430258388293386262),(1152,139104060407989),(1153,932341341543014542),(1154,139104597278893),(1159,69521425950599287017750662),(1160,133605092835482),(1161,1040449725315760270),(1162,1026944424931434711),(1163,68916963067816319242567830),(1166,1103507267595632840),(1168,1026944424662982860),(1169,16175055055),(1171,136352328261805),(1172,125359426871496),(1173,13872496542762007986201),(1174,864792845495984296),(1175,75264635363109006095352008),(1178,1013431975707648145),(1179,1008859097451470879),(1180,9150454358654328406176),(1181,8191075032088930558091),(1183,1013428677173059743),(1184,9150598492536249622688),(1185,72241730450702581410390176),(1187,1013431976714641568),(1188,963886330949066886),(1190,12987016787981636993041),(1191,1094496769738989718),(1192,8597223194669492920498),(1194,12986944727638752886809),(1195,139104597319868),(1196,136905573990569),(1197,999917328870744214),(1198,26599578134303431016529942),(1201,806231205188165770),(1202,10551929440923711389721),(1203,8302034753246612430993),(1204,1071983718934585510),(1205,999920077649854668),(1206,16926990841650492131713038),(1207,11806479192865420607517),(1209,26599578134303431016529945),(1210,9187564047074940551344),(1211,1544788004408262688),(1212,29319698144468883111936022),(1213,62480206769723252257225476491819876377),(1214,16980549813),(1216,29319698112943136233275424),(1217,1950157048700657686),(1218,16926990841650492131721238),(1219,26599578134303431016497166),(1220,29319698112917294823981078),(1221,26599578080272879938953242),(1222,1035925232752582790),(1223,1139516820946149533),(1226,9187577559523492823249),(1228,11806208974138932191257),(1229,9335174022960654942376),(1231,1121523865061089449),(1232,8486331036855090659496),(1233,5030594721826793206153856572547272),(1234,10551929453568162258970),(1236,2515308503280075497729613917339700),(1239,9187550532427432263849),(1240,1121530463808970968),(1241,1139547611231781084),(1242,9187577558973266985127),(1243,1121529911972389045),(1244,9335174031210750705864),(1245,9298276039463033012434),(1247,36574286156395326617550880),(1248,29319845686895725909377038),(1249,3579060207452397232153),(1250,11437373169657520209951),(1251,139104530301141),(1252,36573843362462369485094944),(1254,1139544312227045589),(1256,8191160601031942029459),(1259,1121528814205984976),(1260,36574286084320138514137113),(1264,1139532765811146906),(1265,12618009843415447429145),(1266,7464553199813961816979552584138841),(1269,7626978369070845925781767211909152),(1270,8357145114802306061043868258205728),(1271,849303339624973870246088081440),(1272,72542670448848202592682128),(1273,123709823844512),(1274,76473745650163272316977352),(1275,9335174027361922941128),(1276,34155991687204313848217632),(1280,136354476007629),(1281,11806461196059701379097),(1282,1085473625686147217),(1283,1085498367919333552),(1284,1139544311555875029),(1285,1139544311555596466),(1286,7261830577983853547571568783458310),(1287,103375628089503363965288518),(1288,4464548965583463874585),(1289,1135043461982617789),(1292,12618036865563303231567),(1293,1540347076943732806),(1294,8892357587952868188320),(1295,8191345273908451557514),(1297,1949855),(1298,1121502422705299632),(1299,1139544862318362829),(1302,1085492868750647441),(1303,1121523315976560841),(1304,1094496770006950035),(1305,1139547610493149365),(1306,1121529912375042229),(1307,1139540462862180509),(1311,1080990369305968814),(1313,136905372803299),(1314,16175096030),(1315,130307027779789),(1317,626472924476876542457211945160),(1318,1094498968359321746),(1319,76473745663681218561597640),(1320,76473745663680668939780273),(1322,1103507267192979656),(1324,10551929453568162258958),(1326,1121502422705299616),(1327,134156727894231),(1328,999920077649633427),(1329,8966117537701804040339),(1331,103916064104594),(1332,12987052816778589241376),(1333,8781650092007912693775),(1334,1139531665762771132),(1336,1892559),(1337,1949903),(1340,1139547609419415733),(1341,76473745668182069678473425),(1342,1139544311153000629),(1343,9187505493132019638479),(1347,123615100291544634567647238),(1350,71939277553795349765021835),(1352,8892402596457726746766),(1353,1585388571379564576),(1354,614086269754247219197479911584),(1355,34155733468823776722681870),(1357,869295894964723857),(1358,8892402629995650326701),(1359,117659959222411),(1360,72846562281873423809978566),(1362,8412715216039937900698),(1363,67707778714526292569571424),(1364,98416425255046),(1365,133605831139506),(1367,1094498968694866066),(1368,1040432681274695830),(1370,11806208973588706598929),(1371,8191322730618527391891),(1372,968361341193633816),(1374,5387070839943407804471),(1375,8781677113613797769358),(1378,8523422700980582056135),(1379,73148498413213370851410054),(1380,1080943079298834479),(1381,15369437304),(1382,123160268374094),(1383,1445686270402904102),(1385,1008911876089978911),(1386,139101778206877),(1387,828762947891486858),(1388,1090001967211135142),(1389,8486511180284925698087),(1391,1049465171377447046),(1392,1035947225669755014),(1393,1013425378637856907),(1394,927828394320977935),(1395,12322888959833724805134),(1396,13577312602188029632529),(1398,12617969311018801094687),(1399,279805581116675472230868787222),(1400,927828395126538267),(1402,12987070831177165439005),(1404,1067475718978773158),(1405,16913268832),(1408,71939498793112749145948328),(1409,1085464278964977830),(1410,36574286124867380446691360),(1411,130854300278953),(1412,1080977169931051089),(1413,36574175471427282584936465),(1414,1085494518353567920),(1415,131957301805227),(1418,16175194339),(1419,1139547611231781052),(1422,36574175493945280184918033),(1425,12987016787981905813536),(1426,13577348635934797389872),(1428,1121528814205984944),(1429,1013430876531966156),(1430,1294366),(1431,914317596245057682),(1432,9335174030111037751517),(1433,16241639454),(1434,86867928686625),(1435,72846193360510996046348500),(1436,1139544861445783740),(1437,9335151504963860373685),(1438,139104060121269),(1440,16912728094),(1441,794833976715789493584905240608),(1442,1121502422369714342),(1444,136345415245882),(1445,1121523865061171383),(1446,136354474958935),(1448,1080981022584717456),(1449,91819892498566),(1450,136354475982937),(1454,1139516820946280621),(1456,16913416216),(1457,16175055023),(1459,136904567423190),(1460,15503966383),(1461,122056126210131),(1462,819741997224173585),(1463,68917073752784360993030304),(1464,12987016787981637378080),(1466,86871888846983),(1468,1139516820879220912),(1469,9298086833846011830353),(1471,108202698242195238399959087),(1474,132507124932784),(1475,9298194954321929101383),(1476,8191178615430451536019),(1477,75264635363083714307678358),(1478,4827783005190447963240506927964294),(1479,7084252339176946802713),(1480,8781442908837834277003),(1483,8265069165717538734161),(1484,8191291231260732743815),(1486,58337459954917691727519774),(1488,1117019159009247337),(1489,8412526040113757872262),(1490,8929151952371149840465),(1491,869298094524981417),(1492,13872496542763753201720),(1494,75263934283211826116313222),(1496,101167351849095),(1498,1040432681274720431),(1499,9187577554575019221164),(1500,1121521114201645228),(1501,133605092581515),(1502,98967590600728),(1503,927840490828922958),(1504,1687630),(1505,16913121358),(1506,12081004712),(1507,242),(1509,1139547611231748280),(1510,16711983320),(1511,869298093920878737),(1512,8744797145060078903469),(1513,1013416029702013070),(1516,8781582524825738797191),(1519,1121530463808970936),(1521,1013428677307007121),(1522,1071953480082833423),(1523,1753174),(1525,123709823795354),(1526,1139547611231649980),(1527,1139531664621772981),(1528,299615645461932311582263738393),(1530,76473745672688417816322255),(1531,75264635322574957832405161),(1532,1099011914909270196),(1534,9003105606936741445811),(1535,9335146998614648610997),(1536,76473745668180420343922876),(1537,626472924366146514227314466984),(1538,1139544311555612853),(1539,1612380482799722566),(1540,103916131229862),(1545,1121530463137489065),(1546,1121528813870096557),(1547,10552181672741024563231),(1548,871584749912597875665628561425),(1549,138550679789622),(1550,26296534923593984359268377),(1551,1049461873044013268),(1552,9187577550176570228920),(1555,10551893420373096783894),(1556,86441406191725022686732313),(1560,8412544060560386654376),(1561,123314123386407213708361757),(1562,1585388571379499040),(1564,16913399920),(1566,1022417731935420554),(1567,68623707732133345900019043124610875426),(1569,113643491624268673533354039),(1570,564566249851307184059699069068),(1575,10551803340134145040398),(1580,139101174472872),(1581,2031736),(1583,16913465464),(1586,1490998),(1587,1080963428250927248),(1588,106394807241541537069924384),(1589,927828388549615631),(1590,138552290164795),(1591,1139544312495177909),(1594,76473745668175471400419512),(1596,105559626096671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397761,get4 s2397761 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397761 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161a22dcac510f9 0x138e2dd8959125a 0x6bc0d482c511a1 0x13b60bf84ca858b) (w 0x26ca280c9210ad5 0x2c406345298726 0x59e21181668163 0x1cd2298c8ef0efd)) (q (w 0x5760ae86f90626 0x1f043d481730da1 0x1cec0ac87008627 0x1d0c0ac87088a67) (w 0x1bc40a6872e8ad7 0x55c37245a78e26 0x1ec40b887008b63 0x179e0738aa88b9b))) (q (q (w 0x1b522f4c2b50de9 0x72e0e586f902da 0x267a2f5ca0502b9 0x55c36045ed8a4e) (w 0x133a317c15b0be7 0x2d435643e587ca 0x19665e6892e8c8f 0x16c224bc185092d)) (q (w 0x17343f3415182a2 0x1eac49b87348b63 0x91428e41e583ca 0x72c0ed87aa8a3b) (w 0xf960c383e483b7 0x17360a58bcf02b9 0x1c2a33ec78b0615 0x169c0a886e702c6)))) (q (q (q (w 0xf0e1e189f882a3 0x1d22d3c2ad0ddd 0x9e43cb4075838e 0x9e642d86ea838f) (w 0x1e22342c0cf184d 0x56437746878556 0xf0e11a83c28d1b 0x2942355c6070c95)) (q (w 0xe642b846ad83be 0x1aee4448a4a8ae3 0x7be0f783a30e55 0x7da1d1c4eb0851) (w 0x1ac46444eb84c2 0x164443386ba8d83 0x1b26445842e8d77 0x16ea36cc8bd026d))) (q (q (w 0x8c10e46f38982 0x1b6457340239606 0x1f2c4028ba500ca 0x1cfc36f87db1026) (w 0x1b7e03281368db3 0x4d238ac86d0979 0x1c41da473f9046 0x12b40758342876b)) (q (w 0x16ec2928a548687 0x2d0c18547518b7a 0xd2e253834a8ec7 0x1dc6001800901dd) (w 0x19523c4c1d1041d 0x3da208c4110142 0x7c232ac84b0d56 0x29401e801f03a2))))) (q (q (q (q (w 0x4dc09a82130422 0x7e13786190bfa 0x2a7201ec54b12e9 0x166c4d840a58a82) (w 0x275c100803c83a3 0x6e3c4801a807b 0x1944185801f0611 0x3dc0508132803f)) (q (w 0x2d2c01940a18196 0x26603880988197 0x1c520f8c0091721 0x1a7c4954201877e) (w 0x184c307882b0c92 0x19244f5459b856a 0x1a7e309860f1056 0x26a2355c64913d9))) (q (q (w 0xe442078275078a 0x16b425e84b90a2a 0x193c415886b0b5e 0xad442586550c96) (w 0xefc45c42758456 0x163c31c825c8723 0x1456338842a878b 0x1bc231cc6af07ea)) (q (w 0x2dc46d465582aa 0x39c070874c8e2b 0x1e5622687fe8f13 0x177a3cdc0ff054d) (w 0x80c04e47cb84fe 0x20c5c6409d83fa 0x20e0f581ed0006 0x7ae29381df0761)))) (q (q (q (w 0xbf2101c78b0a61 0xf7c266411d823a 0x55c614453182fa 0x12640c184ca8fb7) (w 0x1fae29f896a8fbb 0x1fc64eb84e707b9 0x1aa41b880fd0ed1 0x150451b476988d6)) (q (w 0x152c0d889ae8ff7 0x1fc20d8c5271176 0x31a23f8c9b103a2 0x1dcc46c864f10d6) (w 0x1b443e083130476 0x30543f88b290772 0x2efc2a0803d0a86 0x6c42a581d10f52))) (q (q (w 0x146c15289b10b3a 0x14fc51787588627 0xe64006800b000e 0xc4c479803d13ae) (w 0x7440d884e70b3a 0x167402b40079362 0x16f42db854103d6 0x2e2a688bb0ada)) (q (w 0x153418e85411335 0x266a006c00b0a4e 0x15340058527063a 0x6c658b8bc6807b) (w 0x1534006803d014a 0x167459d85ba801b 0xc740058525001a 0x18dc4fb400b8a9a)))))) (q (q (q (q (q (w 0x1e5c35c8718801b 0x139c5fa403d8f56 0xf344ca800c83a3 0x1af2006c88903a2) (w 0x11dc16e81730446 0x1f8c44f86d7170a 0x21120b9c7ad1112 0xf6c1eb817307a6)) (q (w 0x36006854d0772 0x5ce0b481cb0f55 0x176a005c00d0015 0x15043e185b71662) (w 0x362f68815177e 0x2c00685910b89 0x7463f585da801b 0x1714006859109c5))) (q (q (w 0x1e003800b09ae 0x2592005c4450809 0xaec5d3400d82ae 0x25e04b8c4483d7) (w 0x1462160c2c10b29 0xb2c40c431383aa 0xc7660d87868597 0xf3632486af12f5)) (q (w 0x10a4206857b141d 0x111425e43d38cde 0xf6e4e683d087af 0xc941fb80190075) (w 0x1afc3388c3f0852 0xcdc25e867f0b92 0x7cc13888e28033 0x28407b81d30026)))) (q (q (q (w 0xee09b80f90616 0x9c62358b2f08dd 0x1c0a01dc03b060d 0xaac3c7432582ae) (w 0x150445743f78f4a 0x8ac107440d834a 0x74e0e9802e841f 0x18b2271c3690a59)) (q (w 0xc22273c68f05a6 0xb4416c83098e7e 0x8ac28cc06b09ce 0x14b64bb842a8a37) (w 0xfaa006c59b0019 0x5e44a343eb918a 0xefc11587628a7f 0x15ee2c68b048a87))) (q (q (w 0x21322cac67113c5 0x1b2452c459b80c6 0x23ac23a45c581ba 0x20741cb45ed88e2) (w 0x8ee11d86b2872f 0x18b619b81590d81 0x1eda31bc4a701dd 0x16ea337c8170456)) (q (w 0x2e5c3f4468f975a 0x25f42ee46bd9612 0x1b265ae8c308d83 0x15ea313c5e30c4d) (w 0x17322bdc6c9054a 0x189c5aa857b0956 0x17742f084770d82 0x16122bdc89f03d6))))) (q (q (q (q (w 0xaec02345cd88c6 0xe64023c23d037a 0xbc417a85d70b9a 0x2c041868c30847b) (w 0x8f402b42bb8bc6 0xbd417882bb1112 0xaea02bc57b008e 0x139417a82f1008e)) (q (w 0x3c58e8bbc847b 0x88c12182410fee 0x2f1a007c5e31602 0x3c15b88ab18de) (w 0x8f4272853b03d6 0x31c02c400f80ae 0x2f1c2c387650ba6 0x135c0d5800903e2))) (q (q (w 0x7ec10e813f0312 0x16644985e3046e 0x4fc02c84a9011d 0x178c11b81fb043a) (w 0x2fc43a740599126 0x3d432b86eb0cb6 0x87402c807d00de 0xa940a582950386)) (q (w 0x2be42a08bd103f6 0x3c5ae8893046e 0x3e62d85e300ae 0x7e454d405798be) (w 0x15741208079179e 0x1660a585e302d2 0x1412037c60b01f5 0x2d742824079801e)))) (q (q (q (w 0x1e60f48079057a 0x1e40f58bff0109 0x1e5c2e187ef012a 0xbc4023808480fb) (w 0x1e42e187ef00fa 0x3c2df407d8f2e 0x237413e82611716 0x21615b807d053a)) (q (w 0x23e3ce85c31011 0x13dc40b849b0dc5 0x1b3434c849a818f 0x23c06385c30f42) (w 0x1f40078057094e 0x15e12082430446 0xb0425383ff183d 0x31e2df89b7146a))) (q (q (w 0x20542ce843318e9 0xadc1888057018e 0x1412063c14b010a 0x23a2063c0c716f2) (w 0x97c07787711762 0x7142f18085027a 0x21625382b7018e 0xa1c44e89b500ad)) (q (w 0xc6c18b80591812 0x2140f386a5098e 0x1e410481af056e 0x2d9c618405780fa) (w 0x16602b8079057a 0x1e400780470ed9 0x162007c05700fa 0x3e253800f008e))))))) (q (q (q (q (q (q (w 0x1ab410d4047819a 0x34c216405783ae 0x3c2f24059888a 0x1e65e085551162) (w 0x7a40bf80f51759 0x268418d81dd0196 0xcc15e8551131a 0xa64013875b005a)) (q (w 0x1dd44268734804f 0x7f45d1407d8fd2 0x1792042c1bb0636 0x7f42754027804e) (w 0x6ec52e831b08e6 0x31e5a282bd0b4a 0xb4063818703d1 0x164409040cb8066))) (q (q (w 0x319c10d8505019b 0x32c01982bd144a 0x11c2077c75b004e 0x1a3c262822f16ea) (w 0x5fc28285910ffe 0xcc15e88d1030a 0x3bc2398373016a 0x9c0198b45057a)) (q (w 0x2f2c28240ef8eb6 0xc6c4f8847303c2 0x9c06580ef14ba 0x9e3ad8033057a) (w 0x1b3439682070b35 0x1b9439487168197 0x1182077c70b0d86 0x3ee15e8bc70ede)))) (q (q (q (w 0x4f60c282f714b9 0xaf401380fb0541 0x7da013c0330a0a 0x61c0dd821503ce) (w 0x32e56480ca81f7 0x9e03c80271781 0x23440f3808514b9 0x91c5124079857a)) (q (w 0x313c077408585ea 0x3be10986310bf6 0xca09fc923004d 0x1e4c636802700b6) (w 0x127c0234027827e 0x1d6c0168acc827f 0x3e013849f001e 0x2b4a013c2390e61))) (q (q (w 0xea42f2418998f2 0x70e0b187008377 0x12e20ebcacf1095 0xcdc50d41e78886) (w 0x7c634a861283d7 0x7e607b811b060d 0x18da021c54d0085 0x2f9a0fdc4710956)) (q (w 0x84e32486710856 0x16c0ee84f909c5 0xaf45a287ff1796 0x8562558a230066) (w 0x14145e381bb1159 0x18e449542378956 0x13f411cc58d0b16 0x9d211eca230ea6))))) (q (q (q (q (w 0x1e643d0879702e2 0x32411e42418f22 0xad4074805f17ce 0x16e428282150baa) (w 0xa6c11b8c5b053a 0x8e42c3423d978e 0xad411e84d70473 0x16e411b8c5b00be)) (q (w 0xa7406480e917ce 0x141410a85d50536 0x6ec505423d978e 0x85425581d9059a) (w 0x169411e8bc70a0a 0x1c7424c853e8377 0xc4a0e1c1c30b62 0x8ce209858f0466))) (q (q (w 0xc2c07b82af05c2 0x1e7c3ae81c3060e 0x10942828bc70aee 0x70e1a885d50956) (w 0x3dc0f982730465 0x1b32119c3070616 0x8cc0a5816d1276 0x16bc0e185c90e8e)) (q (w 0x182c35785ad09be 0x15dc33c86710ca2 0x17542558425178e 0x4120e1c3510226) (w 0x1d6c0a58241160a 0x1243bb8b69028a 0x11d42c68477090a 0x10ac1fa858908de)))) (q (q (q (w 0x66c089870d0386 0x1754255857709c2 0x37c072823d054a 0x6ec15180e917ce) (w 0x13a45e38505042a 0x3a45f3823909ae 0xa945e381bb0546 0x2b540c540df847a)) (q (w 0x5240a1804900da 0x101c0e48c3d16a6 0x9fc2c484d712ae 0x76416685991416) (w 0x141410a84ab0546 0x37a082c23d178e 0x41406480e900be 0x47c26b40df8b4a))) (q (q (w 0x16e2082caab0802 0x255401e40df81be 0x52c49d8422807b 0x10ac338867f007a) (w 0x66c5f384410426 0x123c06480e51176 0x100423b8467090a 0xa8c27983f5080e)) (q (w 0x179426b8589120a 0x164411b8bc50b72 0x316c15f82b9115a 0x175411e82a501be) (w 0x14145e384ab042a 0x37e3c88000807b 0x47e00981190e8e 0x3e407b82d30072)))))) (q (q (q (q (q (w 0x182c18381370142 0x10ac33c86510c32 0x526068815712ba 0x4c08c87470001) (w 0x3e407b82d30072 0x182c09981370142 0x16b444186b70c32 0x16242c6859118b6)) (q (w 0x3440a483f50642 0x2cb40ab8505178e 0xb4c08f4013807a 0x4dc07c80f7006e) (w 0xa8c06483f30266 0x1adc30c860b0142 0x316c0ec85ad1106 0x16341418591059a))) (q (q (w 0x2f9c55584010b12 0x2f1c2ea81570026 0x16e401e8b2d0a0a 0x4fc0194037854a) (w 0x9ea08cc2bd0067 0x66c1a0833f108a 0x20c443e84e109ae 0x2aac20084a714c6)) (q (w 0x211208fc505178e 0x2f3426b89050a42 0x22b42c88bb91176 0xdc220811f00be) (w 0xde2828bc70232 0x2f2c456895109ad 0x46601b8505178e 0x31ba009c2b50025)))) (q (q (q (w 0x17c009413f85e2 0x175462d85b917ce 0xb7a0c5c1190066 0x88c439875b1096) (w 0x16b435b86510616 0x135c2c484410b1a 0x62c5558401023e 0xcc2ea8157056a)) (q (w 0x2cb45e3811918b6 0xf601b85b9007a 0x2f9c55584a71489 0x16e401e8bc70026) (w 0x110408f805e8027 0x4c01985d48233 0x22b2009cc5b0232 0xf40098bcb1486))) (q (q (w 0x4e2828bc7006e 0xde2cb83ff0b11 0x1b3201ec3b50119 0x1f44296408d8cc6) (w 0x2f1a08ccbe703d2 0x250208fc505006e 0x47c42183330c46 0x127c2658947178e)) (q (w 0x62e28284851112 0x22240c5852908a9 0x2f1c242849f0996 0x234c35d418b8a0a) (w 0x13542a38333162a 0xdc44489050726 0x2f1c45685911366 0x158c2f240378a0a))))) (q (q (q (q (w 0x17540b885b88377 0x14140a588790387 0x84e1fa86c683b3 0xe4c0dd81d90a8d) (w 0x5642dc41bb83d2 0x25aa10ac1e903b3 0x5a439383cf07ea 0x70c28282f70b72)) (q (w 0x2f1c199835d17ce 0x178444481e918ca 0x70e28285db0b1a 0x2f9c1fa87270b71) (w 0x70c1c4862308d6 0x2f1c0dd85db0b1a 0x47c62d8c650a0a 0x52c0c58013006e))) (q (q (w 0x1c442e4871c8377 0x8ce0b285b88387 0x8cc0e1848f0375 0x52c0c581e90a0a) (w 0x12ac0ec8b2c8377 0x52c0c581e90376 0x127c10a8b2c8377 0xa0c49c41d98956)) (q (w 0xbdc4c785df17da 0x5c40ac85d5165a 0x8cc0e1848f0b72 0x856282814b178e) (w 0x76410a84b503d1 0x52c00985050376 0x85625588b48377 0x188a01ac4a90069)))) (q (q (q (w 0x16442c24237894e 0x1e02d80068473 0x2a8211ec32f0921 0x155454642418a9a) (w 0x94e2548252848f 0xd2a083c1070701 0x154c03a425f800a 0x9f624f84b480eb)) (q (w 0x9ea143c4a50a7d 0x2e141cb427b87f2 0x48e2a881228547 0x8a157c4ad069d) (w 0x129429840238a9e 0xaee2508b6e856f 0xfaa01ec0030079 0x58c0fc42c18656))) (q (q (w 0x9d6224827483f3 0xc2077c14f01dd 0x1e406340318b4a 0x31e15c8c0280f3) (w 0xc2215cc32f0581 0x135a160c0630452 0x1004555843f068e 0x4cc5f380c9094e)) (q (w 0xc260dd8bc7134a 0x2962186c2ad0e11 0xf12000c0010072 0xa3c13684130146) (w 0x34c15688f501ee 0x19e4321860b088e 0x7a2136c6710d5e 0xc4e4ab85df1526)))))))) (q (q (q (q (q (q (q (w 0x10f2190c6530af9 0x2dc425e8bc10772 0xc425864f10d6 0x9fc12c432b800a) (w 0x2f7c4d88b0d0626 0x19c416f867f149e 0xaa422289e30656 0xb142c88c650b72)) (q (w 0x2da43ad83f50602 0x9662558bc709ae 0x132432484410a29 0x121416e8037060e) (w 0xfd412c81e912ae 0x2f1c45685910b12 0x34c25585050376 0x4c63285b90552))) (q (q (w 0x18d40c8861c806f 0x1adc3cc825d0ca2 0x220c17482eb05c6 0x42c2c681c31256) (w 0x11bc2c4818d015a 0x2341fa8291051e 0x1aac15b842b0c76 0x15dc242888913de)) (q (w 0x12ac28281bb178e 0x31942dc82a901a6 0x17c08f8c5b0026 0x70a056c427006e) (w 0x182c23781f90216 0x1adc1fa84770ca2 0x12ac4958727160a 0xa3a08fc2a901a6)))) (q (q (q (w 0x19443218307059e 0xfd4215867904da 0x7a408f858d0b12 0xdc62d805f015a) (w 0x15dc2dc80d30552 0x14142e581bb178e 0xde0098c65084e 0xd5c0ce87910ca5)) (q (w 0xb3c1358383081e 0x16b42d7818d039e 0xa4414784b909be 0x19c4321867f0d5e) (w 0x109c08c842b0cf2 0x2b60f984430966 0x4663f985c90f31 0x194418380ad0615))) (q (q (w 0x110c155842b0cf2 0x1ef42e48790815b 0x64606985b8823f 0x1d22056c3f5015a) (w 0x42c08881c305c6 0x2c1423b827b08de 0x2b42c4858d1106 0x12ac0dd8bc70886)) (q (w 0x319462d82ab006e 0x4440cf40ad8026 0x16245f5827b0b32 0x12ac2828485178e) (w 0x34c4f7842a833b 0x6741fa85b900be 0xaac05681e9090a 0x109c28281bb18b6))))) (q (q (q (q (w 0x2b601b801318ca 0x119432888ed17d9 0x34c4f184050cf2 0x115c15281e90b72) (w 0x148445d8bcb0882 0x101c0cd81130e1a 0x22842c484d707ea 0xdc05688ad0b22)) (q (w 0x319428281bb178e 0x2fda01bc4ab0026 0x16442c984d7120a 0x14144448bc7115a) (w 0xd5c0518320815b 0x16bc07b828f081e 0x2b462d82ad0e4e 0x12e425e84770706))) (q (q (w 0x182c321867f0d5e 0x6ec4f186790ce2 0xdc2ea811f0232 0x11140098c6501a6) (w 0xd5405186a0833b 0x3e407b828f00b2 0x1abc30586430ce2 0x16b41c1840b0d6e)) (q (w 0xab42c68835160a 0x2f1c2bb8c5b0b12 0x34c08f81190376 0xfd4222801318ca) (w 0x6741fa8865033f 0x6762dc8505178e 0x5fc0c5c18b04f9 0xdc2ea819d03d2)))) (q (q (q (w 0x62c28240378a0a 0xb5c32189c48317 0x2bb44b9867904da 0x6ec5e38577033e) (w 0x4c63285050b96 0x6762d28037165a 0xa940c581e90b72 0x3164066831883f3)) (q (w 0x9665e3805b0586 0x96462d844303f1 0x7e60c581e90a0a 0x177c23384650809) (w 0x14140dd8bc70b12 0x308405642598886 0xb162828bc70b22 0x16e40cec2ad0339))) (q (q (w 0x7e41628c5b0886 0x4c632818b03d2 0x110c582418b884e 0x16340e6825883f3) (w 0x6ec5e38c5b03f2 0x319401b8b2d01ba 0x12140f484770026 0x62c18782a50a0a)) (q (w 0x1194231800a839b 0x16442c485b908ce 0x3740dd8bc7039a 0x4c6328037165a) (w 0x736282848503d2 0x19c4576819f0b71 0x316c22184b90cfe 0x12140f481cd058a)))))) (q (q (q (q (q (w 0x109c28281bb08ee 0x4c6328037165a 0x2f04254846e833f 0x3744d286df01fa) (w 0x4c0ce8c64839b 0x67c0568c5b0886 0x16340f8419d8b72 0x6ec5e38589039a)) (q (w 0x61c0468037165a 0x6740f485b9055a 0x67c0568c5b0316 0x9b20e6c01318ca) (w 0xfd44ae842b01fe 0x16e402f81c3039a 0x316c0ce81e9030a 0x2cb406e819f015a))) (q (q (w 0x15dc009818b18ca 0x14142e581bb178e 0x522056c037084e 0xfd42dc8149888e) (w 0x31941558037165a 0x62e05685d50026 0x6762d2842700bd 0x740c6826b11c5)) (q (w 0x7cc0e780ab0072 0xa441478aed085a 0x19c418589a514b2 0x1abc32886190c86) (w 0x67444185ad0d6e 0xaac0c585890b1a 0x47c08c81bb178e 0x2cb406e80ad0baa)))) (q (q (q (w 0x760098c65006e 0xc4c16e89990b71 0x19e433886510cfe 0x2f1c2c880dd0856) (w 0x9fc1028bc48157 0x25642908b391372 0x2ac22087ff1176 0x22842c484d707ea)) (q (w 0x7462d88ad0b22 0x2f1c6328b2d0baa 0xdc28281bb0026 0x12a4454401d815a) (w 0x178c2a8896a806f 0xca44d1846a8157 0x80a056cb2b093e 0x127c59b418b8026))) (q (q (w 0x16342008588833b 0x1abc0e6c5ad033f 0x7c65e3801d17ce 0x13a412cc4d71555) (w 0x18a4146820d0372 0x2f9c2bb861b0bde 0x2f1a0dccbc7003a 0x83600e8be704b2)) (q (w 0x154c2538105043d 0x6e4113875b041a 0x32406a80d900c2 0x183c31d8133026a) (w 0xba4175822303e2 0x2f9c0dd83070616 0x73206acbc7003a 0x2f9c06a864b1056))))) (q (q (q (q (w 0x3563cc8bc7003a 0x6ec171819f1105 0x3665e3801d17ce 0x1df20cfc3470335) (w 0x35600980d901aa 0x225c1bd80b30335 0x135c19f845b0d52 0x2aac418887d0876)) (q (w 0x14140ca84a70802 0x2f1c00e8be71142 0x6e61118be4832b 0x35606a84410329) (w 0x3543ae85c90e8d 0xc042d2818a81ab 0x10fc088819e8317 0x100425387d90aca))) (q (q (w 0x3dc05185ee833f 0xa4414785b9039e 0x2cb43a3819f0192 0x190c1858c650232) (w 0xba417586510c16 0x3642d688830d6e 0x162426b84410b1a 0x15dc2008aab032a)) (q (w 0x745f388a10376 0x62c06a8bc70026 0x44c08681c281ab 0x67c07380e10336) (w 0x12bc2008aab09ae 0x745f388a10a0a 0x9ec0cd40d9978e 0x70c184848f1462)))) (q (q (q (w 0x129c2828c65165a 0x745f38aab0802 0x1adc30c8bc70026 0x1624220858d0b5a) (w 0x745f38401032a 0x35406c818b178e 0x454073819a81ab 0x175c13d846f0166)) (q (w 0x2aa059c4a705ee 0x2ae200823714da 0x7a42dc82ad1609 0x2cc0558477090a) (w 0x17542f284fb087e 0x135c220858d18ca 0x100455581950b12 0x14140dd80d5094e))) (q (q (w 0x2f1c009801d17ce 0x10044328c5a8157 0x2f1c00e8be70a0a 0x7a2055c0ab0167) (w 0x110405981bb160a 0x1414237848508ee 0x65405580fd094e 0x2f9c20085890b1a)) (q (w 0x16e2055cbc7003a 0x2cc0558c65055a 0x61426540138026 0x2ce1788a7c8157) (w 0x15a06ac03f0255 0x15e0d38033057a 0xaf42918bcb0c05 0x142c14d40d98066))))))) (q (q (q (q (q (q (w 0xaf42d28acb03ee 0x36402b41158066 0x2d7427f852e80af 0x1ffc0f0821b022a) (w 0x128422885bd102a 0x155a095c033057a 0x2ec42f281ed0432 0x164434786f30006)) (q (w 0x2d14150821b016a 0x5fc15e800f0736 0xbd45bc811501b2 0x15a20c5c033144a) (w 0xaf406c84d70a56 0x4542b487950066 0xaf42d28acb16ba 0xe6c51f41958066))) (q (q (w 0x2c5a0ddc0d9001e 0x21410d83150a0e 0x6ac0d282f516ba 0x452042c033057a) (w 0x2b620ddc0850376 0x31c13084350aa6 0x3c1cd81a714f2 0xcc15e82a1168a)) (q (w 0x3242e386d8834f 0x1d6c0bf81870196 0x1184228814b0366 0x4540de81dd133e) (w 0x62c5bc8a2505ea 0xcc15e85050636 0x2a920e6c00f0736 0xa7456381a30172)))) (q (q (q (w 0x6fc22b84c1039a 0x11840ee81bd133e 0x2de417a818b022a 0x16945658a250636) (w 0x62e0198505057a 0x31c08a8b5d0a5d 0xcc15e8a5100ae 0x62e282818b018f)) (q (w 0x3bc2838b171665 0x61c18880cb15ca 0x4f41cd814b02fe 0x4ac02b82230066) (w 0x3e007875b0a0a 0x724007807913e1 0x62c01982bd0366 0x952007c50500ae))) (q (q (w 0x3c5a2808501f6 0x15c01982bd0b4a 0x69c08a400f8a0a 0x15c0078b5d038a) (w 0x62c2828033057a 0xbd406c8114801f 0x62c0078a2516f2 0x252007c0330a0a)) (q (w 0x1d6c0dd802d08c2 0x45406c800f008e 0xaf45bc8a2505ea 0x3c5bc81950066) (w 0x28cc1788c00801f 0xaf42d28acb0b3a 0xb600780c70066 0x45417a80cd178d))))) (q (q (q (q (w 0x3c0198057005a 0x16c282400f8a0a 0x1be2007c033001e 0x1e92016c55d0a2e) (w 0x1df2019c6ef056a 0xad4419404787ee 0x1e61568b0a80af 0x2165f682051365)) (q (w 0x51a04ac2350ec5 0x1f2437a87cd09a6 0xbb43d340c78f8a 0xbe2065c2e50e22) (w 0x8fc11d40cd8b32 0xaac31d86aa81b3 0x5d43df40ef90aa 0x44c088874c81f7))) (q (q (w 0x4ae1ff8bc6822b 0x25209ec2db0f91 0x7ac2c240958792 0x2c3458a87930f3a) (w 0x1ae411182a30762 0x19fc32886710616 0x5c44aa81c30d12 0x7a42dc8be7091e)) (q (w 0x110440e84530baa 0x16c24288bb054a 0x11dc5e38bcb0b22 0x14140a3c525065a) (w 0x23c0d083a282ff 0x21142708a5e830f 0x123c43f88448317 0x5fe0bf850500b6)))) (q (q (q (w 0x1214422818b16cd 0x6565e3818b8b22 0x2543ad807f0431 0x98c14a85d51096) (w 0x3446328b2d001e 0x1944338842b13c6 0x11144aa86890cfe 0x245a03fc2a50026)) (q (w 0x191c03f8be70802 0xb7c009832d08ee 0xca458785910242 0x70c119817f032a) (w 0x2f1c58b848503d2 0x2f2c2d98c2080ff 0x23204ac4850b22 0x2cb42ea822d11f6))) (q (q (w 0xefc61485430abe 0x29c45b48bc10eb6 0x23545e38b170a76 0x255434486830c32) (w 0x8e448b84d717ce 0xa94323807f07ea 0xcb423b85b9012a 0xca40bf854705be)) (q (w 0x70c1198013032a 0x2f1c58b848503d2 0x123c17e407f891e 0x2cf45e385710586) (w 0x12e40f440958bb2 0x115c220864f10d6 0x48418385d48243 0x2740b94121854a)))))) (q (q (q (q (q (w 0xbd4090809d8296 0x115c1b5809505f6 0x654196847706ca 0x7a204ac07f05ba) (w 0xc1c327886b12aa 0x11dc04e85b90baa 0xdb41b382a505ba 0x25642b882f505f6)) (q (w 0xcb42ec8b3d0b22 0x16cc5f3848500fe 0x2f1c04a88bb032a 0x4c26b8bfc80ff) (w 0xda43ff4095978e 0x2f1c0ca807f1796 0x1ff42e1879880ff 0x1ecc1df87a8813b))) (q (q (w 0x1fe03f85048243 0x1a24103875f0ef9 0x142459182a5052a 0x14845e087a11796) (w 0x12ac12d8797028e 0x4c242818b0952 0x129c2f1847703b2 0x5fe5e3807f0a0a)) (q (w 0x1e7419b84a90f25 0x129c5f3833502fe 0xefc3d0417f80fe 0xefc4e186ee832b) (w 0x51c3c9872d0f42 0x62c25484ab0f2e 0x129c5f3817f090a 0x5fe5e3850500fe)))) (q (q (q (w 0xefc07f82170c79 0x2cb43f3880b0386 0x12ac0a381d91782 0x1214247818b0952) (w 0x1fc2538be708ee 0x14140bf85c9178e 0x51e2868c0680ff 0x5fe38885c30e49)) (q (w 0x17520c5c20b0025 0x2fe42918c1d176e 0xb742c8809518ca 0x15c42538be717da) (w 0x1fc44480850316 0x96c0ec8bc70a0a 0x304c02841a38026 0x16442dc81a3057e))) (q (q (w 0x2140c58571094e 0x2f1c282807f1112 0x47413e4051893e 0xe4c295800f08e2) (w 0x27d426b8095071a 0x2f2c1b485270a46 0x11340288bed1366 0x4c10586b312b2)) (q (w 0x164403f8889010a 0xbf204acbc70a0a 0xb0c15f885f1462 0x4c10586b3012a) (w 0x22245e38bed010a 0x146028850500fe 0x1104221883117cd 0xf7c1f482b880ff))))) (q (q (q (q (w 0x1f744a3891c812b 0xf6404a411d8932 0x25649a82bb1242 0x1ec43c388fd101d) (w 0x68e12d80128317 0x24e20d3c4470799 0xa0c0ddc00f05ee 0x9e01387a8837b)) (q (w 0x1bc20e4c2830f95 0x73637286f902d6 0x18520e7c1630e31 0x1b7c1e080650382) (w 0x7761ac84108383 0x1b3a0f5ca27143d 0x1a8a0f8c62f0caa 0x7de08584ab0fea))) (q (q (w 0x792102c5510689 0x81e007814b0742 0x1f544038a690fc9 0x1c1c0ab8740841b) (w 0x86e01088e68433 0x7a119c401178d 0xb4c0c787990f22 0x4d42fe88a30422)) (q (w 0x8e625c86890c32 0x8ee16c82d10581 0x95a11fc55517b1 0x8c203bc0770112) (w 0x139c3a040898006 0x18c443581e70f4a 0x8ec3a042118422 0x1cb2118c6e10f4a)))) (q (q (q (w 0x110c451823905a2 0x2f12108c2110462 0x29ca118c1a9035a 0xd0c02f42398a9a) (w 0x20ac2d7805f8882 0xad40ab884b0c96 0x78c56b8b2d0b72 0x3c2ea80030a1a)) (q (w 0x8e416f805118b6 0x4c1308bc5037e 0x14402f41bf978e 0x81c1ed827c80bf) (w 0x1a74416853b0296 0x14142dc82b500be 0x143c00785d50456 0x2f1c16f805118b6))) (q (q (w 0x81436981e38472 0x6a411f875b037e 0x2f1c0098261178a 0x78c481875a837f) (w 0x78403b82050da6 0x7b45e281a9037e 0x98411c8003001e 0x1ada03bcbc70026)) (q (w 0x2cb42d781570a8a 0x1b4c10287b90a1a 0x16e402f82b503c6 0x17540028003124e) (w 0xb7c0288c5b001e 0x1d6c03b81ad0472 0x8ac2d440058112 0x1de3e889d880bf))))))))) (q (q (q (q (q (q (q (q (w 0xa7a044c2630025 0x22402541a9924e 0x21ac0f34089800a 0x2260448bc6837f) (w 0x141413084d90271 0x11ac238810f0026 0xdf42548051001e 0x1de41088be683c3)) (q (w 0x1c404081230eb6 0x207c021824700c2 0x5ac0188551067a 0x123c24281c303d2) (w 0x141462d8489108a 0x1400780130baa 0x11dc1be84a900a2 0x2260448bc703c2))) (q (q (w 0x224091c1af0461 0xcf44b483ac8113 0x12140f480310aa2 0x141425481e1108a) (w 0x1c1414c805118b6 0x98c0028089052e 0x8c40258bc70026 0x2f1c009826304c2)) (q (w 0xde40214005800a 0x234421c87510832 0x1e8c32f4043895a 0x6be100884a8113) (w 0x15940cf8111155d 0x4240368140833f 0x1b6c11a87b080db 0x384089819a8213)))) (q (q (q (w 0x10040cf838b01ce 0x1020a0c4e1094e 0x1b2020c26514ce 0x12945c4406d82ea) (w 0x12940a2419f82f2 0x5f431041e182f2 0x7b62578ab683c7 0x1e0c37c88250fd9)) (q (w 0x2560c180948403 0xaea102c2190f69 0x492103ca1d07e2 0x110c21641258502) (w 0x11dc4e04211866e 0x86623a846f06e2 0xdc433f8c3508d5 0x3f409a86690c1e))) (q (q (w 0xe1429e42198432 0x8d62a78a908463 0x12f211cc2771129 0x19cc33f842d11be) (w 0x36211dc6130c1e 0x3665da887304c2 0x4ca06ac0d50289 0x2eec5e340018002)) (q (w 0x91e1ae8928847f 0x158212ac4990995 0x2cd212bc5ab060a 0x1baa12cc6f90956) (w 0x98e42d807303da 0x9e2036ca9f00d9 0x1ea135c7bf1712 0x2cd418081cd0216))))) (q (q (q (q (w 0x1baa03dc1cb0df2 0x1b40fb807b0e2a 0x52c0a181cb04d6 0x96437c8b350216) (w 0x9641318301039a 0xc040e58b35039a 0x2182036c6f90296 0x2aac5e3407b891e)) (q (w 0xa0c126887a8397 0x152418c85df039b 0x9360a5848f05ee 0x52c18b81cd0631) (w 0x129c13186e7039b 0x1be403686f10296 0x107c51880ec84b3 0xdfc509859f07fa))) (q (q (w 0x96417982ef177a 0x98c373824d001e 0x1b4378814b094e 0xdfc5de40ed8df2) (w 0x73417984db05de 0x129c13186e701da 0x1be403686f10296 0x162405a887481db)) (q (w 0x3c37e8401122e 0x7362468b61094e 0x1b4378824d16c1 0x21d42c442598df2) (w 0x73412c84011462 0x98c373824d001e 0x52c07686f9094e 0x2d82076c06d0de2)))) (q (q (q (w 0xfc024807b1222 0x22cc45b810b0dd6 0x1bc4076815d03ee 0x1baa03dc14b00da) (w 0x5a43d180731166 0x52c253807b0aba 0x30643f6407b8df2 0x143c10040ed8dc2)) (q (w 0x1fb456d87e50fd2 0x8062a58a22839b 0x1b5406e806300f9 0x253203ec78315b6) (w 0x18640f484430d12 0x316c046806314b2 0x2faa126c2df00a2 0x82c13280b9017a))) (q (q (w 0x134205ec013090a 0x18c40b8809045a 0x9662428bea80c7 0x2062131c58b178d) (w 0x44c312426b8592 0x1b603686f084ef 0x1b9a13cc5f30d89 0x5b613c816d02b6)) (q (w 0x1b3213ccba11015 0x1e4c635806702f6 0x9fe2e086e280cf 0x2f1a130c261178d) (w 0x16245e342818b0a 0xa562bf8bc68507 0x2f1a14bc583178d 0x15dc20442998b22)))))) (q (q (q (q (q (w 0xa762038bc68537 0x2f1a14fc911178d 0x8f45e342a19376 0xa8e5048bc6847b) (w 0x2f1a15cc9c7178d 0x28c45e342bd90fa 0xb065578bc6857f 0x1682161ca5f178d)) (q (w 0x29345e342c58aee 0xb3e1ae8bc68593 0x2f1a16dc565178d 0x30145e342e58b66) (w 0x99e1338bc685db 0x2f1a05dc0bb178d 0x8dc5e342ef8806 0xbc63438bc6846f))) (q (q (w 0x2f1a179c8bb178d 0x2145e34105820a 0x2ce0598bc6810b 0x2f1a066c0cd178d) (w 0x253c5e3407f80fe 0xbee1e38bc685f3 0x2f1a0a0c141178d 0x91c5e340d981b2)) (q (w 0x4fe09f8bc6848f 0x26020ffc07303fd 0xe540574301877e 0x25c02e40af8666) (w 0xcbc2258421153e 0x13340f08143015e 0x12940858487050e 0x7bc31e405d82f2)))) (q (q (q (w 0x1c3c167815301fe 0x1df418e848f108a 0x11dc39583b90f0a 0x1e0c242831c812f) (w 0x11141f14097812e 0x123c38741539852 0x12143c141e182ca 0xada0f0c6ed03c2)) (q (w 0x1cac3c18857047a 0x1e14387814d02ca 0x117a0a6c6ed03c2 0xbdc4c7878117de) (w 0x127c02e87dc860b 0xc143bf81710f06 0x53437681e10f0a 0xbdc08e85de860b))) (q (q (w 0x1e0c3bf849f126a 0xc14395815902ae 0x52c3c286ed029a 0x2db4365411d83c2) (w 0x16d40de414d823a 0x127c17b80ab0bbe 0x52c376816f0f06 0x263c08e86cb03c2)) (q (w 0x15e43bf414d829a 0x53608e86cb029a 0x53438781610dd9 0x47618e811d0d96) (w 0xa020a6c49f0999 0x42c431416f87ea 0x124c4f941bd82f2 0x128c0c2849714fe))))) (q (q (q (q (w 0xb94167856c830b 0xb3e00e8be683c3 0x7f42ee829503c2 0x21142a08b15140e) (w 0xaac2ea41e1835a 0x163462d81e903f2 0x9240fe81730bba 0x123c23b85410496)) (q (w 0x8a43354249890a 0x1f3437088270782 0x19dc02c87068497 0x15d42868b7f0d26) (w 0xcdc3da824b07ce 0x1dec403826b0f9a 0x2f9c0d281ab0fda 0x152c2a7854d0516))) (q (q (w 0xb2a02cc541140e 0x4b41cf41a58516 0x183427785370a1a 0xa3431f88710d22) (w 0x1f9419b801d04b6 0x185c3f387c115b6 0xee425b412d8516 0x1904286886b0aea)) (q (w 0x175415588551082 0x110c23b801d04b6 0x281c2a7875b036a 0xcdc0d688450a82) (w 0x1d6c0968bc10da6 0x153c2a58059034a 0x2f9c1248a070a9a 0x6b442284850a82)))) (q (q (q (w 0x72c05a82c880b3 0x1642538233122e 0x122c0d6828b03c2 0xb2405d846e80b3) (w 0x136411982ce825b 0x10342f18b15025a 0x17840fe828b120a 0x26fa096c54100b2)) (q (w 0x8dc62d81e90fa2 0xf741f6850d02e6 0x15bc1dc88f3145a 0x4b42a58a07014a) (w 0x241417a81fd0b1a 0x6b402c85e10ff6 0x15d202cc5410572 0x7f44fb852514f6))) (q (q (w 0x21414c81b10916 0x1662a081ad00b2 0x1e3c388816b0f2d 0xb42ae8734810b) (w 0xb417b85ea805b 0x1d32052c1e50296 0x12bc0f6885b00e6 0x3860708aa6825b)) (q (w 0x1eaa0b5c171039d 0x5ae036816b171e 0x1cc3d188b30ead 0x2d416d4173895e) (w 0x2d616081cb0176 0xc1a039c4af00e5 0xb9c3db41a58556 0x20402541ad8196))))))) (q (q (q (q (q (q (w 0x16ba010c0b70042 0xeba0d8c42b111e 0x13220e7c071079e 0x48c0e741e187aa) (w 0x1cec39b86da839f 0x170403186e283fb 0x13dc40d4063863a 0x6b4065878e8493)) (q (w 0x1b6c1e4827e8197 0x8b42cd41ad8792 0x1e1c36d8801036a 0x226c215422d9016) (w 0x3c600280f08497 0x3c2135c68d0e59 0x23cc10d40f18466 0x78213fc1230a9a))) (q (q (w 0x48c25683fb07a2 0x48c09583d0851b 0x133c09d828c852b 0x3c42588431086e) (w 0x9b43da413b852a 0x17042e486f10efe 0x194441d818b0cfa 0x250c33c8bd30296)) (q (w 0x119423482b70536 0x110420a822f0856 0xebc3ad854d03c2 0x21c0148b990436) (w 0x32409d8be71292 0x3c425880b707ea 0xa60028123052a 0x9743f7853b0589)))) (q (q (q (w 0x25bc08d8093070e 0x314017805305c6 0x181431a85ff0cba 0x187430d85f50512) (w 0x2fc209825b0146 0xb740f9827306b6 0x3e407b828f03aa 0x182c321867d034a)) (q (w 0x19e4338858d0ca2 0x1fb421587270362 0xfd40648b4d058e 0xaa43f087bb0eaa) (w 0x443c186f90f56 0xbe05b842701e6 0xe6c13f8415000d 0x2382003c0f10962))) (q (q (w 0xa64029c5db071a 0x119401487ef000e 0x172c0148afa8147 0x109c079802f0146) (w 0xa40028371016e 0x2f9c1be80e0805f 0xbe01480f1005e 0x10ac051c3b912ed)) (q (w 0x3cc5aa80bf8436 0x2dc1fa80c917ce 0x1401480f10962 0x278c00384be818b) (w 0xfd45f380f3018a 0x1e2a68005016e 0x1c21884370579 0x96c14786410cee))))) (q (q (q (q (w 0x1e01780c90026 0x2dc073837d0e89 0x2fa08dc00501e2 0x46c5f380f3088a) (w 0xfd406480070dda 0x1407884b1016e 0x9fa003c54d005e 0x12c405b80f30256)) (q (w 0x1d1205fc00501e2 0x10dc2dd8043157a 0x80c05f80e70862 0x3c405b8007054a) (w 0xdf43c44007800a 0x86a021c00701e2 0x3cc22289e30146 0x1bc43bf804317ce))) (q (q (w 0x12c405b83f5000e 0x1534017800501e2 0x195c577875a800f 0xabc55c808b0e8a) (w 0x2dc064865b0f12 0x10c407880e7000a 0x1c22017c00706fa 0x1e3440487b7110e)) (q (w 0x96c44287b08087 0x30e418e85c1097e 0x19bc021408b8026 0x238418e40a38116) (w 0x190c12d8581051e 0x2d5421586790026 0xfd406480510406 0x1c2328be70052)))) (q (q (q (w 0x1e1bb8005005e 0x12f447081ad1871 0x1d6c00981cd0b02 0xa3a017c5550aa2) (w 0x1e0c47280bf8346 0x190c33f802f018a 0x2d5421586790ce2 0x2f9c01483f50192)) (q (w 0x4ac13f8051000a 0x21c234814502f6 0x2dc079846506ee 0x3c400380050962) (w 0x2dc02540078466 0x7a400585b8805f 0x32401780e717ce 0x1c07884b10052))) (q (q (w 0xc0028948800f 0x992003c233000e 0x2e00985050416 0x1c2338005016e) (w 0x8601080f0800f 0x514014c4670015 0x3c425880b70042 0x1e00280070296)) (q (w 0x210a010c1230129 0x48c422402f8246 0x21e09183d08097 0x287204ac1231241) (w 0x48c40e40b78246 0x3c60918416818b 0x225a079c123157d 0x48c1ef411b8246)))))) (q (q (q (q (q (w 0x6b6091886e8277 0x99a0d8c12305b5 0x48c49441d58246 0x7ce091850083c3) (w 0xada101c1230ed1 0x48c15d420b8246 0x65e09181968437 0x672117c123079d)) (q (w 0x48c17d419d8246 0x81e091820684bb 0x362123c123048d 0x48c05740d98246) (w 0x176091805c815f 0x6120dec1230379 0x48c05a41858246 0x48e0918914816b))) (q (q (w 0xe0c07b81dd01f1 0x99e58382cc83bb 0x186418581b9026d 0x216c3a641b98ca2) (w 0x8207dc10701f6 0x4ec26440218942 0x10ec20e824e84db 0x1b3c0aa872e849f)) (q (w 0x2520aac16d0de2 0x17dc05f416d92ce 0x13408d8504817f 0x10fc05c83470332) (w 0x4c11981b112b6 0x5d4310404d894e 0x9ce192873c82eb 0x133213fc4a3117d)))) (q (q (q (w 0xa2624f821b092a 0x11fa146c11f0be1 0x47c1934295823e 0xa6e08f86528533) (w 0x2a1a154c11f0fa5 0x47c05342af823e 0xade08f8c32814f 0x7a054c11f0151)) (q (w 0x47c13a401f823e 0xee08f803a84eb 0x200cc11f0031 0x47c0ee4001823e) (w 0x1a244c18282823f 0x127c4a341dd8b1a 0xae625382f88507 0x13b20f1c4a503c5))) (q (q (w 0x3c43a42bb894a 0x3ee00780fa857b 0x35a0a9c15902a5 0x129c08240d7801e) (w 0xb06222862c820b 0xf206ac00901a9 0xcec0f0403d867a 0x7345a68404858b)) (q (w 0x2b8456f82f303de 0x3141d741cd97ce 0x1f439a40c595c2 0xd842db407d8eb6) (w 0xee407683af0cb2 0x1d02076c4bb03ce 0x16dc44c844301ba 0xcd456f8429085e))))) (q (q (q (q (w 0x147c3a042c797ce 0x93439e86c50e72 0x3c404b83670b6e 0x19c446a82c7075e) (w 0x1604076867f0d06 0x2f9c062807d003a 0xdc3ad80030466 0x11c423b83f50a9a)) (q (w 0x94c00280f30aa2 0xdf42548475000e 0x11d4003825302ba 0x141200ec37d0952) (w 0x12a4238801d090a 0x2642f6401d86fa 0x8bc23880c517c6 0xc1a683630652))) (q (q (w 0x73c0798551053e 0x7425484750256 0x22c021407d86fa 0x60404d81ef0446) (w 0x28a021c14b00aa 0x10c24e83e503de 0xd43ad807d0296 0x11c40628005006e)) (q (w 0xca4117800704a6 0xa7c001834d06c6 0x4ac0e780f30aa2 0xdf400e84a908ea) (w 0x121414f81cc8087 0x1214247802d08e2 0x4ac12981cf0086 0x11d42388551000e)))) (q (q (q (w 0x12a400e803501e6 0x1d6c002837d0006 0x1c40ae401d806e 0x2a5201ac01d0102) (w 0x49c05581850836 0x12a4243815508da 0x20401f807106fa 0x53c01a814b003a)) (q (w 0x10e00e808100e2 0x12a40f081ad0079 0x53a01ec551006e 0xfec0434055890e) (w 0xd402a846d099a 0xdf4254814b0086 0xd600e808100e2 0x10e1be84a908e1))) (q (q (w 0xc72031c0630459 0x2f9c3ad806301ba 0xdf444080639682 0xd40388037000a) (w 0x204021803d090a 0x1c4031407d803a 0x20401a803d090a 0x10c0028037003a)) (q (w 0x1f41d583611182 0x121424181ad03c2 0xb1201ec01d0086 0x10c01e8475000e) (w 0xa7a003c37d0952 0xcd4120403d86fa 0x2cb4025824d0b8a 0xdc3ad850518ca)))))))) (q (q (q (q (q (q (w 0x74040807100c2 0xf45f38007006a 0x11d41fa8471000a 0xb22003c37d0952) (w 0x1c26b80090052 0x43c0164009800a 0x53a00ec0070226 0x44c087801d07b2)) (q (w 0x12a400485510766 0x761be8007008a 0xa600381131659 0x316c12e86971315) (w 0x3f42828c6500a2 0x144898be70766 0x242a883b7066a 0x1c022837d0952))) (q (q (w 0x10b2003c029003a 0x69c09b8671073a 0xee4068881b0d62 0xefc40b80510013) (w 0x1edc0af85e30f9e 0x2f9c3848611001e 0xad4028881a803b 0x194430c860b0076)) (q (w 0x20dc4c486890206 0x1c2430880d1003a 0x57c5f3876b0ffa 0x205a00ec00f0f6e) (w 0x3440a987210012 0x1f7c2f1875b0e12 0xa63f7815f0492 0x1a2401ac1c50371)))) (q (q (q (w 0x57c4e183d7170e 0xee068800f0f6e 0xec1df80090f41 0x178c384801d056a) (w 0x57c40d87cf0fbe 0x1edc014800f0f6e 0x1f3c2558743001e 0x14412487ef0952)) (q (w 0x1ada004c49f094e 0x140c62184f50372 0x1d42b983490a1a 0xee45bd82450a3a) (w 0x37412484a90bc6 0x1d0c0af84a70fbe 0xaac24f87ef0956 0x14440d80090f1a))) (q (q (w 0xa605f8680803b 0xaac00e803b897a 0x92440d87ef02be 0x1e3406e849f00a2) (w 0x1f7c25587430012 0x37401d401d894e 0x8d201dc7df0f1a 0x1adc0d98619182e)) (q (w 0x15cc28685af104a 0xab401d83b916f6 0x1edc121870902b2 0x1d0c3ef85e3003a) (w 0x206c3f784a90956 0x127c25380510492 0x184a00ec0090f1a 0x1c2442e82ad017e))))) (q (q (q (q (w 0x3743f7875b00d6 0x10e2b587ee807b 0x205c1df830d0075 0x1d0c3ef803d003a) (w 0x206c3f784a90f9e 0x1e3425380510492 0x12ac24f80430012 0x8d40a38572803b)) (q (w 0x29643ad8061048a 0x18643488817184e 0x19d437183b9077e 0x8440e089790cf2) (w 0x10c00e8809170e 0x924004878d01ba 0x1f3c3f780511036 0x12a424f87df0e86))) (q (q (w 0x262f184a70956 0x1bba00ec23308dd 0xee3c9872d0fb6 0x20e450c858d02dd) (w 0x10e13987b2807b 0x21ac2158b6b0971 0x116324864f0ce2 0x28421680170001)) (q (w 0x18242fd867701f2 0x606789c50c82 0x5e1ac809303a5 0x2ac2031c3bf0431) (w 0xee435840718472 0x123c06681ba80eb 0x2d042ae814b00fb 0x1240cd408182b2)))) (q (q (q (w 0x22dc0fb8475016a 0x8cc00784a70216 0x1cc04440879166 0x52c459808702d2) (w 0x206040808782ca 0x213a044c1c90375 0x2e72045c15d05fe 0x5742ae808b06fe)) (q (w 0x52c0ac8081010e 0x1ee259807b0966 0x2060f684a703fd 0x38401f812501a9) (w 0x263c2538143028a 0x52c0858afb05ee 0x5cc36a403f80f6 0x52c01f871902c2))) (q (q (w 0x2d201fc07b0b72 0x3c0a588b30336 0x52c3d1814b00e6 0x1b740b0871e810f) (w 0x24e144831e8117 0x24c1e581f3063d 0xf2c0f9817e8127 0x25c144817e812f)) (q (w 0x16e40a5809302c2 0x1332049c087007e 0x25e253821b0906 0x2d44261802f046d) (w 0xaea017c559012e 0x52c04b802f048e 0xbe0498087007e 0x81a049c247099d)))))) (q (q (q (q (q (w 0x22c05b8123127e 0xfc2dc814b005e 0x3c02e402f810e 0x21c24380aa810f) (w 0xbe01f84a7005e 0x7a201fc0bd0a09 0xf9203dc02100f6 0x132a043c4a7089e)) (q (w 0x52c0f084a702da 0xbc03d802d010e 0x1ec02a815c80f7 0xe2411b4055805e) (w 0x132c2668095010f 0xbc03d815d00aa 0x16b2017c14b094e 0x13202ac82b0882))) (q (q (w 0x584389407b81ce 0x1ca045c1670d9e 0x21c1f740738296 0x91c05b84a710b2) (w 0xbc0ed80e703aa 0xa82043c0730296 0x8cc228844b09ae 0x76c04382890572)) (q (w 0x52c073807b00e6 0x840aa4073805e 0x1cc017807b82a2 0x1ce039802f03ca) (w 0x1ee017807b03c9 0x87c11081df032d 0x25e2538142810f 0x176243805d0995)))) (q (q (q (w 0x52c25380930995 0x2b8c0b3874c8127 0x112c04a81230416 0x17445980730126) (w 0x52c04b84a701d2 0x58c2dc405d805e 0x44c08581150cbe 0x22cc039802f00ba)) (q (w 0x5aa02ec2330296 0x17403d4073805e 0x4b2039c07300bb 0x1b40ed808102e2) (w 0xbc03d805d00e6 0x4444e8402f8296 0x52c0ec805d857a 0x16c429980738026))) (q (q (w 0xc8c05a407b8966 0x12cc399800f0bca 0x12e40ee81f88103 0x9e412183b08127) (w 0x16bc3e383b90a1a 0x21ac357821107ae 0xa3c320863b0cee 0x1ec05a87d701a6)) (q (w 0x14440782ad0102 0x96c00787870e02 0x2da440084d70026 0xbdc1ba86da8103) (w 0x25b43cd871d00ca 0xab4009850504b6 0x1f1c3cf8051101e 0x12ac25487d70e76))))) (q (q (w 0x1e1c03d8081094e 0x2612040c701001e 0x25606782ad0346 0x12f425c8015023d) (w 0x17dc33f80f90522 0xab4309860f0c0e 0x2c409440158892 0xbdc086848f13c2)) (q (w 0x7f43e384a90a0a 0x3f408180150d0a 0x1ec3f9875d012a 0x14440780810eb6) (w 0x1e1c39d80cf0e3a 0x563cf8701001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119793849687142923019997385145995940298777),(2,1695927),(3,1695883),(4,16913260668),(5,14765441170),(6,5131994359914374254142538232578073),(7,1581239),(9,178),(10,7121253947253346541596),(11,1188994835135143942),(12,155185875094005305429377127042839549837335),(13,411078048925822023393198867443441444667426),(14,122060556394650),(15,8782530966035846037480816169443342),(16,123709487816849),(17,72846377850447738093035690),(18,71939609680763667063554191),(19,927847086958428193),(20,194067560849430),(21,74962256289212361784475745),(22,123155906789409),(23,1761313),(24,8486502173637977514081),(25,136343804395577),(26,71949293057327853681225703434213384214),(27,1695919),(29,86445796872620928569655343),(30,7627032830268672708767972214890575),(31,1843382),(32,66497635499878090183688332),(33,1080969474289303585),(34,794824606286236820655181135894),(35,1116998272918437945),(37,16980353224),(38,15503909014),(40,249),(41,1139544862251253963),(42,1896134748255715384),(43,299615645461932312132623532057),(44,139104395567159),(45,139104932995265),(46,999905232162128031),(47,279805884528870633537433624608),(49,549708850217639663341953867790),(51,7600927841610996506639),(54,123158187483160),(55,130869466852459754039705608),(56,1040432131384664214),(57,12953313313),(58,5821648315282515740462937895338009),(59,554661819595834264948295598105),(60,36574175471427282517827601),(61,7114334241),(62,1139547058119901341),(63,74225155842137),(65,71939572769261121202127019),(66,1008911880116715553),(67,8781483443984602022030),(68,76473708666583888547807389),(69,864776900026048537),(70,1179664),(71,16913317990),(73,34894689301104259678079943681692139542),(78,2064485),(82,1139543211909562401),(83,56831271426894235268499945912483307554),(84,34456525915544701768908806),(86,74961702841849758124490958),(87,4503239689708736480843299328073882),(89,139102986444981),(90,15168364726),(93,15167873171),(94,16980385974),(95,231450956193814),(99,5030631862445306370962464950312992),(101,138551351279677),(107,1116993322700849286),(108,1085494516138827951),(109,15168102547),(111,17530678889124769464139782),(119,5131994359914411147643331310567456),(122,15436538003),(125,8191178614880561406016),(130,118209446731926),(131,8191178614880561422481),(132,864770300876505137),(134,1139532765609566362),(140,101),(141,1139532765609935048),(142,12214255649),(144,8855365002463449587776),(149,1745107),(156,9335151500565276950684),(157,123709286916241),(158,8855473096552094556231),(159,139104328622261),(160,8523418197380484743327),(164,36573216146142265327476761),(166,123709823778976),(168,105563720744993),(169,29319661219454987001913369),(170,105563720646689),(174,123155906691105),(179,85771571175457),(181,123158188490785),(186,8191142586083542515857),(191,16912711708),(195,623991300634986486338262065234),(196,123158187483167),(197,96723216019022085041291296),(200,5838921751),(201,194621209395299),(202,1080917242319331386),(204,98416089710726),(205,124804368777350),(206,1085491220020134100),(207,1013410532143898771),(208,1135033563759697991),(210,11806461178467179749408),(212,74960485190087913254469782),(215,279803768576604373966018437152),(216,14429667478),(219,10846928735012546469894),(221,9335169500119573987485),(222,15100797085),(223,15827851404130195791904),(224,255044967754003262176997064721),(225,1277980),(227,123158187687969),(229,15168364722),(232,76473561187222836313997518),(235,279794095989347741577211330592),(237,123158188392481),(241,1013406134097363089),(242,123158188507169),(243,12987052816778924843040),(244,1835104),(245,626471413245729475083998806154),(247,117659959279639),(248,105562780213279),(251,87971601817735),(252,36574286124867380379582496),(253,8117477204229461524614),(256,16175128735),(257,42041338606387068421567555897875750926),(258,1116998271308333089),(262,871584749544235018415329902624),(263,11142342363015744405542),(264,103367622153040725921095702),(265,15237960912789815353375),(266,100616052662419),(267,5838725143),(268,549708849627267291789582917646),(274,122105197422654854925770786),(280,2515288693821595278891962281033762),(281,1761491),(285,47690882111977470631171091330083586070),(286,139104328884437),(287,14429806731),(293,240186967199498103152007438358),(295,74961665957372658452152470),(298,9335065933273478987933),(299,7627097171416228316218063256559649),(300,139103322128538),(303,1035946125621125267),(304,12282405043),(305,15168323762),(306,100067639189650),(307,9150657022836784660655),(309,86867928629281),(310,8302034753247350784145),(312,8191345276104387821714),(314,20106885910746344471045829746059583510),(315,999895335282401419),(316,1117024664419123305),(317,122060556353675),(318,139103322112160),(319,1013430876330262673),(320,16376414418),(321,123709823721632),(322,8892344075504718160017),(323,1013430875927601309),(326,1823976541990764550),(330,37480390175749196260900892),(331,15235440819),(332,1805998431794724936),(333,1824012830304206920),(334,1728659),(337,139103389278421),(339,26296202859679909463449626),(340,1747451636638908488),(343,15089702383366206349318),(347,15052993577442286829597),(348,14497276054),(351,122060555919507),(352,31133418915283602346598425),(353,16376414423),(356,124258908291218),(367,1966192),(374,139103389016245),(375,122060556378318),(376,127243907094936548807204902),(384,34155733468823776722993184),(398,16912924726),(408,74961702850856957110714528),(412,1008923972396064826),(431,1080995317645164591),(439,34155991687204313848086545),(455,111611974123661),(456,34155733468823776454246414),(466,12322780866295170981919),(481,34155991682700714220716049),(489,15054083459546891345990),(496,106394622792125094088638496),(514,549706433878633453079281008662),(530,125),(556,8120705081),(574,16913006656),(576,117655865213017),(607,2064408),(619,1884387),(642,252),(652,23878683279857277890461727),(653,34155069282443334821085215),(668,106691651544554202632413198),(676,1139516820946133137),(685,34156139369260888915304480),(691,115),(704,16443400371),(714,15237447501882203758617),(721,569519521387309359251695526038),(723,66524346261559),(732,24),(744,37783396393906147640672288),(746,1572928),(755,968372336846889098),(756,927808048926826553),(762,15089887040847405711394),(764,3023169),(766,3547439),(768,3318025),(772,3514649),(775,3383583),(780,3547423),(783,11142297321521979711530),(793,1544801200426909752),(797,3383607),(801,3547447),(802,136345952133178),(808,3547457),(816,255042247670909137507758366745),(818,34156139369251542462447686),(822,3187027),(824,3383639),(825,3449175),(829,8523395679382683443335),(840,3481959),(844,1117015867252219962),(847,710654055225011279457386168352),(849,87971601817742),(851,14757953769650516557876),(853,1020139065046356348182167224352),(862,1080987069696835665),(863,3383631),(873,1884262),(891,100949106358957323512569887),(909,1035914786183626779),(912,279803768576604364068803043350),(913,9150404801458388541468),(939,1008886590141939808),(941,1425454),(951,15503966415),(955,16175128798),(965,136351656190009),(977,87971601719435),(991,8191178615430451437703),(1000,123159664599129),(1020,23878683284360327426474001),(1030,11806425149670160719904),(1045,3449209),(1047,3383599),(1050,36574286124865180886564896),(1052,13872496542763753201752),(1059,2810191),(1061,11806425149669892284448),(1064,1013406134097330321),(1066,11437526296992653131814),(1069,999886538987937931),(1077,3514721),(1080,3481935),(1094,26599578080260235488083990),(1096,122606015725596),(1123,1040432130981970062),(1130,3481969),(1132,11806208971939372072977),(1133,999914579822854282),(1134,1085473625216540847),(1140,1071952929722843274),(1146,13872496542762075086873),(1151,19647258430258388293386262),(1152,139104060407989),(1159,69521425950599287017750662),(1187,1013431976714641568),(1190,12987016787981636993041),(1194,12986944727638752886809),(1197,999917328870744214),(1201,806231205188165770),(1205,999920077649854668),(1212,29319698144468883111936022),(1218,16926990841650492131721238),(1219,26599578134303431016497166),(1220,29319698112917294823981078),(1234,10551929453568162258970),(1247,36574286156395326617550880),(1252,36573843362462369485094944),(1266,7464553199813961816979552584138841),(1271,849303339624973870246088081440),(1280,136354476007629),(1281,11806461196059701379097),(1286,7261830577983853547571568783458310),(1287,103375628089503363965288518),(1288,4464548965583463874585),(1292,12618036865563303231567),(1297,1949855),(1315,130307027779789),(1324,10551929453568162258958),(1328,999920077649633427),(1332,12987052816778589241376),(1333,8781650092007912693775),(1336,1892559),(1355,34155733468823776722681870),(1368,1040432681274695830),(1370,11806208973588706598929),(1380,1080943079298834479),(1386,139101778206877),(1396,13577312602188029632529),(1398,12617969311018801094687),(1400,927828395126538267),(1402,12987070831177165439005),(1405,16913268832),(1418,16175194339),(1426,13577348635934797389872),(1429,1013430876531966156),(1430,1294366),(1440,16912728094),(1444,136345415245882),(1446,136354474958935),(1450,136354475982937),(1457,16175055023),(1460,15503966383),(1464,12987016787981637378080),(1466,86871888846983),(1488,1117019159009247337),(1492,13872496542763753201720),(1504,1687630),(1505,16913121358),(1523,1753174),(1550,26296534923593984359268377),(1555,10551893420373096783894),(1556,86441406191725022686732313),(1569,113643491624268673533354039),(1581,2031736),(1583,16913465464),(1586,1490998),(1589,927828388549615631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2397761 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x540bb81bb0a09 0x2ca00ac71d00a2 0x54040c505091e 0x2ec16440158e3a) (w 0x1340d8823309ae 0x1e1c06480d30fae 0x1a9a04ac701001e 0x3041ad83830532)) (q (w 0x2bd447a85af0186 0x3dc07c84bd0972 0x18ec304886b0d5e 0x159c12d828f0c82) (w 0x25e22482ad0026 0x1444078015012a 0x1fcc00787870e02 0x1445aa401580f6))) (q (q (w 0x25e204ac49f094e 0x129c5f340198032 0x28442e781f88133 0x36204dc2b50ba2) (w 0x98400785e304ce 0x30a403a81528143 0x2542f180a10eb6 0x1a2401a875a80eb)) (q (w 0x1d416f8b7104ea 0x46415a80950bc6 0x18ca01ac0d10026 0x1b4c14082110b1a) (w 0x5241fa803509ae 0xad45968bc101a2 0x175425584a9012a 0x3c2b38c5b0132)))) (q (q (q (w 0x1d62478718806b 0x79201ac03503d1 0xd600780350956 0x24c33f83f50b29) (w 0x18ec14740998972 0x4c23b825b0d56 0x28e01a8c648143 0x26c04c80a10011)) (q (w 0x28c62d81ef0f16 0x129c01a8be70956 0x1d1c0004009812a 0x25c00a825b0b92) (w 0x175459680130232 0x28c62d8009055a 0x12ac0f78be7012a 0x60f48035094e))) (q (q (w 0x2d042a4848f0111 0x12ac44881e502ba 0x40b281590296 0xb403e8afa8013) (w 0x240a584ab03ca 0x1442dc849f0002 0x283c33682a88003 0xb60438ab08013)) (q (w 0xd604982130cfd 0x2f0436981c10119 0x714038802c80fb 0x1c60008776805b) (w 0x29a2016c5530059 0x2fc32540298052 0x184c4d24087834a 0xaac04380bf05a6))))) (q (q (q (q (w 0x7c41f4814c8113 0x79c3cb40938296 0x13c47440958f4a 0x45b4404f918e) (w 0x9c423b80948133 0x261c30783f50cfe 0x26e000812f026e 0x714463823f11d1)) (q (w 0x184635875b0aa6 0x1e4c09782330432 0x13c23a40a18002 0x3f41fa8553038a) (w 0x2624125875b00c2 0x41df8721026e 0x9414b8218809f 0x154c0e2802d00c2))) (q (q (w 0x8ac00f40258002 0x324012875b00d6 0x4c3448619009e 0x2845f3869914d2) (w 0x1e5c03887a1077e 0x316c3cc87470f26 0x6640cd81ca803f 0x8cc24782bf04f6)) (q (w 0x146c16f40258002 0x7c04c875b1782 0x2643ad401f80e2 0x4bc0f2801e805b) (w 0x13e06e8088803f 0x2fa044c1b117cd 0x2dc402686810192 0x286023877d0c8a)))) (q (q (q (w 0x2845f380dd0051 0x1df402387a1077e 0x1c400f8c5b0f26 0x261416980868053) (w 0x4c026825b0192 0x3192043cc650556 0xa40438be7009e 0x7940f4801f18b6)) (q (w 0x1d8200fca71025e 0x79a014c18d041e 0xd606e8443006a 0x6a200fc01f0ba9) (w 0x258c17e80e3020a 0x9448085e104e2 0x2cac33d827b148e 0x42428233003a))) (q (q (w 0x2d24019869e804b 0xb7c28d803b8076 0x1d6c0388c5b1782 0x1214012809917ce) (w 0x1754282812f003e 0xa0c22e8254804b 0x544243802f0296 0x121c17785050002)) (q (w 0x7c097802502a2 0x9b2012c0050002 0x2f400f404f8882 0x55200fc505004a) (w 0xa12012c14b04fe 0x7d411840878002 0xacc1818b250ac2 0x1ba437f850f0562)))))) (q (q (q (q (q (w 0x28615a87030df6 0x23545d489e50b5d 0xc1c325864d1056 0xcc2051c0010a1e) (w 0x840c1813b0506 0x2d8a055c0010932 0x121403a40b18002 0x4075803080eb)) (q (w 0x2cc26b80b48167 0x8cc0d882590f2e 0x79a05bc7a701fa 0x4e433884770cfe) (w 0xbb41fa85811432 0x3f426b801311b6 0x143c9879d0f4e 0xc05b8be70886))) (q (q (w 0xe9205dc0010062 0xfd41b88a19108e 0x2ec247810d08e2 0x1e4c19b80fd0886) (w 0x1e7405b8be7000a 0x43d380b10eb6 0x1e5c242803a8177 0x2c43ad80bb0077)) (q (w 0x2f9c00287a7025e 0x2ee00f87a5016e 0xefc1c8813112f1 0x160402940c18886) (w 0x96424284710026 0x2ec3d080c10f2e 0x3f40028793066e 0x2dc5f3879d0f4e)))) (q (q (q (w 0x14e000801f0f4a 0x11dc2ef858108dd 0x694009803505ba 0x406e8443008a) (w 0xd405e8796806b 0x11c3be8be70f4a 0x1e943d380b700a6 0x6c201ac0fd003e)) (q (w 0x16040f540458166 0x1c7400988db091e 0x172407e80310006 0xe000800501fe) (w 0x1f1c04387f90119 0xc03a81e90e3a 0x1724058875b18b6 0x1416c82d301fe))) (q (q (w 0x11dc50887088007 0x1a4437b8a0c80a7 0x61c33a851310e2 0x11c41fa83711432) (w 0x18ac0c9805308de 0xabc14681a10d16 0x114008807f17ce 0x40c2e480fd0062)) (q (w 0x202414582d30202 0x40028bc30ed6 0x1d6c3fc86e280a7 0x1fbc2438b63010e) (w 0x206c3928bc300a6 0xb6416980ff0006 0x302001c001000a 0x1c6c578871f066e))))) (q (q (q (q (w 0x4c41254053825e 0x6da05bca97077e 0xc1c37b84f10566 0x64c32888710d22) (w 0x1a2c31586790cea 0x4f4157828d1432 0x40c05b87611006 0x17a44e440b78202)) (q (w 0x2dc3e487c50a1e 0x43423883f506e2 0x445f38053091e 0x3f4018804500fe) (w 0x116000828b01fe 0xb7c0f484590145 0x316c02280750da6 0x1416980ff0b92))) (q (q (w 0x159c00f80030a0a 0x3740444003806a 0x1c3c022c8ff0192 0xafc00540538e46) (w 0x112005c001091e 0x2c40d831d0556 0xb5c169800300a6 0xe07e803501fe)) (q (w 0x66201ac3c906dd 0x116000826304f6 0x2cc02284850f2d 0x11626b823301d6) (w 0x12c029c3350405 0x1ac022895b087e 0x8cc3d280b10eb6 0x4031404b8002)))) (q (q (q (w 0x1214010827080c7 0x1b3403187970043 0x4d430a88d515d2 0x1e5a031c001025e) (w 0xcd41b880ab0602 0x10fc220811b16ea 0x6c415c895b121e 0x1b3426b80450546)) (q (w 0x1e84287806300ca 0x4bc119825f0096 0x143c9879d0f4a 0xb0437740458002) (w 0xec00287930f3a 0x1e9409780b10eb6 0xee002804517ce 0x1fc2ad85350601))) (q (q (w 0x16e2025c0010062 0x12c3cb8485001a 0xec3d0850f0f3e 0x1e4c0228be7066e) (w 0x3600287a50f3a 0x256c21f847700a5 0xc403f80b30972 0x9c201dc0010466)) (q (w 0xec0f48485010e 0x2f0428c82290db6 0x4d4307867f18b6 0x2c43ad85c9025e) (w 0x4002825f0466 0x1140358bc0808b 0x116058875b000a 0x2f0424086610b71))))))) (q (q (q (q (q (q (w 0x1400f8c5b0da6 0x2f9c058875b0b92 0x7c001800d008a 0x20e4242804e808b) (w 0xa8c01d858d03d2 0x2f0436984d70586 0xf201dc001000a 0x1b6c01d8be70902)) (q (w 0x19cc46a867f15d2 0x184c30a860f1056 0x2f0436984d7026a 0xefc4df403b800a) (w 0xf6000802b00fe 0x163401e802103d1 0x316c26b82330586 0x145e082df01ea))) (q (q (w 0x85c44640218002 0x845f38481066e 0x9e401d80650db6 0x316c36982df1782) (w 0x7c00685c9008a 0x141409780050006 0xaac1538be6801b 0x4c63280b504b6)) (q (w 0xc00684d718b6 0x2862001c425003e 0x741fa8be70886 0x36000848f021a) (w 0x624001c0030ba9 0x9609780248043 0x1a6c2ed858d04ad 0x199c35f853b1056)))) (q (q (q (w 0x11ac1b8839f0cca 0x9c095850f066e 0x2ac02183b9040a 0xbc5f3814b04fa) (w 0x12fc0008151090e 0x5442438093011a 0x55c09780210dfe 0x9400f800302b6)) (q (w 0x4bc0a88021090e 0x144001c5d50006 0x8600085e4803f 0xfa012c1950f25) (w 0x169c05f4027801e 0x3740268be68077 0x540f4403d8192 0x1e92021c5c9002b))) (q (q (w 0x309c30980430076 0xf401380990eb6 0x3c63280511782 0x20404f82648077) (w 0xe403480df0026 0x1d1c0078a59134a 0x109414a403d822e 0x29a420583530706)) (q (w 0x19fc576842d012a 0xf4309860f0ce6 0x12cc5f380dd022e 0x4a01ec7a50f32) (w 0x26c1fa847714c2 0x19fc0308aed012a 0x184c307823b0ce6 0x11600084b301ba))))) (q (q (q (q (w 0xee000876f0075 0xfba025c26b0f2d 0x13e00084cd128e 0x12a029c07b0fcd) (w 0x9c01d812f0086 0xa4413480a88077 0xe40da80690526 0x70c04b85b88073)) (q (w 0xa7405c80dd021a 0x4fc05a826517ce 0x1e6426b85050026 0x1e5c007877d0076) (w 0x402180510f4a 0x4cc01c81368097 0x12a01cc6190c86 0x10c097879704d6))) (q (q (w 0x2e41d384048097 0x8c10e82650ae6 0x1534007824311ba 0x29ac09b40238002) (w 0x1a24022842d14d2 0x1d6c01c803d0cf2 0x1e742a680830046 0x16400987a50f2e)) (q (w 0x14434c804b0a0a 0x159c05a8be701ba 0x10c3be803b09ae 0x87a011c001001e) (w 0x1d6c03081b30a9e 0x190c01c81370526 0x84412886790c32 0x1e74011879300fa)))) (q (q (q (w 0x12c02887a50f2e 0x2f9c06e801304b6 0xec26b8567016a 0x29400780430efa) (w 0xfc097804b0a0a 0xe65968023801e 0xe4000805d0025 0xf600082768077)) (q (w 0x5044b5847707c1 0x405a823309ae 0x1b34322894c808b 0x1e43ce404b8f42) (w 0x16637786cd0f4a 0x16200cc3370031 0xec01c817b0086 0x19c29c405985be))) (q (q (w 0x17245e0804b1592 0xe40bd8a710d7a 0x5401d8b690eb6 0x7a4028800100b2) (w 0x12e0008142802b 0xafa02cc00112d5 0x42d1405d8002 0x18e000885a80c3)) (q (w 0xc2032c0010f7d 0x401540318002 0x19e00081068057 0x742034c00105dd) (w 0x4057406b8002 0x1e600080fa80eb 0x5d203dc001049d 0x400e407d8002)))))) (q (q (q (q (q (w 0x2d40698be68003 0x316c0e185b9012e 0x54007805b0232 0xec01c817709ae) (w 0x288c596401d8a0a 0x5400e854b0046 0x824048401583d2 0xe6428875a803b)) (q (w 0x1d6a01dc0b10eb5 0x78c3ad4037806e 0x1f603e875a80b7 0x2f9a01ec03d0eb5) (w 0x10c396402f805e 0x1cc00a40238046 0x10c3be40158046 0x3e013800f002a))) (q (q (w 0xbc053840b1431 0x19c44358b71096e 0x16bc35786b50d7e 0xbc432540158a1e) (w 0xa2c023878f1096 0x6d43d2850f001e 0x9e22180188047 0x8c30f82d503ad)) (q (w 0x1924417822b036a 0x3c23e402f9096 0x2633880088087 0x1e4c366850f0785) (w 0x71a039c79d0f42 0x63c0144081801e 0x202c115818a8053 0x29a401b80248107)))) (q (q (q (w 0x2f9c62186b510d6 0x1b4c26b850f016a 0xa2c62d87a10f1e 0x112012c00f00a2) (w 0x179c05f80070d02 0x4c145804d0192 0xb4012400780a2 0xa2c01f40258f2e)) (q (w 0x2f9a012c025006f 0x192c00380bf0322 0x8c396884b0f3a 0x941458003008e) (w 0x1e5c007878f0f42 0x202011c03700a2 0x1f2011c023006e 0x272417181c30216))) (q (q (w 0xbc01a87d10db6 0xaac13c8053016a 0xb7c2e486d3165a 0x135c2ea8c5b03d2) (w 0x3c00180230516 0x9940d5838e804b 0x2b5402e807d0082 0x16e2017c48f0216)) (q (w 0xbc38e82e3183a 0x4c12d80230b92 0x1754155800717ce 0x2fa017c28b001e) (w 0xbc041864b0322 0xaac029800717ce 0x316c0f485c9165a 0x3c00180250baa))))) (q (q (q (q (w 0x141402880230516 0x8e00785d4800f 0x2cb2003c037000d 0x1a001c00f0006) (w 0xa2c00540258076 0x190423b81be8017 0x2f9c3e8885501de 0x135c36980b5036a)) (q (w 0x7a401280230516 0x1a012c01304b6 0x1e62d802500e2 0x3c00585c90109) (w 0xa2c01f800700a6 0x3194003c50500a2 0x7e007801e8017 0x76c3ab80630e31))) (q (q (w 0x16002800a804b 0x16e200fc01f1659 0x1b4c62d83bf00ae 0xb401180051782) (w 0xa94030402d80a2 0x1d2c03f8233002a 0x3c3d780050f52 0x1400781210f6a)) (q (w 0x31a00ac02b01d2 0x18422082a5035e 0x5407482330572 0xb400f85670016) (w 0x8200ac051000a 0x9c3da402b86be 0x1d2c3d481210f5e 0x9e002800f0f1e)))) (q (q (q (w 0xce43ce850f00bd 0x143c3b3402f8f4a 0xefc5aa801900be 0x20342e180a08033) (w 0x1a0c0d7865111aa 0x83422185c90d12 0xefc0178019100e 0xb42b38027018e)) (q (w 0x14400a8be7000a 0x66074804c802b 0x9e00a801f0016 0x6a017c0051781) (w 0xa413782e105a2 0x137432885fd101a 0x2dc402f80330d12 0xbc1df8b4d035e))) (q (q (w 0x2f9c00a84e9000e 0xb4011822b004e 0x560f482df00a2 0x143d2803300e5) (w 0x53419780748037 0x121c085804f050e 0xfc00a402782f2 0x39408980d68053)) (q (w 0x8a016c03900b6 0x135c06d802d0036 0x6e00a801f0052 0x42457485f91569) (w 0x2345e081c31742 0xbe002800f0b92 0xce01e81f701ad 0xbc00d403582f2)))))))) (q (q (q (q (q (w 0x36c01a802d0046 0x5400f802909ae 0xca00dc05105be 0x35a014c179033e) (w 0x5f410a87a300ca 0x7ec024801c805b 0x42c35181f70096 0x6a00ec179090e)) (q (w 0x2b200dc0050056 0x98401381390b02 0x8f42428019005a 0x3c00185050026) (w 0x6c0058005002a 0x3c0ed401380a2 0x59c01140158026 0x18c06b40198052))) (q (q (w 0x3c0b5401b80ce 0xc0a580650036 0xb40038013023a 0x1c009811d0006) (w 0x22a00ac0150037 0x1400786f1004e 0x67c00e40238026 0x5400c802302ce)) (q (w 0x47400280030036 0x92001c0070026 0x144001401382e2 0x59c04586f08007) (w 0x76c0de801e802b 0x1c08e8079001e 0x4c0364019803e 0x4e08b814b03ee)))) (q (q (q (w 0x1b4c15a89ef0019 0x16e45e08c5b03d2 0x123c0008b550baa 0x7c0858005001e) (w 0x280402c40018a0a 0x3a415c823300f6 0x36002801f0016 0x1dc23b858d0271)) (q (w 0xf4a00dc00f1422 0x29a441a867f0ce2 0x104c0378688803b 0xadc14d895503f2) (w 0x741dd83bd002e 0x89c11285f50c02 0x11dc0354017856a 0x16b44aa83f50b1a))) (q (q (w 0x19c4415886b1432 0x14324864b0c9e 0x1d1c00b401d8006 0xba400e82e30616) (w 0x16e415a801b05d6 0xbb401883370022 0x4640f486d30fa2 0x70c2ea8bc118b6)) (q (w 0x3c01d8021162a 0x4002800b0006 0x22008c00d17ce 0x192423d84790a22) (w 0xad45018a111392 0x2bec0478443097e 0x68404e8c5f02fe 0x2f9c00880cb0086))))) (q (q (w 0x142b3800f001a 0x163402a40018002 0x1a409c864b033a 0xad424282ed11b2) (w 0x16e428285d518b6 0x288c01d8b15011a 0x1400781bd005a 0xc000801f0016)) (q (w 0x600f80030402 0x85400780130031 0x1c08e801f0296 0x4007816b0002) (w 0x6f401680148007 0x47400f800f0006 0x2880070002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h76 h93 h95 h97 h109 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2397761 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4153 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),(R u109 Z2102 109),Z3357⟩,⟨Z341,(R u82 Z1328 82),(R u109 Z2356 109),Z3760⟩,⟨Z630,Z1606,Z2639,(R (R Z3935 u76 76) u117 117)⟩,⟨Z817,(R u34 Z1911 34),Z2948,Z4039⟩⟩,⟨⟨(R u65 Z125 65),(R Z1181 u95 95),(R u98 Z2158 98),Z3493⟩,⟨(R u1 Z411 1),(R (R Z1392 u95 95) u123 123),(R u127 Z2414 127),Z3830⟩,⟨Z707,(R u34 (R u1 Z1668 1) 34),Z2681,Z3958⟩,⟨(R u82 Z902 82),(R (R Z1982 u47 47) u55 55),Z3015,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z225 65),Z1216,Z2223,Z3578⟩,⟨Z471,Z1433,Z2468,(R Z3895 u76 76)⟩,⟨Z772,Z1789,Z2794,Z3979⟩,⟨Z952,Z2020,(R u63 (R u61 Z3126 61) 63),Z4105⟩⟩,⟨⟨Z300,Z1265,(R Z2275 u76 76),Z3670⟩,⟨Z551,Z1502,(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z788,(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64),Z4009⟩,⟨(R u82 Z1009 82),Z2053,(R (R Z3227 u125 125) u128 128),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R Z2114 u97 97),Z3437⟩,⟨Z345,Z1337,(R u109 Z2361 109),Z3764⟩,⟨Z646,(R (R Z1630 u31 31) u64 64),(R Z2645 u123 123),(R Z3939 u76 76)⟩,⟨(R Z825 u76 76),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z4047⟩⟩,⟨⟨(R u65 Z129 65),Z1190,(R (R Z2191 u47 47) u59 59),Z3500⟩,⟨(R u1 Z423 1),Z1400,(R u127 (R u109 Z2422 109) 127),Z3848⟩,⟨Z720,(R u98 Z1735 98),Z2692,Z3963⟩,⟨(R u82 Z909 82),Z1996,(R (R Z3092 u59 59) u64 64),Z4067⟩⟩,⟨⟨(R u65 Z233 65),Z1223,Z2242,Z3614⟩,⟨Z512,(R Z1444 u76 76),(R Z2482 u128 128),Z3900⟩,⟨(R Z776 u95 95),(R Z1794 u97 97),(R Z2804 u117 117),(R Z3986 u93 93)⟩,⟨Z963,Z2031,(R u63 (R u61 Z3139 61) 63),Z4110⟩⟩,⟨⟨Z317,(R u18 Z1290 18),(R u109 Z2320 109),Z3684⟩,⟨Z557,Z1512,Z2594,(R Z3920 u76 76)⟩,⟨Z792,(R u98 Z1839 98),Z2898,Z4014⟩,⟨Z1038,Z2057,Z3318,Z4137⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4161 u117 117),Z88,Z88⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3462⟩,⟨Z349,(R (R Z1366 u31 31) u59 59),Z2367,Z3789⟩,⟨(R u109 Z657 109),Z1646,Z2655,(R Z3945 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),Z2992,(R Z4051 u93 93)⟩⟩,⟨⟨Z186,Z1199,Z2200,Z3542⟩,⟨(R u65 Z441 65),Z1407,(R u127 Z2428 127),Z3860⟩,⟨Z735,(R u98 Z1742 98),Z2699,Z3969⟩,⟨(R u82 (R Z916 u66 66) 82),Z2007,Z3111,(R Z4074 u117 117)⟩⟩,⟨⟨Z244,Z1228,Z2255,Z3619⟩,⟨Z519,(R u61 Z1456 61),(R Z2487 u128 128),Z3906⟩,⟨Z780,Z1799,(R u127 Z2849 127),Z3995⟩,⟨(R u18 Z972 18),Z2042,(R u61 Z3187 61),Z4115⟩⟩,⟨⟨Z330,(R u18 Z1305 18),(R (R u109 Z2326 109) u125 125),Z3716⟩,⟨(R Z561 u76 76),Z1539,(R (R Z2620 u55 55) u59 59),(R Z3925 u76 76)⟩,⟨Z796,Z1852,(R Z2909 u128 128),Z4019⟩,⟨(R u18 Z1081 18),Z2061,Z3325,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z3467⟩,⟨Z401,Z1381,Z2371,Z3823⟩,⟨Z677,(R (R Z1656 u95 95) u128 128),Z2670,Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),Z2998,(R Z4057 u93 93)⟩⟩,⟨⟨(R u1 Z205 1),Z1211,(R Z2217 u123 123),Z3561⟩,⟨(R u65 Z449 65),Z1424,(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z751,Z1764,(R u61 Z2720 61),Z3975⟩,⟨Z940,Z2011,(R (R Z3119 u123 123) u128 128),Z4081⟩⟩,⟨⟨Z281,Z1233,(R Z2271 u76 76),Z3637⟩,⟨Z529,(R u61 Z1467 61),(R (R Z2539 u97 97) u117 117),Z3912⟩,⟨Z784,(R u34 Z1812 34),Z2859,Z4004⟩,⟨(R u82 Z998 82),Z2046,Z3223,Z4120⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2342,Z3724⟩,⟨Z590,Z1545,Z2627,(R Z3931 u76 76)⟩,⟨Z807,Z1882,(R u61 Z2917 61),Z4030⟩,⟨(R u82 Z1107 82),(R Z2089 u45 45),Z3335,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),(R u109 Z2103 109),Z3399⟩,⟨Z342,(R u82 Z1329 82),(R u109 Z2357 109),Z3761⟩,⟨Z632,Z1617,(R Z2641 u123 123),(R Z3936 u76 76)⟩,⟨Z818,(R u34 Z1916 34),Z2958,Z4041⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u98 Z2160 98),Z3495⟩,⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),(R u127 Z2416 127),Z3831⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),Z2682,Z3959⟩,⟨(R u82 Z903 82),(R (R Z1983 u47 47) u55 55),Z3017,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z227 65),Z1217,Z2229,Z3579⟩,⟨Z472,Z1438,Z2472,Z3896⟩,⟨(R Z773 u95 95),Z1790,Z2795,Z3980⟩,⟨Z960,Z2021,(R u63 (R u61 Z3128 61) 63),Z4107⟩⟩,⟨⟨Z308,Z1277,(R u109 Z2303 109),Z3671⟩,⟨Z554,Z1503,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨Z789,(R u98 Z1829 98),Z2888,Z4010⟩,⟨(R u82 Z1011 82),Z2054,(R u127 Z3260 127),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4158 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,(R u34 Z2122 34),Z3439⟩,⟨Z346,Z1341,(R u109 Z2363 109),Z3774⟩,⟨(R u109 Z648 109),(R (R Z1631 u31 31) u64 64),(R Z2646 u123 123),Z3940⟩,⟨(R Z829 u76 76),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4048⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨(R u1 Z424 1),Z1401,(R u127 (R u109 Z2424 109) 127),Z3849⟩,⟨Z721,(R u98 Z1736 98),Z2693,Z3964⟩,⟨(R u82 Z910 82),Z2003,(R (R Z3093 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z237 65),Z1224,Z2250,Z3616⟩,⟨Z513,(R Z1445 u76 76),(R Z2484 u128 128),Z3901⟩,⟨Z777,(R Z1795 u97 97),(R u127 Z2837 127),Z3987⟩,⟨Z966,Z2039,Z3177,Z4111⟩⟩,⟨⟨Z320,(R u18 Z1293 18),(R (R u109 Z2323 109) u125 125),Z3686⟩,⟨Z558,Z1514,(R (R Z2615 u55 55) u59 59),(R Z3921 u76 76)⟩,⟨Z793,(R u98 Z1840 98),Z2901,Z4015⟩,⟨(R (R Z1071 u93 93) u117 117),Z2058,Z3319,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4162,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3463⟩,⟨Z372,(R (R Z1367 u31 31) u59 59),Z2368,Z3791⟩,⟨(R u109 Z659 109),Z1649,Z2656,Z3946⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),Z2994,(R Z4053 u93 93)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1200,Z2203,Z3543⟩,⟨(R u65 Z443 65),Z1412,Z2435,Z3861⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2705 61),Z3970⟩,⟨Z917,Z2008,Z3112,Z4075⟩⟩,⟨⟨Z262,Z1229,Z2257,Z3620⟩,⟨Z522,(R u61 Z1457 61),Z2488,Z3907⟩,⟨Z781,(R u34 Z1800 34),(R u127 Z2850 127),Z3996⟩,⟨(R u18 Z982 18),Z2043,Z3220,Z4117⟩⟩,⟨⟨Z331,(R u18 Z1306 18),(R (R u109 Z2327 109) u125 125),Z3719⟩,⟨(R Z562 u76 76),Z1540,Z2621,(R Z3926 u76 76)⟩,⟨Z797,Z1868,(R Z2910 u128 128),Z4022⟩,⟨(R u18 Z1087 18),Z2062,Z3327,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1177 u95 95),(R u98 Z2152 98),Z3488⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2375,Z3826⟩,⟨Z690,(R (R Z1657 u95 95) u128 128),Z2678,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3003,(R Z4058 u93 93)⟩⟩,⟨⟨(R u1 Z207 1),Z1212,(R Z2219 u123 123),Z3572⟩,⟨(R u65 Z450 65),Z1425,(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨Z755,Z1777,Z2753,(R Z3976 u117 117)⟩,⟨Z941,Z2013,(R (R Z3120 u123 123) u128 128),Z4085⟩⟩,⟨⟨(R Z295 u66 66),Z1235,(R Z2272 u76 76),Z3639⟩,⟨Z530,(R Z1468 u31 31),(R u34 (R u18 Z2551 18) 34),(R Z3913 u117 117)⟩,⟨Z785,(R u34 Z1815 34),(R (R Z2880 u55 55) u64 64),Z4006⟩,⟨(R u82 Z999 82),Z2047,(R (R Z3224 u125 125) u128 128),Z4121⟩⟩,⟨⟨Z335,(R u82 Z1322 82),Z2344,Z3745⟩,⟨Z591,Z1546,Z2632,(R Z3932 u76 76)⟩,⟨Z811,(R u109 Z1887 109),(R u61 Z2918 61),Z4032⟩,⟨(R u82 Z1109 82),(R u109 Z2091 109),Z3337,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),Z2106,Z3417⟩,⟨Z343,(R u82 Z1331 82),(R u109 Z2358 109),Z3762⟩,⟨(R Z643 u45 45),Z1623,(R Z2642 u123 123),(R Z3937 u76 76)⟩,⟨Z819,(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125),Z4043⟩⟩,⟨⟨(R u65 Z127 65),Z1184,(R u98 Z2161 98),Z3496⟩,⟨(R u1 Z417 1),Z1394,(R u127 Z2418 127),Z3832⟩,⟨Z718,(R u34 Z1723 34),Z2690,Z3960⟩,⟨(R u82 Z906 82),(R (R Z1984 u47 47) u55 55),Z3071,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1218,Z2230,Z3591⟩,⟨(R Z484 u2 2),(R Z1441 u76 76),Z2474,Z3897⟩,⟨(R Z774 u95 95),Z1791,Z2799,Z3984⟩,⟨Z961,Z2025,(R u63 (R u61 Z3135 61) 63),Z4108⟩⟩,⟨⟨Z309,(R Z1282 u93 93),(R u109 Z2307 109),Z3680⟩,⟨Z555,Z1504,(R u98 (R u82 Z2586 82) 98),(R Z3918 u76 76)⟩,⟨Z790,(R u98 Z1836 98),Z2895,Z4012⟩,⟨Z1021,Z2055,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4159 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1135,(R u34 Z2125 34),Z3445⟩,⟨Z347,(R (R Z1363 u31 31) u59 59),(R u109 Z2364 109),Z3784⟩,⟨(R u109 Z651 109),Z1643,Z2647,Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z2965,Z4049⟩⟩,⟨⟨Z141,Z1192,(R (R Z2195 u47 47) u59 59),Z3536⟩,⟨(R u1 Z426 1),Z1404,(R u127 Z2425 127),Z3854⟩,⟨Z722,(R u98 Z1737 98),Z2696,(R Z3965 u93 93)⟩,⟨(R u82 Z912 82),Z2005,(R (R Z3094 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z238 65),Z1225,Z2252,Z3617⟩,⟨Z517,(R Z1446 u76 76),(R Z2485 u128 128),(R Z3902 u93 93)⟩,⟨Z778,(R Z1796 u97 97),(R u127 Z2840 127),Z3988⟩,⟨Z967,Z2040,(R u61 Z3183 61),Z4112⟩⟩,⟨⟨Z328,(R u18 Z1297 18),(R u109 Z2324 109),Z3697⟩,⟨(R Z559 u76 76),Z1516,(R (R Z2616 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨Z794,(R u98 Z1841 98),(R Z2906 u128 128),Z4016⟩,⟨(R (R Z1074 u93 93) u117 117),Z2059,Z3321,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3464⟩,⟨Z378,Z1369,Z2369,Z3794⟩,⟨(R Z665 u93 93),(R (R Z1654 u95 95) u128 128),Z2664,Z3949⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),Z2995,(R Z4054 u93 93)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1202,Z2205,Z3559⟩,⟨(R u65 Z446 65),Z1413,Z2446,Z3863⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,(R u61 Z2708 61),Z3972⟩,⟨Z935,Z2009,Z3113,Z4077⟩⟩,⟨⟨Z275,Z1231,Z2261,Z3632⟩,⟨Z524,(R u61 Z1465 61),Z2513,Z3909⟩,⟨Z782,(R u34 Z1803 34),(R u127 Z2852 127),Z3999⟩,⟨(R u18 Z983 18),Z2044,Z3221,Z4118⟩⟩,⟨⟨Z332,(R u18 Z1308 18),(R (R u109 Z2328 109) u125 125),Z3721⟩,⟨(R Z563 u76 76),Z1541,Z2624,(R Z3928 u76 76)⟩,⟨Z805,(R Z1877 u45 45),(R Z2911 u128 128),Z4025⟩,⟨(R u18 Z1094 18),Z2064,Z3328,(R Z4144 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1179 u95 95),(R u98 Z2154 98),Z3489⟩,⟨Z405,(R (R Z1390 u95 95) u123 123),Z2381,Z3828⟩,⟨Z700,(R u34 (R u1 Z1663 1) 34),Z2679,(R Z3956 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1965,Z3004,(R Z4059 u93 93)⟩⟩,⟨⟨(R u1 Z211 1),Z1213,(R Z2221 u123 123),Z3575⟩,⟨(R u65 Z452 65),Z1427,(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨Z757,Z1778,Z2778,Z3977⟩,⟨Z948,Z2016,(R (R Z3122 u123 123) u128 128),(R Z4093 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1260,(R Z2273 u76 76),Z3641⟩,⟨Z531,Z1500,(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨Z786,(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),(R Z4007 u117 117)⟩,⟨(R u82 Z1000 82),Z2051,(R (R Z3225 u125 125) u128 128),Z4122⟩⟩,⟨⟨Z336,(R u82 Z1323 82),Z2345,Z3756⟩,⟨Z618,(R Z1547 u93 93),Z2633,(R Z3933 u76 76)⟩,⟨Z812,(R u109 Z1893 109),(R u61 Z2919 61),(R Z4034 u93 93)⟩,⟨(R u82 Z1113 82),Z2093,Z3339,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R u109 Z2109 109),Z3434⟩,⟨Z344,(R u82 Z1332 82),(R u109 Z2359 109),Z3763⟩,⟨Z645,(R (R Z1629 u31 31) u64 64),(R Z2644 u123 123),(R Z3938 u76 76)⟩,⟨Z823,Z1929,(R (R Z2960 u123 123) u125 125),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1187,Z2170,Z3498⟩,⟨(R u1 Z421 1),Z1399,(R u127 (R u109 Z2420 109) 127),Z3847⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2691,Z3962⟩,⟨(R u82 Z907 82),Z1988,Z3091,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1222,Z2233,Z3613⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1443 u76 76),Z2476,Z3899⟩,⟨(R Z775 u95 95),Z1792,(R Z2802 u117 117),(R Z3985 u93 93)⟩,⟨Z962,Z2028,(R u63 (R u61 Z3137 61) 63),(R Z4109 u117 117)⟩⟩,⟨⟨Z310,(R Z1286 u93 93),(R u109 Z2309 109),Z3683⟩,⟨Z556,Z1510,(R u98 (R u82 Z2587 82) 98),(R Z3919 u76 76)⟩,⟨Z791,(R u98 Z1837 98),Z2897,Z4013⟩,⟨Z1037,Z2056,Z3317,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4160 u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3460⟩,⟨Z348,(R (R Z1364 u31 31) u59 59),(R u109 Z2365 109),Z3787⟩,⟨(R u109 Z653 109),Z1644,Z2652,Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z2990,(R Z4050 u93 93)⟩⟩,⟨⟨(R Z164 u2 2),Z1197,(R (R Z2196 u47 47) u59 59),Z3540⟩,⟨(R u65 Z434 65),Z1406,(R u127 Z2427 127),Z3858⟩,⟨Z724,(R u98 Z1739 98),Z2697,Z3966⟩,⟨(R u82 Z914 82),Z2006,(R (R Z3096 u59 59) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z239 65),Z1226,Z2254,Z3618⟩,⟨Z518,(R u61 Z1454 61),(R Z2486 u128 128),Z3903⟩,⟨Z779,(R Z1798 u97 97),(R u127 Z2841 127),Z3994⟩,⟨(R u18 Z971 18),Z2041,(R u61 Z3184 61),Z4113⟩⟩,⟨⟨Z329,(R u18 Z1299 18),(R (R u109 Z2325 109) u125 125),Z3706⟩,⟨(R Z560 u76 76),Z1538,(R (R Z2619 u55 55) u59 59),(R (R Z3924 u76 76) u93 93)⟩,⟨Z795,Z1850,(R Z2907 u128 128),(R Z4018 u93 93)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2060,Z3324,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1165,(R u98 Z2148 98),Z3465⟩,⟨Z383,Z1370,Z2370,Z3813⟩,⟨Z671,(R (R Z1655 u95 95) u128 128),Z2665,Z3950⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z2997,(R Z4056 u93 93)⟩⟩,⟨⟨Z194,Z1210,Z2211,Z3560⟩,⟨(R u65 Z447 65),Z1421,(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨(R (R Z749 u31 31) u47 47),Z1763,(R u61 Z2717 61),Z3974⟩,⟨Z938,Z2010,(R (R Z3118 u123 123) u128 128),Z4078⟩⟩,⟨⟨Z276,Z1232,Z2266,Z3635⟩,⟨Z525,(R u61 Z1466 61),(R (R Z2537 u97 97) u117 117),Z3911⟩,⟨Z783,(R u34 Z1811 34),(R Z2855 u117 117),Z4000⟩,⟨(R u82 Z997 82),Z2045,Z3222,(R Z4119 u117 117)⟩⟩,⟨⟨Z333,(R u82 Z1316 82),Z2329,Z3722⟩,⟨Z588,Z1542,Z2626,(R Z3929 u76 76)⟩,⟨Z806,(R u109 Z1880 109),Z2912,(R Z4029 u117 117)⟩,⟨(R u82 Z1103 82),Z2068,Z3333,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1180 u95 95),(R u98 Z2157 98),Z3491⟩,⟨Z406,(R Z1391 u123 123),(R u127 (R u109 Z2411 109) 127),Z3829⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),Z2680,Z3957⟩,⟨(R u82 Z901 82),(R (R Z1979 u47 47) u55 55),Z3013,(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1215,(R Z2222 u123 123),Z3577⟩,⟨Z459,Z1429,Z2463,Z3881⟩,⟨Z759,Z1780,Z2793,Z3978⟩,⟨Z951,Z2019,(R u63 (R u61 Z3125 61) 63),Z4103⟩⟩,⟨⟨(R Z299 u66 66),Z1264,(R Z2274 u76 76),Z3663⟩,⟨Z550,Z1501,(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z787,(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),(R Z4008 u117 117)⟩,⟨(R u82 Z1007 82),Z2052,(R (R Z3226 u125 125) u128 128),Z4123⟩⟩,⟨⟨Z340,(R u82 Z1325 82),(R Z2354 u45 45),Z3758⟩,⟨Z621,(R Z1551 u93 93),Z2636,(R Z3934 u76 76)⟩,⟨Z813,(R (R Z1901 u97 97) u117 117),Z2947,Z4035⟩,⟨(R u82 Z1114 82),(R u109 Z2096 109),Z3352,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
