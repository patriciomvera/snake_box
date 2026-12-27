import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (lf 32438747488267) (lf 1646665) (lf 130307900334283)) (node (node (lf 43433863553039) (lf 126456051843126) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526737) (lf 16175079629) (lf 134706483601589)) (node (lf 963870386017198214) (lf 1396146674501730326) (lf 118211594469526) (lf 3277083)) (node (lf 53330676293657) (lf 4094124061) (lf 6376054863) (lf 3359055))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 1053944579064422538) (lf 58829979607051) (lf 7584194605)) (node (node (lf 10035244966473436872716) (lf 123158187999296) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 8855301943827497320592) (lf 50033618214931) (lf 16712106168)) (node (lf 828750302635278484) (lf 35737953558553) (lf 103972048137830297449857048) (lf 3244331)) (node (lf 368681) (lf 1581239) (lf 15705358563) (lf 3473755))) (node (node (node (lf 1138699) (lf 128653061865496) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 1679437) (lf 16175177961)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 1089990970819895442) (lf 1056865)) (node (lf 120409073885339) (lf 106115288703129) (lf 120410617757850) (lf 3424567)) (node (lf 10847144912192706764806) (lf 12953559201) (lf 127558852591782) (lf 3457383))) (node (node (node (lf 7453250302387237781643) (lf 1753174) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 1504253957890457670) (lf 134156727894226)) (node (lf 30238247673875) (lf 12685058227) (lf 1761367) (lf 3350935)) (node (lf 121508719730837) (lf 1414162721943142426) (lf 123709890977997) (lf 3440961)) (node (lf 7046832169) (lf 56630151012359) (lf 136904835915977) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 10994520702001000833034) (lf 1646791) (lf 129758144512202)) (node (node (lf 96216999387275) (lf 105565599039546) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 15101141137) (lf 136355885252788)) (node (lf 48930482233367) (lf 101717107957911) (lf 53332287348809) (lf 3293473)) (node (lf 88521223381137) (lf 4094074909) (lf 106390194929471084095537184) (lf 3490127))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 11879456905) (lf 133053792796736) (lf 11879456905) (lf 11879456905)) (lf 32439284441139) (lf 120410953392339) (lf 7852630109)) (node (lf 1269787) (lf 35737953542169) (lf 12765570287955625000986) (lf 3408175)) (node (lf 1482921) (lf 1499311) (lf 57731273482311) (lf 3375457))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 6241755149) (lf 1990771)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 837769598330101906) (lf 6241820755) (lf 8658034753)) (node (lf 981886983818403986) (lf 136902151184553) (lf 6510321755) (lf 3211577)) (node (lf 127005875364007) (lf 869298094524989600) (lf 62129454243913) (lf 3342697))) (node (node (node (lf 95117487743115) (lf 1917034) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622097) (lf 13893198023) (lf 133605831098546)) (node (lf 10256632912558071889926) (lf 12416622741) (lf 52232775720983) (lf 3514795)) (node (lf 8117414157133615939724) (lf 12550824091) (lf 123709890928797) (lf 3547567)) (node (lf 11342766217) (lf 118211393167559) (lf 132506789159081) (lf 3359091)))) (node (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 1646729) (lf 1062978719843958954)) (node (node (lf 113811198713999) (lf 123157785346106) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607917) (lf 1008919579920498832) (lf 66528305946681)) (node (lf 84122774184073) (lf 12282388631) (lf 66526426882073) (lf 3260709)) (node (lf 123705863938193) (lf 106115557187741) (lf 15101304993) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 129207314800843) (lf 130307833036972)) (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 120410819158163) (lf 1711438234930479196)) (node (lf 50031738707987) (lf 66524816023577) (lf 121510733439131) (lf 3522863)) (node (lf 30239724216359) (lf 35738222010401) (lf 1612345848116297766) (lf 3514795))) (node (node (node (lf 11476770955) (lf 123155772080156) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 1810637) (lf 1666395641519816786)) (node (lf 86321931657363) (lf 1482805) (lf 7852499029) (lf 3162371)) (node (lf 33537319477275) (lf 1531963) (lf 6510321749) (lf 3391803)) (node (lf 1035923583082487942) (lf 1745097) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 105564793733166) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672337) (lf 16174932173) (lf 66528306159669)) (node (lf 100615582834823) (lf 16443154581) (lf 12617996333166656897094) (lf 3244303)) (node (lf 18143888220177) (lf 35738222026805) (lf 1008927827197264028) (lf 3293509)) (node (lf 15637815465) (lf 127007083520135) (lf 1117024664621220008) (lf 3506547)))) (node (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 58829174317131) (lf 62129722712109)) (node (node (lf 927837190414786698) (lf 133053390143546) (lf 927837190414786698) (lf 927837190414786698)) (lf 132503030800529) (lf 1080987069563076752) (lf 13872528070710125068344)) (node (lf 101715631349909) (lf 35737953558581) (lf 53332287234073) (lf 3211559)) (node (lf 123708011454617) (lf 106115557073053) (lf 194620672491619) (lf 3211609))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 1053962173398221003) (lf 1657395039200706664)) (node (node (lf 10134659219) (lf 128657491050586) (lf 10134659219) (lf 10134659219)) (lf 11289920815357093109778) (lf 133605092909203) (lf 1056863)) (node (lf 102814874558611) (lf 136901614297269) (lf 990912328639266970) (lf 3309875)) (node (lf 56628540203047) (lf 11806492703664571351072) (lf 128108608643239) (lf 3342691))) (node (node (node (lf 13624270987) (lf 1490998) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 14832738445) (lf 134706483716307)) (node (lf 810733705035423890) (lf 4094107701) (lf 16443482325) (lf 3260675)) (node (lf 121506572230805) (lf 32439015923739) (lf 6510321693) (lf 3244349)) (node (lf 3288670247) (lf 47834058006599) (lf 13282196226605859799080) (lf 3309933))) (node (node (node (lf 918828892453732493) (lf 105565330604086) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446929) (lf 13893181585) (lf 8121131061)) (node (lf 118209782145159) (lf 31339772796951) (lf 118211661586583) (lf 3277079)) (node (lf 53328528777233) (lf 33539064504349) (lf 6510338135) (lf 3342663)) (node (lf 1400875) (lf 127008023044231) (lf 1630362445917470794) (lf 3252619))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 5973286983) (lf 130307900334251)) (node (node (lf 43433863536651) (lf 128655075131446) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849709) (lf 15101173905) (lf 136905641074869)) (node (lf 963870385950048390) (lf 1396146124410372118) (lf 14430027926) (lf 3293467)) (node (lf 53330676293649) (lf 4362575925) (lf 1843297) (lf 3408207))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 12175328513094859710474) (lf 7315497005)) (node (node (lf 10035244966473436872712) (lf 126456722931776) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 8855301943827497287824) (lf 63227757748243) (lf 136905574121656)) (node (lf 828746454143238280) (lf 66524816023607) (lf 1794139) (lf 3309867)) (node (lf 434217) (lf 1581231) (lf 16242229475) (lf 3490139))) (node (node (node (lf 1812062219) (lf 131951596797976) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 6241755211) (lf 16175177905)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 1089990970954113170) (lf 1056833)) (node (lf 120409073868947) (lf 136902151184565) (lf 1810525) (lf 3473719)) (node (lf 127005338443943) (lf 12953526449) (lf 127008761233574) (lf 3539303))) (node (node (node (lf 15944059559947) (lf 1785946) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622121) (lf 1504253957890457614) (lf 134156727894194)) (node (lf 47832447000599) (lf 12148170901) (lf 52232775721043) (lf 3416479)) (node (lf 6936696433977169445004) (lf 12685107379) (lf 123709890977949) (lf 3473729)) (node (lf 7046897705) (lf 56630687883271) (lf 136904835915945) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (lf 10994736874783114616842) (lf 15638012103) (lf 129758144512170)) (node (node (lf 113809185431691) (lf 113262180548666) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607919) (lf 16174882961) (lf 2039929)) (node (lf 48932092846103) (lf 12416639143) (lf 66526963769431) (lf 3178789)) (node (lf 106113677893785) (lf 4094009373) (lf 12987084341976450695200) (lf 3162451))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 129207314784459) (lf 130307900154029)) (node (node (lf 6493974569610265067656) (lf 136352327729216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610018867) (lf 133605092925651) (lf 7852630077)) (node (lf 32437539397651) (lf 66524816023605) (lf 12765570287955624935450) (lf 3440943)) (node (lf 1482925) (lf 105565600006318) (lf 57731273482279) (lf 3408225))) (node (node (node (lf 5033385995) (lf 105563585773596) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 1679563) (lf 64329148555347)) (node (node (lf 14161436819) (lf 136355146301546) (lf 14161436819) (lf 14161436819)) (lf 1089971177462849682) (lf 7852433491) (lf 8657969249)) (node (lf 981886983818403978) (lf 136902151184537) (lf 53332555816989) (lf 3277113)) (node (lf 127005338427527) (lf 630857) (lf 62129454243881) (lf 3359083))) (node (node (node (lf 95118293049483) (lf 1966192) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446959) (lf 13893165199) (lf 2007157)) (node (lf 10256777027746147745798) (lf 16443187381) (lf 48934106488855) (lf 3547567)) (node (lf 8117414155484147122316) (lf 12550758555) (lf 123709890863261) (lf 3178821)) (node (lf 15637749927) (lf 127007486189767) (lf 136904835670185) (lf 3391859)))) (node (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 15638012041) (lf 129207784521898)) (node (node (lf 113811198697611) (lf 126456320278586) (lf 113811198697611) (lf 113811198697611)) (lf 132503030833297) (lf 1080977173958426768) (lf 66527500640313)) (node (lf 101715094462613) (lf 12282290327) (lf 66526963769429) (lf 3309861)) (node (lf 123708011454621) (lf 103916399665309) (lf 15101296800) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 128652524994576) (lf 92919001325703) (lf 92919001325703)) (lf 12684992683) (lf 120410416439435) (lf 131957301805228)) (node (node (lf 5570224147) (lf 131955220676686) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 133604958691475) (lf 1711438234930479164)) (node (lf 50031738707979) (lf 94300641405253634983526424) (lf 121510733373595) (lf 3211569)) (node (lf 56628003282983) (lf 35738221944865) (lf 1612345848116068390) (lf 3539297))) (node (node (node (lf 13624254603) (lf 128653330300956) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 1941709) (lf 1666395641519816754)) (node (lf 117108257235091) (lf 3825639475) (lf 14832804051) (lf 3187075)) (node (lf 51129237069845) (lf 33539064487979) (lf 53332555767837) (lf 3440955)) (node (lf 1035927981128999046) (lf 1745101) (lf 66528037642281) (lf 3506539))) (node (node (node (lf 112711552966797) (lf 123156980039726) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 13893214353) (lf 7852679253)) (node (lf 118207768879239) (lf 9002857885867424759956) (lf 12617996333166656897046) (lf 3490065)) (node (lf 35736342732825) (lf 35738222026797) (lf 995415378645057692) (lf 3342661)) (node (lf 15637881001) (lf 127008023109831) (lf 1925227) (lf 3539315)))) (node (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 58829979639883) (lf 7315742797)) (node (node (lf 927837190414786694) (lf 136351925076026) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 1728595) (lf 13872528070709319761976)) (node (lf 101715094446217) (lf 31339772813337) (lf 66526963769369) (lf 3309863)) (node (lf 123708011454609) (lf 864795044787683500) (lf 194621209362531) (lf 3359067))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 11879686285) (lf 981897982156300426) (lf 13577380161132188991536)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 133605361344659) (lf 25636634718)) (node (lf 120407060603027) (lf 136902151184567) (lf 120960977617050) (lf 3391797)) (node (lf 56628003266567) (lf 11806492703664571285536) (lf 127558852821190) (lf 3359079))) (node (node (node (lf 11476885643) (lf 1523770) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 15906480269) (lf 134706483716275)) (node (lf 954862087250813074) (lf 7852204085) (lf 14832803989) (lf 3285391)) (node (lf 121508719730843) (lf 1414163272303001642) (lf 6241820701) (lf 3350935)) (node (lf 3825541159) (lf 56630151028807) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 1171471) (lf 113261912113206) (lf 1171471) (lf 1171471)) (lf 91882494582086001678942224) (lf 16175079631) (lf 13724918087124272185396)) (node (lf 819738705199775878) (lf 30239992635415) (lf 14430126278) (lf 3293463)) (node (lf 53330676293661) (lf 4094124085) (lf 6510338127) (lf 3162443)) (node (lf 32438747504683) (lf 963883583378350214) (lf 1630362445917470762) (lf 3375481))))) (node (node (node (node (node (lf 141838208024582) (lf 3187075) (lf 141838208024582) (lf 141838208024582)) (lf 58827026554891) (lf 7047028807) (lf 130307900137643)) (node (node (lf 43433863536647) (lf 131953610063926) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783081) (lf 16174915729) (lf 136355885498580)) (node (lf 1253401) (lf 12416639155) (lf 118211594469526) (lf 3178785)) (node (lf 10625612834976674545680) (lf 4362575917) (lf 53332555800609) (lf 3440975))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 12175328519691929477130) (lf 13429734148749316948012)) (node (node (lf 10035244966473436856328) (lf 128655746220096) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 8855301943827363070096) (lf 12470512451469814947858) (lf 16712007864)) (node (lf 828750302635278472) (lf 66524279136297) (lf 51133398278171) (lf 3326251)) (node (lf 160532187676712) (lf 1532087) (lf 16242262243) (lf 3539291))) (node (node (node (lf 2885804043) (lf 136349643374616) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 7315497035) (lf 16175145137)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 1744981) (lf 8658034801)) (node (lf 120409073868939) (lf 136901614280857) (lf 53332555817045) (lf 3506487)) (node (lf 127005875314855) (lf 12953526433) (lf 1908841) (lf 3211625))) (node (node (node (lf 24740957921293) (lf 1835104) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 1504253957890424846) (lf 134156727763122)) (node (lf 47832446984211) (lf 16443154611) (lf 48934106587159) (lf 3449251)) (node (lf 8117288054694580748428) (lf 12685107355) (lf 121510733455517) (lf 3506497)) (node (lf 11879653543) (lf 12027736546106405347334) (lf 136905372803273) (lf 3482023)))) (node (node (node (node (lf 9799024774) (lf 3416479) (lf 9799024774) (lf 9799024774)) (lf 10994736881380184383498) (lf 13490512009) (lf 1062978719843958954)) (node (node (lf 96216999387271) (lf 117660227125306) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 16175079569) (lf 66528306077785)) (node (lf 48932092846089) (lf 12416639127) (lf 53332287348761) (lf 3195173)) (node (lf 123705863938201) (lf 95507501207548606221221916) (lf 12987084341976450662432) (lf 3293523))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 120410282221707) (lf 132507057627309)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 118211795902611) (lf 7852499005)) (node (lf 32437539397643) (lf 35737953443865) (lf 12765570287405265141786) (lf 3457327)) (node (lf 12081004712) (lf 1581121) (lf 57731273252903) (lf 3440993))) (node (node (node (lf 9597722763) (lf 113260167282716) (lf 9597722763) (lf 9597722763)) (lf 25841409253391) (lf 14832738507) (lf 64329148424243)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1089973376486105234) (lf 6241853525) (lf 8657969217)) (node (lf 981886983751221386) (lf 136901614182553) (lf 6241869909) (lf 3309881)) (node (lf 127005875298439) (lf 178126521466952) (lf 66527500755017) (lf 3391851))) (node (node (node (lf 112710479093899) (lf 1982578) (lf 112710479093899) (lf 112710479093899)) (lf 62125695688721) (lf 113813011087502) (lf 8121131123)) (node (lf 100615582834835) (lf 12685058197) (lf 52232641470535) (lf 3383707)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 1008927827197329612) (lf 3195205)) (node (lf 12416589993) (lf 127008023060679) (lf 1080992019110232232) (lf 3424627)))) (node (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 1663051) (lf 1941613)) (node (node (lf 113811198697607) (lf 128655343566906) (lf 113811198697607) (lf 113811198697607)) (lf 106114751733905) (lf 1080987069697327248) (lf 13872528070710125199448)) (node (lf 101715631349911) (lf 828762948696850582) (lf 53332287332377) (lf 3326245)) (node (lf 106113677861009) (lf 103916399599773) (lf 1859683) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 131951059927056) (lf 110511187370119) (lf 110511187370119)) (lf 11611234445) (lf 129206509461643) (lf 1974385)) (node (node (lf 3422773267) (lf 133055269191766) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 133605361377491) (lf 1711438234930348092)) (node (lf 10404224881745549475850) (lf 94300641436780481642561560) (lf 120410684874907) (lf 3162419)) (node (lf 56628540153895) (lf 35737953509409) (lf 1612345298024710182) (lf 3162467))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 1679501) (lf 1666395641519685682)) (node (lf 99516339658901) (lf 4094074931) (lf 16443416787) (lf 3195139)) (node (lf 51131384569883) (lf 33539064487963) (lf 6510321741) (lf 3506491)) (node (lf 1035927981531652230) (lf 14228750536) (lf 13282160193960348811304) (lf 3539307))) (node (node (node (lf 918820095555379338) (lf 131953073193006) (lf 918820095555379338) (lf 918820095555379338)) (lf 62126769446953) (lf 15101190345) (lf 7852679221)) (node (lf 118209782161559) (lf 1499191) (lf 12617996333166656798742) (lf 3522833)) (node (lf 53328528777241) (lf 35738222026781) (lf 1008927826794610844) (lf 3162439)) (node (lf 15637749897) (lf 118211393151111) (lf 59930564976683) (lf 3309941)))) (node (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 837765199746654346) (lf 50033081278475) (lf 7315742765)) (node (node (lf 1187857) (lf 113262583201856) (lf 1187857) (lf 1187857)) (lf 8855301943827497320616) (lf 63227757764691) (lf 16712106216)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 66526426767385) (lf 3326247)) (node (lf 864779649611399312) (lf 851282596235411612) (lf 194621209395299) (lf 3391835))) (node (node (node (lf 900812294115631238) (lf 105563317338136) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 1053955576194228362) (lf 1657395039200706608)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 981902380739747986) (lf 1056889)) (node (lf 102814874558603) (lf 101717107875993) (lf 120960977551514) (lf 3359031)) (node (lf 56628540137479) (lf 11806492703664302850080) (lf 127558852821158) (lf 3408231))) (node (node (node (lf 13624369291) (lf 1572928) (lf 13624369291) (lf 13624369291)) (lf 35737416622125) (lf 1695823) (lf 134706483585203)) (node (lf 954862087519248530) (lf 93091568025198314593337364) (lf 16443416725) (lf 3293443)) (node (lf 103914386137229) (lf 1414163272303001626) (lf 6241755165) (lf 3375425)) (node (lf 7046766631) (lf 56630687948871) (lf 132506789404873) (lf 3375473))) (node (node (node (lf 25839664226315) (lf 119858981978166) (lf 25839664226315) (lf 25839664226315)) (lf 91882494649641645356941328) (lf 15101190289) (lf 136905641320661)) (node (lf 963853893275631750) (lf 1396146674501828646) (lf 118211594469526) (lf 3490073)) (node (lf 35736342700049) (lf 33539064438813) (lf 6376087639) (lf 3195211)) (node (lf 58827026571307) (lf 1035941177416278150) (lf 1630362445917274154) (lf 3424633))))) (node (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 7047159881) (lf 129207851638955)) (node (node (lf 9961593089371192508422) (lf 136351656640566) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524493969) (lf 16175079625) (lf 134706416484532)) (node (lf 31338296188951) (lf 101717107957927) (lf 53332287348821) (lf 3244321)) (node (lf 10625756950164750401552) (lf 4362575901) (lf 12987084341976450695256) (lf 3457359))) (node (node (node (lf 13355835527) (lf 1179664) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 9731940489) (lf 131954281152576) (lf 9731940489) (lf 9731940489)) (lf 1466419) (lf 12470512453668838203410) (lf 136905574121656)) (node (lf 828750302635262088) (lf 66524279136281) (lf 12765570287955625001034) (lf 3359023)) (node (lf 1417385) (lf 1532079) (lf 1892455) (lf 3318163))) (node (node (node (lf 5033287691) (lf 1277980) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 7315628109) (lf 132506990739632)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 133603213598867) (lf 5973385299) (lf 8658034785)) (node (lf 837755303000948874) (lf 106115288604825) (lf 53332555817037) (lf 3522871)) (node (lf 127004935774343) (lf 106115288670369) (lf 66528037642343) (lf 3309929))) (node (node (node (lf 86321394720907) (lf 1884262) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 12322848423038629232654) (lf 1099011914909499570)) (node (lf 47832446984199) (lf 12685090997) (lf 52232775721031) (lf 3482023)) (node (lf 8117414157133615939732) (lf 12550824107) (lf 121510733389981) (lf 3522881)) (node (lf 12416524455) (lf 12027736550504451858438) (lf 136905372803241) (lf 3539313)))) (node (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 1908937) (lf 129758144315562)) (node (node (lf 113809185431687) (lf 119859250413626) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 1080987069697327304) (lf 66528306077753)) (node (lf 84628054252200188107210772) (lf 101717107859607) (lf 66526426882121) (lf 3227941)) (node (lf 106113677893777) (lf 106115557187757) (lf 12987084341976316444704) (lf 3342675))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 7315365933) (lf 129206375243915) (lf 131957302051020)) (node (node (lf 1812127763) (lf 123159127523406) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 133605361361107) (lf 7315628093)) (node (lf 50031738724379) (lf 66524816023593) (lf 121510733439179) (lf 3506479)) (node (lf 1368103) (lf 35738222010417) (lf 1612345848116297798) (lf 3490145))) (node (node (node (lf 10403029131) (lf 119857237147676) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417126) (lf 15906480331) (lf 63228563054643)) (node (lf 29139004497941) (lf 1089973376620322962) (lf 7852466261) (lf 8657838145)) (node (lf 1286173) (lf 7084382990303170461848) (lf 6241869853) (lf 3359035)) (node (lf 819750800968704134) (lf 1679561) (lf 66527500754985) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 15101190349) (lf 66528306159701)) (node (lf 118207768879251) (lf 16443220149) (lf 52232641470487) (lf 3211535)) (node (lf 1318945) (lf 1548349) (lf 1008927827197329564) (lf 3260741)) (node (lf 11879653513) (lf 118210990497927) (lf 1117020816129196200) (lf 3473779)))) (node (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 50033081294923) (lf 7584194667)) (node (node (lf 783705509597364358) (lf 131953878499386) (lf 783705509597364358) (lf 783705509597364358)) (lf 132504104607913) (lf 1080987069697294480) (lf 13872528070710125199416)) (node (lf 101715094462601) (lf 1515577) (lf 66526963769417) (lf 3162407)) (node (lf 123705863905425) (lf 106115557138589) (lf 63229100089443) (lf 3539287))) (node (node (node (lf 92919001391241) (lf 1245208) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 129207314768011) (lf 62129722695729)) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (lf 11289920813158069854226) (lf 120410953375891) (lf 1711438234393477180)) (node (lf 10404368996933625331722) (lf 101717107974297) (lf 120960977617098) (lf 3277107)) (node (lf 30239724199943) (lf 11806492703664571351088) (lf 128108608643271) (lf 3309923))) (node (node (node (lf 11476787339) (lf 1425454) (lf 11476787339) (lf 11476787339)) (lf 11745452199) (lf 15906611405) (lf 1666395090623021106)) (node (lf 117108525703317) (lf 7852171315) (lf 14295916693) (lf 3227907)) (node (lf 51131384569877) (lf 33539064422427) (lf 53332555702301) (lf 3522875)) (node (lf 1384489) (lf 1630279) (lf 13282196222757367775272) (lf 3244397))) (node (node (node (lf 918828891648401546) (lf 102266795671606) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695639569) (lf 16174932169) (lf 8121131093)) (node (lf 118209782145171) (lf 31339772796967) (lf 12617996332616565440534) (lf 3211543)) (node (lf 35736342732817) (lf 4362575931) (lf 6510338139) (lf 3211591)) (node (lf 8560118009301034123400) (lf 127007486173319) (lf 58830516477995) (lf 3342709)))) (node (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 1053937981860438154) (lf 58829174300683) (lf 7584194637)) (node (node (lf 26940249612303) (lf 119859653066816) (lf 26940249612303) (lf 26940249612303)) (lf 8855234388183685070992) (lf 63228026216531) (lf 136905574121656)) (node (lf 720660063086346376) (lf 35737953558569) (lf 103972048106303450790821912) (lf 3162411)) (node (lf 1008911880453030032) (lf 1581243) (lf 133606435250403) (lf 3440987))) (node (node (node (lf 900812294652502150) (lf 119856968712216) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 1053962173263995018) (lf 1657395039200673840)) (node (node (lf 14161191059) (lf 128657893703776) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 1089988771796639890) (lf 1056881)) (node (lf 120407060603019) (lf 136901614297241) (lf 990912328639266970) (lf 3408183)) (node (lf 10847144907794660253702) (lf 12953559225) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 13624500363) (lf 1687630) (lf 13624500363) (lf 13624500363)) (lf 26941189365777) (lf 43435743043599) (lf 133605898215603)) (node (lf 1237015) (lf 12416622771) (lf 1098999269653364884) (lf 3326211)) (node (lf 121506572181645) (lf 1414163272302936090) (lf 123709890978005) (lf 3408193)) (node (lf 3825606697) (lf 47834057990151) (lf 132506789404841) (lf 3408241))) (node (node (node (lf 43431850270727) (lf 123157516910646) (lf 43431850270727) (lf 43431850270727)) (lf 106114751783085) (lf 16174932113) (lf 136905641320629)) (node (lf 963870386017198226) (lf 1396146674501828630) (lf 14430126230) (lf 3244315)) (node (lf 53328528744465) (lf 4094124077) (lf 6376087631) (lf 3342667)) (node (lf 58827831877675) (lf 1035945575462789254) (lf 1630361895557480490) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ca467c4b509f5 0x21c2439c82f04da 0x20b2438c26d04f2 0x20a6438882904d6) (w 0x11b2438c57b08c1 0x3cc00648d18812 0x235640c87ba91a7 0x230a46bc7ff0e55)) (q (w 0x1d7245ec8bd0b8e 0x15c04b48d99032 0x1d9e375876691b7 0x2376437851b106d) (w 0x1d8446fc7ff0ff9 0x238613c83bc8ec3 0x32471c59f0b75 0x206439348e58972))) (q (q (w 0x1ff43ff87ac8e4f 0x239e2e386948ffb 0x1aea474c0230019 0x1fea475c6ed102e) (w 0x20643d448ed9032 0x23c640c881691df 0x1634479c6bb0f52 0x16bc46a87fa91eb)) (q (w 0x1d3a47bc5c711ce 0x1e9c389474f9032 0x23e61e681a50ee2 0x16d447dc6e70f81) (w 0x23fe162800c91fb 0x1aec478c8f10ff5 0x23b439e490191ce 0x240e218853691db)))) (q (q (q (w 0x17c2482c40f0be1 0x20643ee490783d6 0xf52485c8171213 0x1bca486c47308f2) (w 0x6e412746f38f62 0x244639387dc921f 0x1aea489c26b0779 0x85c42d49159042)) (q (w 0x3cc281491790ae 0x21942bb88629233 0x247610182509237 0x248642b891f90b6) (w 0x32491c6930c7d 0x201439a42c7858e 0x69415b870b0e6b 0x249e19182fc924b))) (q (q (w 0x1a22494c377076d 0xdec359492b85d6 0x18ea496c6bd0cf2 0x140a497c2670ba6) (w 0x24243dd49318812 0xff423883d48f77 0xb7c16449338812 0x24de3a7875c926b)) (q (w 0x1eaa49cc3410359 0x215a49dc80b101a 0x634432493d8746 0x25063768808927f) (w 0x1d944a1c7b10f5d 0x1e1a4a2c58b0ecb 0x251e40f87878fca 0x1cbc3c4c7b10f11))))) (q (q (q (q (w 0x1b9637287408e5f 0x2526405880d0ebd 0x324a5c57d10c5 0x324a6c13b027e) (w 0x254609c894f827a 0x1ea44a9c8190f35 0x255e374875492ab 0x1e8a3a8c80d0ea1)) (q (w 0x2534447495792ae 0x254c404495992a2 0x158423a83d492b7 0x207640e86ba92bb) (w 0x3249cc3471271 0x258621b895f8976 0x20224b1c6e70e59 0x2c0a449658e4e))) (q (q (w 0x11bc1ea41498296 0x217c2c088608297 0x1cf640c873c92cf 0x1d724b4c7610d31) (w 0x201c3b6496b8e7a 0xd724b6c3cd0f32 0x1ba43a2496f854e 0x1e4e3ff879292e3)) (q (w 0x1fec3c8c8190f21 0x18fc37587e692e7 0x25de060810292eb 0x1aec39687e5103d) (w 0x1cc24bcc2530e5b 0x16d4433497b8dd6 0x25fe406880a92fb 0x21fc45083231185)))) (q (q (q (w 0x1d24403870c90ff 0x1ebc2c54749834a 0x1b6c39b46e98dd2 0xf3236dc7110572) (w 0xd1c0d647118ed6 0x69437087148e6f 0x1c562bc88648dc3 0x183a3d7c4b709fd)) (q (w 0x1d4439f4981842e 0x26162cf860a9307 0x1ea44c3c8190f01 0x262e406879c9313) (w 0x263636186bd1155 0x263e36286cb1185 0x3723a0c8d70e81 0x235e17684db02c2))) (q (q (w 0x21823c2c7ff0f09 0x10cc29b494b9296 0x264e0e485c09323 0x1aec1dd88d9102d) (w 0x26562e385b291b3 0x2182199c7490665 0x165c43447158e2a 0x3724ccc86d132f)) (q (w 0x159c0b2499b85c6 0x267e25684fe933b 0x17be323840f0bdd 0x2332410c7b11041) (w 0x263e4c788c10d8e 0x16924d0c6e70fc5 0x22da4d1c05d0c1e 0x18ca4d2c8510a9e)))))) (q (q (q (q (q (w 0xf4c24c49a788a6 0x20643e549a987a2 0xe04101835e9357 0x26be13483bc935b) (w 0x1d4c3f6c7ff0fd9 0x14402b80aa8ea7 0x1f2e48487ca9363 0x20643f449b38c76)) (q (w 0x18c622986309033 0x18c42f749b58c8e 0x26de25484fc8c63 0x324dcc9490771) (w 0x26f604789bb8116 0xf524dfc8190fb9 0x203439f49c18952 0x1fa24e2c7eb1387))) (q (q (w 0x194c35a89419282 0x271e35c82b10702 0x6b24e4c7fb0d35 0x201436849cb8462) (w 0x694002870b139b 0x27460fe8205139f 0x1a62337c66f0d31 0x19b443749d38a36)) (q (w 0x275e40687ea93ab 0x276632989c505fd 0x1cfc34c84e905fd 0x1fac37686e30ff6) (w 0x1a62274c6b90fd2 0x13bc27182ff11da 0x13a635c84e90caa 0x1ef2277c20304a9)))) (q (q (q (w 0x12371c7eb101a 0xffa368c6d30da2 0x146c2c746d38812 0x1f7e4bf87de8b1f) (w 0x1a6a3f4c66d0ca9 0x11b23f5c30111da 0xc8c42246d38da6 0x185c43548458642)) (q (w 0x276e23b83d491db 0x1d5a4eec0c10019 0xe0435a46eb8dd6 0x274a3abc6b90ab2) (w 0x6e42da49d3864e 0x27862a186b093bf 0xd744f1c74f1011 0x279e373874293cb))) (q (q (w 0x27a602d805d0c25 0x12424f5c43108d9 0x184a4f6c647081e 0x13a24f7c05700b2) (w 0xc8c1de44e98cda 0x27ce136863e93e3 0x171c34d49f58d72 0x1e06484878093ef)) (q (w 0x217a373c6e70ec5 0x10c4484c8650af6 0x1b9c3f149f99236 0x1f8e191885c8dcf) (w 0x14ea4fdc0ef09f9 0x1f943e849fd8286 0x1f064f387c08fa3 0x17f23f2c2b106b9))))) (q (q (q (q (w 0x20343e649e78406 0x27fe17082c88f9b 0xd6a500c4d5097d 0x24441284a038dd6) (w 0x27d613689f51223 0x1dac3c5c8050f15 0x1dee402877a940b 0x164c4aec55f12b9)) (q (w 0x28262188540940f 0x20d2470c6b911c1 0x9ac43ac87504d2 0x20a443a4a0b848e) (w 0x27de35c89f690eb 0x22aa506c6170d6d 0xfa42814a0f864e 0x284e23485029423))) (q (q (w 0x18f250ac4b50a81 0x1ffc3df4a178c2e 0x28661f9846c8fff 0x212a50dc56107a9) (w 0x6ac1524a1d8702 0x287e1fa8504854b 0x1d061808741049d 0xf523cec9c30f39)) (q (w 0xbac34349c389a6 0x286a510c69d0d4a 0x69c1504a1b8abe 0x165c45242a18546) (w 0x11a427d42a39146 0x28963e083009447 0x1714513c66b0d39 0x28ae2e286a49453)))) (q (q (q (w 0x7cc2f64a2d862e 0x52a517c69d0d42 0x259435b414b88ea 0x1ae4101861704a2) (w 0x184c11b89a692cb 0x258c1284a318c12 0x1cc64ba87309467 0x1bb637688090d6d)) (q (w 0xf3400289cd0ed5 0xaa415789ce8ed7 0x1ac1cc816292eb 0x13fc2698592939b) (w 0x28de24383d4946b 0x15c251cc4510b25 0x13fa2b7c56f07a6 0x13643304571896a))) (q (q (w 0x28f6257853b1477 0x28fe34e81f30d41 0x290617f896b0779 0x14ea36dc6db0349) (w 0x19a2521c541089a 0x23c434c4a458586 0x291e33688f18d76 0x206a479c8f30b11)) (q (w 0x1aec2938a499316 0x15dc36085491497 0x14a43ce82fe949b 0x1daa3cec49f0562) (w 0x170220ec417083a 0x10f2527c40f0812 0x10f629d853700ba 0x294636183870771))))))) (q (q (q (q (q (q (w 0x25a636489690771 0xf442c981910925 0x1bb43cd4a5387a6 0xa5c32346ed8a4e) (w 0x295630b85f88f37 0x245251bc481146d 0x292a52bc7a30f62 0xfcc2824a598d7e)) (q (w 0x19443d887f094b7 0x1d6c3bf4a5d8f46 0x297e00284230dbe 0x18e2530c2750c75) (w 0x174c5304a638b92 0x25c64b8879494c3 0x182532c3490359 0x177c2de4a6780ce))) (q (q (w 0x29ae0f281d094d3 0x208635d88210f29 0x872536c81b0d75 0xff42804a6f846e) (w 0x29ce2a488f294e3 0x1aec405880d1035 0xf3240dc6b11017 0xc408e47738ee6)) (q (w 0x29de40486b294eb 0x6b431981c714d1 0x29a64a486b6838f 0x184a53cc6410d39) (w 0x161a53dc633046e 0x16ba40bc81711de 0x1e523ddc6390f76 0x86c16347958f62)))) (q (q (q (w 0x29f6375882291df 0x3253fc6bb06c2 0x1da43a34a81886a 0x1aec17f88230e8f) (w 0x2a1607183271507 0x2a1e27d802b09fd 0x287c1fa802308d9 0x2a261c0835c943f)) (q (w 0x2a2e54383fd09f5 0x16ba485c90b0d75 0x79c3524a8d8b8e 0x16f2547c5e30b7a) (w 0x198a548c5e3038a 0x6b2549c67f0576 0xb41fd4a95868a 0x170a54bc5bb0b7a))) (q (q (w 0x1a72483c5bb120e 0x158429b4a998bb6 0x19ac35a4a9b8856 0x1dc63b883cc953b) (w 0x1a2254fc5950cc1 0x2a86330866905ca 0x1aea551c7fd0d29 0x28141e64817902e)) (q (w 0x1e8e3d887a2940b 0x1aea552c1450a81 0x17142d74a7d94fa 0x2aa606b84de954f) (w 0x182c304805f0875 0x29f653e835c9557 0x6b23c2c7850f7d 0x292429447bf8522))))) (q (q (q (q (w 0x157c4814a498d76 0x2abe2e28646955b 0x21c2558c3dd08c1 0x30c0064ab387ba) (w 0x2ade1f984fa956b 0x1a824a3c9470d75 0x2f44cd4ab98676 0x21d61d688749337)) (q (w 0x274a473c6c511cd 0x1b1449749d38d8e 0x23de36288f6925f 0x294a55dc6cb0b19) (w 0x15dc5394a538ad2 0x2af61d4885694e7 0x1236ec6dd0009 0x1b5400246df8dbe))) (q (q (w 0x1b5e36b80048dab 0x692002c6d90009 0x1c340d246d98e16 0x1c3638781a48e17) (w 0xb720d2c7130349 0x1db41e642dd8e76 0xf363b783cc8e1f 0x1aea389c8230d75)) (q (w 0x203416e46bb903e 0x1bf63d886fc85bb 0x1ed237ac7690de9 0x20143ba473b900a) (w 0x1c5e40287168ed3 0x1df238fc8050e3d 0x201c36a476d900e 0x1c2e403870a8dab)))) (q (q (q (w 0x1b5a387c8070e1d 0x1fe438646d78ff2 0x163ed80048e1b 0x1bea1e6c7db0799) (w 0x1e9c38146fb8f4e 0x1c263d387088e07 0x1b723b7c7a70f19 0x1e9c3b846dd8f4e)) (q (w 0x1c763ad871c8ee3 0x1b7a392c75b0e49 0x1b0c49446df8eb6 0x1dd602d89a28eb7) (w 0x1e723bec6c114e5 0x734164478d8afa 0x1e9e11981ac8f3b 0x2a223d8c41b1561))) (q (q (w 0xc2449a47b5825e 0x1fe600f81d08fb7 0x23e2402c3750771 0x1d72403c5cd0b9e) (w 0x242c31e480d91d6 0x208e14b81ac903f 0x13ca494c6dd0e71 0x208a4d1c69912e6)) (q (w 0x1d1c17f48238522 0x28ee2698a3a94e7 0x2a2633184d50cd1 0x14aa558c3850dc1) (w 0x153c09786b712b6 0x19f454c4abf8702 0xddc37383ba9583 0x2a7e24d8a9e9587)))))) (q (q (q (q (q (w 0xef2562c6df0f71 0x126c3324ac7901a 0x207e30b881e9593 0x1ad2565c44b0a6d) (w 0xf842324acd92fe 0x1d9c1dc4acf80fe 0x2b4e4ad852895a3 0x268a56ac8090d69)) (q (w 0x106c37649a381c6 0xd0c53246ed8c2e 0x2b5e40683b894cb 0x1a5a569cad30d69) (w 0x19342944ad9864e 0x18ca56dc6b50f6a 0x29ec3044add846e 0x2adc23485a315bf))) (q (q (w 0x38c2794ae189f6 0x268e19389a295c7 0x2b961ef83d90839 0x1f62573c7710f8d) (w 0x17523ecc6250ee2 0x16623e2c70b0f8a 0x10c429e4ae9958a 0x13fc54389dc95d7)) (q (w 0x2bbe1cb81ac95db 0x2bc6310861f11f1 0x18e2579c90b0c71 0x4a429e4af58c2e) (w 0x105429b4af7882a 0x10c456f4af98936 0x2bee2ed8a9695bf 0x2b6a57ec49b09fd)))) (q (q (q (w 0x18fa56dc54f025e 0x149a57fc3bd0dce 0x2ec06d4a5d94ba 0x1292580c16d02d2) (w 0x106c29344a5940a 0x292e20d8a4a940b 0x1752581c01507cd 0x165432b4b0583c6)) (q (w 0x18fc0ef8696960f 0x185c3584b098ba6 0xf5c24d84fa9617 0x2c3e4388527161b) (w 0x140c27d80c50981 0x18963eb86249623 0x1f5e1f685dd0b75 0x16ea589c5950ca5))) (q (q (w 0xc7434b4b1587da 0x2c662078646962f 0x2c0e2318b0308c1 0xf7c27a801108cd) (w 0x2c6e2cf860887bf 0x118258ec0f50a05 0x4436f4b1f8886 0x2c862328461008e)) (q (w 0x13c427a80b3094d 0x129c590878e9647 0x1e3e27884f50166 0x2c1634a8b050d31) (w 0x2c96313842b0c11 0x119423080470849 0x2ca625b800c964f 0x2cae22384430bf1))))) (q (q (q (q (w 0x1f22596c29b0791 0xa40e74b2f8dc2 0x2cce1f684fa9663 0x2cd635a893b0b11) (w 0x2c2a59bca3b1541 0x4fc50a4b0b8cda 0x51421b853c9673 0x170c20585bc9677)) (q (w 0x2c6c2268aaa967b 0xfe42814b3f8b3e 0x2d0e1f783d49683 0xef25a2c40909f5) (w 0x3bc0064b478eba 0x3325a5c0f31693 0x32425f4b4d81a2 0x4a44b74b4f8a7a))) (q (q (w 0x1d6a4b7c53b0cca 0x23625a8c275065e 0x2c25e4b5386ee 0xf742784b558876) (w 0xcbc13a83b696af 0x1ad433c867715e2 0x10245884b598d6e 0xfb45884b5b87a2)) (q (w 0x126c32a4b5d87a2 0x49c05c80dc96bf 0x15642c540b9824a 0x159c2b283d496c3) (w 0x184c22b8adc96c7 0x19ac34f4add8c12 0x25fc1dc86b5062e 0x162c3d987ab0ece)))) (q (q (q (w 0x1c34390820a96cb 0x2d962ed8b648e43 0x2d9e593877b0e21 0x175a374c6e91229) (w 0x24ec35b4b6995ce 0x24ee2ac83810b16 0x16f42dd802d039d 0x2db618b86a096d7)) (q (w 0x2a3c352830b16d5 0x189c304430b8b7a 0x2dc62f283d496df 0x18ac5b9c05b0439) (w 0x16ea5bac6090c26 0x178458a4b778bc2 0x2de607c8b40962b 0x2dee2a885070b0d))) (q (q (w 0x2a645bec4d91441 0x17945104b7f8bb6 0x270c5454b8187a2 0x2d3e5a785369707) (w 0x1a925c2c34d0359 0xddc1dc4b878696 0x2e2e1bb83ba9713 0xa40f3830f039d)) (q (w 0xc2a5c6c5030b7e 0x103c5104b8f8bb6 0x1fb43284b9187a2 0x17142dd4b93903a) (w 0x2e5e1778686972b 0x4925ccca8f0359 0x2e761a68b9b806e 0x1a1a561cac30c7d)))))))) (q (q (q (q (q (q (q (w 0x182a5cfc5ed0352 0x10543084ba18b2a 0x208424f8b569747 0x26e64dc86b496af) (w 0x19a25d2ca8f16d5 0xddc5b24ba78976 0x261c4a98b0e96cb 0x2bbe1cc8aee961f)) (q (w 0x1a825d4c45107a9 0xafc3324bab867e 0x2a543504bad8cfe 0x2ec603780aa975f) (w 0x2b6a58ac59f1629 0xf4c5a74adb8702 0x16ea5d9cadf15ba 0xf2c1f24bb587e6))) (q (q (w 0x2bc36f8a5f0ef2 0x149c29480190096 0x1a823bcc4f309e2 0x1cca52fc1ad0d06) (w 0x11b213dc27b0e16 0x13541ea4bb78116 0x1c443bd84229773 0x136426a89028847)) (q (w 0x2b8e2868ae28ef7 0x2e125d9c4311765 0x2d8c29e4bbb868a 0x19d41558652977b) (w 0x13c400c83e4977f 0x127c3bc4bc189e6 0xf441f48b108ef3 0x2dbe2148b6e9787)))) (q (q (q (w 0x1ad2069c0d30199 0x1ff42c44bc58cda 0x9bc13a86e08ffb 0x173c0da85b084df) (w 0x2f1e17b8696836b 0x325e4c2d31249 0xf525e5c143028a 0x940e74bcd8966)) (q (w 0x1dc43fa867a979f 0x12e407b84fe8feb 0x2f4e33e866097a3 0x50c2a04bd58956) (w 0x11c44ed41438976 0x2f662ef879a97af 0x270a5edc66b0cc9 0x254c3bc4bdd889a))) (q (q (w 0x1de62c487a90f22 0x195a5efc6150c11 0x176c5da4be1854e 0x81e10385fe97c7) (w 0x2f960e683f70b81 0xfcc28180c5156d 0x3240608a5a97cf 0x2a8e551858c97d3)) (q (w 0x178c5f5c34d0d49 0x2dde1f58b7697db 0x1b825f7c45307a9 0xe640d64bf1844e) (w 0x2fd624f84f297e7 0x25a25fbc49f09e1 0x255c1af49698cda 0x2fee1f484fa97f3))))) (q (q (q (q (w 0x1a925fec7350571 0x1bac1af4bff878a 0x1e36071878c9803 0x2bc2601c3490d49) (w 0x14a2602c6790cee 0x167c4834c07825e 0x21fe43f86969813 0x302e34481ab0c65)) (q (w 0xa4606c0c50019 0x30461fa8502981f 0x304e36c871f0419 0x221a60ac4bb0a81) (w 0x25145c548878662 0x167c30949458a92 0x11b4239843e982f 0x306e1c086b69833))) (q (q (w 0x30762e885d315e1 0xee2373c6e7142d 0x1b6260fc32b0706 0xf52610c25d04c6) (w 0x692611c56b0ad2 0x2e52612c25d04c6 0x24c2364b958b2a 0x14f40648536984f)) (q (w 0x25a61bb89689853 0x5b2615c44b087d 0x29ea616c1690176 0x198a53dcb1b0b3e) (w 0x1ac2617c2bf0cfe 0x2a7c52a4c318d1a 0x30ce09789ac953f 0x30d606080550019)))) (q (q (q (w 0x29ca61bc3a710ad 0x7e44fa4a7381be 0x11c4229860f10d6 0x215c1ea85a50b8a) (w 0x24c42e185c1104e 0x23c04a84b50952 0x3450f8023004a 0xfcc236807b00aa)) (q (w 0x246c484871517d2 0x2fa60bc884693eb 0x30e64848c110e29 0x199435b82a713c9) (w 0x183c570861513cb 0x30ee12d825895c3 0x16d450b8857035e 0x1d3c46a89a1135a))) (q (q (w 0x28ec40488111332 0x2b8443485a1141a 0x51402d885b0702 0x219c00683d708d6) (w 0x30427d8a87108e 0x13645b1812913ea 0x1ae429b85410a86 0xf5425484ff10d6)) (q (w 0x288c38a89091236 0x1c541ea84a91212 0x11cc23c847f1236 0x136451749ad9212) (w 0x30f61c0884695c3 0x13fa61fc5411235 0x6bc1294c418182 0x3116334886c9887)))))) (q (q (q (q (q (w 0x32623c4fb0e29 0x2f9c0064c499882 0x13fc06085409897 0x311c1fa891b001a) (w 0x3ea626c7151212 0xee442e833b0696 0x19ac4ea86a1062e 0x1ef43b3897f0eae)) (q (w 0x1ef61c086b90f86 0x20da5becb7d0d39 0x204c07a89430b1e 0x27544e3875710b2) (w 0x16bc2e28b7d10de 0xfd41eb86b90f7a 0x2d8c42381790a86 0x246c38a890907d2))) (q (q (w 0x21b44d6882710ca 0x216c1ea8a3b1332 0x30fc0a2845109fe 0xfa42d385a11236) (w 0x2c38a8909188e 0x24246268991189a 0x242462384691236 0x1d5e620853a8b1f)) (q (w 0x1ef65108b9f145d 0x1944409c9bf0c71 0x1ae443789d50b8e 0x24c04a800c937f) (w 0x1b8e3718650938f 0x24225cfc1b910b1 0x246c2c784a917ae 0x2e441ea4c3f8e2a)))) (q (q (q (w 0x30e60118c389883 0x12a462083cf0f79 0x169c38a891b096a 0x21ac4348617137e) (w 0x12d44368999187e 0x163c24d87151236 0x114c4ed89a68b1f 0x168c3048613046e)) (q (w 0x242438a84b50952 0x27924dfc9f91236 0x216c2d186150702 0x16c0a286130c1e) (w 0x3041ea800d0ef6 0x287c35c84ff08a2 0x27e42a081290a86 0x13ec1f48b63108e))) (q (q (w 0x246c48489030e2a 0xfa62d3858f137e 0xc022c7c6150c79 0xc5c4dfc651138a) (w 0x271634e86a50cd6 0x163a4edc39f10b9 0x1694393860f0fba 0x21ac5da826d04a6)) (q (w 0x13ec607850293cb 0xfcc2d285c3143f 0x27e438a83e910ce 0x233c484891b0866) (w 0xfa443383f31236 0x2ca24fcc7151212 0xfcc23684fb1872 0x27e41f488671212))))) (q (q (q (q (w 0x15d261cc7151236 0x14f4254845716c6 0x170c2d284fb0c1e 0x246c4fa8a15149e) (w 0x27e42368c3900ae 0xfa4433871507e6 0x103c4f24c3f9212 0x14f422883d508ee)) (q (w 0x28541f9846d00f6 0x27d44d688270d72 0x24c42b80571236 0xfcc4fc846d1872) (w 0x24241f488670e2a 0x2ada4d6cc3f035e 0xfa443389ad0952 0xfa648d89090e2a))) (q (q (w 0x170c2e281af0fd5 0x1f042da47158b76 0x9242fd47c18602 0x1f4431d85b10fd7) (w 0x242635c89a111f6 0x2442398c73104a5 0x2902488ca170406 0x134c5d4491b8642)) (q (w 0xb224d6c5410a7a 0x2796334866105ca 0x19a24fac61d0d65 0xb9433449f9896a) (w 0x273a520c4b50cc2 0xb243344ba9844e 0x246a520c4b51482 0x1b9c5c5491b8d72)))) (q (q (q (w 0x7ac0e746e784f2 0x48261cc5bb0b86 0x115c3194c3f81a2 0x184c5378608988f) (w 0x31361f985c294df 0x26b2627c3d70b69 0xf52628c46d0812 0xfcc61c4c5387da)) (q (w 0x315e218861298ab 0x31660dd81b3139d 0x195262dc5970ca1 0xac432a47538ea6) (w 0x317e30a860e98bb 0x1c7c36c4c61882a 0x318e4eb86548e3f 0xbf2632c97b049d))) (q (q (w 0x90c0304c678562 0x9c2e14c69846e 0x9a45c54c6b804a 0x317e0fc8c5e98db) (w 0x2a9425f84d30a79 0x13a615884e898df 0x16f2638c4d3097d 0xdec1ad4c738bb6)) (q (w 0x15a40a54c758552 0x31e62c983e898ef 0x27da63dcaa70d39 0xcc428883bd0ec2) (w 0x1944e747618d72 0x165c329406380c6 0x182c227861280cb 0x27de0408826889f))))))) (q (q (q (q (q (q (w 0x9ac42e4c7d90be 0x32062b0853c98ff 0x15244314c838856 0x321e314860a990b) (w 0x21f4424854f14b1 0x1c1fd8c389093 0x1afc31c4a598876 0xbf43a189a11913)) (q (w 0x1714153886b1092 0x170c0d7894b082a 0x296421a800d07ee 0x135c1d3836902d6) (w 0xf545ea8a3b095e 0x321c18b849b145e 0x90430a8613089e 0x24d4109860b0486))) (q (q (w 0x28fc35082df035a 0x198c33080cb0d3a 0x211a424c69d081e 0x18e2645c85d02f6) (w 0x280c3894c8d8d96 0x1c8a647c3771407 0x134c2604c918dba 0x32563c084629927)) (q (w 0x1a6264bc66310d9 0x2cf41fd47fd8ffa 0x326e2cf85c29933 0x47a64ec4d30979) (w 0x1ee42cd4c9f806a 0x106c2304ca18dc2 0x329625c84fe9947 0x6b2653c4ad07a9)))) (q (q (q (w 0x15644274ca98686 0x28e42b94cab8a92 0x165c4404cad8b26 0x2b263358ac89103) (w 0x32be1e783d10ae5 0x21824d2ccab1349 0x2a1c07d4cab8a22 0x2240064cb189fe)) (q (w 0x183c434408d811a 0x60c2c988649967 0x120c24483d4996b 0x32de11b81ac8907) (w 0x14f265cc20f190d 0x32f621b8cbb827e 0x1ad440889a10c7d 0x12541e78496997f))) (q (q (w 0x125e1e98490892b 0x47a660c65b0b45 0x33160ca8cc38072 0x28da663cb1b10d9) (w 0x7941e44cc987a2 0x1da436c4ccb83ce 0x333e54483d4999b 0x51a668c5db0c8d)) (q (w 0xd2434f4cd380ba 0x335e20d886299ab 0x14aa66cc99910cd 0x122c1ea4cdb8836) (w 0x337e0a0853a99bb 0x16ba670c7850b5d 0x241fe46e38dc6 0x2bca671c4c11622))))) (q (q (q (q (w 0x1a82579c6bf0c2e 0x21243318ce5860a 0x68c15b46018c02 0x1b7438d87390382) (w 0xd6c1af8013016a 0x1c9c3a7824f04a2 0x68e10183b70eba 0x1d3c128804306bd)) (q (w 0xedc0d1875d0e4e 0x80c2fd41a38406 0x198c2cf8a2e856f 0x26c465a88268e4f) (w 0x7c410e8ac302de 0x183c2f681a703ea 0x9ac1d2885b1636 0x217436683a910ae))) (q (q (w 0x112c2e2886b0742 0x1ce42a18cbe8e73 0x19ac33e83d506ee 0xe9442d85c50e4e) (w 0x1b341d4885704d6 0x1c9e43583a110ba 0x70c164800b14dd 0x23bc0d68739838a)) (q (w 0x167c33086690cfe 0x208641084f0996b 0x32fe2cf867f1731 0x10d4673c4531635) (w 0x32c006843514f6 0x167c65f86631532 0x10a45e64cbf87ee 0x8dc10a8b1b001a)))) (q (q (q (w 0x2f361f583f7197e 0x10d41ea84b30019 0x167c5e68613089e 0x16f25e6c3eb07ee) (w 0x18ac65a81ad0bc6 0xf5422784291636 0x2f34330867d0cfe 0x18ae1f583f70b3e)) (q (w 0x5925e6c42919cd 0x1ed42c4884702de 0x1e5c3c886eb0f52 0x21942a4850b09e2) (w 0x1e4653d86bd08f6 0x1e5e423836f02d5 0x16c028879110b5 0x3421a861311de))) (q (q (w 0x135c25988631296 0x28ec430849b095e 0x1e462cf8a89054e 0x6b42ef87390b79) (w 0x184c53d823711de 0x211a39cc59f1636 0x2afc121824102d6 0x1ce265fc6150c66)) (q (w 0x1e44330868108d2 0x21bc5e683d51512 0xfcc1fb83eb0c56 0xfea1f5c3d70b3e) (w 0x70c59e862b89fe 0xfac2cf81ad043a 0x102c315479180be 0x1e440d3820f16d6)))))) (q (q (q (q (q (w 0x32c16082c50186 0x1e461f5859f0012 0x2f360d383a90439 0xfac02f844b0875) (w 0x33a60b58c3c99cf 0x29fc3a8812906b6 0x6b411a823314da 0x137416486bd179a)) (q (w 0x28ec25786610d02 0x259c673842b07aa 0x1e4400683f907e2 0x21bc1f5859f10b6) (w 0xd9c153805f03f2 0xfec00484bc8f23 0x339e1fc88e4979b 0x33ae1ea842b1799))) (q (q (w 0xf3c1f8895f1555 0x19a45448ce719d6 0x167c302805f0f22 0x10dc006479187d6) (w 0x2d564b08b5492bf 0x18aa397c72f04a5 0x17c2315c0090186 0x71c54b81a7190e)) (q (w 0x1a04315800d07f2 0xfac21b84af0cc2 0x10241ea8a890c16 0x18ae2cf8791089e) (w 0x1ac4359854f0f2d 0x137435e88eb1012 0xfec25586610cd6 0x15fc003805300ba)))) (q (q (q (w 0x28ec31588630876 0x113c30a840907aa 0x217c2cf87910c16 0x1ce2315c86f07d6) (w 0x2a2425586610d02 0x2fbc39cc59f07a6 0x2c6c1f5800707f6 0x1ce455047918c56)) (q (w 0x18ac2cf83f919ce 0x167c5e68aa08e73 0x2c6c3208a7a8f2f 0x1ce454b879707a6) (w 0x18ac1f5859f0f22 0x198434081c68f23 0xfec5f783d3095e 0x184c58d823707d6))) (q (q (w 0x71e3c8859f0c56 0x71c50a805b0e71 0x167c31586130f22 0x14444d141c78812) (w 0x184c11b8b988c57 0xf3c1f88b551636 0x19fc33e83eb0b3e 0x178c65b4739838e)) (q (w 0x33ac54b844f1636 0x167c673873907aa 0x71c33f867d07d6 0x16f40168cb48e73) (w 0x2c6c11b81ad0bc6 0x23fa3c8c1c70b3e 0x1e5e2de8b6b005a 0xf54227844b0f21))))) (q (q (q (q (w 0x167c0e3867f0cfa 0x1acc2a18ce88f23 0x90c12088090d62 0x182c35f88eb0c2a) (w 0x1e5c65c820f10d6 0x216c5cc859f034e 0x3416380c7017a 0x17841f683f112ce)) (q (w 0x19fc39c86690f22 0x71c1f5859f0cd6 0x198c15d8848817b 0xb2239cc59f07e3) (w 0x198433180cb19ca 0xb0c42447918b3e 0x2f433187390f22 0x184a05ec1c70b3e))) (q (q (w 0x2f410a860b0c02 0x1a92300c59f038e 0xf542f08b3d060e 0x85422786010cfa) (w 0x2f415d8a91035a 0x2e92183c59f038e 0x113c1ea85e1074e 0x19f433f82c911de)) (q (w 0x2f400580070b3e 0xc1c4248307038e 0x2d52183c1c70b3e 0x184c22783d507da) (w 0x19a405e800707d6 0xfae2cf83071512 0x19fc1f582151731 0x71c05e83070cc6)))) (q (q (q (w 0x17741ea40bd8b3e 0xf3c53d41c78c4e 0x19fc183c1c70be2 0x6b415d86631512) (w 0x86410a8b1b1872 0x170c0f5800700be 0xfae05e88e30b3e 0x87406581cb0019)) (q (w 0x19fc61786610cc6 0x340e5821c8be3 0x198433180cb057e 0x180434083068c03) (w 0x8dc30281ad0be2 0x238c2cf85c303d6 0x872183c3eb017a 0x93a302c1c9074a))) (q (q (w 0x2c415c87351842 0x25ec3a3830105fa 0x217419186971006 0x215c10e8351073e) (w 0x6bc47185c50c92 0x1af433582d103f2 0x1804302885910de 0x170c1f581ab0be2)) (q (w 0x59a39ac59f017a 0x150c2a48847127e 0x1ce62968527025e 0x21943c8c19910b9) (w 0x1a5c28583230242 0x1ce43cf88df0d2a 0x21844a5862b106e 0x258425c80c910c6))))))))) (q (q (q (q (q (q (q (q (w 0x91c0e58917001a 0x1af430288590e6a 0xbc4550849b181e 0x19ac34082ef05d6) (w 0x6ac2f8860110de 0x238c2e2859f0b86 0x2c6c20a83eb017a 0x1c9c61c42f1860e)) (q (w 0x1a2400485e10bb6 0xc1c26a865d097a 0x7ac17881ad041e 0x167c05e85c311c6) (w 0x18063ce800c8be3 0x287c2f846058196 0x1a242f083d50856 0xfac30286631512))) (q (q (w 0x6b410983071636 0x167c2e181eb05e2 0x30e2183c0bd11c6 0x170c3008009058a) (w 0x17c418386688be3 0xbc40d6820f0426 0x167c2e181eb07d6 0xb22178c0bd11c6)) (q (w 0x7260d581c9074e 0x238c2e181eb1209 0x2122183c59f017a 0x238c2f083d50cfa) (w 0x167c178844f017a 0x17c402e8cbe87d7 0x218c1f582c310b6 0x72425784d71296)))) (q (q (q (w 0x28ec5448bd50cc2 0xc1c2f083d50cfa 0x21ac31986bf0356 0x182c05e85c311c6) (w 0xbc43098415089e 0x38c38a41c98b3e 0x219441b850b064e 0xa400f847b0246)) (q (w 0x21642e18c3914b2 0x1740b542c390c2 0xb0c0e5800d00a6 0x218c4a58abf108e) (w 0x198442d84ab095e 0xafc17082df05c6 0x2a2434086bd0576 0x71c43781ad1476))) (q (q (w 0x7242ed85dd190e 0x2f447185c303d6 0x18543098415089e 0x7262cf82f10c16) (w 0x71c0d682c11511 0x238c2e181eb190e 0x167c178860b017a 0x19f460441c78392)) (q (w 0x17841ea42bf87a2 0x198415f8aa10583 0x113c05e88e30196 0x71c0e4859f05e2) (w 0xf542f08c0a8393 0x71c0e486631512 0x238c178860b089e 0x140a05ec59f017a))))) (q (q (q (q (w 0x1a9443741c78626 0x1b0c45041c98a16 0xc8456342bf8d82 0x1aea161c1810d9e) (w 0xb32178c59711fa 0xc1e172865d0196 0xfae1e883d30925 0x2a2a2f8c7dd0c71)) (q (w 0xf2300c4fb0816 0x2d8442346058822 0x2182315c16f0316 0x3cc092468181ea) (w 0x123463e47158066 0x2f4436472788f6 0x1ce62f389b48e6b 0x1e5e27d840b0d49))) (q (q (w 0x216a3cec3d916d1 0x103401e479f874a 0x209c0c1886491df 0x23fe34183d491fb) (w 0xf248bc5630b25 0x120c14f401d803a 0x354093493f946e 0x1a8426c859292c3)) (q (w 0x29661a289609347 0x21625aac4d9172d 0x23f442e4b618742 0x2e2e3618b8a96d3) (w 0x2f1250bc6bf142d 0x1afc5064b998d7a 0x2e962be8bf4941b 0x2dea3d8c57f0f61)))) (q (q (q (w 0x1af460f4b7b8af2 0x2f36365858a978b 0x2d5a57ac6cb15e9 0x1b343734b578afe) (w 0x1ce60d387388dcf 0x24023cec3dd0f39 0x1af452349018d8a 0xf7e2c083de948f)) (q (w 0x2c2240bc6cb102d 0x1b0c4dc4b098d8a 0x2b0e35f8ac29373 0x2a8a4a2c5771289) (w 0x1b2c3154aa38d8e 0x1de62bb87788c57 0x26604c80070135 0x26e07f80090201))) (q (q (w 0x2dea07fc6cb14c5 0x15e457141018d82 0x15f62be8bf694c7 0x2c2a571c57b1799) (w 0x1b0c6364b0b8d8a 0x205e2bd881696f7 0x24ea525c57f1495 0x1b3c4a2493b8d82)) (q (w 0x2d4e3618b52928b 0x24425e6c6c3191d 0x1b3c5b249118d7e 0x2f561ba88d896cb) (w 0x15e41ee808108c9 0x174299843e8af3 0x2a2434486628a67 0x1c004814697eb)))))) (q (q (q (q (q (w 0x30262cb85b097ef 0x2afa60fc43118a1 0xf742d94c6d8836 0x21940cd8826991f) (w 0x182402f821c996b 0x1fc0514cbf8c16 0x175e59785d680ff 0x21ba2bec57d10c5)) (q (w 0xe045cc4ce58d3e 0x182c227863299cf 0x326664c85c299d3 0x33ae00384350da5) (w 0x17fa2c7c9a10b1d 0x19ac3334ced8836 0x1a0634088368ccf 0x13ea677c6030c8d))) (q (q (w 0x13543434cf18a5e 0x33d62cb886699e7 0x1a5a67bc6830359 0x143804cf98b8e) (w 0x33ee25a8a868e03 0x3a267ec1410a79 0x2a9237bc6d50dee 0x311c3074aa5886e)) (q (w 0x33fe54e86a0988f 0x1f7e50687df142d 0x18fa61ac0231869 0x33643294d018b8a) (w 0x340e20786a499b3 0x182a682c0f5106d 0x209a683cce9047a 0x202c5cc4d0984da)))) (q (q (q (w 0x2b2435a4d0b8d7a 0x23ac3d188090a52 0xf7442f4ac9922a 0x1e3e1ee878e9a1b) (w 0x21a256ac8eb15a9 0x34464368d0f817a 0xd261a485e30d49 0x2bc460e850f0d29)) (q (w 0xac417f4d138d7a 0x1a7c66a8ca89a2b 0x16c02f8a149953 0x126c3a9836080bf) (w 0xd8629e85370252 0x17623a9c5db16d5 0x270c5434ae795ce 0x335606f84fe9387))) (q (q (w 0x1da68bc6c70dd1 0x34660b68167009e 0x211a68dc6c711e9 0x15fc42f4d1d825e) (w 0x146c36385869a3f 0x319663287129a43 0x233a205c40b119d 0x10cc3004d238812)) (q (w 0x19942db80c3001a 0x136451d8cfb119e 0x15c450a840b07aa 0x102e25a853b1486) (w 0x2ea2521c6bf0d75 0x2ea6129824f008a 0x215a692c3170791 0x9ac1dd4d278372))))) (q (q (q (q (w 0x34ae15783029a53 0xd6c1ae80490415 0x116e22d86328417 0x34b60ed82db0349) (w 0x1c1a2833901f5 0x127c62e43398016 0x34be33586a098bb 0x282e5058829114d)) (q (w 0x247444181b91189 0x1b0c5344d3184a6 0x7b414e4a698eb6 0x34ce30b82b6853b) (w 0x13fa563c323158d 0xf742324d358186 0x2fe65fc852a9a6f 0x2ac269cc5510ee1))) (q (q (w 0x9bc3fb4ab18706 0x34f6022820c9a77 0xa0614082870359 0xa1e2aa85510ee5) (w 0x34ee16d8d3b0cf5 0x34f61278d3d04a5 0x34e269fc5170b19 0x75c0d64d398aaa)) (q (w 0x19b433c8ca09a83 0x175e0f185d69a87 0x93c12880130381 0x351600b81be8383) (w 0x1b82618cc310b0d 0x31d26a3c325063a 0x4e40064d4983f2 0x18ec34786b29a97)))) (q (q (q (w 0x2bae0a08aea9a9b 0x353e36c87170381 0x162a6a8c7d10bf5 0x24b40d24d538a92) (w 0xd7c57b85fe9aab 0x1a7a57bc74f1356 0x1c343124d578bb6 0x300660087128c4b)) (q (w 0x3566313842b0c1d 0x356e4b384311295 0x35762c985690905 0x12f2031c0630141) (w 0x14aa050c6691512 0x2b4a2fac6b70bea 0x28da569c49b0cd6 0xe6439b4d5f9582))) (q (q (w 0x358669c81a48e6f 0x358e33f83430d41 0x1b626a9c6bf1aa5 0x19ac5af47178e2e) (w 0x1d743a787e496bf 0xdf61be86d89acb 0xada6b3c66b1531 0x10142ec4d698b2a)) (q (w 0xbf26b5c5b10b6a 0x31e26b6c3250362 0x161a6b7c1930ac6 0x80c5014d718a2e) (w 0x37c18b82fe9407 0x1b6439d85989ae7 0x35de0fd824e9aeb 0x184c4f7805b18a1))))))) (q (q (q (q (q (q (w 0x35ee69c8c249af3 0x147e38787990a3d 0x249462c8263049d 0x33762428cdc8f33) (w 0x2f226bec20306b5 0x2f261af835b016a 0x1dcc21283db08c1 0x165c32b43db8efe)) (q (w 0x35fe076800c884b 0x21a6c0c0390245 0x1a926c1c6d70de2 0x17fa6c2c33f0bc2) (w 0x361e2cb8a6d0f9a 0x362637087c91ad5 0x1aca6c5c26b16a5 0x106c4f34a299452))) (q (q (w 0x36360cb859293cf 0x27c26c7c411023d 0x19944364d9184d2 0xc7c13983bc9b27) (w 0x146028816a84e7 0x277a6cac5490d69 0x19ac5664d9787ba 0x197432f8848959b)) (q (w 0x36662f586a48cbb 0x366e120823919a1 0x14826cec4130079 0x17ac1ea452192da) (w 0x2b562a48ad492db 0x20e642288871071 0x21164228a0f1079 0x2362443c0e3106d)))) (q (q (q (w 0xd143504a0f84d6 0x242e485863e9b3f 0x35fa4bcc1b912f1 0xf741784d7f81e2) (w 0x17140e44da18372 0x3696135863c9b47 0x12424cdc4dd1335 0x154c3b94da788a2)) (q (w 0x1cbc69b45538aae 0xa9c53e45578372 0x21641918ad68e5f 0x176c3524ad790de) (w 0x36ae55882869b53 0x36b600380090299 0x1a926d7c36f0489 0x5926d8c3d50bca))) (q (q (w 0x4726d9c56501ae 0xcf45cd4db581aa 0x2e6e06a8120867b 0x36de364826b158d) (w 0x912507c6cd141d 0x36e603782130c52 0x360a6ddc2b114f9 0x4d26dec0e701ca)) (q (w 0x219a09ac6d70dfe 0x60c4124dbf8b82 0x16542da482582f6 0x370e0dc88669b83) (w 0x19fc3504dc585fa 0x6e46474dc7868a 0xc8c285869a991f 0x185c4594dc98d9e))))) (q (q (q (q (w 0x35c0904dcb9162 0xac424f86569b9b 0x1fe60f487f89b9f 0x374632382411369) (w 0x5926e9c5491171 0x21b211fc39b047e 0x19c0064dd59512 0x32c49a4dd78156)) (q (w 0x1b72065c6610cc6 0xcd26ecc1310266 0x19fc34f47498e92 0x377624d853e9bb7) (w 0x1bda6efc49d0ed5 0x1bde27a84f10166 0x30224adc95b0d61 0x27543294c098372))) (q (q (w 0x1b044324de18562 0x3426684886a9bc7 0x21a26f2c97b04a6 0x37a64bd8de79242) (w 0x21aa5f4cbe9104d 0x1cda6f5c85b1222 0x6bc2e047378682 0x37be0c088369bdb)) (q (w 0x5d641b8175108d 0x17026f8c51b1135 0x8dc58d4df387ae 0x37c441d4b1b982e) (w 0x37c628688369077 0x20da6fac50d10c1 0x1ada6fbc82702fe 0x136c06d4df99b96)))) (q (q (q (w 0xf226fdc16302d2 0x29ba6fec18f051e 0x23b44344dff8862 0x38064f78cea91db) (w 0x14f42a0865f15b9 0x9141e3816c9c07 0x18421e3c39900d6 0x8d403982430876)) (q (w 0x18462268060846b 0x15b26fec3991bf9 0x1ac0b54e0588a2 0xf1e1e3805b0732) (w 0x140a703c13f0a71 0x10d45db4e0987e6 0x382e4828bb4976f 0xfcc55b84d51621))) (q (q (w 0x272647589c89c1b 0xb941664e0f8b8e 0x2f7e20a8bde9c23 0x205c47586a90be1) (w 0x21b22f8c5c71202 0x177c4da4901896a 0xa7a709c1a7052e 0x2bbc1e4423d847a)) (q (w 0x171c4f94e158316 0x385e01681d093e7 0x3002485c5c71215 0x206a70cc3810406) (w 0x2b745a74e1b8c2e 0xfa70ec3d30856 0x14ca01fc0ab0822 0x90c22d4533889a)))))) (q (q (q (q (q (w 0x282e1238a0a88b7 0x328a69bc5811a6d 0x1b344894ca38afe 0x34fe2bd8d3e9227) (w 0x35c26a9c5771aa5 0xa4c6dc4d718d8e 0x27ce36289f29b73 0xfa270fc1891ab9)) (q (w 0x1b0456a4d6f9ade 0x36862c08da095ab 0x2d62618c6c71861 0x1b1c69f4b598d9a) (w 0x35c62bd8d709a7f 0x36e26cac6c11b29 0x15fc66d4db9872a 0x29a61bb8a688aff))) (q (q (w 0x364266dc6cd1b49 0x1b245634d918d92 0x207e35f881e8d93 0x38722bbc57715a9) (w 0x15ec1ed4ac7964a 0x15ee2c0878e87b7 0x22fa24bc3d1092d 0x8a41ad45818c2e)) (q (w 0x127415688068f1f 0x2e4c329861b0c3a 0x1f443368597056e 0x201e40e87ed0d76) (w 0x219a56ac511106d 0xb146694d0d9a1a 0x3696334853b0a6e 0x34cc497892d1941)))) (q (q (q (w 0x904674492f8c2e 0x387664288f29943 0x2236446850b1121 0x2192710c66d10d9) (w 0x18140934be997d2 0x1a5c08686948c0b 0x1f8437a88df0146 0x28e2e3863f0fce)) (q (w 0x382a37ac4ab1515 0x7ae5da8c4d03d6 0x14da488c26d1221 0x34246f54e0b896a) (w 0x120a6f5cc7d10d2 0x2ccc1ea4a35946a 0x140c51c8c529667 0x339e2a78ce69c47))) (q (q (w 0x369625a8b371b49 0x219c41b80a3104d 0x31f4684886b10de 0x211c0b888268147) (w 0x223444d4171906e 0x2b5656a886e911b 0x1eba712cd1d10c5 0x37bc42e4e2781ee)) (q (w 0x7a60f481d09bdf 0x1992714cc7f049d 0x309446c4e2b89b2 0x23cc1438d391562) (w 0x38be2188c289c5b 0x19b41dc83771131 0x242c4334e318d22 0x22c6754e3384d6))))) (q (q (q (q (w 0x38de09f8bbc9c6b 0x217271cc5491419 0x38cc42e4e3b8742 0x1eba71ec3a110ae) (w 0x146c430883d01ea 0x62408e47af8a16 0x389c0064e3f81a2 0x142c27f88609c83)) (q (w 0x38f671e886a9c87 0x38f2722c18902c5 0x352c6454e3d8752 0x38f671e886e9a97) (w 0x14a25d3c2c5174d 0x10c43694e4795fa 0x203640689ae9c93 0x38b2212c49f0849))) (q (q (w 0x2f1434a832f0b9a 0x207446f866d148e 0x346a716c8eb0eba 0x345a725c8610a16) (w 0x292c4344e4d990a 0x140a728c85f1c9f 0x12ac4994e539266 0x39566828e430a06)) (q (w 0x293272bc50b11e9 0x145c6bd4e59882a 0x38b45a98bc51a16 0x38b6475875d06ee) (w 0x30943488d390d69 0xddc5a98bc50772 0x145c47588090eba 0x2cd63368b348d23)))) (q (q (q (w 0x218272dc40d07f9 0x229427884371652 0x126c5c985970b52 0x1a542a1853b0a7a) (w 0x23ac3fd866d11e6 0x27822d4c9150f2a 0x10dc304853d0c2a 0x126c5c98597114a)) (q (w 0x20f400680f51c86 0x142c28d87af10c2 0x202433685a30b52 0x16a645188a911d6) (w 0x224c5c58bc51af5 0x226462d8894907b 0x38c435a83771126 0x165c716889493c3))) (q (q (w 0x1a4444c4b298ca2 0x1a44594883c8d23 0x1d7428b8e3113c2 0x20743f688eb1012) (w 0x342c1bb883a907b 0x14ec721854301ea 0x2184348883d0936 0x150c37446918a16)) (q (w 0x1a4400684370a7a 0x23d428588611c4e 0x39341d285a910ae 0x394a2d4c3a90742) (w 0x395c430469181ea 0x39342d4853b096a 0x12d468284fe9077 0x23cc285851b10c2)))))))) (q (q (q (q (q (q (q (w 0x20ec2a18e4d0b52 0x20ee2ac884a8b53 0x22244528e191095 0x390c24d8abd107a) (w 0x142c28d81290d02 0x389c006813f0742 0x2f2c47a850b10c2 0x16a2340c5a91c9a)) (q (w 0x20f634085a313d2 0x277472180c90299 0xe942d4883d1c3a 0x142c7208860907b) (w 0x1a0441e89e911ea 0x322d4c5a30b52 0x154369468193d2 0x395471e483d80ba))) (q (q (w 0x346c28d85a91c96 0x21a42bf885e8b53 0x27541bb85769133 0x218c436885d10b6) (w 0x352a4f0c3a1074a 0x13fa594cc8b027a 0x11fc42f4bcb8192 0x161a70cc3dd1a97)) (q (w 0x142c47587a9190a 0x15247234e1d90c2 0x280c30e87989c5b 0x18223ccc3770406) (w 0x10540dd83e11b82 0x126c6b88527083a 0x21a423f84ff10be 0x19e433b86150f32)))) (q (q (q (w 0x38b42bb86b70262 0x1ea43248c8506ee 0x20743ff88eb1012 0x29b44c5871312f6) (w 0x217442d88630082 0xbd40068e1d01ea 0x160c5b48def1c7a 0xe842d4879990ce)) (q (w 0x142c70c84f09b83 0x33424d84b910c2 0x370416280ed01a2 0x219c1d2881d0f26) (w 0x215c6f78b691916 0x16a471e85830742 0x2ca43cc4dc193c2 0x1a623ccc3a10b52))) (q (q (w 0x4725edc31717b6 0x390c5ed831503d2 0x31c06080bb0192 0x215c47587fb0f32) (w 0xe844f08dc11bde 0x2ef205dc5a902de 0x192c34c41e9885a 0x6ec12985b5076a)) (q (w 0x13d427886f70022 0x6ee020850b1c32 0x25ec0dd869110c1 0x1c4c3fd87930ffe) (w 0x38ec43688eb103a 0xbd400680671b66 0x160c5b4816f1c7a 0x219c6f781051916))))) (q (q (q (q (w 0xe842d480bb10ae 0x2d8c05381648377 0x291c18b8e3f0072 0x2da40b788a90f5e) (w 0x37bc06880ed0b06 0x16a405d81bb1916 0x88c65f40a78742 0x15442aa86150fb2)) (q (w 0x201c68586b310d2 0x275434a83770b9a 0x23ac40487fb0c6a 0x192e285885b10ae) (w 0x21b43258e2710c1 0x168c0dd83a5014e 0x29e05d88671c7a 0x150421b85a11541))) (q (q (w 0x142c70c88208377 0x6ec24d84b510c2 0x37bc0b780671b66 0x219c645858316d2) (w 0xb140768b4c8377 0x29c0dd800d0976 0x2ec6458def1c7a 0x322c4a683a10b52)) (q (w 0x29e2d483a10176 0x20b205dca3b0ad9 0x5e6412884b02f2 0x377a0ddc3a9014d) (w 0x2de44a542c58946 0x35bc561885c8b53 0xfa42b18c7902de 0x2fdc6b7885d04d6)))) (q (q (q (w 0x176c42b886b10b6 0x7341fb85c10b8a 0x259c2d483a50752 0x1b9c43445a996f2) (w 0x11d44358a2f0ef6 0x35bc42e847b0296 0x31e40c8882702de 0x52a325c3e90ac6)) (q (w 0x192c5fb4691895e 0x192e4b385a910b6 0x1d8c4bf8a291211 0xe1c30b83bb0ebe) (w 0x21ac4cc826b0d72 0x1bde433884710d2 0x192a3ccca0707d1 0x28dc3de464b874a))) (q (q (w 0x140c25483ef07d2 0x192c07c84ff19f6 0xe946d645a98b52 0x28f40a545a98b52) (w 0x14f2325c96707d2 0x34ca3d7c3e90b22 0x1d744d5864b1332 0x219c435826b1716)) (q (w 0x16844b3879902de 0x1ebc6ad847b10d2 0xe8442e87990f3e 0x259c1d488570b52) (w 0x10c44d6464b87d2 0x34cc30b89b28f5f 0x1ebc43488078d72 0x1654435879f04d6)))))) (q (q (q (q (q (w 0x21742e285e10bb6 0xfdc1d085c10b86 0x215c2d4864b039a 0x3202325c9670752) (w 0x12a41f783d50896 0x192c07c84ff0a06 0x252c2d4c5a907d2 0x208668f88628c97)) (q (w 0x3e4412c50307ea 0x1d722d4c5a90c96 0x1d8441b464b95ee 0x2fdc1f4816f031a) (w 0x201a3b0ca3d0f32 0x171c0a587611332 0x259c1f485a110ce 0x21ac135886910de))) (q (q (w 0x16542e288068ec3 0x7341fb85c30b82 0x16a4435826b0ec2 0xea442b885d12ce) (w 0x21a41d088610f3e 0x16a64b383e908f6 0x2b0a3b0c47b10d5 0xfdc416c5c10b8a)) (q (w 0x164c2d1816f039a 0x52c1358903095e 0x37fc23d886b12ba 0x217442b879f0b52) (w 0x1c1f483a10752 0x139c37145a992ce 0xe942d444e389c6 0x16a607c8c1089cf)))) (q (q (q (w 0x12a45a146e389ce 0x37aa454ca870a06 0x215c1e983e90906 0x3e437188a90752) (w 0x28da371c3a509ce 0xfa407c88a907a6 0x22a2371c6e309ce 0x24261f484b51536)) (q (w 0x22a4641842b16e9 0x1b8c48485a307d2 0xea41d284e701f2 0x252c273c4e716f2) (w 0x3e427388248dc7 0xddc4b240f98dc6 0xfa4348899089cf 0x150c03d84e68dc7))) (q (q (w 0x9ac21986e30da6 0x215c3cf886b001a 0x21a41d083a910ba 0x259c2d08ba701f2) (w 0x3461a8c1489cf 0xfa2371c0f90862 0x1b8c41e853d12ba 0x139c21880f91c92)) (q (w 0x344ae8c288dc7 0x139c21880f907d2 0xc5c534879e904b 0x74442e8a0b062a) (w 0x185431981a70742 0x14f4307865f0a86 0x38d402b88570a82 0x2094049883d1c02))))) (q (q (q (q (w 0x3924218846f0dc6 0x259c27380f907d2 0x197e3cb83d489cf 0x102c51e86a51541) (w 0x197c6d2440b896a 0x4fc29b85610abe 0xc24006840b00ba 0x2e9c3348a4509fe)) (q (w 0xc2625a80f907d2 0x183c33287971815 0x157c1ea8311061a 0x3421b805f0a6e) (w 0x168454d8bd109fe 0xfa427384b50612 0x12ac0a5430981f2 0xcc457f440b87d2))) (q (q (w 0x19f443784e78b8e 0x19940b7814b04d6 0xc442c9885d10ae 0x1ae420583a10752) (w 0x21ac410886707d2 0xc244a580f5106e 0x199426c814a8cbf 0xfa432f840b0622)) (q (w 0x102e184894b1042 0x28ba273c6b909cd 0x12ac27f465f8cfa 0x102c412c14b0dc7) (w 0x20841f483091296 0x206462d43098612 0x239c47b87fb09da 0x21b44cc89d509c6)))) (q (q (q (w 0x201a205c86f0b8e 0x2174135886f0b8e 0x158c32544e390ae 0x5bc37b83771716) (w 0x266410184e30f32 0x217442b826b0f3e 0xc244b383a10752 0x21ac433894b07d2)) (q (w 0xc242d18bb310d2 0x31ba271c9671296 0x21a2276c00b028a 0x3e4006440b8816) (w 0x13fa325c4e31c4e 0x3dc2378a11194e 0x3427183e91042 0x316a325c0f90c96))) (q (q (w 0x235440c8a8d161a 0x14da37bc5971012 0x12a40a548079446 0x24260a583e891ef) (w 0x192c27189910952 0x1bde37b8b0a92cb 0xfa44b2855f1211 0x259621685369213)) (q (w 0x1f744d5899914a9 0x26ce35c86170c72 0x14dc40c849b18b5 0x26cc31c84150fba) (w 0x185c35c85c70cda 0x2a2a4d9c86d10d2 0x2e443de89e18952 0x21ac43389b310de))))))) (q (q (q (q (q (q (w 0x242418484e31367 0x1bde33686f69213 0xfa42af85611881 0x24242a186f710de) (w 0x21ac434830910da 0x14f2484c4e310ce 0xc2421b85a313d2 0x10dc56e864b1212)) (q (w 0x192c18485a31212 0xe1c0c688469213 0x20a427383bb106e 0x1f9c3b383a110ba) (w 0x164c23e816f0c72 0x20841f486b90752 0x219c43786170b8e 0x139e484886910d6))) (q (q (w 0x21bc27385430ded 0x21b4435886709c6 0x1a92273c8690612 0xf5c3dd85c5061a) (w 0x185c26a84ff09f6 0x165c2738a2f0f7a 0x21ac43386b910d2 0x21b427188211786)) (q (w 0x18ca271c3091212 0x27a4304846f18d2 0x2084271843513de 0x168c1f4864b1212) (w 0x1f2c31c43098612 0x316a271c6b90bf2 0x139e35c86171026 0x124a2c7c58f0c1d)))) (q (q (q (w 0x11ec1f4464b9722 0x259c409c3090f97 0x10b40a2853c9213 0x288e4f08a369423) (w 0x121c48488131042 0x216a184c3e90612 0x12dc4fe481386ee 0x10f2484ca11001a)) (q (w 0x9ac31d496592ca 0x71e0e385c09423 0x28a621e84370a6d 0x157c2548e27001a) (w 0x12044b3882107aa 0x3e41f4847b090e 0x14f402d860e947b 0x18f44348615086e))) (q (q (w 0x1d8c00689a1142e 0x1ae40b78b8b1c4e 0x216c410896701f2 0xe8442e826b074a) (w 0x28f443583a910ae 0x71a522c3e90b26 0xf541f681c7881e 0x208452285610abe)) (q (w 0x291618483e912ce 0x29a642e8b8b10b5 0x20a40b7882d10b9 0x164c1d0879f0626) (w 0xfcc43585030752 0x291423e8309147a 0x5bc3cc482d87d2 0x3430a87748f33))))) (q (q (q (q (w 0x2b7c31e8c290a7a 0x1d8c43489a11ab6 0x209c3cc8a690dce 0xe84414885b10ba) (w 0x252c43583a9074a 0x28f407c86b9105a 0xfa4522846f08fa 0x2adc4ae8c928f33)) (q (w 0x20b61f4830917ce 0xfa4416895d1295 0x2ada3ccc799148a 0x2914184814b0956) (w 0x285a416c79907d2 0x1f7442b8a699a12 0x17e42e289ab1326 0x185c5d3859509c6))) (q (q (w 0x21a4006841508d2 0x12bc55689910a6e 0x252c435814b12ba 0x291423e8799105a) (w 0xc2407c83e9147a 0x16fa184c85901f3 0x241a2dfc5c5035e 0x259c1e7890907f2)) (q (w 0x20b6565843c8f33 0x1b9c42e8deb1279 0x209c51b886b10d2 0x259c41684a90906) (w 0x164c0b7835107d2 0x103c2dd499387d2 0x259c3cc83d507da 0x170a3ccc3e9146e)))) (q (q (q (w 0x28f65a083f90052 0x26cc3cc864b1212 0x12a42418a370b4a 0x216c1f48967105a) (w 0x28a44ee47999326 0x2a1c27f89098a76 0xfa42408a370952 0x2a6c484499392ce)) (q (w 0x259c1f48a8709fe 0xd840fc860e9213 0x20da1b0c44b08a6 0x1e4619383230f22) (w 0x24c24d9c30907d2 0x1fa41ea87f314e6 0xd8633682b106c2 0x114c641836b0c1d))) (q (q (w 0x215a4eec3e90896 0x3cc1d385c10146 0x22a42078409181e 0x2cec00689dd07aa) (w 0x19b44d9836110b6 0xc2443686b910de 0x126c4c9859302de 0x24242548483096e)) (q (w 0x28e1f489670f32 0x217441b82791235 0x64c0c680df0562 0xdac0a38b4110b6) (w 0x1ef4307805b001a 0x2e4422584531906 0x120c41380a30c96 0x21ac48484b70952)))))) (q (q (q (q (q (w 0xfa42c9816f1326 0x1e64184886d12ce 0xfa43c884e88147 0x32c20a3c0f910b2) (w 0x3e429d84ff0182 0x13a6624853a86c3 0x218442d814710d9 0x185c2cb84e2828f)) (q (w 0x23dc40380a289c7 0x241a3c8c0a307d2 0x169423a853708d2 0x1e6605183e908f6) (w 0xfdc23484ed0019 0x13b621984ec8f7b 0x1e6425887bd120d 0x11ec2d2814b08ea))) (q (q (w 0x1e66051879107d2 0x22d42718af909cd 0x11ec435840b0b8e 0x21bc71080a307d2) (w 0x164a205c79110d2 0x102c4338799028e 0x102e3c8886f07d2 0x26841288c5f0c79)) (q (w 0x1ae43f987ef12f6 0x139c328886c89cf 0x1ec04a88571a12 0x2cec3de800d13d6) (w 0x21ac23e8593028e 0x356c61483e908f6 0x28c481849b0f22 0x102c5d985a30b2a)))) (q (q (q (w 0xfa423d886f1c42 0x217204ac7910146 0x209c49e81478dce 0x297a205c85b0406) (w 0x21744898245062e 0xd9403a88570542 0x102c0a083a7073e 0x1d9c4d585fd03f2)) (q (w 0x171431c87e70fba 0x14dc20a84690b76 0x11f435c89910a76 0x31e40b7814b08de) (w 0x2a3c23d886b0c2e 0x9e457f407587d2 0xf142e282a190ba 0xd96350869d062e))) (q (q (w 0x1ae403a84b11402 0x11f4413814b10d6 0x169404a8c7902de 0x11bc317879110d2) (w 0x1d605183e908f6 0x211c37583810fc9 0x217452a81930faa 0x216c373886d1332)) (q (w 0x21a40b7830907d2 0x1d642ae838c89cf 0x9c40d2870d0ee2 0x1acc35882ab04f2) (w 0x1f744048065142e 0x17243e789ab0fda 0x165c2718a550b96 0x362138c6170d72))))) (q (q (q (q (w 0x1a9c26f82e90232 0x138c13885c50cd6 0xd440a089fd10da 0x14dc094841509ce) (w 0x11ec43583090a76 0x11f4413814b098a 0xfa404a80a318f2 0x36603a886710d2)) (q (w 0x3642588a01145d 0x52c23d847500ea 0xfa404a87910146 0x1d43bd836480eb) (w 0x1ae404a8c7902de 0x209c0a5847b10d6 0x1d605183e908fa 0x237c2d88bc700c9))) (q (q (w 0x1f743f088d51032 0x219c2e385970c72 0x11ec43581eb0c2e 0xfa435c88690b4a) (w 0x19b418488211296 0x1d4032c86d10de 0x28e470882a812b 0x66441489f110b9)) (q (w 0x8c62580fb0126 0xc2407c83e90d72 0x20841f9850317ce 0x2b6206cc16f1296) (w 0x24642e088370b8a 0xc2435c800d143e 0x252c4108be707e6 0x286406c859284e3)))) (q (q (q (w 0x1d9c3fd8271086a 0x126c32887f31032 0xfa40f58ab70b2a 0x2084437886d1296) (w 0x217206cc07510d6 0x37c1d18d150146 0x319c42d40a39426 0x182c10b80a283d7)) (q (w 0x185468488570c12 0x1d1c4d086390c7e 0x1a5c40188010ece 0x1ae42c9816f1366) (w 0x171c2d183091296 0x25423e80d910ce 0x21ac437886d0cda 0x1d441083e908f6))) (q (q (w 0x28e13c8826812b 0x1a84014811501f5 0x38345f38c4d0a06 0x252c41080f907e6) (w 0x85e1d3885a81b3 0xac43e081b910ae 0x1714352831713b2 0x13ec06f83d70f76)) (q (w 0x165c33584d509fe 0x185c06c8867145e 0x21b435c88690b4a 0x52c4358b910612) (w 0x9c641083e91296 0x217457f8c3b10e9 0x8c50c8607078a 0x4542e285b901f6)))))))))) (q (q (q (q (w 0x140c350869d062e 0xfcc7068be701b2 0x5bc4a580f90d72 0x163a06cc82110d6) (w 0xc043a0874303f2 0xc2435c81b91a12 0x28c21b2c86710d6 0x28bc26a84fb08d2)) (q (w 0x52c13880d90b46 0x2e442c9847b08fa 0x20844a583e9012a 0xf5c27d407580ea) (w 0x13fa06cca8d012b 0x17467d83611692 0x1d425a853b0a6e 0xd86403882c84e3))) (q (q (w 0x24f21c6c88710c1 0x18f442e84e39a12 0x26ac3b387dd11c2 0x209c43586b90faa) (w 0x102c1b48a8889cf 0x139c52a85fd0b2a 0x14dc20a886b0c2e 0x5bc4d984af0a76)) (q (w 0x1d42c9847d0296 0xfa44b3847b10de 0xd82205c27110d2 0x4641a74361896a) (w 0x137c33283c505be 0x12bc33e86a1147e 0xd844b38c790296 0x1d407c83e90816)))) (q (q (w 0x259c348890281f3 0x1d41f480f904e2 0x1a5c153866681f3 0x164a08cc6b905fe) (w 0x237c08c82719366 0x18e43f387e10e8e 0x197c30b886f0b8e 0x37c55b88670b42)) (w 0x52c412886b0956 0x1ae4434847b08ea 0x252c184882107d2 0x8cc07501f2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(14,900812294585450633),(31,435805674616520401644369838214),(40,66497856824778177679360139),(47,1094495120404078731),(49,45194806660840863775906372992012238854),(50,1117025764200104031),(58,16242147423),(63,82209870535548805429919751),(70,96217066512527),(74,14430126151),(76,113261375783055),(77,117659959230615),(80,8966135553199758000274),(81,79172421034033),(83,5030607089438461857925034515636318),(92,64079857652130375701569672),(93,8966135556498762973388),(94,16309379303),(101,9003105606937009922230),(105,64383048328715367900954771),(108,108206793901283456028827746),(124,14765744223),(127,13577312604388663763017),(128,193520556761173),(140,15705276511),(154,2139948428184489377798),(161,1094495119531794579),(163,7084058689890192457745),(164,119859250954395),(165,15101231311),(184,85772108693537),(186,85772108308513),(188,864776900026572833),(209,174243515532930815350438074963846827999279),(210,222104838832168),(218,13208413748962376736809),(221,614087779472288341232139903070),(224,747804643539490373091471999016),(227,1040449724913074359),(228,1044936275129999447),(244,8080597252170094690443),(245,11437819058456290058278),(259,13355924648406880313355),(261,777516413555760094553181634604),(267,1433658),(282,581900130816645208529855160458),(286,8855504605810728960144),(287,4462605538907061055616509398958228),(311,1842034374364004401),(312,1013430870558367801),(313,96718788228417418722279441),(317,33851841631294956146851856),(320,98967926202513),(323,224306882388040),(334,8855301948225745174700),(336,58033162216949006286979089),(337,8634112159971199967296),(338,8855301946026721869968),(347,13355929156955920621615),(351,15033958529),(352,1121524415823773900),(353,3579091724402445123609),(354,34759827421229969580310534),(355,1094477525801844870),(366,126034796609696959604080660),(376,38689869460746878073749542),(387,134704335896755),(388,778294),(389,1121523866068074670),(409,36269877760486248263516184),(412,1121498024188764299),(414,6752269527285920612497),(420,136904701386921),(434,4868360206215552791494076003639318),(446,14314948153214964662301),(454,117657945169943),(483,584374196584054767858239045771),(486,220457719136328),(493,67797402372312750923445173886997069834),(495,103375480398456633684475911),(500,1835103),(501,131955691208848),(504,9187577560622870315189),(526,27506161805062804009533446),(529,32039633624114613744893962),(530,111829881547431942942285874),(542,8634067138824709456076),(551,129207784546474),(557,16108069005),(577,15101231249),(586,131956429406352),(587,123159598186640),(594,34457559077345613054541842),(625,131954348523569),(628,8117553798962190827654),(630,8929210537655454359691),(631,11142315338119445266446),(655,36271058496239748084465688),(656,36271316764167578900299800),(665,128657693171867),(681,1837521980522823709),(683,255044061059638563850640809998),(695,123160135155868),(696,133605361377430),(699,63778184716348),(700,100949106403997718168330257),(701,6937411062853300212682059015684175),(702,12618554794363924963398),(703,12765628834750780792858),(704,1053965465691201632),(724,118211393020039),(735,1040455772024938535),(747,36271648864101102483046444),(759,9150670557827942449320),(760,316949224232528777659311390799),(762,63145347830451359732031829871780257818),(768,1049465171444646094),(770,55616786528941771397922950),(776,66800715464475091397607563),(786,33853944816841031007174696),(789,106392593294463479491338334),(792,74962293200719305290121384),(805,9187568551772401795216),(814,9187573052623585460403),(815,9187573055373639852232),(823,113643749955256794804297784),(832,1058470167649075334),(861,28455207006),(868,4464535439940503601184),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,133605092925590),(882,3449143),(884,576514084926357536),(885,3547451),(886,2596428236058526387165762186502204),(889,3514641),(890,8966153565948933161160),(891,64984227434328242588016732),(893,3318039),(894,3514649),(896,155582103371782),(897,3318043),(900,3318049),(901,216057524879400),(902,218256548134952),(903,216059672625224),(904,213310893555784),(905,28992077918),(906,7932928706946014584967),(907,162181455118376),(910,3350823),(911,164380478373928),(912,32038452888361113923944458),(914,3350827),(915,132506251026447),(918,20335034462),(919,6604510890821396422682),(920,38689795660229544629288974),(922,15772475506),(923,869298644347756697),(924,1121528814071316649),(925,3187043),(926,3383607),(931,3547447),(932,36270136028414079079350296),(935,3383611),(936,3416379),(937,75264524642109965081100456),(939,990912328974876819),(941,1441187618846343216),(944,15101190256),(946,2892097),(947,3547457),(948,3187015),(949,3099395317538511470598),(950,3219787),(951,3318099),(952,222656742391880),(953,224306009833544),(954,1090000867430719627),(956,174243681666147888533857810186315397447712),(957,1103511116020621519),(958,53332421574688),(960,3023183),(962,2941263),(963,3481935),(964,3514703),(965,3187027),(966,2332704912893443004169322554933273),(967,11585046203638290464813),(969,3449175),(970,3514711),(971,1121514518809747640),(973,1085497268139204777),(974,297137346941367964621597106216),(975,1499194),(977,3514715),(979,103915929821352),(983,1058466322848481434),(984,12322906983029065572431),(986,1414180314733232157),(989,38689795678274733222936646),(991,1085473625149415592),(994,33853797224871843798024232),(997,16174932063),(998,3416427),(1000,3481963),(1003,1085494518957662409),(1004,33853944816845430664527916),(1005,837771247530205330),(1007,508965587939459120),(1009,105561236906039),(1010,11585073225236054728730),(1012,1666398390298755122),(1013,109411771653782901061181479),(1014,3449203),(1018,36272091640008665385730100),(1020,126455515504777),(1022,2596448045819348736855267885908000),(1023,3449191),(1026,96718788228419618752167965),(1029,25569525854),(1030,38689094508318756245340177),(1033,12482781245),(1035,508960090381549647),(1036,3383667),(1037,576524531226361948),(1038,28186771550),(1039,62129588387888),(1040,14631419999),(1041,132504104632497),(1042,1094498418939256982),(1052,1116992773347090489),(1053,864776896872423488),(1054,8486466158036507517062),(1058,1116998270905163831),(1060,9187577560622870315190),(1080,1504255607157899334),(1081,8264925050529462878257),(1082,1080959577744744497),(1087,62478746394127924395127306217507848288),(1088,8486321992267675230262),(1091,83568722632727),(1094,9150593984536695742522),(1100,12766200854575686836250),(1118,9150621011627119288416),(1127,133605361377478),(1128,113813011112078),(1129,968358042658816138),(1130,3383655),(1131,121508719665298),(1132,4722789856972772868128),(1133,783720353071489158),(1134,136349643186265),(1135,3449209),(1137,1094503917638443206),(1138,1094492921112117382),(1139,13872496542763753201752),(1140,83022926962826),(1141,27717009502),(1142,16108044397),(1143,896308694488260742),(1144,4722911482202540408888),(1145,4722803383716721393696),(1146,576514084926324768),(1147,1013430327111737551),(1148,3099395317540793450536),(1149,3481959),(1150,123154966519841),(1151,1121531011081502901),(1152,120410953375858),(1153,1058466873409683663),(1154,136355549880488),(1157,4722911480553876996144),(1158,14228775057),(1159,11142297321521979711530),(1160,4169446078257234583566),(1161,11806425149669892284448),(1162,28723642462),(1163,123709756276893),(1164,118210788794503),(1166,11142315338119512449038),(1167,11142671148878353784846),(1168,11142671185715952746510),(1169,111225898316026437010137136),(1170,34456378341592113233592338),(1171,11437526296992653131814),(1172,168776242905094),(1173,136355885252793),(1174,1711434386102509621),(1175,517290349550164463064450039035320150122540),(1176,14430052502),(1177,1085493968262193286),(1178,837771247731761298),(1179,2629947),(1180,106115288629401),(1181,3984933620766124277789),(1182,1581102),(1183,8301989693608758182056),(1184,3121523),(1185,3514721),(1186,3579078213603831447584),(1187,22482518110),(1188,3121473),(1189,14631485535),(1190,120407060603014),(1191,842259452384133254),(1192,102814874558598),(1193,3383643),(1194,2892123),(1195,2842939),(1196,707150362641645626),(1197,1562819447227252828),(1198,123709890977999),(1199,1058466322579603590),(1200,6789217058629136621704),(1201,3481903),(1202,8634067138824709456011),(1203,14362984543),(1204,36574249190831991028121632),(1205,2629943),(1206,1121524414548639913),(1207,777500098112323837167787278395),(1208,2810167),(1209,3088727),(1210,17833685210871661313736710),(1211,963870386218524806),(1212,38689426680315922522431502),(1213,3547439),(1214,1612415117013073958),(1215,3416445),(1216,1062978718233223343),(1217,2580791),(1218,1094504467595583658),(1219,3383631),(1220,2892111),(1221,3416411),(1222,16644571265),(1223,136355549806721),(1224,990912328639307915),(1226,13208413754460270542886),(1227,128650578813027),(1229,134702188167317),(1230,66196252509633430609363084),(1231,118211795402899),(1232,3481969),(1233,1121520016569073824),(1234,123159933321309),(1235,16108069036),(1236,131956429463696),(1237,3383659),(1238,120410080870554),(1239,96718788228417968880746513),(1240,6494024117452704669832),(1242,1085496168627437740),(1243,986406530189934742),(1244,4280058992004488953888),(1245,932325396946477190),(1246,113809252556943),(1247,287236849347453308771902996502),(1248,986406530055766216),(1249,995413728840712327),(1250,616564261504849560192244039702),(1251,113811198722191),(1252,4722911475605470642232),(1253,98967926169768),(1254,58337054090517623562469515),(1255,1918659564040838266886),(1256,32340684347767820887670790),(1257,13872496542762679066649),(1258,16643956851),(1259,3416435),(1261,1531968),(1263,13208332681418425950255),(1264,8486488680436583743688),(1265,3121467),(1266,8966135548799832473746),(1267,109411771653779054783848495),(1268,129207784136843),(1269,1058466322848465038),(1270,72846488503903778604712080),(1271,129207784038539),(1273,13577348635934461386769),(1274,14020102020550418202669),(1275,79170139185167),(1276,1094498968963571890),(1277,968389381894381715),(1279,851282596369686674),(1280,1103514963975757970),(1281,38689574254271261716135983),(1282,104576031423286146071412815),(1283,123709756661920),(1284,1058466323049865370),(1285,1080969473349263407),(1286,1711429987989159996),(1287,4169387534761486311456),(1288,111225898279994892218802223),(1290,1094495120404332698),(1291,202317723689008),(1292,1040449725315760270),(1293,123709890977992),(1294,864776894657568827),(1295,118210788909194),(1296,136905439903956),(1297,72846267147485641281487048),(1298,1616823056242884630),(1299,16712007797),(1301,16711614569),(1302,16710967353),(1303,1121530463741853896),(1305,1914056233065988110),(1306,1013428124396994705),(1307,16175079636),(1308,15101173920),(1309,133605831188693),(1310,127008761372807),(1311,16712106153),(1312,73450582456316567458594962),(1313,28455084126),(1315,544998783139381304),(1316,4722789871818260496410),(1317,4722848418613416312911),(1318,53332421525578),(1319,15503794342),(1320,1441187618644819997),(1321,1080987619922919581),(1322,1630365194696540234),(1323,23287824478),(1324,9187293788211378331784),(1325,1040449725517127830),(1326,287236849347507371761057022026),(1328,111225898316026438285271081),(1329,12618009843415447429145),(1330,136902151184556),(1331,61057026490673648194666635),(1332,13577884581333220286511),(1333,1035925232752582790),(1334,27918336094),(1335,8670987639222433071242),(1336,69521167673662057521266822),(1338,55616491349509745386070151),(1339,1855553423006335036),(1340,136905574195437),(1341,8966198612941531087050),(1342,4722789854223926706202),(1343,4722789853673566847002),(1344,1058459725509836934),(1345,4722789852024635015190),(1346,38690090763120168722120729),(1347,14430126215),(1349,1035946125889749192),(1350,13208413754460270772294),(1351,136904701657257),(1352,1121523315976364201),(1353,1121529913046130869),(1354,1121498023584923801),(1355,8560329705974331457736),(1356,136905574195431),(1357,1058469622188753101),(1358,1711502557165879356),(1359,109416789780668749611425866),(1360,1117026313418997970),(1361,36574286156395327020269600),(1362,1058466323049701515),(1363,1612416766616289350),(1364,9003002017000365203609),(1365,8707921672962785788108),(1366,8670983144970466771151),(1367,132506990280809),(1368,224854490456104),(1369,12322888965331752706122),(1370,98416425255046),(1371,127008023134415),(1372,136905573802167),(1373,12987016787982040104992),(1374,1499182),(1375,38689611147776452572176413),(1376,1121529914053157077),(1378,195164521971718),(1379,8929282601847367581901),(1380,601692661014457536417509113882),(1382,1878135743378587708),(1383,12322888963681947885575),(1384,15975456864322930016288),(1385,606654394809610878207796936730),(1386,136349643120727),(1387,74960116007462272821067808),(1389,7708172398800219968447085843800093),(1390,1080993118353596618),(1391,8855495625552529318092),(1392,9187559539076595622088),(1393,12987016787981905813536),(1394,27506272508047443628711954),(1395,36271907132035531643879464),(1396,3911169165215450349574),(1397,8670960626971927077021),(1398,118211594117258),(1399,106115557032093),(1400,4169455099202062680104),(1401,62129588469854),(1402,1657386792460812385),(1405,75264524642109967228846280),(1406,14429634643),(1408,544757697290793403921059741836),(1409,827042477460491792596377092168),(1410,7627077366491404415415201427030088),(1411,1666456664415027250),(1412,13873608934620694192169),(1413,14020070494803673833564),(1415,1022603455791620132633085337674),(1416,1089990971021230278),(1417,1666456664482406450),(1418,9187573052624927908041),(1419,113643749955257345633607733),(1420,132506990485680),(1421,1094503917571096749),(1422,118210789040281),(1423,12322848430735546228806),(1424,123624987904018871474118674),(1425,6937420966373282454330931436748870),(1426,1085496717980950733),(1427,827043686533885362014251483206),(1428,7084391982655930638369),(1429,1630361895557636173),(1430,8892199941622528737425),(1431,198465338834984),(1432,819750800968704151),(1433,1040449725651370188),(1434,2596448045517117281951610592264224),(1435,1117026313419071698),(1436,8966104026352293486731),(1437,1058466873409495179),(1438,127008761258150),(1439,73450951463264434129682638),(1440,127008022642823),(1442,14430126281),(1443,15200693613226860347424),(1445,118207768879242),(1447,8929215044004330766538),(1448,11806461204855794393129),(1449,423374103060545568),(1450,134706416558269),(1451,38689869442725882091987023),(1452,940931148387079202435282509884),(1453,133055538454729),(1454,1089998118048161993),(1455,1666466566462398514),(1456,1581110),(1457,121510733349021),(1458,5050916748227246663339448310652960),(1459,6774587279321063975439518378033222),(1460,123158188392481),(1461,8560329705972183711912),(1462,16712106041),(1463,1085496717980852429),(1464,1121528814004502732),(1465,837765199746654363),(1466,71032730754029767500349595),(1467,1121523315976560841),(1469,11806208973588639514641),(1470,136905439903965),(1471,1121529364297343197),(1472,136905439977673),(1473,8486497687635368706248),(1474,1121498024121827481),(1475,136904768495769),(1476,11806492703664504242208),(1477,1441187618846277664),(1478,70126220951342272520593582),(1479,1121528813870399662),(1480,16712089801),(1481,4722888963654916227154),(1482,127006881423459),(1483,134706416484541),(1484,1711434386572542012),(1485,6789217058629136621718),(1486,9187239745015581425809),(1487,100062470725671),(1488,129758144053347),(1489,1062978719843696715),(1490,12618090910408166268950),(1491,1094498968963309715),(1492,6125438744705404038538038238920710),(1493,136905573720217),(1494,1121529911972421813),(1495,1121530459177943193),(1496,53199119357155448965939336),(1497,73148867582310617599099087),(1498,1044962122311327951),(1499,1058459725174284427),(1500,134704336044232),(1501,136901614207129),(1502,986399382491603098),(1503,1666395090622799925),(1504,6937391252185562137352696987500616),(1505,1089990971021189321),(1506,1441218405574549536),(1508,6368958884011645846577117779017768),(1509,118207903088787),(1510,423374103060561962),(1511,819750800968704143),(1513,1121529913046376658),(1514,38689094508320405579890717),(1515,16174973135),(1516,1085497268072095913),(1518,121510196502728),(1519,129207783759947),(1520,1666430276136091730),(1521,9187564043226314367183),(1522,1044962121035997319),(1524,123155772473377),(1525,136904768299161),(1526,136904701190297),(1527,15906537672),(1528,1842005786189193256),(1529,869298644012302493),(1530,1117026313418735794),(1531,102265051635847),(1532,232760536037143348928926007322),(1533,118211594543305),(1534,14352080331592878678034),(1535,136904768495777),(1536,4722789854223926640666),(1537,136904768495785),(1538,4464639049123836264488),(1539,104575551798932480008347677),(1540,108203104088588605979025455),(1542,116008611299462),(1543,116009685147786),(1544,118211392749703),(1545,32038674276311596202786826),(1547,1094503917571096746),(1548,70730204160225928333607050),(1549,14020102016151365050397),(1550,4464621032526035189812),(1551,1058466322848104590),(1552,1747432393037717551),(1553,123709890822301),(1554,1819489987075645487),(1555,932356186829086859),(1556,120960977551507),(1557,128657491845258),(1558,8117414157133615882380),(1559,1121529913046163637),(1560,940940819793613608619046846556),(1561,11585037213481465929757),(1563,1531950),(1564,8523413684433464967302),(1566,10469482555),(1567,6789122481387425939603),(1569,1360178899908419598),(1570,124258908258418),(1571,8855495622802609111210),(1573,1040449725315235974),(1574,1040455773166624934),(1575,1612398074918617126),(1576,986402131404865678),(1577,1040449725651321031),(1578,69823804979453883109982342),(1579,1058470171944542378),(1580,31131758528153741401669642),(1582,111829918476942290041921591),(1583,129206173147179),(1584,129204025663563),(1585,1878064824006098994),(1586,4722789847626051567654),(1587,11437499272096421175334),(1589,127008760782983),(1590,316945295002213565533790887965),(1592,1089992620221554834),(1593,1121528813870399654),(1594,1414162722278776874),(1595,123709890879645),(1597,13208990287230585815110),(1598,113259361722383),(1599,105560699969583),(1602,14630527069),(1603,1085496717980573866),(1604,202317723697256),(1605,105563586043937),(1606,1657386792527921249),(1607,108202698242195238399959087),(1608,164378196393990),(1610,1661879944848424974),(1611,134155586650226),(1612,8523413693231168536710),(1613,1094503917571063974),(1614,995415378779332754),(1615,7416311777694326096007),(1616,8855504637700055998634),(1617,1504261105521385542),(1618,133605092409491),(1620,1121530463204679852),(1621,117655865073689),(1622,1013429777154179228),(1623,121510666248348),(1624,968389380820631698),(1625,129755929460842),(1626,106113677393936),(1627,130304208887976),(1628,1085496717980590253),(1629,990912328102027403),(1630,1058466873409249419),(1631,8707921672960638042284),(1632,134705611301043),(1633,7416311777694326096017),(1634,7416460396482029322385),(1635,1062978720179503218),(1636,16175079625),(1637,869298093518282912),(1638,179773641162792),(1639,1094498967956816050),(1640,1121528814205984944),(1641,914332989407846546),(1642,14430126103),(1643,119853948723275),(1644,111834567592453638510764082),(1645,1657386792527601711),(1646,16174973073),(1647,990912328639144093),(1648,1508763056686776390),(1649,599232500292500700848365093064),(1650,134155989352568),(1651,14020070494802197045277),(1652,1080993118353195178),(1653,8671005660219421343883),(1654,13355924648408021327914),(1655,8892389116999019921579),(1656,995415928602190022),(1657,134706416476340),(1658,126451555590243),(1659,1121531011685253288),(1660,113643749955257346237980728),(1661,133605361377415),(1662,990912328102273181),(1663,14020646993490134925372),(1664,1657452764567838768),(1665,16711753912),(1666,118209782145048),(1667,1080993118353236138),(1668,131951059410991),(1669,544998783139414076),(1670,126457662332999),(1671,16309346410),(1672,15503081578),(1673,7626485627525553365355790273511464),(1674,11437499272096421175318),(1675,544988887534764064),(1676,544755279439118145865691332752),(1677,544988887534731296),(1678,85768014356507),(1680,12987052816779059101721),(1681,133605361377481),(1682,869298093987987513),(1683,95664424280103),(1684,96718788444595699669393440),(1685,11437247068317056942099),(1686,1819518574713471015),(1687,16711614581),(1688,747786514375139103323181146126),(1689,13355951674954057474095),(1690,118211594313875),(1691,1504258906229694478),(1692,222657614946376),(1693,297140974715081595626671513649),(1694,747805852612901954708832616486),(1695,12987052816778052313120),(1696,12081004585),(1697,4464639043075850993704),(1698,10847144907794660253719),(1699,1842038771873669164),(1700,1414224295198384181),(1701,16174424142),(1702,7708226811946639649682388093968432),(1703,6125540256393235927987932551790632),(1704,1914089222441812010),(1705,1585329197751689248),(1706,122115527851568498404065320),(1707,1121530463808970936),(1708,1085496717511073962),(1710,123705796829329),(1711,1121529914053157089),(1712,3579087224650907090984),(1713,136905506693301),(1714,11843327642267988451354),(1715,136905372786805),(1716,13356465085861937504303),(1717,891425031574052344718489354278),(1718,11437526291494759424041),(1720,12987052816778924777545),(1721,1396217599444312114),(1722,3911169165217732329512),(1723,11142099159290017587238),(1724,8670987648569691422859),(1725,29319882544347378251866159),(1726,11585037196439035723823),(1727,100615582834826),(1728,7416419864085382987921),(1729,2877773149089082458118),(1730,1121523314298642585),(1731,38689869460746878073782314),(1732,7261399777570449922909246547361830),(1733,4169387534761419202592),(1734,123709823328401),(1735,905311496300576916),(1736,96718529974000387191210001),(1737,134154512908402),(1738,1711431636585504828),(1739,108202661326189092844003375),(1740,136902688047273),(1741,1121528813870096557),(1742,1049431081818857606),(1743,136905573703833),(1744,316947410622438421332469669935),(1745,828720062306918487),(1747,1008927826391924880),(1748,136905372786872),(1749,3579087224651779645480),(1750,119859250946183),(1751,8707655931444491026493),(1752,1121528812595151032),(1753,66196547657538609962229900),(1754,55617266144289887205113992),(1755,36574175430877293685628960),(1756,8892389092256384262289),(1757,38689869402176441069002778),(1758,26297014516404308202872842),(1759,127556637737062),(1761,126447528566823),(1762,11438017184404234190895),(1763,136905506594969),(1764,113643491624268673533354039),(1765,1080992567254687822),(1766,7859141725703172726934),(1767,111829881506892948957519927),(1768,1085496168627544240),(1769,1053962166686457949),(1770,124259109585010),(1771,435803256654173686345998860422),(1772,1824007880823758854),(1773,1121529913448792245),(1774,990912328102002771),(1776,13651707570481151828023),(1777,1835137),(1778,15975961310911032246286),(1779,11142887365099632590862),(1780,15975934312411535114254),(1782,127558852591655),(1783,105563317608481),(1784,83569393999959),(1785,127558852329543),(1786,117654254460953),(1787,83572548182049),(1788,940906974040069925068044091452),(1789,465519862336850895076083253388),(1790,869295894763380881),(1791,71032730817082911062605962),(1793,73451099037210425460940954),(1794,123160135155924),(1795,8117553796212875042955),(1796,127008023109782),(1797,1094495670428688586),(1798,9039994594235728453839),(1799,38690090848697360352739384),(1800,1103514962096447634),(1801,1085496168560468137),(1802,7121271971551621914777),(1803,1035937327380496551),(1805,4722888962556008579164),(1807,123705595469969),(1809,8523409190181699584150),(1810,119857236893723),(1812,11142698173774585741350),(1813,1094496219781808306),(1815,1058466873409659027),(1817,69517957539321730818383919),(1818,8671005660219421368459),(1819,986399382491603083),(1820,14020034461607534485564),(1821,1499200),(1822,9150666050926625685598),(1823,55616380669045303061651592),(1826,56825306493165181198278796),(1831,8633652737832016035919),(1832,8634004038394227417170),(1836,111606940524626),(1837,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2adc32f827110dd 0x11d44a5814b0956 0xfa403a882108f6 0x11f4413427181f2) (w 0x3e441083e905bf 0xe8c0b782a086c3 0xd841f486b90b26 0x171c138836510ae)) (q (w 0x11a4433865f10de 0x12ac06f84fb156e 0x11d40a5882510d6 0x208408c847b08fa) (w 0xfa403a80f91296 0xc042df869680eb 0x2054407874711be 0x21ac2818b0b01be))) (q (q (w 0xfa435c8cc907da 0x21a418480750a86 0x168c56e40f98cda 0x235c49f83c88233) (w 0x49c1d181a90356 0xc8c41b885d0172 0x16442b18317064e 0x157c2b083d50822)) (q (w 0x169407c40b987d2 0x16544df40f990da 0x3e42e08add035e 0x13ec24d830900ea) (w 0x21a207cc86d0cda 0x219c2d186f715ba 0x12dc29780b901f2 0x2e4427d80df10de)))) (q (q (q (w 0xc2443685431262 0x10242078a3710d6 0x1d42af856107aa 0x348c1ea40b987d2) (w 0x1d42af85610172 0x276c42d40b987d2 0xe04138c38701f3 0x2e44ae89668543)) (q (w 0x208205cc07507d2 0x1921b0c0b90f96 0x11a408c40658172 0x52c26984fb156e) (w 0x1d41f4806506c2 0x19605c88211296 0x12ac55b85a11475 0x208403a83e90296))) (q (q (w 0x46605c894b00ca 0x28ec5508bdd15b9 0xc0c10c8d2686c3 0x1f0c30a87470c1e) (w 0x2ad42e38a8d0f76 0x219c1eb8469054e 0x16542cf84fb0cca 0xd8425584d901be)) (q (w 0x52c41289c310d6 0x464237847b08ea 0xfa435c886f00ca 0xc24410894b00ea) (w 0x2adc51740658172 0x11d40a584d309b2 0x252c410806508f6 0x1961f480750172))))) (q (q (q (q (w 0x10f203ac0811221 0x13f205cc3d3095e 0xe1c506411987de 0xc2662988ce8433) (w 0x1ce21b2c6170bf9 0x1d4c2ed85bd03ca 0x102e56086f487d3 0x176c341834f0d49)) (q (w 0x164a21eca99151e 0x286c05c44e79846 0x13f618b86a68173 0x33e06782a905b9) (w 0x21e216ec4530c11 0x113421c455d908a 0x4bc52b857e8ac3 0x212c452889d0d7a))) (q (q (w 0x1944558889113e 0x16e60328ad68b1f 0x9e01380230a05 0x21ac30b86bf18d9) (w 0x218c42f8869108e 0x1afc46645bf80ca 0x3944431462f8d7a 0x20da341c49b0ccf)) (q (w 0x325450b469182fa 0x1b9e6fb88648d73 0x2fe237bc9530afd 0x1ce6032812f0702) (w 0x17f42bf83571419 0x23ac3e887a31012 0x185c35f8a43122a 0x1cbc564435780ca)))) (q (q (q (w 0x28ec2b9472f80ca 0x1d0659f859f08ae 0x1d661bb8d1d0e5d 0x28da3c8c5430d86) (w 0x1e442c7840b8816 0x218c2a18caf06a2 0x80c39c88468b1f 0x1af439747398836)) (q (w 0x1ce442988cb0702 0x32bc42f840b1a3a 0x163c1d188570a86 0x1644656458f90c6) (w 0x163c3a08a8b09a6 0x3324611458f995e 0x2d4a2c7c58f0e73 0xf442b6479180ca))) (q (q (w 0x1a0c5454799879e 0x168451d8e048f77 0x6e439682548f7b 0x186c252472d80ca) (w 0x250c09885f91ae2 0x245439786670f9a 0x2b042ca886f14da 0x11442b684c51476)) (q (w 0x106c43286490a86 0x163c270806510d2 0xddc2c7885f057e 0x218c42e858f0f7a) (w 0x167c22b80ba8f83 0x19437440bb967e 0x38123e5c8650dd3 0x1e6454587cf89a6)))))) (q (q (q (q (q (w 0x163c3e087e18176 0x1f9e18b8cfe8f83 0x17fc3f7c595166d 0x29b433387cd0936) (w 0x21a42a1893d0406 0x217c434841b00ca 0x20065608e048fe7 0x1f042c787f30f7a)) (q (w 0x2a2a3dec58f1bc6 0x1f843de47c189a6 0x30c538458f8b1e 0x163c43147bd8012) (w 0x1a843de89348b1f 0x134c26c86651572 0x22741bb8df88f7b 0x21a420d83568fe7))) (q (q (w 0x25fc3f9835790d6 0x19437647f394da 0xe04097872e8ddb 0x150c1ab885e8e5f) (w 0x200e431858f06af 0x212a403c58f10d5 0x18bc2a1872f0eb2 0x100457847598b1e)) (q (w 0x19dc42e8b511846 0x150c35b86b50cf2 0x29b44bf87130ece 0xddc42e481580ca) (w 0x201c3ac88151043 0x1d66437858f0c5e 0x265240acd711809 0x20544324829837a)))) (q (q (q (w 0x2d4442e481590be 0x1adc35a886b102a 0x29b44bf87130ece 0x205603289151286) (w 0x144c57886ab1611 0x171c40b8d71191a 0x227445388a31142 0x1fec40a837706f6)) (q (w 0x245447589430fba 0x2ec437862f00ca 0x200c2c785430eb2 0x150c39788468eb3) (w 0x2cc240ac58f0c5e 0x2cf41d18e23034e 0x2cfc2cf863306c2 0x20b60c9856b0ad2))) (q (q (w 0x692422c4b90591 0x188413b8677162e 0x18e431f86dd083a 0x4cc09885c7159e) (w 0x219c42f8859104e 0x13ec24d85290a4e 0x308c20084890812 0x1e243ee87fb10d6)) (q (w 0x29b448a88eb1316 0x200c2a18815105a 0x163c31787590742 0x20a231cc86f00ca) (w 0x35c4289841d07c2 0x219c42f88590be2 0x149c098886510d6 0xe84545849b0a52))))) (q (q (q (q (w 0x262c3cc87590a86 0x1ffc48a894314da 0x200c31c80bb103a 0x21bc032858f0c5e) (w 0xb0434e441d90c6 0x1fca160c5690ad6 0x17c6032858f0a86 0x2c543a08c230175)) (q (w 0x2a722f8c41d0be2 0x32bc4258a2f06ee 0x103c34e46398a86 0x25fc35a866b0eb3) (w 0x308c410806514da 0x25fc2a1872f0c72 0x28ba31cc06514da 0x208435a47f38cd6))) (q (q (w 0x18e43cc8a2f0cd6 0x150c2f88a6d12fe 0x17c6032841d0b1e 0x16fe2c787410b7d) (w 0x17841f686590b75 0x18e61608c231666 0x17e457a83d71729 0x261c4d589a11946)) (q (w 0x283430b88091022 0x30c3ed48038836 0x13fc3cb86690fb7 0x2a2c5698a2e8f2f) (w 0x1942a18caf1a3a 0x185c4ad857e9023 0x1afc36188a6902b 0x17c62c785f11043)))) (q (q (q (w 0xfb468186591719 0x308c1608b330bc2 0xe8c2df85690ad6 0x1982160c41d0be2) (w 0xd5a2dfc69d0b6e 0x2ee2c782c10176 0x198433183431089 0x214a160cab90d42)) (q (w 0xe044268855102a 0xd5e2a18d1d1022 0xd5c61186830f2d 0x150c2d082c10cd6) (w 0x2ec20e85f106a2 0x1d6451742c18b1e 0x2ec61e881086af 0x37ea2f0c58f083a))) (q (q (w 0x36b453282350732 0x12e432c80fb000e 0x24c419d834b09f6 0x64c6118d030812) (w 0xb041ab867f0bc2 0x10742f8858f06a2 0x182433342358176 0x28bc545849b0cb2)) (q (w 0x1ef41ea8457089a 0x150c05d82350f32 0x10742f8858f06a2 0x2ec35f88068177) (w 0x8d62df84fa8177 0x218a160c4d309b2 0x19458740bb8176 0xd5e2c088c08677))))))) (q (q (q (q (q (q (w 0x21a220ec2f70b69 0x185c4f34457940a 0x163e20d8a548b03 0x21921f7c3ef1231) (w 0x30c33445e19916 0x115a2f8c4ff13ca 0x3bc08f445780ca 0x9ac1db466381a2)) (q (w 0x1d666f788648d07 0x2cf428180291871 0x25821f6c59f07da 0x217a3cbc2c9126a) (w 0x347444c445788ae 0x15ce22885728f7b 0x1e4121823b0c8d 0xda41b3809900c2))) (q (q (w 0x16dc246885b074e 0x13fc27d8a8b156a 0x136451d89c30cca 0x2ec2b983d309a6) (w 0x1e62b78561195e 0x217441b8173108d 0x21ac405821882e7 0x2a7a1b3c06510d2)) (q (w 0x386c52587cd0cd6 0x21542b9c41b14da 0x21741b3884d10a6 0x150c03c8065131a) (w 0xd9e2288b8280f3 0xd9a403c0bb10b5 0x32bc03c83678e82 0x1942b9407990c6)))) (q (q (q (w 0x1d0635e886e8ae7 0x1e603c839f100d 0x2172405c39f10b5 0x1b0c44f48118d86) (w 0x15bc657840a902b 0x340434e440b80f2 0x1ad420d866b1192 0x254c4bf89a10a4e)) (q (w 0xeec3ae875f0ec6 0x1d7a3b1c065070e 0x126c1dd8235159a 0x1ae23b1c763070e) (w 0x19442988550836 0x1ae43b1885c8d73 0x20845058c7d10be 0x210c19088848d73))) (q (q (w 0x1d8e1c38d2914a2 0x1ad424d866b0469 0x1d7c4a9897f08ae 0x211c1c387630eba) (w 0x65c1d2882110ba 0x85c42b885b0d72 0x5bc20580bb0a86 0x34a20cbc56f00f2)) (q (w 0x86442b86b99292 0x22ec40a83a7070e 0x223c427889f1172 0x102c05d8543032e) (w 0x2084536419782de 0x126c22b898b00ca 0x65c43184579516 0x65e2058caf0a86))))) (q (q (q (q (w 0x21aa160c2c10cbd 0x202c0cb465f8d7e 0x2ec20582c1195a 0xd9c2b78079195e) (w 0x34d46584079995e 0x85e05d8216832f 0x38aa160c0f31681 0xafc3e5436789a6)) (q (w 0x102e2a180790e72 0x4d22b7c73910c9 0xc0402084670026 0x37c077800d07ae) (w 0x37bc27f8a8709f6 0x126c2bf80b700ca 0x292c4c586e50f0e 0xc8c536881d0d76))) (q (q (w 0x21a443788590836 0x15bc42e876380ca 0x217c15f814f0a86 0x1e420580bb0e72) (w 0x218c05d885b074a 0x102e03c87391002 0x1e642a182bf0f75 0x102c2d08a3b146e)) (q (w 0x165430d85f88817 0x15b42628a3b094a 0x15fc6b880b708a2 0x23ac4c587cd0f52) (w 0x1ce44488a4d14da 0x1e4324854309c2 0x1af444588950836 0x2ec44d80650176)))) (q (q (q (w 0x2002252c40b073e 0x28dc702456f8e72 0x12942b785a11476 0xe7c44744a580f2) (w 0x102e20580bb094a 0x163c3588a611a85 0x254c4d087d11012 0x1bb429383850f42)) (q (w 0x129603286170836 0x15be2b4856b1665 0x1f744048c3115e9 0x185c3e989ab1286) (w 0x1fbc2c7457f80ca 0x126c2b788910afe 0x222444b889b094a 0x169c2a1888b112a))) (q (q (w 0x9ac40f44a5931a 0x19444e88b11166 0x26342a188571c9e 0x15be1d3856f0936) (w 0x15fe45f85731181 0x26344528573114d 0x15cc3b187ca8ae7 0x53c2a1885f0afe)) (q (w 0x102c252856f131a 0x12941d280bb00f2 0x129605d80790816 0x15be2b4856b0c71) (w 0x1f7457183b3142d 0x15ce3e989ab1286 0x285c02486f70fb9 0x1ee4392826f0412)))))) (q (q (q (q (q (w 0x15cc52a85fd0b36 0x200c30b83850706 0x222444b88910836 0x91c2d3888b112a) (w 0x2a1c1634209874e 0x72c2e1457f8cd2 0x150c104461b87f2 0x15bc20580bb0c92)) (q (w 0x1f7a104c079094a 0x215c2c7826b0ae6 0x225444488971122 0x87c1b645739116) (w 0x2fb4658800b0272 0x253c0b1421f835a 0xd3c08a811301de 0x15b422c821f034e))) (q (q (w 0x8d435284d90cb6 0x2a1c27d83a50b6e 0x16542b98bad09fe 0x102c03c856f0412) (w 0x87e25285430176 0x87a11ac06508c9 0x1e4252856f0f9e 0x28fc26c8e04843f)) (q (w 0x87c1ca8393035a 0x1e42b785950ae6 0x12942a180bb0816 0xcec3ee421f8412) (w 0x215c20d826b142e 0x225444488971122 0x1ae4506433b9116 0x15ce472857e88cb)))) (q (q (q (w 0x18403d89470469 0x25442b981ad0422 0xafc61c8a8f07ae 0xcec42f8c2f08b2) (w 0x28f403285430ade 0x150c2b7833b074a 0x82410f8a3b0ada 0x1e405d84a50ade)) (q (w 0x202c431840b0ac2 0x126c5a242098176 0x150c03c8c230cce 0x216c1cf840b1042) (w 0x150c22b421f8176 0x102c104821f0f32 0x218c05d885b073e 0x82639c80788177))) (q (q (w 0x87e2cf83ed06c1 0x1943178e3310d5 0x87c15fc85d10de 0x85c42b80bb0412) (w 0x201c1d28807073e 0x3712104c0bb0fc2 0xe541b642178dca 0x10ec3198237027a)) (q (w 0x13ec32c8add1556 0x15ac20784090d3a 0x201c2b48c23146e 0x2d1210fc0790176) (w 0x824611821f0cba 0x201a03cc0790176 0x221203cc079074a 0x1f82104c8c70372))))) (q (q (q (q (w 0x23e203cc0bb00f2 0x209a05dc5170a26 0x292210fc84702ee 0x335c434423780ca) (w 0x2a2c3e08ce28677 0x278c3da436180f2 0x1943fe43ed99ce 0x115e03284f08817)) (q (w 0x162222cc0650b19 0x19429544a580ca 0x14a6032852889e3 0x162a293c0650a4d) (w 0x1942c3452b80ca 0x13d603284f48ac3 0x13ca27bc06509ed 0x19429644f380ca))) (q (q (w 0x118e03284628a5b 0x119a230c06508c1 0x194479446780ca 0x15ae0328aba8ad3) (w 0x2a0a2b7c065148d 0x194542457380ca 0x161e03288ea8aff 0x1c4a2c4c06511e1)) (q (w 0x19440e458b80ca 0x18be0328a6c8b1b 0x1aea31cc0651229 0x19452e465b80ca) (w 0x1ae60328b268cd3 0x2c8235dc0651605 0x19453f46ed80ca 0x1c4e0328b228def)))) (q (q (q (w 0x2afa392c06515b5 0x19458f476380ca 0x1e860328b648f33 0x2d9a3dac0651275) (w 0x1945e047bb80ca 0x1f3e03288f48f97 0x301a3e9c0651799 0x19457947e180ca)) (q (w 0xbc603282f08fdf 0x2a8a3fec0651725 0x194161480180ca 0x200e0328bd48587) (w 0x206a315c0650c55 0x194685480780ca 0x206e0328a7c902b 0x348240ec0651591))) (q (q (w 0x194364482180ca 0x20a60328d1a8d93 0x290a416c0651a2d 0x1942fa484380ca) (w 0x21160328a028beb 0x362a40fc065103d 0x19446c484b80ca 0x213e0328c30909b)) (q (w 0x319242ac0651b0d 0x1944bc488b80ca 0x155e03285569137 0x36da454c0651801) (w 0x19450748b180ca 0x22e60328dba916b 0x272245fc0651c1d 0x19459a48c780ca)))))))) (q (q (q (q (q (q (q (w 0x29e03280a69197 0x20320ddc0650375 0x19471e480d80ca 0x196032890a919b) (w 0x300a1b0ca1b06c1 0x1e5427a48d98bce 0xe361c6885891c3 0x164a182c3051269)) (q (w 0x28dc33e86a1078a 0xc12472c86d1022 0x1682063c0c706d2 0xf7467043698c52) (w 0x1c9c42f88671a6e 0x21842e283a310ae 0x2b0451d869d0b2a 0x204423d80790cfa))) (q (q (w 0x11441ea88e510da 0x239450d88e5090e 0x2e5c35048e5890e 0xf061e089a311d7) (w 0x216469b8785191d 0x2a2c430886710be 0x28dc23d84d518fa 0x171432283c90336)) (q (w 0xf045c086a10d4a 0x19241d083a310ae 0x286c2c943c191ca 0xf14478ccc90f0b) (w 0x23cc6d483c091e7 0x12043208aaa8783 0x1bac3f28b608903 0x153c1c087e10f4a)))) (q (q (q (w 0x211c42d849f1a3a 0xf04472819310c6 0x28da3d2c8610c83 0x13fc1e286a109aa) (w 0xf1435047a58f4a 0xf0406284c109aa 0x1e963d288e50c92 0xff4479c5db17fd)) (q (w 0x192454384fb1702 0x1e94320886111ca 0x215a320c39f08f6 0x9c62547a584b2) (w 0x36a41758cf291eb 0x19c0b249079532 0x145428c87729213 0x1d963b284588a2b))) (q (q (w 0x267a485cd291579 0x17945dc40f781ee 0xc1a488c6a50d42 0x24563508315074a) (w 0x123a48dc5470a55 0x2c07e493b8896 0x2dc3b5493f800e 0x76c12744c98992)) (q (w 0x251e03482448ed7 0x26ba4a4c9890a55 0x18a466847658eca 0x1dae3b58d4e9297) (w 0x142c31c89430ac1 0x1c240d2494f8d8e 0x2546229860e8e13 0x161c3b3880916b1))))) (q (q (q (q (w 0x254e36183770b16 0x1bda4adc97f0c5d 0x262411a49678406 0x261e1c38d2892f3) (w 0x118a4c4cc2b08d9 0x127c11b47818f02 0xb9c51f87a6846f 0x8a41af47a78d42)) (q (w 0x20e42ae498d845e 0x20e615883028abb 0x2faa4c9c6010d39 0x161c5a349998bce) (w 0x26be48e8868933f 0x226c43b49b390b6 0x14a243bcd311126 0x127c27b49bf893e))) (q (q (w 0x224440288509387 0x20324e4c8111142 0x112c55549d982fa 0x10242dd49dd8c12) (w 0x268432d49e3952e 0x267c4d0892293cf 0x153c39749238cb6 0x27c63ca84f68e5f)) (q (w 0x162a4fecc630c5d 0x121c2734a0395a2 0x283e0688164940b 0x376a06ec4db01b9) (w 0x1f4432d4a138686 0x1afc2c38a769453 0x40754a318c2e 0x2c436d40018006)))) (q (q (q (w 0x3ae0f087c48007 0x18e23e2c18d1409 0x2f640d64a3d8f12 0x29165b18aea9487) (w 0x134c29880c90979 0x167c2048cce8a63 0x256c35b48e391c6 0x29264b1865a948f)) (q (w 0x292e28385090ee5 0x1ba23d8ca3d0f61 0x213252bc6c10ab2 0xeb40bb83751022) (w 0xf74470863894bb 0x291e1bb8a4691c3 0x286a403c66d100d 0x334c29d4a5f890e))) (q (q (w 0x20443174a618a6e 0x28a651485fe94db 0x29c642e86c910dd 0x29ce408899f10b9) (w 0x194a538ca7110b1 0x7e43e94a778cda 0x29fe15886f694fb 0x942127c26b049d)) (q (w 0x18e2541c97b1a12 0x25ac5c44a858d7e 0x131c253496b9a2a 0x19ea253c4f509ee) (w 0xddc52386b309a2 0x35e233dc5871012 0x1e0431e4a898862 0x2a360c48cc28f03)))))) (q (q (q (q (q (w 0x2342529ca53091d 0x4e40b14a8f8862 0x2a76426885c952f 0x21b453689d719b1) (w 0x2a8631f886a953f 0x2a8e4348af510d5 0x18ea50bc26b142d 0x270a555c86b11da)) (q (w 0x112c4a849c387ba 0x2ae64088638956b 0x228446083571421 0x1302508caf51022) (w 0x2afe3508abb89aa 0x2192561c42f0c1d 0x4f44844ac9990a 0x2b2e0b785e116d2))) (q (q (w 0x24ea54eca0b1539 0x2ac5b4493b881e 0x22c54e4acd82de 0x286421a85a4953b) (w 0x1a401f4acf989a 0x16545fa403f800e 0x2b0466e406990da 0x2b4e19f86a495a3)) (q (w 0x143456bc0e309e9 0x20f6003883c95b3 0x14f256dc44b08d9 0x4a40b24aeb97ee) (w 0x22ce35f88b295e7 0x2f5a57acc6b012d 0x129257bcab70956 0xd1c1e444a58a16)))) (q (q (q (w 0x87c42e4af9852a 0x1906320881095ff 0x2be2581c213190d 0x1b0c5c44af9832a) (w 0x2c2e3668d289613 0x14aa1e0c3c11021 0x1b1c0dd4b0d8d96 0x25964c889648377)) (q (w 0xfa4c3c6cd130d 0x1b1c053403f834e 0x102e363840a814f 0x1f02067c379019d) (w 0x1afc23247c187a2 0x25ae361896a88cb 0x37e24c8c3d11219 0x1af446548b39166))) (q (q (w 0x19636280649197 0x294a366c6cd1215 0x1b3c3e7490b87a2 0x294e4088a9c8d9f) (w 0xeee1d688110775 0x22fa0ddc68b0375 0x1a2c05346c58d8a 0x33e18d80ce814f)) (q (w 0x291a35ec6bd100d 0x1b2c3e748078d86 0x120623d84808d97 0x21c245fc3d31215) (w 0x142c432490b882a 0x1f8e3f18858948f 0x13ea54ec8d117dd 0xdfc4fa46598cb2))))) (q (q (q (q (w 0x2c3e0c9859293eb 0x10e258ac06510cd 0x15401f44398896 0x2c5e6868456807f) (w 0x2c7e02a80591359 0x1992590cac90dd1 0x19f42df4b238fb6 0x277631389dc8b7f)) (q (w 0x5340a4804f02d9 0x8fe11f81668293 0x2172593c3270b11 0x2516431885b128a) (w 0x1782598c0550299 0x248a599c16f02d2 0x22f443f492384f2 0x21fe4c788c11186))) (q (q (w 0x21ba45ec7e310dd 0x22a2461c86719f2 0xc8c584498f9a3a 0x343c1018cec966b) (w 0x2cde42f886310b6 0x2174051c0a310d5 0x38fa4a2c9451687 0x2c844324b4781de)) (q (w 0x2d2613c884c9643 0x59a066c0ef0199 0x152445641498292 0x2d361ee8456915b) (w 0x2d4e29e8c710a81 0x2d963048cb70c25 0x13da5b3c4331c6d 0x20ba4b8c30312e2)))) (q (q (q (w 0x5e442888a102ee 0x5e621b8b3882ef 0x13a21f8c67f07e1 0x382c25a8a87086e) (w 0x118422187ba896b 0x124112872089d3 0x21ba33fc35d06b6 0x2182428c8370662)) (q (w 0x17ea59cc50b19f6 0x14444704b799a86 0x36325c1c861071a 0x34454b4b898a86) (w 0x2e0e5c18836952f 0x21325c6c4d30295 0x23943a04b938146 0x8644bf8a6c972b))) (q (q (w 0x308c423854310d6 0x343c6af8b9790ba 0x2eac0b94bad8742 0x1d7435a86cd0cd6) (w 0x2044536858712fe 0x211c1d0885d070e 0x150c5d68b7f10d6 0xe1c40a4bad9846)) (q (w 0x2f061d08bb990ba 0x1e7a5e3c86f108e 0x215c53687511866 0x343c42388630752) (w 0x308c5d68bc710da 0x2eb61d085431436 0x1d741dc848d043d 0x355a5e3c8110b0e))))))) (q (q (q (q (q (q (w 0xc5c45e86b50cd6 0x2e5c5368bc712fe 0x150c1d686c3070e 0x343c5d68c23108e) (w 0xe7c397885a8d87 0x211c50d8863172a 0x1b0c42e86491846 0x202460d880a972f)) (q (w 0x21ac47686bf0b0e 0x2f4361885d172e 0x2f661188470a86 0x262c392821901f1) (w 0x162c31788090dd6 0x218c2a188690b0e 0x21b461188471436 0x3e643586bf017a))) (q (q (w 0x34743f089570fc9 0xac41f646c38702 0x1f861cf8bb887db 0x276a4abc3ed10b6) (w 0x1f844374b97870e 0x262c392885b0a86 0x161c404886d0c5e 0x162c3758a1b10c6)) (q (w 0x211c05e886b0d7e 0x1c9413847e19846 0x2024436862f1316 0x1bac50d88630b0e) (w 0x211c05e86bf0b16 0xbdc1db42719846 0xe7c42e8e2904d6 0x165442b81f90cae)))) (q (q (q (w 0x105456e89810c1e 0x25ec3ae88590a4e 0x262c392885b13ae 0x1bac50d88630c5e) (w 0x21b461188470b16 0x202413886b70c2a 0x2eb405e80f90b0e 0x3e62a1886b0d7e)) (q (w 0x21843508d7309fd 0x3e424d849f0c9a 0x1f8413886b50cd6 0x161c2c588090e8e) (w 0x216450d88630a86 0x1afc5d680bd10da 0x205443640f990d6 0x2f45bf886f0a86))) (q (q (w 0xfb442d8b9701f2 0x21b407c8b7f10de 0x218c5d68859017a 0x2f661188471436) (w 0x218c2a1895710b1 0x21bc61188471436 0x150c4378bc110da 0x3e64368c23108e)) (q (w 0x150c335895b0d69 0x211c42e83871022 0xc5c50142719846 0x9c45d581730d42) (w 0x21741c3881101f2 0x9c661188470742 0x20241c387f30d69 0x276c43586bf0b0e))))) (q (q (q (q (w 0x2024375872510b6 0x2a142c3858b0f46 0x218c2a1886b0d7e 0x21b461188471436) (w 0xd8207cc0f9017a 0x1b0c405464d88f6 0x150c3268861093e 0x308c4238a1b10c6)) (q (w 0x9c442c886d017a 0x2f7c293427181f2 0x199c404898b0d6e 0x218424f85870c5e) (w 0x218c2a1864d08f6 0x2f42d1886d1436 0x21741c380f91022 0x3e6611884704e2))) (q (q (w 0xe044c78c5f1835 0x105442b83a710b6 0x118441388690102 0x211c24687b11a6e) (w 0x202432d87871a1a 0x217c03c88610b0e 0x219c07c8649172a 0x308c50d8863017a)) (q (w 0x1ad2040c47b0a86 0x211c2a1866b0542 0x1afc2c388091846 0x16c2138c08110d6) (w 0x16541d388591a4e 0x1cbc51d885b0f3e 0x32b4517886f0b8e 0x196c47d82710b22)))) (q (q (q (w 0x3e4040886b0d7e 0x218c42380bd10ce 0x217a05eca1b1846 0x106c2314271846a) (w 0x193630b8c888543 0x1b0e09282e9023d 0x21723cfc2031151 0x2bfa3f0c8111726)) (q (w 0x285403c4957891a 0x26063248b8092b7 0xc7c6108d770db1 0x20c396498f8632) (w 0x39469549db8402 0x2e4e2298cd09703 0x12bc33280c70d41 0x11dc5eb89ad0cfa))) (q (q (w 0x2c944ee40c78862 0x1efe70987be93bb 0x222c3ae82f70eb5 0xddc1018587108a) (w 0x32e06586a0972b 0x1f3a440c8811105 0x80c4874b978a16 0x2ee63c48466975b)) (q (w 0x16342fb87ff1b2d 0xf7451e84670e5a 0x17de2448a1a88cf 0x2f0623e847b1415) (w 0x309a5e3c1f51b39 0x312c1f98bcd886a 0x2f562a4894e97a3 0x1d620bfc17f0f9d)))))) (q (q (q (q (q (w 0x2d8c4814bdb8742 0xf4460f84af17ee 0x279e4f3863e97bf 0x230a5f3c3a116d1) (w 0x31dc2c94beb93aa 0x218c212886897df 0x209a5fbc86110ce 0x21d44cf46918d22)) (q (w 0x6244cd86a097f3 0x29ba4cdc1250246 0x279c44b44298852 0x2f5c5b488750f22) (w 0x204435285c508e6 0xcfc1d48e3b0742 0x279a5ffc3d3074a 0x266c43a886b1022))) (q (q (w 0x19f41ea84130bca 0x1a842e282e5059a 0x38ec1d08bff0d4a 0xea407883150012) (w 0xf52172c3a5067e 0x104e68186a109ba 0x3c4091cadb0246 0x7c0168025067e)) (q (w 0x20443e742e585ca 0xb944308df10742 0x179645a886a89bb 0x2f9226ec4dd10c9) (w 0x279c435499b8bb6 0x21ac13589e697ff 0xe8440883a910ae 0x266c71d8be50b8a)))) (q (q (q (w 0xb400f81229337 0xcfc0788315004a 0x38445e9814a803f 0x1a8400f8cc1060e) (w 0x7e4cd8009067e 0x162c3b38bc11715 0x215c71d83a11022 0x5ca012c85b0752)) (q (w 0x94091c16f17de 0x7e1d2801f0742 0x9600f85a909b9 0xef41dc825b1b5d) (w 0x941728bda860f 0xfd448c401f803e 0xb9619b8db4804b 0x178448680d7023d))) (q (q (w 0xe840b78be70062 0x135c08f433781e2 0xcde19b8bda87eb 0x30606280c11411) (w 0xfcc02a81c70f5d 0x140a0e3c4311432 0x5bc51a44dd9c2e 0x5cc07a85e115fe)) (q (w 0x12243c247af8742 0x24664c1835a8f0b 0x260e6148aeb0019 0xa924cdc26b133d) (w 0x18a430742a58352 0xedc31b86b2946b 0x2f6e24d87e895d7 0x21aa5f3cca10c15))))) (q (q (q (q (w 0x51c43547ef8fde 0x20cc13c88a4828f 0x102432c87d684f3 0x2e4c5608a9907aa) (w 0x1f5e56d83d48cb3 0x19f427f8b230d41 0x121c37a4ac18956 0x2d1454546f5946e)) (q (w 0x1f5e1f987d69647 0x1f5a4aac9550a4d 0x14125a2cab70956 0x198433285b70186) (w 0x28615d80a08a0b 0x164c65684d90d39 0xbe017807e8577 0x1fe13787f70cf5))) (q (q (w 0x37fa0c8c1911ab9 0x14543e746619512 0x199631c89431236 0xcb6131832d133d) (w 0x43428a84490149 0x18e437986e90f9e 0xcc428d8764814b 0x142c27a410d8302)) (q (w 0x2524231444987ba 0x150429d84150a86 0x101c3498ae689eb 0x146c367467b83c6) (w 0x1b3e19383008a37 0xbca288c51115ad 0x6642c94765868a 0x7c40f285c08fef)))) (q (q (q (w 0x176c23d89e29237 0x2b5e35586529293 0x28c2573c3811029 0x11ec37a4c018cda) (w 0x28f651e8ca28deb 0x2c22601cd231435 0x163a3f3c3770fce 0x300c03c458f8b2e)) (q (w 0x192e228864a9807 0x1afe35f83811035 0x27f2603c6e51a29 0xac440a88b90a4a) (w 0x326c43645258cda 0x161427285289817 0x15142a38710982b 0x319c124835a8a8b))) (q (q (w 0x27e443645478562 0x144c60e884e93f3 0x19b42b786970b0a 0x161c40487fb0f52) (w 0x20a443246c18d82 0x1b1c22c4c2b90de 0x80c40588108d8f 0x300c5bf4c2f90d2)) (q (w 0x2d84408436186c2 0x30c6320874096c3 0x1692619c7270cbd 0xe842ed83e91426) (w 0x268c32488ea986b 0x20441df874111ca 0x378a475cde31862 0x33b443d4c3b9862))))))))) (q (q (q (q (q (q (q (q (w 0x220c440887d08f6 0x1cac3e686e503d6 0x20441d082550e52 0x2d8212ac8e5185e) (w 0x16941f482551b86 0x1d0447283c10c92 0x30cc61d83c9062e 0x20441d088eb073e)) (q (w 0x28da12acde3048e 0x6b440883431346 0x378c6188291052e 0x9563a0881104aa) (w 0x21b2394c7bd10c5 0x25d41ad40b98172 0x16543278c448e57 0x95432f464f8936))) (q (q (w 0x168c24082ba84ab 0x164c39c864916fe 0x95432f88e50782 0x954320865e84ab) (w 0x2cfc43642558e82 0xe7c2cf8cbe8577 0x12061cf8cbe8783 0x1b9a12ac2551bc5)) (q (w 0x24f2320c16f165a 0x21b212ac81104aa 0x28c539465f994a 0x3632051c8bd10ba) (w 0x1ce623e878500f2 0x120a3a0ccaf0179 0x343c3358a2f07a2 0x161c40482190d6a)))) (q (q (q (w 0x217443583871712 0x178457f8173108e 0xed4463421984aa 0x174428787bd8c7e) (w 0x1d743ee880916b2 0x21bc5c483870b0e 0x2184423885d10d6 0x5cc57f816f0e72)) (q (w 0x86612a82190bc2 0x1ef239cc0bd1b19 0x9542c387dd0ba2 0xcbc5788d4c8f7b) (w 0x204612a83b70656 0x2bfc43dc4870e71 0x17844ab821890fb 0x220603781ac8433))) (q (q (w 0x220e42e875b10b5 0x532341c2550d05 0x30b41228169042a 0x216c0be814691cb) (w 0x5f641b885d104e 0x163442c8c0710b5 0x9545ff48eb84aa 0x268e12a89e692af)) (q (w 0xb9c0b684551a31 0x7409042e785d2 0x6a44b080d50822 0xba65728462803b) (w 0x77c15883190cfd 0x299e0448a6694e7 0x2b962198b631c0d 0x21b2596c28f18f9))))) (q (q (q (q (w 0x167c1f84985930a 0x165465f88ec967f 0x185434f866b0ca6 0x21ac4f3863d0b8a) (w 0x9542c687ed048e 0x1f7442c82b10686 0xe841cf885b0b0e 0x2cb412d829b04aa)) (q (w 0xb321a1cc7d10da 0x167c43642cd8c92 0x1a1632486848b3f 0x21b2343c6490d0d) (w 0x19242d242c7858e 0xef612a83bc8b4b 0xb2a1dbc255076d 0x192426042cb8c92))) (q (q (w 0x116612a84588983 0x1a6a34cc2550d31 0x95434a469b84aa 0x1a5e12a86968d2b) (w 0x21b2255c4ab10d9 0x12cc43644af895e 0x12fe32484be8967 0x21b2261c6490985)) (q (w 0x12e443644bb8976 0x18f612a863c8973 0x1ada358c2550d61 0x95431d46b784aa) (w 0x1ace12a86b28c77 0x1582295c2550a55 0x95435a456184aa 0xb3e32482ce8d6b)))) (q (q (q (w 0xee233ec67d10d9 0x95431f43b984aa 0x1dd632487748c7f 0x28024f3ca1510d9) (w 0x19242d14a018c92 0x19be12a866e8b47 0x15a250ac6491441 0x9542b9456984aa)) (q (w 0x15fe12a857e8ae7 0x161a510c6491621 0x9542c4458784aa 0x2c1612a8b048b13) (w 0x16322c5c2550b15 0x954317458d84aa 0x18e612a86388c5f 0x1bda32dc2550cb5))) (q (q (w 0x28ec43646f784aa 0x1c9612a87249477 0x2dfa3b1c2550ec5 0x19245ae4b118c92) (w 0x233e467886c965b 0x2d3a4b7c96f10d9 0x19245c84b4f8c92 0x2d6e3248b5a96b3)) (q (w 0x2f0a0a1c14310d9 0x9545ab4b5d8c92 0x2d863248bb296af 0x21b23bcc2550ef1) (w 0x21244364a419482 0x1f3e12a87ce9093 0x2df253dca7b10d9 0x19245aa4b7d8c92)))))) (q (q (q (q (q (w 0xbc612a82f096ab 0x68a3fec2550ff9 0x2fd443641a384aa 0x200e12a880296ff) (w 0x1ba25c4ccfb10d9 0x279443646e984aa 0x17e02f886c93cb 0x21b240dc2551035)) (q (w 0x21b240ec255103a 0x15c44364b919a46 0x17d612a85f48ae3 0x2132422c2551089) (w 0x2a4c436484d84aa 0x2ece60b886c9527 0x222a42ac25510a9 0x9542dc488b84aa))) (q (q (w 0x226e12a889a8b73 0x9ca454c2551151 0x9546d0427384aa 0x2c6e58d886c9787) (w 0x383245cc2551171 0x380c4364bf58c92 0x231e12a88c697ff 0x2b1a603c2551835)) (q (w 0x9544064ac78c92 0x233612a88cc901b 0x21b25d3cba710d9 0x19242764825904a) (w 0x1e603c886c89db 0x21b2396c2550e59 0x382c43645f18be2 0xc26184886c982f)))) (q (q (q (w 0x1cba333c2550ccd 0x21b2397c86d04aa 0x954398465d8cba 0x241e32489068e63) (w 0x267a11bc255046d 0x95443b499f84aa 0x306e6b1886c90ef 0x33ca4ecc25513b1)) (q (w 0x238c4364c2f8c92 0x292612a8a4891c7 0x201253fc25514fd 0x954470480584aa) (w 0x1e0612a878091c3 0x28a2509ca1310d9 0x9543d84a2984aa 0x129612a84a48f63))) (q (q (w 0x2afa568cad110d9 0x357c4364abf8c92 0x2bde57b886c9863 0x2aaa550c2551541) (w 0x192454f4aab84aa 0x27f612a89fc953f 0x2aea567c649159d 0x9544fa4abb8c92)) (q (w 0x16fe2df886c93eb 0x2d4a5e9cbd310d9 0x2cdc4364b538c92 0x12d625a886c966f) (w 0x21b24adc95b10d9 0x9545a443f187e2 0x280e12a8a029693 0x2e0a491c2551245))))) (q (q (q (q (w 0x9544b34b8384aa 0x230e12a88c292cf 0x21b2593c255164d 0x192407c4b399672) (w 0x2c8612a8b2081f3 0x21b20bcc17910d9 0x9544ed40c7818e 0xcb612a832c93b7)) (q (w 0x1e7a050c0a110d9 0x1414436479f84aa 0x43612a810c8a0b 0x2fe24cdc2551335) (w 0x9542334bf984aa 0x199612a866488cf 0x2baa5f5c25517d5 0x2d144364aeb84aa))) (q (q (w 0x2b06560886c968b 0xc1a371c6e310d9 0x95427a430784aa 0x196632c886c89eb) (w 0x2e52065c0cb10d9 0x9540bf4b9584aa 0x1fe12a807e82ff 0x21b2052c2550149)) (q (w 0x9545cb4bdf97be 0x1bd637a886c972f 0x28f21b3c36710d9 0x9546a64a3d84aa) (w 0x1f9e12a87e69867 0x192a601cc0310d9 0x954292464b8c92 0xf061e0886c84ab)))) (q (q (q (w 0x21b2292cdc710d9 0x2cfc43642198432 0xd0e324834290db 0x13022fbc5f71b19) (w 0x165c676464987d6 0x30ee1908a02967f 0x153c1c085f506bd 0x1cf468a412f825e)) (q (w 0x16c028454f8eba 0x196c2cb8d5080a3 0x225417888928beb 0x310631e886a987b) (w 0xada624cde90b15 0x312e4338869132e 0x316e616814d02d1 0x228c4528c0910f1))) (q (q (w 0x318e158857298bf 0x1622632c2b112cd 0x2b9a634cd930cd6 0x1e4c2c64c6b8ab2) (w 0x482637cba518db 0x337414e4c7189b6 0x8e41cd429d8156 0x185c20d87808473)) (q (w 0x31de63b8b0e8f03 0x1d7e3af897f0d65 0x33f263cc56300f1 0x15243744c818856) (w 0x321e35486e89907 0x324e2c387dd0c79 0x217264ac32310dd 0xa0c3a94c9b8b72))))))) (q (q (q (q (q (q (w 0x2192141c1a719a2 0x1b2442e4ca18dd2 0x329650188888d93 0x14aa653c5430dd1) (w 0x188c35b4cad9286 0xbfc6a282fc8c47 0x32be66e8b6885ff 0x1b1200ec3410039)) (q (w 0x1944374cb18a16 0x330e66581ce9983 0x332e0038c531871 0x223a661c3a11985) (w 0x31be2b98c6f0562 0xc0a667c17510c9 0x30c2b84cd3836e 0x31ea061ca4113f2))) (q (q (w 0x13443fe4c7b8b2a 0x127c3e54cd7893a 0xc9c2b747cb8ed2 0x33863a3858a99b3) (w 0x4723f8ccad0fe1 0xc8c1dc40338066 0x338e24f89fc995b 0x339e46f85c50d2d)) (q (w 0x33b62c58767076d 0x1ad257dc98115f5 0x204c50e4cf39012 0x8dc35689fc943b) (w 0x33e6158849f1172 0x33ee506897f0c5d 0x28ca67ec2290419 0x2174413865b04d2)))) (q (q (q (w 0x2da267fc07b137a 0x2fc454149bb9376 0x294c1968329014a 0x12a45eb89d90b16) (w 0x209c0c1826900f6 0x2afa052c3a110ba 0x217441389d9062e 0x2f5c4a24a538742)) (q (w 0x29452983a50956 0x60c42b800d1a0a 0x21bc1d0885d104e 0x8c06289c7014e) (w 0x94c0d98332814b 0x2134113896305b2 0x33fc082865b101a 0x219c05380a501fa))) (q (q (w 0x9a401182f500f6 0x60c06289c710ae 0x2961d0885d104e 0xf9411381db1999) (w 0x94412985090036 0x258c16c84f309ee 0x196c406884d0f26 0x126c0c182690b1a)) (q (w 0x169c1d0885d104e 0x215c03d80df10c2 0xc345fa86a08037 0x3414086886f038e) (w 0x215c42e800d104e 0x29422e80230036 0x29e1d080c5138e 0x6bc43585c50e61))))) (q (q (q (q (w 0x6ce6268be3176a 0x21bc0d980a70b49 0x29400d8d05021a 0x209c1d0885d04d2) (w 0x117406289c710ae 0x2bdc4a240a780f6 0x6c0538901074a 0xe8442e8183014a)) (q (w 0x3144e3845d104e 0x16b430a863a8037 0x13dc129886b0c1e 0x1e4c4b187c510d2) (w 0x196c42382030fba 0x297467f85870b1a 0x215c46d805904d2 0x271c00680fd104e))) (q (q (w 0x37c03d8023137a 0xe8442e80c50936 0x2b52052c86110ce 0x29e0068d7f003e) (w 0x11ec4358b43103d 0x11f467583a110d2 0x17143f7410d9afe 0x243426a86a30367)) (q (w 0x71e71a886908fe 0xc361e989111351 0x209c1868bd7028d 0x6c675886916d2) (w 0x6ec437833f038e 0x216c07883a110ca 0x4320a3cd7f074a 0xe9442d8147014a)))) (q (q (q (w 0x43663684f2814b 0x37c052893f014e 0x29643080c50936 0x2184437850b0219) (w 0x12f426a8bab028f 0x2194062849b01be 0x13cc4b9869a838f 0x2f9443788510b8a)) (q (w 0x24fc07e80a7003e 0x2174062849b01be 0x29e05288610742 0x215c23d8bc112ad) (w 0x5bc09340fd8742 0x7141878923007a 0x135c435882710de 0x11ec23e8ad30b82))) (q (q (w 0x3f42e284750296 0x1e4c27984f707ae 0x3c41d0885d0b1a 0x218405280a70752) (w 0x6a052c0df0936 0x13dc1eb846d137a 0x71c219858d0f26 0x126c06f80a510ca)) (q (w 0x29c6bf8861018a 0xc5c3508850814b 0x21744cd8abc814f 0x1a44053886b0742) (w 0x52c26a847b08fa 0x29407a83a110ba 0x2b3c18786a0814f 0x71640f886881fb)))))) (q (q (q (q (q (w 0x22c07ec0fd145d 0xc3628d886e838f 0xc340e3801b01f9 0x1d644328d0510ba) (w 0x12ac26a80f50742 0x16a400680a707a2 0x14aa07ec0a5018a 0x211c2a581c792aa)) (q (w 0x1054029805d02ca 0x126c00d819f08da 0x3142d4800d09f2 0xe84053875910ca) (w 0x218c26984d701ea 0x3f423f80a50952 0xe94486817c81fb 0x3d41d0843510d2))) (q (q (w 0x16a400680fd17ae 0x11b20bec0a5018a 0x5f405388650036 0x3f448680a509f2) (w 0x2962e2863e8037 0x29e0b7816515fd 0x3f65678a4f1689 0x5f644b899b1111)) (q (w 0x169452784af07a9 0x8c2e189eb15b6 0x15402680a6833f 0x14c02e8164814f) (w 0x27c431c430d831a 0xf960c48908861f 0x1fdc4358b4300c9 0x219c4ae847d08f6)))) (q (q (q (w 0x67c00d809b10de 0x314081802b0052 0x45435040658036 0x25740a5859309aa) (w 0x19600d809b00ca 0x21644348c0910cd 0x217440688268a37 0x146c2e286a7062e)) (q (w 0x280a28dc58d0ffe 0x2724295883b1026 0x1d9418b8115047e 0xe9c3d386a1126a) (w 0x215c34e864504b2 0xa404d8b690a36 0x18e44a181030046 0x244228dc58b0ece))) (q (q (w 0x14bc29a851b0696 0x27ac500809b08da 0x12fc1e8849909ae 0xac0118adb00ca) (w 0x146e00d80c50206 0xf4428d847f145d 0x12fe06284bf1402 0x282c0e2c1c510d5)) (q (w 0xe9c44a451b90ae 0x229446482790f22 0x9cc6d586e884f3 0x229c41a88c1109a) (w 0x162c3b3881f110a 0x9e45b484011686 0x103c5c38b690a36 0x12bc1ea890d17ae))))) (q (q (q (q (w 0x1944f5809b097e 0x40c011802b15b6 0x22aa13cc01b018a 0x20ba25fc8a1172e) (w 0x222228dc50b1246 0x432297ca1d1026 0x126c06f886f148e 0x67c13c806510c2)) (q (w 0x314081802b0052 0x172429040658036 0x13cc29384470b8e 0x1e543d1863d0c7e) (w 0x2d0c2c386390fba 0x126c433886b10c6 0x41443087f70b06 0x10fc6058415098a))) (q (q (w 0x37c04d8c9d08da 0x1c25e83d30046 0xac03284c30052 0x126400d80c50206) (w 0x19425e83d307a2 0x3964236409b818a 0x11b420a81c6821b 0x218a0cfc0230056)) (q (w 0x71e432810d821a 0xac24d809b08f6 0x19400d81030046 0x126c0e3409b818a) (w 0x26c23e80230056 0x6c062810300ca 0x194255890c80cb 0x94c31e82088137)))) (q (q (q (w 0x1f744bd8d09038f 0x183c30a85870b16 0x2f5c049805710ae 0x1ec255800d086a) (w 0x2f442cf8c388413 0x126606289c684f3 0x9e404d80c50411 0x6c03284f901e6)) (q (w 0x824540846c8413 0x19427c80c501e6 0x26c3738b208413 0x32140cf409b8412) (w 0x3ec373886510c6 0x67e062801b0936 0x134104c18b02c9 0x3421a846d00aa))) (q (q (w 0x3cc5908b6917d2 0x134c26b80c5033e 0x19427c809b1442 0x19406288d28137) (w 0x9e646e87ce833f 0x8c08644bd90ca 0x6c062819f01f6 0x219424d806509f2)) (q (w 0x19427c809b176e 0x4366848c408137 0x293c0e781a7134d 0x15c58f85a30c1e) (w 0x27ac2188a89179a 0x27ac0118bd7001a 0x31404d89010952 0x26e03284f90036)))))))) (q (q (q (q (q (q (q (w 0x27120cfc0c511d1 0x67c23644c38b8a 0x21ba279c06509f2 0x268c2cb81b90986) (w 0x21ac684886713e6 0x1f7442c8869104e 0x309c42b8c550b0e 0x2f5c2798007121a)) (q (w 0x13e400d849b01be 0x19448085a50952 0x23b42fc44c38136 0x18bc4cb87cd08ee) (w 0x303c626886910ce 0x1054213843307aa 0x240425485a50986 0x2622261c09b00ca))) (q (q (w 0x13e4062800d0046 0x13ce04d80650986 0x3214293841508d9 0x218c43284f90936) (w 0x19426186390f46 0x215c684889a8a43 0x152e03d8093137a 0x148231dc31719c9)) (q (w 0x219c06284f30a96 0x18ea279c01b10b2 0x302418085c50d1e 0x11b44e388570372) (w 0x265c3fe8a4d082a 0x218c434849b1576 0x16343ff858b0e8e 0x14842558bd68a43)))) (q (q (q (w 0x31406f886709e6 0x130c04d806509f2 0x13ce432801b10b2 0x303c47a8a4f0fad) (w 0xb4c1ac8bfc8a43 0xc0418180b50a8a 0x1e8c3a3852d0a4e 0x165431c858b1452)) (q (w 0x1054200840f176a 0x3f450c87d7035e 0x12ac43188650936 0x6bc524825281fb) (w 0x17144d142d390ae 0x342416985c10a97 0x3f403d89c710ae 0x2f5c486886b0a42))) (q (q (w 0x130c06280df0956 0x26c434801b10b2 0x3f603284f309f2 0x25aa169c7ef10d1) (w 0x216c5b4885d117a 0x2f8c23f83a7127a 0x171462a824705a6 0x169462685bb0052)) (q (w 0x37c42c84f301fa 0x26c03284f90036 0x126447b89888137 0x3f604d806509f2) (w 0x219c4358d091981 0x10fc50c82d3945e 0x52c23d846f09aa 0x215c47b847508fa))))) (q (q (q (q (w 0x19406280fd11d2 0x341c12c40fd8136 0x246468a446f8b46 0x5ac1b78ca50562) (w 0x5bc0ce855d10b2 0x83c03b85930746 0x11f4517846f03f2 0x135c23a8bdd08f6)) (q (w 0xe9c0a584ab09aa 0xd3c350890480ef 0xe8c12c82a51236 0x1dc2e08c4d0c0e) (w 0x11b44f583a7029a 0x135423d847d15b6 0x34244d140778296 0x171423d847d10d6))) (q (q (w 0x1dc42b82d30b82 0x11ec26a8c0d01e6 0x67c23a847d0296 0x31406f8c0f01fa) (w 0x26c03284f90036 0x3f65c687f680ef 0x21ac42e88bd1335 0x134c2c9816f033b)) (q (w 0x3f442b814b08f6 0x6c03b800701f6 0x164a07ec09b018a 0x12ac2698abf022a) (w 0x19407e814b0952 0x1dc00380fb0136 0x11b207ec0c50036 0x29e0538aff061a)))) (q (q (q (w 0x164c08a86a10145 0x135c26a87f7014e 0x11f40a5847b17ba 0x3ec07e8c2708ea) (w 0x13e404d8077000e 0x196062801b00ca 0x14203bc43318a1 0x19427d405181b6)) (q (w 0x161c40486b28137 0x1ffc5cf85b4814f 0x17c42ca88670b1a 0x3161cf88570742) (w 0x216442d81b91071 0x36e2c686e510ce 0x215c1d0839f018a 0x364a062c3d7156e))) (q (q (w 0x44406a86890f2e 0x3f60b4816309b6 0x1941d180df0189 0xe8400381030136) (w 0x31645c885a8137 0x18e442f87890469 0xf5c49e8c7d033f 0x1304093803709f6)) (q (w 0xe6403c8939035a 0x26740b18209072e 0x8260c583d300da 0x82401d80370925) (w 0x1c07d81030136 0x1a1417942098742 0x1e2107c8cf059e 0xe8c14f42a58982)))))) (q (q (q (q (q (w 0x2bbc0b1806b00ce 0x62c08b82091c2a 0x8261d0800701f6 0x82409389cd1271) (w 0xe8400380fb0316 0xb3e59680da8413 0xb4e1d08079073e 0x16946658a4910ed)) (q (w 0xc242d042f390ae 0x10dc1cf82f31482 0x18422683d505a6 0x215c04c816918fa) (w 0x9fc03582311bfa 0x62c1e4825b0742 0x14c5c380fc84ff 0xe8448089e7073e))) (q (q (w 0x257c17940538316 0x3f61d08007085a 0x12520afc15f0a79 0x3f40af81690ac6) (w 0x96c06b8053073e 0x6b414281f115f2 0x62c08983c901aa 0x1b4308816880a7)) (q (w 0x1b416783d480db 0x25ec12881f9073e 0x62c06f83a10b16 0x3f62c9849480db) (w 0x31f4029806d00f2 0x2be414288570132 0xf2412d827f035a 0x26c0c5810301be)))) (q (q (q (w 0x82406b80d50226 0x14e1d0800701f6 0x3ec04d818b01f9 0x14c0b083a1000e) (w 0x13045bf406d8412 0x2cda04ccb230b42 0x2dfc2ca862f0f9a 0x57e1d0839113fe)) (q (w 0x8d445788ad1165 0x161c1eb87891012 0x2640af8a210c72 0xe441d089ff06de) (w 0x374c51888ba8133 0x20241ab86b50aee 0x1a843358587014e 0x14f442b860f0132))) (q (q (w 0x1ec02c8089134e 0xa544d880ab0b26 0x2bbc0b0815d00da 0x35c029836f0732) (w 0x824089811101aa 0x1c07d818b0206 0x379a029c09b0742 0x1b642b8c7d1a12)) (q (w 0x3144318ac91039 0x56c4ff859310b2 0x4a40c583a106de 0x219a04cc13d027e) (w 0xf5c0cf415b9136 0xe8442c815b0b82 0xf2412d885718fa 0x7c414281e502b7))))) (q (q (q (q (w 0x62c1a38af90792 0x15cc158885a82bb 0x44c1e3815f80f2 0x4f409f80df062e) (w 0x62c14f823d02b6 0xe840ae8007039e 0x44c0af814882b7 0x56a0afc0df062e)) (q (w 0x62c0af83c90746 0x14c09f813d0132 0x1c08180fb0136 0x56e1d088590742) (w 0x2f1c093815901f9 0x62c42c815f02b6 0x4f404d80990206 0x1c07d8053027e))) (q (q (w 0x25840d640fd8742 0x62c1e48dfd0152 0x45c1e180aa82b3 0x1540c580fd02b2) (w 0x14c04c815d009e 0xe8400380fb0136 0x2662f386a480a7 0x7dc255803b07a9)) (q (w 0x3f647181d51646 0xee01d80370921 0x7541ea8cbd1659 0x49c0fb80d702c2) (w 0x374431380fd0076 0x1f1400383a10f36 0xd1c14b83c90746 0x135c093403b8316)))) (q (q (q (w 0x219a07ec3d51516 0x183c0fc88590e5a 0x2dfa0acc627085e 0x31f40ac85a101b6) (w 0x17a40fa80fd090a 0xb2404c803b0bbe 0xe840d48347073e 0x3f61d188570316)) (q (w 0x56e0038bc712c1 0x576003803d12c1 0x103427d820f0549 0xf3c1e88d19024e) (w 0x3540ad86a502ba 0xe7c14d8291035a 0x2bbc0c583a11c2a 0x4fc0af885882b7))) (q (q (w 0x24e41cf806b02c6 0x3f4577815b0226 0x3ec0c5809b00a6 0x37c1d080070206) (w 0x58a04dc8d300a7 0x24ac1218d930a62 0x3ee228856513da 0x3f6039824313d9)) (q (w 0x5b40a688eb01f5 0x1f6c3e280fd02c6 0x24e41cc839f1762 0xe8404d81030046) (w 0x62c18b805301be 0x208c1a581170226 0x170c06d40fb8682 0xda42f740db93ca))))))) (q (q (q (q (q (w 0x318c4468c6e81fb 0x218460589eb10b2 0x19ac34b886e829b 0x16942c68d9311be) (w 0x3f42e085c5029a 0xac011847b01b6 0x1f6c46981030052 0xe8c42b8939073e)) (q (w 0xd0407d80651046 0x14c06f83a10696 0x189c3184023862e 0x2dbc4ee40298bde) (w 0x17bc31680288057 0xf4c2158b4e81b7 0xe8c2d1848081f7 0x2c020a6c1ab1836))) (q (q (w 0xe6403983c90696 0xf4c0a68823035a 0x53622888d90c4e 0xa40b4828b16e5) (w 0x11540d481ab072e 0xa6313844b0c1e 0x215c10e8c7d02b1 0x208c2f781a70746)) (q (w 0x1214225860f0052 0xe84228814d17ae 0xa61cf862707a6 0x3ea0a6c6271485) (w 0x340118cc71682 0x2c0422588e5042a 0x11441e48245185a 0x534148839900e6)))) (q (q (q (w 0xa45ec839f07a6 0x1214173414d8c4e 0xe5c0d584510792 0x183c3ba821c82b3) (w 0x1144322816916d6 0x2f641d0844b08aa 0xa2c1cb81ab0c4e 0x6ac0ac828b0782)) (q (w 0x189c014839f029a 0x2f5c63e8c488053 0xa442b825b07a6 0x5361cf829b0516) (w 0xe8c0b4805b0441 0x1420acc399073e 0xe7c1d182210016 0x18b412281590316))) (q (q (w 0x6b4228839900e6 0x16841e98e130f7e 0x1b441bc837c80a3 0xac4096812b108a) (w 0x56e0d881b718ca 0x34ea0aec0e30d9d 0x33ec501884d09a2 0xba411a415f9462)) (q (w 0x16b42e28dbe82c3 0x144446381af07ae 0x1d1c41b832702ba 0x67e31c87950b16) (w 0x73e42e8b430775 0x1a2c4308ad5033d 0x334461a87be833f 0x2adc0328e0883ab))))) (q (q (q (q (w 0x2d8c09d816683cb 0x8261138c1283e3 0x27f42b9866b16d9 0x2b7c21882dc841f) (w 0x88621889e6843b 0x1d640b981910d21 0x34e25680d2847b 0x90e2b684d309fd)) (q (w 0x1b8213fc69110b9 0x280c196825d05aa 0xc8416186650ae6 0x167c5bf41818302) (w 0x21404186d0850b 0xa4628586c68517 0x285214bcb9710dd 0x143422c429f892e))) (q (q (w 0x15142018a3c8587 0xee40ef8bc8859f 0xb4e3b386eb0776 0x13fa16ec7c90ba9) (w 0xdbc1ad42e781de 0x3ec25883d485d3 0x18a07dcb630a76 0x153c4024063805e)) (q (w 0xc2624d8b0685e7 0x6e40ae430d98aa 0x6360c68bee82bb 0x14a1a7c4b90199) (w 0xa9464e40538016 0x7cc1668314854b 0xcca1abc9050352 0xb6408581e3045e)))) (q (q (q (w 0x21744cd88b50a36 0x13dc22b89a30c7a 0x24341eb814b1416 0x126c17a843308da) (w 0x161c3ee805510c2 0x864435858d0f26 0x215c257813f0742 0x12bc5eb89010752)) (q (w 0x211c1348802845f 0x86442e882710b6 0x9a43c8433390ae 0xe9442b882710b6) (w 0xccc2b189bb10ba 0x1c23f8c510126 0x14f41d283a10016 0x243447e43338866))) (q (q (w 0x7121b4c2190ac6 0xc5c5fc41c590ea 0x18cc0d381d1062a 0x7143078a7b17fe) (w 0x243403b80570126 0xda4199801b000e 0x14f42a084af1c76 0x26b41e783a10866)) (w 0x10cc468401b8866 0x22520e2c01b00aa 0x746444889708ca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252047977019793419),(1,34456525915544702910005271),(2,220453289410566),(13,8080606250023299145842),(14,7121258451955908550800),(15,136903090692231),(17,596745436432401696690921463954),(18,118211392774279),(19,14429577351),(20,8892389102153331114141),(21,132506923581645),(23,82209870535548805966864391),(25,55616823422429918951276679),(29,40047699424425121552434161167193284747),(31,53199119357154349924098187),(40,72846414730437732154638493),(41,106113409409163),(47,986406527370879090),(49,370240342391243578016493674917274920820750),(50,14161666199),(52,1116991675580694627),(54,91282754872015458261123216),(58,4169446089253156413457),(59,986402128183541899),(60,995415378846400626),(63,297140067983800868063471370289),(64,132506252452040),(70,96217066512527),(74,14430126151),(76,136905372401833),(77,7932969232745121374354),(80,68312352552513623454531698),(81,9150666030035837780000),(82,202325776801840),(83,7785513020),(92,70730462468694406227099762),(93,36573585112554983955726376),(94,15101305032),(96,1058466322848080019),(97,8338914727845095194738),(98,837732756636491802),(99,9187564045424867795058),(101,9187577551273732784242),(102,64987511238522682488291475),(103,126034796605192810220724249),(105,64987621918987124745617555),(108,108206793901283456028827746),(109,9150670554527729844392),(110,995394484165582994),(117,33853797224871843798065196),(123,118211795673235),(124,123709890822259),(125,581898015048859899945064489075),(126,74962293182703257513205928),(127,13577312604388663763017),(128,193520556761173),(134,1657456613932236847),(140,968389382095683719),(145,1013423728497983521),(151,114860719424477891580616733),(154,2139948428184489377798),(161,986399381619105906),(163,1117010361842286614),(164,544759510679549847462585991314),(165,15101231311),(166,8892253987566366490781),(172,579422436426859202463803875468),(173,34760565182894980355907613),(174,93696215596118192817561625),(175,36271980955053267146473504),(176,100948663637102303597707278),(184,85772108693537),(185,105563586494497),(186,85772108308513),(187,1008911880117420065),(188,8670956121169920614514),(190,72542633564303475236790304),(191,53332219731985),(192,29319808725840388128186390),(198,123708950945945),(200,15100780689),(203,968389380820852888),(206,9150666030035836985376),(207,117657945710647),(209,18943669410322057190275958781503733807),(210,222104838832168),(217,16108036203),(218,13208413748962376736809),(221,1035928528602734689),(224,747804643539490373091471999016),(226,8080606259920849952882),(227,7464674522471578584564793451339790),(228,1044936275129999447),(231,11806997176647462387744),(232,4868357718850088404377768397496352),(234,75264524664632364552954030),(242,15503909071),(244,8080597252170094690443),(245,11437819058456290058278),(248,66196068168295132548989075),(259,13355924648406880313355),(260,32038784983802034270830602),(261,777516413555760094553181634604),(263,9186996507748172447766),(267,15533194368767754649647),(268,105563586183201),(270,1080993118353580239),(271,85771571175457),(272,8670956121173276180594),(279,66196474082245791328591986),(282,183623744012302),(283,517964540790104090),(284,864795044787683505),(286,105563317346337),(287,544751652587908354480348020884),(289,8265136760400725508246),(295,11142342363015744405542),(298,4464630029826665177143),(311,1842034374364004401),(312,183632266838030),(313,11806208971389213605905),(316,136349643186208),(317,33851841631294956146851856),(319,105563317993505),(320,98967926202513),(321,75264524664630714949877933),(322,9150643533478043730034),(323,224306882388040),(325,1751943688910684175),(328,1585333595798167584),(331,136345952116768),(334,35228436569034580907816840072040382600),(335,9187523506980034576499),(336,1504261105521385486),(337,8634112159971199967296),(338,8154442781860782784658),(347,13355929156955920621615),(349,71335294367430789385797746),(351,1117024664419827759),(352,127008022667399),(353,1585320400987095065),(354,34759827421229969580310534),(355,842271545871089778),(357,819754100241612915),(358,837768498751094899),(359,117269752542751101043810383),(361,8782565628357388804040473824280608),(366,15053047625036465766440),(367,15101190160),(370,55315034689386229911437448),(371,118211594100883),(372,1414234190802993194),(376,517972787932479526),(377,284745856257174233466464870422),(383,767611684168065468537604784168),(386,102266997989522),(387,792352958149339777467081490464),(388,1666456670857748530),(389,1121523866068074670),(390,61481480574048798025138995563043119154),(391,47834259308566),(406,292759817054060569),(411,1008920128266493985),(412,1121498024188764299),(413,128657490829387),(414,6752269527285920612497),(417,616556406365087991601199177743),(420,136904701386921),(423,64986330538815023928729714),(427,5030631863351263253268440619827315),(432,75264524615085620752662728),(434,1630365194696343594),(435,121510330515570),(454,117659959230487),(475,1441187618913452080),(476,1441187618913452064),(477,1441187618913386528),(478,1441187618644951072),(486,220457719136328),(493,67797402372312750923445173886997069834),(495,103375480398456633684475911),(498,66496713050082214595928203),(500,75264524655623515695136942),(501,131955691208848),(502,4464630029826598035485),(503,118210990121095),(504,1121525514999603314),(506,7859263322892843270280),(517,36574286124867380446691360),(521,136902889373845),(526,108202661326179745518772275),(529,32039633624114613744893962),(530,111829881547431942942285874),(532,71032730763038616022532234),(540,128657491869899),(542,616566985868164850988013240472),(548,103367622153040725921095702),(551,129207784546474),(555,1540279456911474758),(556,193520556769312),(557,16108069005),(560,183623744045126),(561,183623744045070),(563,32342566095827116572925966),(577,15101231249),(594,12987052816778924843040),(595,846853145309220564801958363154),(597,118211795902578),(599,120410819158130),(601,117112149532786),(602,1058466873409724530),(605,120410684416114),(606,136354475474976),(607,9150593972435423854624),(608,981901281160478835),(612,28110587807869520008265734),(622,8486470643495065673878),(625,131954348523569),(627,123708481208477),(628,826975986208353579166975197254),(630,8080637788417044865139),(631,11142315338119445266446),(632,1558296054712582170),(634,66196436950019579557707790),(635,1540278906820018198),(638,136905574121529),(642,73753072219680453824766066),(650,1837521980254421017),(655,36271058496239748084465688),(658,136901345615986),(659,1558296054712647754),(660,1558296054712647706),(661,193520556802080),(662,1558295504352788506),(663,105565599793213),(665,128657693171867),(674,1747449987975569480),(675,6369444173129812637842476311650351),(677,15637291056),(681,1837521980522823709),(683,31133049944360137064308750),(686,1116998272919207993),(688,193520556802136),(692,53332488683552),(693,1585329197751664672),(695,66528171720760),(696,120410952876146),(697,30790016974870),(699,63778184716348),(700,100949106403997718168330257),(701,6937411062853300212682059015684175),(702,12618554794363924963398),(703,544983387359035417),(704,109411956121219791879364655),(707,413),(708,66528238829624),(709,432),(710,420),(711,109412029935226482185691215),(719,129208120270962),(721,15436898419),(722,15705333875),(724,118211393020039),(732,1116992767508578336),(735,9187518997333362139250),(747,36271648864101102483046444),(752,123158188490785),(754,1080899648723738656),(762,517973337956999210),(763,123709756219537),(768,1049465171444646094),(770,55616786528941771397922950),(781,1040455773166362759),(785,1711418441103540269),(786,33853944816841031007174696),(789,12987377111140561461345),(791,416),(796,428),(798,202317723697200),(799,202317723664432),(800,72846045642424524179963937),(804,72543592907666668718784627),(805,9187559534127786098803),(806,202317723689064),(807,97863179329587),(812,9187564043225575850098),(813,424),(814,9187537010630480781426),(815,118207567519858),(816,8670987648569691291822),(817,7932820613957418115208),(819,1053962173397303378),(820,35063091961364546388115530),(823,13872496542212319518776),(829,4132543599405718667321),(830,136905641074802),(831,6368939076971017257972522568499240),(832,1058470167649075334),(833,11806425149670160793647),(835,134704402956403),(840,83572547919905),(842,1693419988130267224),(843,1693419988130267192),(844,1693419988130136120),(856,208914994790492),(857,208914994790460),(858,208914994659388),(859,208914457788476),(860,100957481266341228218777670),(861,100957333674372041009610824),(862,66528171884636),(863,508939196841566234),(864,36574249303439573697069089),(865,815239503753166984),(866,544997684231733304),(868,864757652599996448),(869,62128917250080),(870,11806740428032691372064),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,118211795402866),(882,3449143),(883,123155504037921),(884,6510313504),(885,3547451),(886,15090940898005362073618),(889,3514641),(890,1085493969134739570),(891,32438948806682),(893,3318039),(894,3514649),(896,155582103371782),(897,3318043),(900,158882920235048),(901,216057524879400),(902,218256548134952),(903,216059672625224),(904,213310893555784),(905,846853145309220565352855535686),(906,7932928706946014584967),(907,162181455118376),(910,3350823),(911,164380478373928),(912,32038452888361113923944458),(914,114860719424482289627127837),(915,132506251026447),(916,104580717454789898616406075),(917,6368825186185023938097789209231366),(918,463901001343385614),(919,62678270173213),(922,15772475506),(923,869298644347756697),(924,123708481151121),(925,3187043),(926,3383607),(928,123709890969756),(931,3547447),(932,36270136028414079079350296),(935,3383611),(936,3416379),(937,75264524642109965081100456),(939,990912328974876819),(940,123158188458017),(941,1441187618846343216),(943,176479401771068),(944,15101190256),(945,486438792501616669),(947,3547457),(948,3187015),(949,6125540257300004097690147737665578),(950,3219787),(951,3318099),(952,222656742391880),(953,224306009833544),(954,1062974317032202355),(956,19109802627395240610011181250073182240),(957,1103511116020621519),(958,53332421574688),(960,4169446095851568365582),(962,123709756276881),(963,3481935),(964,3514703),(965,3187027),(966,2332704912893443004169322554933273),(967,11585046203638290464813),(968,35738087718944),(969,3449175),(970,3514711),(972,1504253408134668358),(974,297137346941367964621597106216),(975,481918149437284378),(976,616566985867583820107105132576),(977,3514715),(978,792727004046802990),(983,118209782186017),(984,481941791085092943),(986,486442090029645853),(989,826975986097646090377973268550),(990,4464621020979015458849),(992,1035949424760234190),(994,132506251927705),(997,7890704121567751854611087714009160),(998,3416427),(999,6510280736),(1000,3481963),(1001,35738087735338),(1004,33853944816845430664527916),(1007,508965587939459120),(1008,1080969473349353504),(1009,105565331071033),(1010,11585073225236054728730),(1011,114859759901043834822811680),(1012,1666398390298755122),(1013,109411771653782901061181479),(1014,3449203),(1015,16107004008),(1016,203965917265952),(1017,1121528264047263861),(1018,36272091640008665385730100),(1019,123709823656089),(1020,126455515504777),(1022,63779392733266),(1023,3449191),(1024,4464634540575601393696),(1026,11806208973589243494429),(1027,59379802447931),(1029,1581114),(1030,292764765259038737),(1032,63145794518835847095676069033602940976),(1034,66528171753532),(1035,508960090381549647),(1036,3383667),(1037,32989308665882),(1039,7584178224),(1040,1585333595798208537),(1041,132504104632497),(1042,1013428127551111282),(1044,66526963761184),(1046,66526963793952),(1053,864776896872423488),(1054,1035945575932190859),(1057,3473521),(1058,481918149437308975),(1060,9187577556224219463794),(1061,508942495980576800),(1062,35738154827808),(1063,114860939916212598708379740),(1064,136349642924089),(1066,517972787932512298),(1078,1121525515335147634),(1080,1504255607157899334),(1081,8264925050529462878257),(1085,132506251894929),(1086,8892344059007748743201),(1087,7626800101776549316084055187292256),(1088,810740302440702093),(1089,1441257446357532720),(1091,83568722632727),(1093,26391433527334),(1100,12766200854575686836250),(1101,463901001410535438),(1108,32989308600346),(1112,4464621008333423632416),(1114,508942496047685664),(1116,517946946456313882),(1118,136352328237113),(1119,131955691208861),(1121,13873068562588793446456),(1123,66527433523256),(1125,36574249231379233027620896),(1126,136355549855927),(1127,120410953269362),(1128,113813011112078),(1129,968358042658816138),(1130,3383655),(1131,121508719665298),(1132,136905372475561),(1134,136349643186265),(1135,3449209),(1136,463919145969901590),(1139,13872496542763753201752),(1142,16108044397),(1143,896308694488260742),(1144,132506252435616),(1145,1121528813870129313),(1147,1013430327111737551),(1148,3099395317540793450536),(1149,3481959),(1151,1121531011081502901),(1152,120410953375858),(1153,1058466873409683663),(1155,1121528813870276723),(1157,1504313882482171974),(1158,14228775057),(1159,11142297321521979711530),(1160,1121528812528042168),(1161,11806425149669892284448),(1162,9187428909396083916950),(1163,123709756276893),(1166,11142315338119512449038),(1167,11142671148878353784846),(1168,11142671185715952746510),(1170,34456378341592113233592338),(1171,11437526296992653131814),(1172,168776242905094),(1173,136355885252793),(1174,1711434386102509621),(1175,517290349550164463064450039035320150122540),(1176,14430052502),(1177,1085493968262193286),(1178,837771247731761298),(1179,2629947),(1180,106115288629401),(1181,1080992018707628235),(1182,1581102),(1184,3121523),(1185,3514721),(1187,71333560125763489681776779),(1188,9187564043226314449110),(1189,9187564045425672847533),(1190,120407060603014),(1191,66526963794007),(1192,129206375235754),(1193,4464621023177971605563),(1196,707150362641645626),(1197,8154429267762761384050),(1198,123709890977999),(1200,6789217058629136621704),(1201,3481903),(1202,1053963273782313099),(1203,481917599077490714),(1204,36574249190831991028121632),(1205,34759015656393339046199318),(1206,1121524414548639913),(1207,777500097263769101223275757627),(1208,26297162157928486757777430),(1210,17833685210871661313736710),(1211,963870386218524806),(1212,194069104476174),(1213,3547439),(1214,1612415117013073958),(1215,3416445),(1216,136905372541043),(1217,8117553791813754781834),(1218,1062978720179241074),(1219,11806425149669288181789),(1221,3416411),(1222,1414190210337841178),(1223,960732746783178471124440047654),(1224,13893181585),(1225,9187577553474702426318),(1226,13208413754460270542886),(1227,128650578813027),(1228,136905372278937),(1229,508942495779250208),(1231,35737886392352),(1232,3481969),(1233,7584153648),(1234,123159933321309),(1235,16108069036),(1237,3383659),(1239,11142887295272188502030),(1240,6494024117452704669832),(1241,11142887365091176865806),(1242,1085496168627437740),(1243,986406530189934742),(1244,4280058992004488953888),(1245,67707483715237151939543073),(1246,113809252556943),(1247,12765664863547799822362),(1248,986406530055766216),(1249,103367400792108542871592982),(1253,98967926169768),(1255,1918659564040838266886),(1256,32340684347767820887670790),(1257,13872496542762679066649),(1258,16643956851),(1259,3416435),(1260,292764765258981393),(1261,3800385095994014294027),(1263,13208332681418425950255),(1264,8486488680436583743688),(1265,1044962122311319758),(1266,8338874179505261527154),(1267,986406529451376754),(1268,129207784136843),(1269,1058466322848465038),(1271,129207784038539),(1273,13577348635934461386769),(1274,1711431637256331309),(1275,79170139185167),(1276,1017933926738837618),(1277,968389381894381715),(1278,63779392602162),(1279,851282596369686674),(1281,35738154893344),(1282,132506251952285),(1283,123709756661920),(1284,1058466323049865370),(1285,1080969473349263407),(1286,1711429987989159996),(1287,66496823744058005826723980),(1288,7464521016093097152098626695921711),(1289,1121523863517569138),(1290,136904768651379),(1291,1657386792460492847),(1292,1040449725315760270),(1293,123709890977992),(1295,118210788909194),(1296,981902930495455347),(1297,72846267147485641281487048),(1298,1616823056242884630),(1299,16712007797),(1300,58830449360938),(1301,16711614569),(1302,16710967353),(1303,1121530463741853896),(1304,63779258589244),(1305,1914056233065988110),(1306,1085496716369961130),(1307,16175079636),(1308,15101173920),(1309,124259646742642),(1310,58829979639878),(1311,16712106153),(1314,8670956116774760177821),(1317,1837521980254511180),(1318,53332421525578),(1319,15503794342),(1320,1441187618644819997),(1322,1630365194696540234),(1323,6509821981),(1324,9187293788211378331784),(1325,1040449725517127830),(1327,132506252452059),(1328,8117553796211801292946),(1329,12618009843415447429145),(1330,136902151184556),(1331,61057211016662830317445259),(1332,13577884581333220286511),(1333,1035925232752582790),(1334,3408064),(1335,8670987639222433071242),(1336,1116998272918356000),(1337,52174531574125303540517569615538561070),(1338,55616491349509745386070151),(1339,1666398390298886194),(1340,136905574195437),(1342,94012606734386),(1343,517946396431958042),(1346,3506289),(1347,14430126215),(1348,1058470171944542347),(1350,7416298266895443984529),(1351,1058466322848489614),(1352,1121523315976364201),(1353,1121520564311597170),(1354,1121498023584923801),(1355,56826413324833400894414988),(1356,136905574195431),(1357,1058469622188753101),(1358,1067469673812541582),(1359,8634112159971267207218),(1360,202326246490160),(1361,1657456619972001889),(1362,1058466323049701515),(1363,1612416766616289350),(1364,9003002017000365203609),(1365,1657456619972001840),(1366,8670983144970466771151),(1367,132506990280809),(1368,224854490456104),(1369,12322888965331752706122),(1370,15772262570),(1372,3506368),(1374,1499182),(1376,1121514519010951282),(1377,1062978718434410635),(1378,195164521971718),(1379,8670987648570161209459),(1380,15034171485),(1381,67707963330605608711839777),(1382,67706930240855147390500897),(1384,1121528813869736050),(1386,136349643120727),(1387,13651108588432176685106),(1388,12618009843414642122777),(1389,113813212414094),(1390,1080993118353596618),(1392,9187559539076595622088),(1393,12987016787981905813536),(1394,8080619774019407945867),(1395,544998783004925981),(1396,3911169165215450349574),(1397,940931148202611768844542771256),(1398,118211594117258),(1399,106115557032093),(1400,4169455099202062680104),(1401,8117288054694178029595),(1402,8523413671236775043210),(1404,869298093518168209),(1405,75264524642109967228846195),(1406,14429634643),(1407,105563586428961),(1408,544757697290793403921059741836),(1409,1085496717980688557),(1410,931039717331005828323848421448),(1411,1666456664415027250),(1412,1441187618846343200),(1413,11806425149670160719904),(1414,1585329197751697440),(1415,123709823656093),(1416,1121528813870358643),(1417,1666456664482406450),(1418,126451958292528),(1419,12618608887587232473170),(1420,132506990485680),(1421,1058472919582482546),(1422,118210789040281),(1424,15034171424),(1426,1085496717980950733),(1427,544999332492271641),(1428,7084391982655930638369),(1429,1630361895557636173),(1430,1040451375120064627),(1431,198465338834984),(1432,981886983751221391),(1433,67707963330606158870315041),(1434,11806461178467112640544),(1436,8080281956762583310425),(1437,1058466873409495179),(1438,127008761258150),(1439,109412029908202684592807978),(1440,127008022642823),(1441,131954281414705),(1443,64986551913254707258335368),(1444,508942496047562769),(1445,118207768879242),(1446,12618036865563303231567),(1448,11806461204855794393129),(1449,8080637785666051260531),(1450,134705007009907),(1451,4243215057748501389391),(1452,16711753843),(1453,119861197480051),(1454,981902930159935603),(1455,1666466566462398514),(1456,72544220164526320643596403),(1457,121510733349021),(1458,1058470170803470504),(1459,986402131270672523),(1460,123158188392481),(1461,8560329705972183711912),(1464,1121528814004502732),(1466,71032730754029767500349595),(1467,1121523315976560841),(1468,7342531893376476957884493351698472),(1469,11806208973588639514641),(1470,136904768725107),(1471,1117016964482875506),(1472,11437373171306787553299),(1473,7896026202250874249295),(1474,1121498024121827481),(1475,136904768495769),(1476,120410952753266),(1477,1441187618846277664),(1479,1121528813870399662),(1480,120410953293938),(1481,1121528813870227632),(1482,3947895998188907528239),(1483,66526963752992),(1484,1711434386572542012),(1485,6789217058629136621718),(1486,9187239745015581425809),(1488,129758144053347),(1489,1062978719843696715),(1490,12618090910408166268950),(1491,1017933924591100018),(1492,6125438744705404038538038238920710),(1493,136905573720217),(1494,91277847448039477437923375),(1495,1121530459177943193),(1496,53199119357155448965939336),(1497,1058472919582457970),(1500,1932087675817869326),(1501,136901614207129),(1502,986399382491603098),(1503,1666395090622799925),(1505,34760565381070958293868591),(1506,1441218405574549536),(1507,128102769434758),(1509,118207903088787),(1511,819750800968704143),(1513,1121520566325100658),(1514,66526963785815),(1515,16174973135),(1517,1666447868724928562),(1519,581898015011997952937150177394),(1520,1666430276136091730),(1522,1044962121035997319),(1523,1080993118353334442),(1524,123155772473377),(1525,13873068562588726337592),(1526,136904701190297),(1527,123708950970525),(1529,869298644012302493),(1531,111834272426527470155358258),(1533,118211594543305),(1536,544998784414605372),(1537,1013431426623324274),(1538,4464639049123836264488),(1539,1711427238203187229),(1540,108203104088588605979025455),(1541,1058472919313989746),(1544,118211392749703),(1546,856683826994317094600625569815),(1547,990912328974811250),(1548,70730204160225928333607050),(1549,136902151151730),(1550,4464621032526035189812),(1551,1058466322848104590),(1552,1747432393037717551),(1553,123709890822301),(1554,1819489987075645487),(1555,932356186829086859),(1556,120960977551507),(1557,136354474950688),(1559,134704335847539),(1560,1121528813870391410),(1561,940945655496914586780666634288),(1563,1531950),(1564,8523413684433464967302),(1565,292766964819165209),(1566,70730646787462470421659686),(1567,6789122481387425939603),(1568,202326246522928),(1569,1360178899908419598),(1570,124258908258418),(1571,8855495622802609111210),(1573,109416420787241579843117103),(1575,1612398074918617126),(1576,986402131404865678),(1577,1040449725651321031),(1579,1058470171944542378),(1580,31131758528153741401669642),(1581,544759510679549847462585925770),(1582,111829918476942290041921591),(1583,7261682063566002567025611843829807),(1584,129204025663563),(1585,517946396499173398),(1586,4243233054552609906714),(1587,11437499272096421175334),(1588,7748434218219788238904),(1589,544998783340470301),(1592,8154420248466060157078),(1593,1121528813870399654),(1594,1414162722278776874),(1595,123708951240861),(1596,8302030246898272804978),(1597,13208990287238907355206),(1598,113259361722383),(1599,105560699969583),(1600,8670960626971792859293),(1601,6510305312),(1602,14630527069),(1603,64328745885728),(1604,202317723697256),(1605,105563586043937),(1606,1657386792527921249),(1607,108202698242195238399959087),(1608,164378196393990),(1609,7584186416),(1610,136343804387383),(1611,134155586650226),(1612,8523413693231168536710),(1613,1116998272918454304),(1615,7416311777694326096007),(1616,15033139232),(1617,1504261105521385542),(1619,14831853600),(1620,1121530463204679852),(1621,117655865073689),(1622,11806461178467179749408),(1623,1085490669727252513),(1624,4464621029226963460152),(1625,129755929460842),(1626,106113677393936),(1627,130304208887976),(1628,1085496717980590253),(1629,990912328102027403),(1630,1058466873409249419),(1631,8707921672960638042284),(1633,7121289984850552684678),(1634,7416460396482029322385),(1636,16175079625),(1639,123155772538913),(1640,1121528814205984944),(1641,11437229051170372370439),(1642,14430126103),(1643,517967839459205205),(1644,544998782736457753),(1645,1657386792527601711),(1646,16174973073),(1647,990912328639144093),(1648,311),(1649,522480784801194034),(1651,1896143544348737592),(1652,1080993118353195178),(1653,8671005660219421343883),(1654,35738154893360),(1655,8892389116999019921579),(1656,995415928602190022),(1657,226507180703804),(1658,126451555590243),(1659,1121531011685253288),(1660,4243161012352003268634),(1661,62129588371516),(1662,10994750418568285085706),(1665,16711753912),(1666,118209782145048),(1668,131951059410991),(1670,126457662332999),(1672,15503081578),(1673,7626485627525553365355790273511464),(1674,11437499272096421175318),(1676,544755279439118145865691332752),(1682,869298093987987513),(1686,1819518574713471015),(1687,16711614581),(1689,13355951674954057474095),(1691,1504258906229694478),(1692,222657614946376),(1694,747805852612901954708832616486),(1695,12987052816778052313120),(1696,12081004585),(1697,4464639043075850993704),(1699,1842038771873669164),(1700,1414224295198384181),(1701,16174424142),(1703,6125540256393235927987932551790632),(1705,1585329197751689248),(1706,122115527851568498404065320),(1707,1121530463808970936),(1708,1085496717511073962),(1710,123705796829329),(1712,3579087224650907090984),(1714,11843327642267988451354),(1715,136905372786805),(1716,13356465085861937504303),(1717,891425031574052344718489354278),(1718,11437526291494759424041),(1722,3911169165217732329512),(1725,29319882544347378251866159),(1726,11585037196439035723823),(1727,100615582834826),(1728,7416419864085382987921),(1729,2877773149089082458118),(1730,1121523314298642585),(1732,7261399777570449922909246547361830),(1734,123709823328401),(1735,905311496300576916),(1736,96718529974000387191210001),(1737,134154512908402),(1738,1711431636585504828),(1739,108202661326189092844003375),(1740,136902688047273),(1741,1121528813870096557),(1743,136905573703833),(1745,828720062306918487),(1747,1008927826391924880),(1748,136905372786872),(1749,3579087224651779645480),(1750,119859250946183),(1752,1121528812595151032),(1753,66196547657538609962229900),(1756,8892389092256384262289),(1758,26297014516404308202872842),(1764,113643491624268673533354039),(1765,1080992567254687822),(1766,7859141725703172726934),(1767,111829881506892948957519927),(1768,1085496168627544240),(1769,1053962166686457949),(1770,124259109585010),(1771,435803256654173686345998860422),(1772,1824007880823758854),(1774,990912328102002771),(1776,13651707570481151828023),(1778,15975961310911032246286),(1779,11142887365099632590862),(1782,127558852591655),(1783,105563317608481),(1785,127558852329543),(1786,117654254460953),(1787,83572548182049),(1790,869295894763380881),(1795,8117553796212875042955),(1801,1085496168560468137),(1807,123705595469969),(1810,119857236893723),(1812,11142698173774585741350),(1815,1058466873409659027),(1818,8671005660219421368459),(1819,986399382491603083),(1820,14020034461607534485564),(1823,55616380669045303061651592),(1826,56825306493165181198278796),(1837,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc005845114c1 0xcce00d813f074a 0x1684675831109fd 0xccc1ea8a3b06ce) (w 0x4fc53081c500aa 0xe9400d822f0016 0x14ac36688a08623 0x1d543a789430eba)) (q (w 0x4a443581d106ba 0x14bc50d85430432 0xea442b8bb30742 0x13646c982a700b6) (w 0x10cc188845107aa 0x2c09f8a61038a 0x74600d822f074a 0x21a44b38b971121))) (q (q (w 0xa9c0e88a9910de 0x11441ea84d91b26 0xea450c885710c2 0x71450d83111766) (w 0x1541178a610432 0x6c094805b027e 0xe84219800b074a 0x20ec4838e068037)) (q (w 0x228425f86e91622 0x2da42c5876716f6 0x10cc23d8a1910c2 0x71623f801b0742) (w 0x13bc0d7846b0b85 0x25ec42b81c500f6 0x169443483a90b16 0x209a0e2c85b0036)))) (q (q (q (w 0x13b40e281d188fe 0x2d4a0e2c01b03ca 0x10cc00584e1107a 0x150c29b422f8036) (w 0x5dc25488650dd2 0x11ec5eb84a915ca 0x218423b847f0742 0x5de21981c5045e)) (q (w 0x219442d87b5108d 0x1dd457f847b0c2a 0x7942768b53027e 0x11fc0bb8a890b46) (w 0x6c1d084330016 0xea442b85e502ef 0xe8442e83a10a5e 0x8be23e8afe838b))) (q (q (w 0xe840e283118bc2 0x10cc00386d2838b 0xda65fd8ae48667 0xda4032893116cd) (w 0x25ec5058de686d3 0xccc2c5807b0116 0xe842d1866106d2 0x2d4a199c8570036)) (q (w 0x4fc00d84330016 0xea419981e5038a 0x6e1d28177038a 0x6bc61e88b910b1) (w 0x22e443c417787ae 0x96412d884d1112 0x309c2d18a8902ee 0xc441d3852f0252))))) (q (q (q (q (w 0x286400d805b0746 0x5de09f80930866 0x74c319864304b1 0xd9c16481a90356) (w 0x11442d085750c1e 0x5dc60b80c31436 0x2c003805b027e 0x10cc50c83a711a2)) (q (w 0x10cc628801b0126 0x12bc2df41778126 0x7140628858838b 0x51409f852f0252) (w 0x31448687e0818b 0x5dc369801b184e 0xc4421980070126 0xe8c0a2813f0a5e))) (q (q (w 0x2c444838536818b 0x309c0628bd7038a 0x1c04981770da6 0x14bc64d40c58866) (w 0xc440a2801b018a 0x24c628813f0746 0x261c42340938866 0x27cc43740c590ba)) (q (w 0x5de435882710ce 0xcce4358a6910d1 0x71a1b4c5870fba 0x25ec3ee88c110e6) (w 0x215c2c58587129e 0x150c1b4860f0c2a 0x24e4437839902d2 0x1ec42b81250696)))) (q (q (q (w 0x6c430810300ae 0x2f5c00580071376 0x22c3738be91b66 0x10cc0b78077009a) (w 0x2fa45b384110126 0x245a02bc0770116 0xda602b81c782de 0xdf60b8895d0fed)) (q (w 0x22c02b836915fe 0x257429e405780ee 0x2f3c52743698866 0x2d9c2088125068e) (w 0xda44dd86e717d2 0x2c003810300ae 0x1dc04580930036 0x2f5c199405782de))) (q (q (w 0x168c33085870fba 0x2fa41cf8db303ca 0x2c00389bb0dce 0x134045809310ae) (w 0x15c4f3816f00ee 0x23dc29c404d8866 0x10cc02b804d12ba 0x14f42a183691942)) (q (w 0x20b4432404d8866 0x11fc53c8be910de 0x150c16481ab134e 0x24043bd8aad06ce) (w 0x33ac2d18a9d182e 0x10cc0058a890c1e 0x15409f805b0036 0x211a02bc04d028a)))))) (q (q (q (q (q (w 0x2fa403bc86514ae 0x13409f847f08f6 0xf8c00884a68117 0x218436c89750f16) (w 0xabc115879504ce 0x1cb444580c305aa 0x319437b879f0c72 0x216c43582030372)) (q (w 0x148c42c886910ce 0x10402b808b0b42 0x4a404988570036 0x2fa202bc04d028a) (w 0x13409f847f08f6 0x31c449a8d928117 0x2434257896509b2 0x4fc0058be9199e))) (q (q (w 0x15450c8977028a 0x2ecc0b780070036 0x15c026805b0866 0x40c23e837c8207) (w 0x40e026813f0432 0x211c42d82b10d7d 0x2164045886b0206 0x1340a2813f0252)) (q (w 0x275c317408b8036 0x2ab43da88648207 0x2a7408186570936 0x2a2430785950c2a) (w 0x215c63282b110d2 0x22c02d81290126 0x154219801b10b2 0x51442d813f108e)))) (q (q (q (w 0xe043cf401b809a 0x211c42d801b1a22 0x4fc094809310ae 0x6e0268057028a) (w 0x13600d8e2f0019 0x265202ac9010a75 0x15c41eb80df144a 0x1e645254057919e)) (q (w 0x22e07284eb0dda 0xc5c049cb431105 0x51620f82068207 0x81e1ad804906b9) (w 0x3912157cd650775 0x279216ac28101aa 0xd3409343338b3e 0x4ec5b1853e86d3))) (q (q (w 0x266467b437d87a2 0x33bc4f143919532 0x70c144825908fe 0x2f5443141c38bbe) (w 0x15bc259837d072f 0x21bc28581f7062e 0x322c01b80d706d2 0x2340b78def0512)) (q (w 0x7de430858316d2 0x7da1bec0d7024d 0xdc1be81e703e6 0x160c5b48c8b1bde) (w 0x15bc2bd41e782de 0x18e43c48795117a 0x217c0f9c50b17aa 0x21bc26283a908fe))))) (q (q (q (q (w 0xdc64580d706d2 0x5bc6f7858316d2 0x7c41d3839a83ef 0x69e1e881a70352) (w 0x2340d3843b03cd 0x121406b80910112 0x5bc6f78b691916 0x7dc43341a78b06)) (q (w 0x2da443081a70386 0x3cc6eb41a78b06 0x69c331811f011a 0x322c6f7803701ae) (w 0x5bc2c18b690512 0x2362c18b6919ba 0x1bac68a83b106b5 0xac42c6858b0dca))) (q (q (w 0x70e2c28236834f 0x79e1ee8bb90c71 0x175a0fbc4070a3d 0xef42b582d9080e) (w 0xa263ae87a90776 0x2a621cdc5ab0ca5 0x32b21e0cda905d6 0x1ba21e3c7e5126e)) (q (w 0x18e43c484630886 0x3cc01886c2879f 0x107e40a886e87a3 0x10ce1d08cd910b1) (w 0x65e48081971b25 0x19ac0cb8ac91041 0x160c2c38b270f52 0x216443788dd0866)))) (q (q (q (w 0x11fc43541978742 0x2432221c6c50867 0x794433444d9582 0x338463344658372) (w 0xc5c49e844d08ca 0x1b9c1cf83a110b2 0x319c0838302889b 0x162c3a381078562)) (q (w 0x19f44b6446588ca 0x306c35086a5035a 0x24f4232847308d7 0xe7c42d844d1bfa) (w 0xe8442c86e702ea 0x8d2226c1970b06 0x268c3c485c51be6 0x152c50944658c72))) (q (q (w 0x11be435825b035a 0x219c12981af08c9 0xd0c2c5889b12f6 0x190412d886b08de) (w 0x216457781ad0792 0x24f4226885f0742 0x29940b7858302ea 0x6e40834343832e)) (q (w 0xd242c588670e8e 0x1aca237c3a110b2 0x1214335886b0c6e 0x16542d885c50d3e) (w 0x13bc0fc8869089e 0x161c404889b0e5a 0x16343ff858b12f6 0x19ac2bb44818372))))))) (q (q (q (q (q (q (w 0x7d460b869f10c6 0x7d605584510896 0x21ac34f866b1461 0x219c32c85e31a22) (w 0x5bc0fa807b0902 0x5d42c186e700e2 0xf241b7846f08d6 0x21645328343052a)) (q (w 0x24f41cf885b0742 0x5bc0cb85830dce 0xa565c88b6283eb 0xd0e5608b0100f2) (w 0x2c0401f84d715d9 0x15842a1816902da 0x161c63187a90212 0xa3c6fe83170686))) (q (q (w 0x7d40d5839900de 0x1b9c0ba839f10b6 0x21640b78197089a 0xfe41b85830742) (w 0x4260fd8201139d 0x5d65ac83610c95 0x18f20cbc3ed108d 0xfc43241f595e2)) (q (w 0x122405e403f8322 0xfc66783438b26 0x158c5ad403f82de 0x5c463b8c791846) (w 0x219a0b8c03f0dce 0x5c42c943619bda 0xfe0b7803f0dce 0x14020b8c0530019)))) (q (q (q (w 0x104433186490136 0x1f146118c790812 0xfb62c9856318ee 0xfc1f687410b25) (w 0x2b9c405444d82de 0x25740ba884710de 0xfb42c98543089a 0x18120bac16f007e)) (q (w 0xe7c18282c90352 0x3cc26d83670742 0x300c412814b01de 0x5bc01f81750b26) (w 0x20520bac16f0686 0x158443241a99592 0x2d1c04d81248687 0x5bc01f8037068e))) (q (q (w 0x1c449883d4889b 0x35c08d81130156 0x32089c3c90292 0x22040b4411b804e) (w 0x11be2268aee88d7 0xf241a0844d0359 0x120601f816f08de 0x34018811b1761)) (q (w 0x5a44988b628237 0x1bc08d8053027e 0x5bc237803f0902 0x34466281f08237) (w 0xfc237811b01de 0x2f2c722411b82de 0x3bc06881ad00de 0x11be48682a483e3))))) (q (q (q (q (w 0x12060a484ff09a6 0x11bc0898b3108d5 0x7c424080d709fe 0x7c404d83c90682) (w 0x5bc01f83c90682 0x1134577811b089a 0x3cc53a4113873e 0x35407781208237)) (q (w 0x34029812083e3 0xd0406a811b03e2 0x11340b7803f035a 0x251a029c113051e) (w 0x45c46986151362 0x1a5c3718585109e 0x364c335892b0b12 0x1fec3d4831702de))) (q (q (w 0x3452089c5871012 0xc14089411799aa 0x46e2c285888227 0x15e397805710c5) (w 0x156436083891029 0x219c0dc805683e3 0x7c41c08cfb1a22 0x216442383170ab2)) (q (w 0xf241a5886f0742 0x216c1d18857051e 0x2be40d6816f073e 0x5d44328053007e) (w 0x44c282864680af 0x240430a866b01fa 0x218c60386b50186 0x31ac2c3872f1012)))) (q (q (q (w 0x15c43585590702 0x211c437839f10b6 0xa3c1e4834b10ca 0xe840b78af9035a) (w 0x15e0298175007e 0x25043294113877e 0x7c643789d51732 0x1a842db8c2f09f5)) (q (w 0x16542d181f1170e 0x24f442288690c16 0x3bc2b841f18562 0x24043358d9313fe) (w 0x1cbc40488630d6a 0x7c4147c36f0b0e 0x8cc120885b0ab2 0xfc1d08859071e))) (q (q (w 0x5d4432805706de 0x44e0898053108e 0x15c029839f0739 0x12ac66e40578226) (w 0x12a426f41139b26 0x337420f8543134a 0xbb417086a10226 0xa6c1e4836f05de)) (q (w 0xd040ba805302de 0xa3a089c03f00ae 0x216c437855918d6 0xfc1d08865108e) (w 0xf2417786a102ea 0x15c1a0805302de 0x344458a41f1807e 0xe044378cfb18d6)))))) (q (q (q (q (q (w 0x161c67942418ab2 0x156412086a10cd6 0x219401f83410702 0x96c423885b02ea) (w 0x44c435805703e2 0x243c433405380a6 0x14e1cf805280af 0x44e6b68d750ca5)) (q (w 0x2fa20b8c0ef02e1 0xfc0ba8053003a 0xcc0d6401d82de 0xfa019c0f31272) (w 0x5d40298be902e2 0x7c639b8be882e3 0xf22120c39f1b59 0x4761a3811d03de))) (q (q (w 0x47433188ef13f5 0x9040b8800d0192 0x5bc0b3816d009e 0x5d40298be9007e) (w 0x4761a38120809f 0xe64019817115de 0x5d40298be9009e 0x13e0b7803f003a)) (q (w 0x4820f7c94d17d1 0xe64019817103e2 0x14c5f4803f02de 0xf52090c01d02ea) (w 0x47c01a8021136e 0x7bc079803300e6 0x13c090816702da 0x14c5f4803f02de)))) (q (q (q (w 0x327a019c01d02ea 0x1034281403581e6 0x13c08e803c809f 0x5c4029803f02de) (w 0xfc0b8816f023e 0xd40128da6807b 0xfc0b78033007a 0xf52012c17500a6)) (q (w 0xd1c5a083ef01b6 0x6b2019c0f30792 0xcc1cc81f10e2a 0x9406b801d02de) (w 0x5d40298be9007e 0x339c40740338d16 0xdbc57786b50076 0x18b40ac8244806b))) (q (q (w 0x24c41ea8da70052 0xd41e4893900d6 0x2f5c0198171001a 0x5bc1cf82c901ae) (w 0xfc01280d10742 0x740ba805317d2 0xcc08d88648067 0xce0ba801d1046)) (q (w 0xb246c989011591 0x9406883a1073e 0x5d40298be9007e 0xa40284035803a) (w 0x314a014cb1907aa 0x6b407e85030c5a 0xdbc1e483470046 0x2dfc01486150d6e))))) (q (q (q (q (w 0xb2406b85871012 0xe840b78823073e 0x2fa401f802501a2 0x1a2c00e817500a6) (w 0xcc011c66d006a 0xfc01280d70d12 0x1a2c0ba805317d2 0x1a240114029803a)) (q (w 0x1a2c01f802501ae 0x5d40298be9003a 0x185455786948047 0x8c35a86b30b0a) (w 0xdbc2c387fb1012 0x208c01483170792 0x5d4432816f003a 0x2645f983c88047))) (q (q (w 0x208c011886f0696 0x2fa401f801d02de 0x2f1a00ec17500a6 0x26c09285030042) (w 0x3440b7834b170e 0x14c5f4803f004a 0x3cc0b8402382ea 0x31f41384025807e)) (q (w 0xa40f281768053 0x161c31c87dd0f12 0x94011850307ae 0x14c1d18857003a) (w 0x8e22a80aa803b 0x960b9819104fd 0x139c57f40298eb2 0x104400e816f16d2)))) (q (q (q (w 0x1d640c881728067 0xce00e80330062 0x9201acbeb10d5 0xa9408c4025803a) (w 0x52c2c985631846 0x3cc08f800901ae 0xee019816f004a 0x47c01d80dd0b25)) (q (w 0x5bc01280f30d86 0x32ca012c0330012 0x96c229844b103e 0xf4409281ed1396) (w 0x9c1f783d50046 0x47c06b8cdd10d6 0x17843ac803301e6 0x940b7801d16d2))) (q (q (w 0x5a41b78c008047 0x19c65e813f10d2 0x965b485e102de 0x9e25b813b0a71) (w 0x8c0138cbb0019 0x32ba013c01d0bc2 0xd841294033803a 0xee2c5897b1136)) (q (w 0x1ec42e8a7d00c1 0x17840338c7f0076 0xb5201dc01d16d2 0x7e44d8835b06de) (w 0x102401d885714ce 0x1bac019886b081e 0x216c0b782b10b16 0x1784011800d00ce)))))))) (q (q (q (q (q (q (q (w 0x745b487590072 0x216407a89308067 0x1d645b185650066 0x4fc013801b12b6) (w 0x742f08023001a 0x3445468b628067 0x1d64013803301de 0x9e00e8b690bc2)) (q (w 0xf940b480d50471 0x2ac2048cf100ce 0x10b46d983d50072 0x1d640b7806700b2) (w 0xce00e8b690bc2 0xee5b180390cc5 0xec0b382e1047d 0x3406884b7019a))) (q (q (w 0x1d64011816f0066 0x253400e8b690bc2 0x8c00e85e1004e 0x2bfa019c1c7004f) (w 0xcc00e81730bee 0x2d6c6114027804e 0xce5f7859300f2 0x216c01dce251171)) (q (w 0x86429787af10b2 0xf6013801d0322 0xfe45c83b118c5 0x2bfc013816f0065) (w 0x149a01ec01d007a 0x106c3c1898b1592 0x283c260404f9946 0x1461e9845108aa)))) (q (q (q (w 0x3dc06b83e50019 0x5bc02883d50486 0x3d45b485e10046 0x21ba029c01d0eb2) (w 0xf4c24789070352 0x1cd402980c90982 0x216c1bb804f10d2 0xf5c42f802710c6)) (q (w 0xf4204802307fa 0x1d6407a84ff0936 0x2e62027c01d007a 0x195440c88091592) (w 0x1cd424d82b10cda 0x952029c37709fe 0x3bc27c833306ee 0x218c42d875900a6))) (q (q (w 0x14e00e8859004e 0xf5424786290721 0x8e4668406b88a6 0x35c45f82eb0292) (w 0x28543528b7d0d3a 0x17843ac802702de 0x318a039c01d007a 0x176c43589a3076a)) (q (w 0x13e419980730b8a 0x21bc03580df01de 0x216c027885900a6 0x1d64204802307fa) (w 0x1302035c03d003a 0x123c1e980510192 0x1ac27f8735120e 0x1d640b7805310de))))) (q (q (q (q (w 0x102401183fd0bc2 0xf400e8027009e 0x13c51e8868809f 0xf5c42f802710c6) (w 0x14625584fa809f 0x37c2698af3007d 0x1440b7850309f6 0x216466e803f81ae)) (q (w 0x17840338759163a 0x1e92028c01d16d2 0x16c676868304b6 0x5240b2836f1662) (w 0x25d2029c5870eba 0x215c0ee8373036e 0x96c14089a3076e 0x2241d540418082))) (q (q (w 0x35408880410156 0x1d640b7886b00a6 0x2da42f0806710b6 0x6bc2b985870eba) (w 0x37c43783230602 0x1062c5874710b2 0xa04054833912c1 0x74c4c2886880a7)) (q (w 0x16c29682590836 0x123c0b284530252 0x2ac01b80390222 0x1d640b7808900a6) (w 0x2da42f0806710be 0x187c26781f680a7 0x15dc13589a30686 0x21944358ac919b6)))) (q (q (q (w 0x1a2c1bb805310ae 0x1ea43ee87a30082 0x218c27085870c72 0x1443ac8b1d020a) (w 0x140c42d8023001a 0x13ec1528a210936 0x9c027801d007a 0x8c0068067007e)) (q (w 0x216442d8b690bc2 0xf43ac804f163a 0x3bc281403f803a 0xf43ac804f007e) (w 0xfe00e885d003a 0x254a020c01d10b9 0x171c46385850a2e 0x21ac43788cd117a))) (q (q (w 0x1fcc2bb404f90ce 0x794431804f06ee 0x11e40208865003a 0x745b4885b08fe) (w 0x9e01e803f004e 0x219201ec09110ad 0xea442c403f8376 0x3bc32f404f90ae)) (q (w 0x14e146885680a3 0x17840a0829500a9 0x5a202dc027003a 0x4f4486806700f2) (w 0xd3a035c02702de 0x34163813901a2 0x17843ac80270046 0x2c544354073803a)))))) (q (q (q (q (q (w 0x337412d886f050a 0x5bc14e80ab0826 0x3374319408996d2 0x19c04480590c1e) (w 0xdc48680791596 0x1ac1ca8393035a 0xe9c5b4875900b6 0x1cc10d801d0bc2)) (q (w 0x10bc4a84089804e 0x9c039821b0112 0x2da402d806b06c6 0x9c00e85e100e6) (w 0x10d423f8c4680d7 0x2b2c0b18079072a 0x5bc10d806b01ae 0x9c09e805b0eb2))) (q (q (w 0x2da42f0807300ce 0x38e4450406b803a 0x1e043c1826b12fe 0x21a4431886b0542) (w 0x1ec533885700d6 0x1e4599836f10be 0x2c01180611376 0x1cc033813d00b6)) (q (w 0x742f0802716d2 0x1e456580d719ba 0x1d6401180611376 0x9c09e800b00b6) (w 0x2da42f0807300ce 0xe4c0b14061803a 0x2b243ef408981aa 0x243403c8b3306de)))) (q (q (q (w 0x7b4435812701ae 0xdc4d8825b0532 0x21a402d8211035a 0x2da4033808900d6) (w 0x1d642f08073027a 0x26e0b78027003a 0x10e40f6837d1219 0x2432054c0370156)) (q (w 0x5a40b1807901ae 0x16405481ad072a 0x1ac044809b00c2 0x16c039813d00ce) (w 0x17843ac802702de 0xdb202cc01d16d2 0x1861d2805b8596 0x2a5c006813d0422))) (q (q (w 0x5bc0d5806f072a 0x17843ac80270046 0x1ae02c801d16d2 0x5bc013808900c1) (w 0x2b0c30a80a680c3 0x1be3368c0110d2 0x1640378a3f10dd 0x1ac0d6848510d6)) (q (w 0xcf2037c01d16d2 0x1a1c037407381ea 0x2b2a037c05907a6 0x1d645aa868701ae) (w 0x150c20f409b8bc2 0xdc0b78acb06d2 0x21fa053cb690eb2 0x20544318b2d0a92))))) (q (q (q (q (w 0x164345866d004a 0x1a8a012c01d10d6 0x94437834d0bd6 0xf5424585870ff6) (w 0x26c05380d711ae 0x1841b7807300de 0x6b4005805916d2 0x1d642f0813d0112)) (q (w 0x1ac0b78027003a 0x16640f886a804b 0x26c4434825b0532 0x6b401b80250436) (w 0x9c0b7813d0112 0x745b485e10eb2 0xdc08f402580d6 0x3bc0688089035a))) (q (q (w 0x5bc012800d0272 0x17843ac80270046 0x96035801d16d2 0xf540d682bd01a5) (w 0x3bc0688a8d006e 0x1c400686630272 0x2da4035802500ce 0x740b787590bc2)) (q (w 0x1a5a011c0270046 0x634117402595d6 0x8c00e8027847a 0x122407c40418082) (w 0x742c98c0315fe 0x76020802302de 0x5bc00e89170065 0xc5c352401d8046)))) (q (q (q (w 0xce17081628047 0x10602e8535087d 0x3222030cc051911 0x1fec34a894f0d52) (w 0x1ae28585870fba 0x1e00383f71831 0x1d2c1bf86230799 0x1ad2037c3350e92)) (q (w 0x1be03782d905b6 0x1ce2aa8a4b08b1 0x1f92044c6df1495 0x1d44087815302ae) (w 0x34543a2873f0dfa 0x4c00a82f08137 0x1240258a288027 0x29e2ca8aa6802b))) (q (q (w 0x193a054c3771875 0x6e46cb8303054e 0x3261b9876a8157 0x218a066c4af17a5) (w 0x2184433885f16ae 0x36e1d78a7281a7 0x1df206ec3451735 0x22f465840ef8a16)) (q (w 0x36c58440f390de 0x1d442c3875d0f22 0x3d642580db8c5e 0x1aa07cc37702bd) (w 0xddc67d40fd8b8e 0x16e2087c85d1592 0x150c295411186ee 0x46e38b82fe8233))))))) (q (q (q (q (q (q (w 0x167208ec25d05a5 0x8cc62d411f958a 0x49e0f288608243 0x10d40508b1b0359) (w 0x1e42050c59f0016 0x49a08ec58b023a 0xa2431f41398a16 0x5262aa852a827b)) (q (w 0xca4370851508b1 0x52452541538292 0x2f942e2880082af 0x14bc4654159809a) (w 0x19b40ac854316c6 0x57e0d78e2882b3 0x194717847b06ad 0x1340e68be51206))) (q (q (w 0x10044a9416392ba 0x5962f0854316c6 0x1320b4c03107e9 0xab4689416d96c6) (w 0x1fec336865319ae 0x5c62c687ed0b0e 0x27020bac555129d 0x5de09f853b03d2)) (q (w 0x34fc3b9851308b1 0x27d437041a98292 0x165464b41c78fea 0x27d430e866b0bf6) (w 0xd6418141d383fe 0x48e0c6812283db 0x6ea06bc0d702d5 0xad462c416b8b52)))) (q (q (q (w 0x7fc30e85fa83df 0x7fc11685fa83e3 0x7fe3af83b883ef 0xd5429d85431029) (w 0x19b43fe86530936 0x846094858d0fda 0x150c1aa8bdb0a75 0x4a433686bd0d66)) (q (w 0x2b8c2a184b4845f 0x12d42a186b48467 0x27e46c985a10cd6 0x1d444bf835d054e) (w 0x1f042ba42399202 0x17c0bc8a611ab2 0x8e202fc9010016 0x1ada0bcc2210252))) (q (q (w 0x33ec43484f118c2 0x218428787bc8443 0x19e40124239803a 0x5a400640258656) (w 0x8f613a83bc82d3 0x1ae211fcc83111d 0x1c3c20184070c9a 0xc7c11e42418eda)) (q (w 0x2c44483853a847b 0x2a6461784fe8487 0x96618b8da8848b 0x2b7429e42719612) (w 0x2cf40e283d48503 0x10dc00681cd1816 0x2e9c5498b650856 0x7a20e2c59f1522))))) (q (q (q (q (w 0x244430041e9827e 0x2e2400642858d4a 0xa360cd87848513 0x13fc28184a918a5) (w 0xa5633e86a0851f 0x240a14cc19911e1 0xfa214ecb11120e 0xa861d085a50746)) (q (w 0x282437380bf1b1d 0x5bc5b1813b08f2 0x42412840bf8182 0xf22060c58b12f6) (w 0x42612d824905d2 0x4ee0d785c51be5 0xc020fbc59b03ed 0x2eb40dc825b1a4a))) (q (q (w 0xad628b87ce854b 0x3f600e80fd10c1 0x27ac1ea8bdf07fd 0xdec42242bd951e) (w 0x1b7c1ed42ad855a 0xb2652f84b4858f 0x24425d85a314dd 0x10c45048c1f137a)) (q (w 0x446c142d38036 0x4a41698b2085ab 0x195c2ca866085a7 0x282460f849b0122) (w 0x39c5748dce8123 0x296c608830c85c3 0x169c06f82e110c2 0xb6c06042e98562)))) (q (q (q (w 0x1bc42cc80870ca6 0x42436f86d70f72 0xc0c18b81db036e 0xe8c42b82e91a2a) (w 0x24443181310266 0xb4c2d38d110562 0x1bac3a383a10be6 0x216c2c687ed0b16)) (q (w 0x246094845d013a 0x30602180af05a9 0xac40edcdd51219 0x1cb40608303054e) (w 0xe8c42b82030372 0x21a422e809d10b6 0x1d1c169c5a110ce 0xd9216dc0910b16))) (q (q (w 0x1ccc36e827d0096 0x9f663a870b034a 0x6dc17d8d7d0456 0x30449084ef03b2) (w 0x25ec22e83ad015e 0x18bc3e6858b0dd6 0x2be42b8203013a 0x1bac2b983170211)) (q (w 0x74c13e40c18b16 0x30415380b50562 0x248427781d9036e 0x162c375897b075a) (w 0x18bc3e685871012 0x21a084c8570406 0x6c40db870b0dde 0x1d1c6be830306fe)))))) (q (q (q (q (q (w 0x21e375820318ea 0x21c15884af0a75 0x424021890d0aca 0x4a442d88570b16) (w 0x7da084c45d013a 0x56c36f89750f72 0x13bc0ec81b70182 0x1f342c5897b1242)) (q (w 0x364a0fbc8570c5e 0xac4257853b09b2 0x7dc4868087054e 0x424423812d0256) (w 0x162c1d18857015e 0x21a422e809d10b6 0x218a043c5a70252 0xb6c04380af9906))) (q (q (w 0x38ba043c8650122 0x2464f589bd194e 0x2b644378b87106d 0xfcc2db88610522) (w 0x19842ca89df10ce 0x18e44a1879510ae 0x4261eb858d0ffe 0x2c8443280910746)) (q (w 0x21bc285844283ef 0x21841c683c90696 0xa94061825b05f2 0xe8443385a1175a) (w 0x216c2c5874712f6 0x1f7449784328457 0x18bc3e685871012 0x23b213ec5a710b6)))) (q (q (q (w 0x76a0eac61503aa 0x21bc0ea82b70b2a 0xdbc115837f04fa 0x31944b3879f054e) (w 0x18bc3e6885b10ca 0xe8c42b8869010e 0x14f2043cb2103ee 0x240a0edc431194e)) (q (w 0x165432b849b194e 0xac453f81f90c26 0x10c442d858d0fda 0x2ce43e38d6a83ef) (w 0x1f3c69c863504ca 0x10146f2889b0dd2 0x16c44ef807b012e 0x4240dc859513d6))) (q (q (w 0x219c1d1893d0cc2 0x76c09481f70e6a 0x6c2c687ff0b16 0x165c56b4109904e) (w 0x20edc8671896 0x17f406086af094a 0x1f4025892109de 0x2dc37d8703026e)) (q (w 0x35b43f489d3034a 0x18e44a1886f13aa 0x161c3fd874712f6 0x18bc3e6858d0fda) (w 0xe041568203048e 0x1bac1588d7d06fe 0x432000c85b0b16 0x76c00082a103aa))))) (q (q (q (q (w 0xac449e82471afa 0x161c3ee858b0dd6 0x18bc3e6858d0fda 0x209c432885b0a46) (w 0x1424143400190d2 0x218437086e90f9e 0x2eb4061825f04ca 0x25ec1d088670b42)) (q (w 0x1bac42d820318ea 0x1294093407d8b16 0x2182093c6391286 0x150c02a825f972e) (w 0x2bd46284055824e 0xadc2fe8595082a 0x1f402a886f03aa 0x449e82470406))) (q (q (w 0x6c31787cd0252 0x424434882710b6 0x24f2000c08710ca 0x37545eb405598ca) (w 0x1abc43582b70b2a 0x20243ee8127125e 0xdfc31787cd0b0e 0x432093c5a710b6)) (q (w 0x75415b859507d2 0x1f4153812710de 0x24f412389670f3e 0x424434800100aa) (w 0xe8442d8865104e 0x18bc3e685870fba 0x21aa000cb21010e 0x218202ac8631aa6)))) (q (q (q (w 0x442c407d8586 0xf7427440018742 0x21e284850715c6 0x49428180211cb5) (w 0x42c043883710c2 0x1e24433885f0d96 0xc5c06f86391286 0x42657e87e88043)) (q (w 0xc5c084828510dd 0x17140e484588213 0x2c940848861191e 0x17cc291802110d6) (w 0x18e44a1885f0b46 0x37c2c687ed0ffe 0x319c18b82b10606 0x6e442d858b0e8e))) (q (q (w 0x24f44328b2110ce 0x351c08b40218002 0x126c43085990f72 0x1fa4671865306fe) (w 0xac42d3866d04aa 0x16343f6858b0e8e 0x42e25b82e68213 0x14f424d8b0713d1)) (q (w 0x42c00684370a6e 0x21841608c850217 0x216c158829711ba 0x150c365858d0fda) (w 0x18e44a1886b15c6 0x12dc3ab410d90be 0x126c58385c2824f 0x341fc8a87143e))))))))) (q (q (q (q (q (q (q (q (w 0x1fb403b8cbd024e 0x30405241c98b1a 0x22c41b8303170e 0x1d1c31c87890a1a) (w 0x2962c387dd0b16 0x29443081c91909 0x1b2c5718543021a 0xac4432802110d6)) (q (w 0x24f431c894310b6 0x15a2052c00110be 0x1edc69c8771098e 0x27543f486530b32) (w 0x16343f6886f1a7e 0x43631c89430292 0x355c65483c31295 0x1d4c2ca86530cd6))) (q (q (w 0x29408683490bb6 0x217c158858d0fda 0x169c1d1885b10ca 0x41d085f30042) (w 0x19c430c86e08043 0x194c2668c8d0ee6 0x171c15a81b51656 0xac44cb86cb15c6)) (q (w 0x217c433886b10de 0x1f7431c894310b6 0x16343f687ff0b0e 0x4434862f0f9a) (w 0x4c16240a58042 0x264c4308d370a12 0x194c32b866b0936 0x2b8c4cb81451656)))) (q (q (q (w 0x219c43582b10d96 0x250c3c4885b10be 0x1f342c687ed0c72 0x21a4052810d8c5e) (w 0x29643280210002 0xcec16787690d75 0x72631c878910c6 0x330c0068b3d02ed)) (q (w 0x218416080d10392 0x21bc14b88dd056a 0x150c36585a70b4a 0x18e44a1886b15c6) (w 0x6cc185417790be 0x554423816702ee 0xd6c094854306de 0x80c63282b115c6))) (q (q (w 0x24f442d885f10d6 0x250c2d288690746 0x42c586eb0c72 0x29643280a50042) (w 0x1fb415881db1089 0x55631787cd0b1a 0xab41bf86e10351 0x250c15888451ada)) (q (w 0x5de2c587470c72 0x5dc43788d90ea5 0x216c432885f02aa 0x169405283a3127a) (w 0x41d0802110d2 0x8cc04388608043 0x39c055830e810f 0x365c4ed8b81023e))))) (q (q (q (q (w 0x1d1c2f981b907ba 0x2962c687ff0b16 0x34e449689f50349 0x2b8c30b85d30d1a) (w 0x21bc55186cb1a7e 0x250c42d885f10d6 0x161c40487dd0c72 0x1e244a1808682ef)) (q (w 0x2c8431c86cb1906 0x17cc42f886510d6 0x277a043c73510ce 0x30c4808595012a) (w 0x16343ff80a510c2 0x219c1d0885f10b6 0x256590893d0e6a 0x99c1308c7511f1))) (q (q (w 0x1bac2aa84cd080e 0x1b2c37487ef103e 0x6a643582030b16 0x6ce434886510b6) (w 0x28a420a8119182d 0x80c1d080c30b2a 0x46631c894310b6 0x1f3c5c080850111)) (q (w 0x219c0dc89db0e5a 0x250c0a4858b0e8e 0x35a2044c85f0c72 0x21bc04483e903aa) (w 0xe8408c8861172e 0x1f3449e82030746 0x6cc057885b0c5e 0x24f4432809510d2)))) (q (q (q (w 0xe8442c80010042 0x14f409481f68003 0x150c58640218862 0x219431c89430042) (w 0x2260f28df48043 0x152010c02110d5 0x8443286391286 0x2be2ac8c068043)) (q (w 0x211c0c784e31881 0x1f7440488ed015e 0x442d88650b0e 0xb0408540af8042) (w 0x4662cc86568217 0x27dc017889b07cd 0x1ddc3dd88571a12 0x209c28685190746))) (q (q (w 0x15540c788370482 0x17cc03b862b1906 0x250c3c486f30002 0x13342c387dd0c72) (w 0x219443586cb0dd2 0xbfa017c0af10be 0x1a942d3871d062e 0x78408688370a2a)) (q (w 0x207c31585550b8a 0x21a455181770352 0x250c3a387dd005e 0x18e42c585870dd2) (w 0x219443582b10d96 0xbe057800110b6 0x1ad2057c8dd1855 0x15641c0810d9a5e)))))) (q (q (q (q (q (w 0x21820bbc5871012 0xb0c2a18431182e 0x18ac41b86e900aa 0xbc000886b010e) (w 0x21e43286391286 0x6a616180c310c1 0x21ac315883700aa 0x34cc49e40558742)) (q (w 0x250c3e680550b2a 0x21ac42d86390c5e 0x1d603a893c80ab 0x21a401780550001) (w 0x1da017c865010e 0x237466c4055831e 0xa12043c83710de 0xe8c5928661078a))) (q (q (w 0x5fc28688611642 0x1544138837010e 0x1562d18001005e 0x1540c5c18b00ed) (w 0xa545eb40558002 0x2bc1e28095031f 0x62c02a8001005e 0x23cc04340558002)) (q (w 0x15439a8001005e 0x24f202ac0010316 0x6a4590408782aa 0x62c41b80870742) (w 0x442d86391286 0x25602a85a110d2 0x209a057c19504f1 0x20dc05788dd02fe)))) (q (q (q (w 0x208c32c807c815f 0x2bc2ed82a11426 0x18e40c58943106e 0xbc02a80950002) (w 0x319c1cd86968003 0x2192017c2b10cda 0x21c42d40018002 0x6c4c1405590d2)) (q (w 0x31f444d407d8862 0x25649e80879a12 0x87457884010925 0x131c54d8c89051a) (w 0x239c192831d0936 0x275415880350fd2 0x268443785c70b46 0x161c3fd885b1086))) (q (q (w 0x21ac433858d0fda 0x1b140bc8caa815f 0x20dc42383270702 0x216c50381990326) (w 0x24f20bcc8670c5e 0x21bc2e38861191e 0x5fe42f886b10ce 0x30c480859501b1)) (q (w 0xe84057817902fe 0x219c42188fb10de 0x6441f640af90d6 0x31741938861106e) (w 0x65c4ea80350326 0x161c3fd886f10b6 0x211a01ac58d0fda 0x3664318c770e5e))))) (q (q (q (q (w 0x215c4238191010d 0x3640bcc3a30e5e 0x219c0578863006a 0x2be000803590b6) (w 0x216c43389971bc1 0x5fe2c687ed01b3 0x21bc43485c70c99 0x161c3ee886b10ce)) (q (w 0x4bc63b88468317 0x2be057818a832b 0x62e2c98b590179 0x65e431803b0e5d) (w 0x31dc4238381140e 0x219c14680948353 0x211c6ae80948367 0x6cc43188670e4a))) (q (q (w 0x6a40d9886302f2 0x1bac54287a310b6 0x219c2c388090b16 0x164403e417990d6) (w 0xe040cb41a98326 0x6a404a4197908e 0x5e40c9819b032e 0x2e8a0bcc85b10ce)) (q (w 0x281c43141a98c2a 0x6ce63b8847025e 0x164c14685430e51 0x21a40d980951aba) (w 0x4a420a8ddc812b 0xac445c8a550cae 0x1f342c687ed132e 0x19ac06588690c5e)))) (q (q (q (w 0x301c4318a310a86 0x64c423812f0702 0x219c43488ed012a 0x16841d0885b10d6) (w 0x162c37586390f46 0x2560bc85871012 0x2057c001015e 0x164a065c0af08f6)) (q (w 0x218a0bcc487017a 0xc9c01782c90e5e 0x64c41b8b83108e 0x1fec3f681790332) (w 0x162c2c3858d0e8e 0x219c43780cb10be 0x2bc00083a110b6 0xa640618b828197))) (q (q (w 0x1e458741b38742 0x4bc42387c51706 0x11ec42f81b310c6 0x1bac40487ed01b2) (w 0x162c2c3858d0f46 0x219c43788690c72 0x32c2d083a110b6 0x288a03cc0af0002)) (q (w 0x24f2065c2c91302 0xe34686830f0156 0x1ffc06581b390c2 0x162c2c681970e8e) (w 0x6640c9847b10be 0xe8442d886702f2 0x15406181b28197 0x4bc431847b10be))))))) (q (q (q (q (q (q (w 0x1bac40487ff108e 0x6640c987a30e8e 0x18e42c585870b1a 0x216c433886902f2) (w 0x15606585a10742 0x1e600080af00f2 0x150c2b18ae7108d 0x2be42d87350b26)) (q (w 0x216c057810910c5 0x2be39a85f310de 0x156c1178c1d0d2d 0x1fec40487ed019e) (w 0x16343178ae70d7e 0xac443589d50b0e 0x64c423885b0e6a 0x2bc0cc8837064e))) (q (q (w 0x26c3c640cb90de 0xe84430838d15aa 0x21bc41b832710b6 0x3846b680628137) (w 0x31f4379874706f2 0x162c01d85731a12 0x79442f893d0c72 0x32c4318e250136)) (q (w 0x32d441b8847064e 0x2bc0cc81930336 0x42c187350562 0x18e437885b00f2) (w 0x26e03a828d104d 0x21ac42d8a0710be 0x160449e40cb90d2 0x32c431819510be)))) (q (q (q (w 0x1e8c434886b10b6 0x20242c586eb0c72 0x32e31787cd0b0e 0x67a036c3a300d9) (w 0x66c036886f03ca 0x162c4bd80cb0332 0x18e03c800100c6 0x25a036c1cb10ad)) (q (w 0x91c1d54097848e 0x38612b8856819f 0x2dd20cac24716d5 0x91c5c74199848e) (w 0x6ce1238a6e833f 0x215a0e4c2471871 0x91c3a941cb9972 0x7de1238cbe83b7))) (q (q (w 0x29aa117c2470cc1 0x91c3fc4241848e 0x99612383e884af 0x137213cc61b10ad) (w 0x91c214427d848e 0x2360468856850b 0x21820eac24703a9 0x3f44354247803a)) (q (w 0x4432886f10ce 0x127407382c6851b 0x23844ed87890166 0x217c31c817513fa) (w 0xac44ea893d045e 0x17cc433885b0b46 0xa5e291886f0a16 0xf8c30a86dd1aa9))))) (q (q (q (q (w 0x8044ef81b50c1e 0x2e042ca81f9044a 0x6e4117872d1136 0x162c3a385871012) (w 0x24f4218858d0ffe 0x216c23882bd00f6 0xa3414b886f10ce 0x400e824710ca)) (q (w 0x365c4ed811e856b 0x238405980e7127a 0x1ffc15a885f162e 0x219c42d858d0f26) (w 0xa5c437850b0be6 0xa5e000824710ca 0xe5a15ac9d518b9 0x4123886f052e))) (q (q (w 0x28ac647429790ca 0x8bc633885f062e 0xa1c03742c18b46 0x2e042e585c90dbe) (w 0x6e4647808518ce 0x2b640808047127a 0x217c6868d371566 0x741d685a316c2)) (q (w 0x20243d4868b10ce 0x1e4c2c587470b0e 0x18e43c4858d0ffe 0x1be435824710ca) (w 0x11e44868ae11c5d 0x1ec44d8d09137a 0x16544ef83d713d6 0x24f4052885f045e)))) (q (q (q (w 0x1ffc433885b00de 0xa5c00082470b1a 0x172c13b863e80df 0x1d343838335030a) (w 0xc0c0738dd90dae 0x19d449e81b918ce 0x317453181330262 0xeb4158849f19f2)) (q (w 0x18fa098c14f048e 0x243468485611b46 0x21ac123834b052a 0x14342b04277927a) (w 0x29442f8277106e 0x2b240cb8131127a 0x216c435806f10c6 0x1f743d4868b10ce))) (q (q (w 0x1e4c2c587470b0e 0x91c432858d0fda 0x216a037c2970002 0x1ffc2c587470582) (w 0x24f40dc82470b1a 0x4c64338001052e 0x4c405280c710bd 0x24f4433885b048e)) (q (w 0x4c6000829700de 0x6142bc8bd710bd 0x39c3688dcd0e0a 0x4cc18b883701be) (w 0x33e463381070606 0x18e43c483ad0562 0x5bc49e81b91702 0x218c2c5874710ce)))))) (q (q (q (q (q (w 0x216c0988197029e 0x4123806f10ca 0xa545b88b868263 0x11fc6fb41858696) (w 0x29442f8471030a 0xa5c037893d0262 0x219442d8001048e 0x27c0e8406f90ce)) (q (w 0x24f40dc8bad09de 0x162c4bd886910ce 0x27e000885b00de 0xa1c35b4131851a) (w 0x273c36f822d06fe 0x276c63a85cd0b9e 0x24f41018bad191e 0x2c5c22480b301ce))) (q (q (w 0x21a4433813110be 0x1bac4bd85871012 0x16343ff87930b16 0x21bc285885b00de) (w 0x4c6000824710ca 0x259c1af836f0455 0x162c375874705a6 0x21a442d81550406)) (q (w 0x11c16a82a482ab 0x185c50685fd06de 0x342413681551592 0x80c5d684ef1702) (w 0x5bc22e893d0372 0x2024434886710ca 0x162c3a3897b0b0e 0x216c037862f0f9a)))) (q (q (q (w 0x5564358001048e 0x99c1e4836f0e55 0x2eb4042825b04c2 0x20dc1a5893d0406) (w 0x34dc5598ad9008e 0x21ac0aa885f1a1a 0x21a4433886502de 0x1e4c2c586eb12f6)) (q (w 0x91c31c87890b1a 0x4c442d806f0002 0xf2204fc09f02ab 0x323c12d85c51ba2) (w 0x20dc1a5893d175a 0x27c42f8d0d15b2 0x1e4c3ff813102aa 0x21a42c5858d12f6))) (q (q (w 0x216c432886700de 0x1be000824702de 0x240a04fc49f041d 0xd6a098c22f0612) (w 0xc7408981fb06fe 0x15bc3a386eb0fda 0x2754158858b0b1a 0x4123886f0a16)) (q (w 0x17cc432893d0b4e 0x44e037873510b6 0x4c6098847916c5 0xf242e2825b1345) (w 0x7d20aac34b170e 0xf640d880c10636 0x221c56c810718c6 0x1f74158816f106e))))) (q (q (q (q (w 0x16343c9858b0e8e 0x91c2c387a90202 0x2bbc098885f02aa 0x1fb442d82b102de) (w 0x30643587350b1a 0x15641c0834b0219 0x41e4328847199e 0xd2c086ca2b0c7d)) (q (w 0x21ac06086e71a12 0x202408387dd10ca 0x24f442d83490b0e 0x30603781130002) (w 0x221c320831718c5 0x2bbc06085db170e 0x44c42d8349020e 0x1bc39a85871012))) (q (q (w 0xb82060c001048e 0x27c67c80e50266 0x16343f680c110c6 0xac42f985a7048e) (w 0x1bc42d87350226 0x10c48e409f8002 0x1bfc1e4813704b6 0x15bc38684a3062e)) (q (w 0x275415689f50fd2 0x25ec2c388090a46 0x21bc2c687ed0b16 0x218a060c84506de) (w 0x35b40a880c1056a 0x5bc1588c65108a 0x1fb42c5874710d2 0x2194437850b0b1a)))) (q (q (q (w 0xa9c42240c1848e 0x253a083c37f03a6 0x1cec2cd82b70d5e 0x1d1c4228d6d0db2) (w 0x1bac63a862f0f9a 0x44e10182470b16 0xc5c63484af19b9 0x28a2098c29b0792)) (q (w 0x59c20a80d500d2 0x1aac2c440698a7a 0xf242ca8317056e 0x18bc3e6882316fe) (w 0x53468c415190de 0x6ac1a080d50792 0x1a4094879f02a2 0x150c4a740698406))) (q (q (w 0xa9c09886e700d2 0x142c0b78aef0226 0x24bc4358e1310ca 0x169c0608809020e) (w 0x161c3ee886910de 0x1a6123862f0f9a 0x1a44238559129d 0x27c437824710ca)) (q (w 0x1bc000893d10b6 0x91c432886f072e 0x171455140018002 0x9943ee8349032a) (w 0x18bc3e682b70b2a 0x216c2c381d50742 0x27c49e886910ca 0x29da000c06f0002)))))))) (q (q (q (q (w 0x169c68885990562 0x27d44ea859a80d3 0x185c49681a503e2 0x1fb469c87b700d2) (w 0x1f442e885d31012 0x210c03585870b1a 0x21ac2d3885f102e 0x1a6123886f0a16)) (q (w 0x1ae2ca8dcf0b3d 0x61d0800110b1 0x44ae8b0f00f9 0xac4422893c80df) (w 0x25bc257814a80fb 0x1bac518866b00fa 0x211c50d858b0702 0x44358c7708ea))) (q (q (w 0x11ec037886910b6 0x31dc0cb406f8002 0x1be037800110b6 0x4031816f015d) (w 0xd40b7817880fb 0x218201ac00100f2 0x20dc2bf8327022e 0x1fa4431849b0532)) (q (w 0x1cd403e82b10212 0x16343a387ed006a 0x17cc000886f0b16 0x15404a403590b6) (w 0x1e40c5873480f3 0x43203ec0350002 0x66c49e8d09078a 0x161c3ee886b00fa)))) (q (q (q (w 0x76a03ec001006a 0x2a6449e866b1626 0x1cd4158834900fa 0xd42c687ed00f2) (w 0xd600083a110b6 0x4031816f0195 0x2f43fb4063806a 0x1e600080631992)) (q (w 0x1d1c633815b1279 0x1f405c8a3680fb 0xc9c2c98193108e 0x162c434886f106e) (w 0x18c0378cc91436 0x1e442d80350002 0x4bc587884680f3 0x2024434808110c6))) (w 0x1bac31c87a30b0e 0x332442d80790b16 0x18e000803500c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033966778),(1,34456525915544702910005271),(2,220453289410566),(3,70730683825116388485349511),(9,517972787932028935),(10,58830448975883),(13,14698537099),(14,1761313),(15,136903090692231),(16,594282251513958583822637785120),(17,16712007737),(18,940948080690393988921551192117),(19,1013423728497270817),(20,12886147105),(21,132506923581645),(23,7627102180298314910977776543006775),(25,54710497992602620552970380),(26,129205569798199),(29,8043483040905179914295),(30,113809185431598),(31,1035951071879544953),(32,1053958324973297819),(38,1058466873409659014),(39,442414),(40,118207768846450),(41,132503030603822),(42,75264524637605816436211767),(43,11142869278674655764522),(44,16107003952),(45,465521978768795551508016021619),(47,40047760308797574811592452449227595890),(48,111225640043595007573688360),(49,136352395378743),(50,14161666199),(52,614090803558049051007772975137),(53,916146661986501892092209881143),(54,127004801294382),(55,113812407009335),(57,15054128484548384317472),(58,7120952178038953959441),(59,15033663520),(63,297140067983800868063471370289),(67,8855364976075572961327),(68,1040445319886348313),(69,826973266125254944300972040215),(70,72846451466280094962925601),(72,71032472508617733046018080),(73,11806997176650281648184),(75,648596970684858415),(76,136905372401833),(77,68010157896484033531600955),(80,4766938251050645703121184612245618),(81,9150666030035837780000),(82,581866276650408881920485548079),(83,1612416774937829446),(84,292766415063351321),(85,7261870192064704909931283600498710),(93,36573585112554983955726376),(94,15101305032),(95,581899526464474431144378654753),(97,8338914727845095194738),(98,11806780984072058822688),(99,9187564045424867795058),(100,411078048215947592297046454630857218318378),(102,1121520566727778418),(103,105565600006191),(105,8486484176286730051672),(107,66498779238543056822280332),(108,111834788953382527723003959),(109,34760528316430630261211168),(110,9187293788211378331798),(112,11476983854),(117,33853797224871843798065196),(119,544988887333396512),(121,74960485185548574801010775),(122,34760786755498545720516640),(123,118211795673235),(124,36271980955053267146465312),(125,581898015048859899945064489075),(126,544997684231807009),(127,13577312604388663763017),(128,193520556761173),(129,11806997176650281984144),(133,7505073454993165822133478768926770),(135,8265123235301346336827),(136,1116992767508570144),(140,111838699127129623132520498),(141,6287799533827022899667315317899304),(142,282269976215510471314218762272),(143,4206335084793312657414),(144,4462669910881929874801519177597066),(145,1013423728498024481),(147,120960977658003),(154,2139948428184489377798),(156,1040445321497026649),(157,127000640020519),(158,68462706006797076615730131380839219232),(161,986399381619105906),(162,13355924648407215857675),(163,1117010361842286614),(164,193520556679200),(169,871539106506366827239412334617),(171,15054128484548115882016),(172,21468381332489818152179842975330776079893338456096),(174,93696215596118192817561625),(175,11142698203465828917290),(176,100948663637102303597707278),(177,5030619483347846497848255376187507),(178,4543806986911111031668623165317153),(180,527426233476203905599208038538),(181,8486470661638013788257),(182,8670956116774759932038),(184,2454456322407063994486083683835944),(185,105563586494497),(186,66526963753037),(187,1121497468795052061),(188,16175079584),(190,72542633564303475236790304),(191,9150639029329062682679),(192,29319808725840388128186390),(198,123708950945945),(199,1121528812259442802),(200,15100780689),(203,119857236893751),(204,71032730754029767500193839),(206,9150666030035836985376),(207,1121528813870399535),(209,18943669410322057190275958781503733807),(210,222104838832168),(211,34759015656392788417978390),(212,1058470168655405131),(217,8670987639222432776239),(218,13208413748962376736809),(221,1035928528602734689),(224,747804643539490373091471999016),(225,34760196392147388622708762),(226,9187537021628080119922),(227,556765093046626544839066376178954951622696),(228,8523413684433464639535),(229,1085496717980573742),(231,11806997176647462387744),(232,16174931984),(242,15503909071),(243,463918595677175822),(244,986401031759044747),(245,11437819058456290058278),(246,93693927983656080322551830),(247,2332732137901609417499431710023690),(248,1630361895557357613),(249,5030513005691289219620038515523663),(251,8707921672960638025775),(255,4280131049598526881824),(259,1414163272303001611),(260,32038784983802034270830602),(261,777516413555760094553181634604),(264,8080218903068191186971),(267,15533194368767754649647),(268,105563586183201),(270,1080993118353580239),(271,85771571175457),(272,940939008212687616749729185818),(279,8670987648569691291695),(281,7139990078500473355283763900833824),(282,183623744012302),(283,517964540790104090),(284,544997682218278945),(286,11806425149669825126432),(287,981886979858186272),(288,1035925232282550319),(289,9187564043225844105331),(290,75264524642103917632733299),(291,704545),(295,11142342363015744405542),(298,4464630029826665177143),(299,126455045496879),(300,136905372786745),(303,117655865139232),(306,75264524655623515695136815),(311,1842034374364004401),(312,96723253133213549485056032),(313,11806208971389213605905),(316,1040455773166034990),(317,33851841631294956146851856),(318,8486470640196463542319),(319,105563317993505),(320,8855495625552529277082),(321,75264524664630714949877933),(322,71032730763038616022237231),(324,986406525693149298),(325,1751943688910684175),(327,1040451924875903126),(328,1585333595798167584),(330,136903493353586),(334,75264524660127114852950131),(335,9187523506980034576499),(336,9187564044875917172851),(337,8634112159971199967296),(342,517972784979550255),(343,284745856294081232413839851546),(347,13355929156955920621615),(349,71335294367430789385797746),(350,4766935775472798587275838187749490),(351,1117024664419827759),(354,34759827421229969580310534),(357,819754100241612915),(358,837768498751094899),(362,2877795668186798088202),(366,15053047625036465766440),(367,15101190160),(370,55315034689386229911437448),(376,517972787932479526),(377,284745856257174233466464870422),(383,767611684168065468537604784168),(387,792352958149339777467081490464),(391,47834259308566),(392,113812339654689),(406,292759817054060569),(411,1008920128266493985),(413,128657490829387),(435,121510330515570),(454,117659959230487),(456,9187564043225441599641),(459,119854888394839),(476,1441187618913452064),(477,1441187618913386528),(480,136905372786869),(483,299616248522722925113529073690),(487,436892599731879950),(495,103375480398456633684475911),(501,131955691208848),(504,1121525514999603314),(517,36574286124867380446691360),(526,108202661326179745518772275),(529,32039633624114613744893962),(530,111829881547431942942285874),(542,616566985868164850988013240472),(551,129207784546474),(555,1540279456911474758),(556,193520556769312),(557,16108069005),(560,183623744045126),(561,183623744045070),(562,8523143421719665311758),(563,32342566095827116572925966),(577,15101231249),(599,120410819158130),(601,117112149532786),(606,136354475474976),(612,28110587807869520008265734),(632,1558296054712582170),(634,66196436950019579557707790),(635,1540278906820018198),(638,136905574121529),(658,136901345615986),(659,1558296054712647754),(660,1558296054712647706),(661,193520556802080),(663,105565599793213),(665,128657693171867),(674,1747449987975569480),(675,6369444173129812637842476311650351),(677,15637291056),(681,1837521980522823709),(683,31133049944360137064308750),(686,1116998272919207993),(688,193520556802136),(695,66528171720760),(696,120410952876146),(697,30790016974870),(699,63778184716348),(700,100949106403997718168330257),(701,6937411062853300212682059015684175),(702,12618554794363924963398),(704,109411956121219791879364655),(707,413),(708,66528238829624),(709,432),(710,420),(711,109412029935226482185691215),(719,129208120270962),(721,15436898419),(722,15705333875),(752,123158188490785),(762,517973337956999210),(763,123709756219537),(768,1049465171444646094),(786,33853944816841031007174696),(791,416),(796,428),(798,202317723697200),(812,9187564043225575850098),(813,424),(814,9187537010630480781426),(819,1053962173397303378),(820,35063091961364546388115530),(823,13872496542212319518776),(829,4132543599405718667321),(830,136905641074802),(831,6368939076971017257972522568499240),(832,1058470167649075334),(833,11806425149670160793647),(840,83572547919905),(842,1693419988130267224),(843,1693419988130267192),(844,1693419988130136120),(856,208914994790492),(857,208914994790460),(859,208914457788476),(860,100957481266341228218777670),(866,544997684231733304),(868,864757652599996448),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,118211795402866),(882,3449143),(884,6510313504),(885,3547451),(890,1085493969134739570),(896,155582103371782),(897,3318043),(900,158882920235048),(901,216057524879400),(904,213310893555784),(905,846853145309220565352855535686),(911,164380478373928),(912,32038452888361113923944458),(915,132506251026447),(917,6368825186185023938097789209231366),(918,463901001343385614),(922,15772475506),(924,123708481151121),(926,3383607),(931,3547447),(935,3383611),(936,3416379),(940,123158188458017),(941,1441187618846343216),(944,15101190256),(945,486438792501616669),(947,3547457),(951,3318099),(953,224306009833544),(956,19109802627395240610011181250073182240),(958,53332421574688),(963,3481935),(964,3514703),(967,11585046203638290464813),(968,35738087718944),(969,3449175),(970,3514711),(974,297137346941367964621597106216),(975,481918149437284378),(976,616566985867583820107105132576),(977,3514715),(984,481941791085092943),(989,826975986097646090377973268550),(994,132506251927705),(997,7890704121567751854611087714009160),(998,3416427),(999,6510280736),(1000,3481963),(1001,35738087735338),(1004,33853944816845430664527916),(1009,105565331071033),(1011,114859759901043834822811680),(1012,1666398390298755122),(1013,109411771653782901061181479),(1014,3449203),(1016,203965917265952),(1018,36272091640008665385730100),(1022,63779392733266),(1023,3449191),(1026,11806208973589243494429),(1027,59379802447931),(1030,292764765259038737),(1032,63145794518835847095676069033602940976),(1034,66528171753532),(1035,508960090381549647),(1036,3383667),(1037,32989308665882),(1039,7584178224),(1044,66526963761184),(1046,66526963793952),(1057,3473521),(1058,481918149437308975),(1060,9187577556224219463794),(1061,508942495980576800),(1062,35738154827808),(1064,136349642924089),(1066,517972787932512298),(1078,1121525515335147634),(1080,1504255607157899334),(1085,132506251894929),(1086,8892344059007748743201),(1089,1441257446357532720),(1091,83568722632727),(1093,26391433527334),(1100,12766200854575686836250),(1101,463901001410535438),(1108,32989308600346),(1112,4464621008333423632416),(1114,508942496047685664),(1116,517946946456313882),(1118,136352328237113),(1121,13873068562588793446456),(1123,66527433523256),(1125,36574249231379233027620896),(1127,120410953269362),(1128,113813011112078),(1130,3383655),(1134,136349643186265),(1135,3449209),(1136,463919145969901590),(1142,16108044397),(1144,132506252435616),(1149,3481959),(1151,1121531011081502901),(1152,120410953375858),(1155,1121528813870276723),(1157,1504313882482171974),(1158,14228775057),(1159,11142297321521979711530),(1160,1121528812528042168),(1161,11806425149669892284448),(1162,9187428909396083916950),(1167,11142671148878353784846),(1170,34456378341592113233592338),(1171,11437526296992653131814),(1172,168776242905094),(1177,1085493968262193286),(1181,1080992018707628235),(1185,3514721),(1188,9187564043226314449110),(1189,9187564045425672847533),(1191,66526963794007),(1193,4464621023177971605563),(1196,707150362641645626),(1200,6789217058629136621704),(1201,3481903),(1204,36574249190831991028121632),(1205,34759015656393339046199318),(1207,777500097263769101223275757627),(1208,26297162157928486757777430),(1212,194069104476174),(1213,3547439),(1214,1612415117013073958),(1215,3416445),(1216,136905372541043),(1221,3416411),(1222,1414190210337841178),(1223,960732746783178471124440047654),(1224,13893181585),(1225,9187577553474702426318),(1227,128650578813027),(1228,136905372278937),(1229,508942495779250208),(1231,35737886392352),(1232,3481969),(1233,7584153648),(1234,123159933321309),(1237,3383659),(1239,11142887295272188502030),(1241,11142887365091176865806),(1242,1085496168627437740),(1244,4280058992004488953888),(1245,67707483715237151939543073),(1247,12765664863547799822362),(1249,103367400792108542871592982),(1255,1918659564040838266886),(1256,32340684347767820887670790),(1258,16643956851),(1259,3416435),(1260,292764765258981393),(1263,13208332681418425950255),(1264,8486488680436583743688),(1265,1044962122311319758),(1268,129207784136843),(1271,129207784038539),(1275,79170139185167),(1281,35738154893344),(1282,132506251952285),(1285,1080969473349263407),(1286,1711429987989159996),(1288,7464521016093097152098626695921711),(1290,136904768651379),(1291,1657386792460492847),(1299,16712007797),(1300,58830449360938),(1302,16710967353),(1303,1121530463741853896),(1304,63779258589244),(1305,1914056233065988110),(1306,1085496716369961130),(1307,16175079636),(1308,15101173920),(1314,8670956116774760177821),(1317,1837521980254511180),(1318,53332421525578),(1320,1441187618644819997),(1322,1630365194696540234),(1324,9187293788211378331784),(1334,3408064),(1336,1116998272918356000),(1352,1121523315976364201),(1354,1121498023584923801),(1356,136905574195431),(1359,8634112159971267207218),(1360,202326246490160),(1362,1058466323049701515),(1364,9003002017000365203609),(1365,1657456619972001840),(1368,224854490456104),(1369,12322888965331752706122),(1370,15772262570),(1372,3506368),(1374,1499182),(1379,8670987648570161209459),(1380,15034171485),(1382,67706930240855147390500897),(1384,1121528813869736050),(1389,113813212414094),(1390,1080993118353596618),(1405,75264524642109967228846195),(1407,105563586428961),(1409,1085496717980688557),(1410,931039717331005828323848421448),(1412,1441187618846343200),(1413,11806425149670160719904),(1416,1121528813870358643),(1424,15034171424),(1426,1085496717980950733),(1428,7084391982655930638369),(1431,198465338834984),(1433,67707963330606158870315041),(1434,11806461178467112640544),(1437,1058466873409495179),(1439,109412029908202684592807978),(1441,131954281414705),(1444,508942496047562769),(1445,118207768879242),(1446,12618036865563303231567),(1448,11806461204855794393129),(1449,8080637785666051260531),(1454,981902930159935603),(1455,1666466566462398514),(1457,121510733349021),(1460,123158188392481),(1467,1121523315976560841),(1468,7342531893376476957884493351698472),(1469,11806208973588639514641),(1470,136904768725107),(1472,11437373171306787553299),(1474,1121498024121827481),(1476,120410952753266),(1477,1441187618846277664),(1481,1121528813870227632),(1482,3947895998188907528239),(1483,66526963752992),(1484,1711434386572542012),(1486,9187239745015581425809),(1488,129758144053347),(1490,12618090910408166268950),(1491,1017933924591100018),(1492,6125438744705404038538038238920710),(1493,136905573720217),(1494,91277847448039477437923375),(1495,1121530459177943193),(1501,136901614207129),(1502,986399382491603098),(1503,1666395090622799925),(1505,34760565381070958293868591),(1506,1441218405574549536),(1513,1121520566325100658),(1515,16174973135),(1520,1666430276136091730),(1522,1044962121035997319),(1523,1080993118353334442),(1526,136904701190297),(1531,111834272426527470155358258),(1540,108203104088588605979025455),(1546,856683826994317094600625569815),(1551,1058466322848104590),(1552,1747432393037717551),(1553,123709890822301),(1554,1819489987075645487),(1556,120960977551507),(1557,136354474950688),(1560,1121528813870391410),(1561,940945655496914586780666634288),(1563,1531950),(1565,292766964819165209),(1567,6789122481387425939603),(1569,1360178899908419598),(1570,124258908258418),(1575,1612398074918617126),(1579,1058470171944542378),(1583,7261682063566002567025611843829807),(1586,4243233054552609906714),(1587,11437499272096421175334),(1593,1121528813870399654),(1594,1414162722278776874),(1597,13208990287238907355206),(1598,113259361722383),(1600,8670960626971792859293),(1601,6510305312),(1602,14630527069),(1603,64328745885728),(1608,164378196393990),(1609,7584186416),(1610,136343804387383),(1612,8523413693231168536710),(1613,1116998272918454304),(1622,11806461178467179749408),(1626,106113677393936),(1627,130304208887976),(1630,1058466873409249419),(1640,1121528814205984944),(1641,11437229051170372370439),(1645,1657386792527601711),(1646,16174973073),(1647,990912328639144093),(1649,522480784801194034),(1652,1080993118353195178),(1654,35738154893360),(1658,126451555590243),(1661,62129588371516),(1662,10994750418568285085706),(1665,16711753912),(1666,118209782145048),(1670,126457662332999),(1672,15503081578),(1673,7626485627525553365355790273511464),(1686,1819518574713471015),(1687,16711614581),(1689,13355951674954057474095),(1691,1504258906229694478),(1694,747805852612901954708832616486),(1695,12987052816778052313120),(1696,12081004585),(1697,4464639043075850993704),(1699,1842038771873669164),(1700,1414224295198384181),(1701,16174424142),(1703,6125540256393235927987932551790632),(1708,1085496717511073962),(1710,123705796829329),(1712,3579087224650907090984),(1715,136905372786805),(1718,11437526291494759424041),(1725,29319882544347378251866159),(1727,100615582834826),(1728,7416419864085382987921),(1729,2877773149089082458118),(1730,1121523314298642585),(1732,7261399777570449922909246547361830),(1734,123709823328401),(1736,96718529974000387191210001),(1738,1711431636585504828),(1739,108202661326189092844003375),(1740,136902688047273),(1741,1121528813870096557),(1743,136905573703833),(1748,136905372786872),(1749,3579087224651779645480),(1752,1121528812595151032),(1756,8892389092256384262289),(1758,26297014516404308202872842),(1764,113643491624268673533354039),(1765,1080992567254687822),(1766,7859141725703172726934),(1767,111829881506892948957519927),(1769,1053962166686457949),(1785,127558852329543),(1807,123705595469969),(1812,11142698173774585741350),(1815,1058466873409659027),(1818,8671005660219421368459),(1819,986399382491603083),(1823,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c6ae8075104d 0x26c431833b0ec6 0x1e6476886b10d2 0x21ac03c80751969) (w 0x160c42d886910be 0x1be000803500de 0x1bc02a82a11861 0x21640318001006a)) (q (w 0x11cc15e40018742 0xddc07e8a02806b 0x156000885d10b6 0x18e1bb825510c5) (w 0x442e811110b5 0x1d623f8b6880df 0x1e6435800100de 0x2d342c484cb03e5))) (q (q (w 0x280c3ca82470a16 0x15403c885f0c72 0x219c42e88bd06ee 0xbd442d886510de) (w 0xddc50140558002 0xe1412e8cec80f3 0x1be17a806e80fb 0x1fec13a80611185)) (q (w 0x161c676850f1342 0x219c2e386c51086 0x1a42030c85d06ee 0xbc10c848d0f8a) (w 0x162c4eb87fb0e8e 0x1844358a6d0b0e 0xbd445e885d10ce 0x216c02a806f048e)))) (q (q (q (w 0x1802017c86f0002 0x18635286a116be 0x6b2040c00110b9 0x33a04ac0dd173a) (w 0x27e17a809b8002 0x226c48780450411 0x2c464840af9126 0x1140088227041a)) (q (w 0x243c63382fd0602 0x1a0c05cc1b91136 0xc6405740c184d6 0x5f413588b5047a) (w 0x1d740008889112e 0x2be2c5897b0b0e 0x216c2f980db0101 0x204425886a8197))) (q (q (w 0x17cc06580af01ab 0x201c0fc81a8815f 0x219456487d3149a 0x91c431849f10ba) (w 0x150c59940fd8562 0x2f9c30a845b100e 0x22e40fc81290c16 0xac442e83770fa6)) (q (w 0x2bc2d1800110b6 0x1ee42518118820f 0x42637086d90da2 0x158c2af848315fd) (w 0x4360b780010b26 0x24c335840f09f9 0x218c6718593017a 0x161c3ae80011aba))))) (q (q (q (q (w 0x434049c3770076 0xbc083885b0562 0x2f6123816f0102 0x2e0407382070da1) (w 0x2ba083c98f0606 0x313c04840af817a 0xbdc4338865039e 0x2c240ef83190cfe)) (q (w 0x8742ca83770f22 0x1bac2c3875d0be6 0x2c842c687ff0b16 0x24642d80810002) (w 0x1ba4119807310c1 0x21ac432885f04de 0x1d743c88b090632 0x24459085870f52))) (q (q (w 0x1ce42d8081015e 0x1cc048c0d510b5 0x73c2fb883680e7 0x217405ec3770152) (w 0x161c3ae80730002 0x387c41b40d590b6 0x65c1bb80a9039e 0x1d7442d80d510ba)) (q (w 0x1ce03980010b0e 0xd206acc83113d 0x740008b69007a 0x19ac4c88a2e806b) (w 0x2041bb88650aee 0x442d8b6910c6 0x2bc0398035005e 0x201c30f87ba806b)))) (q (q (q (w 0x4042bd85850a12 0xf612383dd10d6 0x2192088cc7b1091 0x17cc291885d007a) (w 0x1e543c485870f52 0xf642f88670c72 0x14243078d490fe9 0x40420a84170c2a)) (q (w 0x15dc5598807102e 0x1ea4123886b190a 0x1e242c586eb0b0e 0x217443283770c72) (w 0x216c42f803d10c6 0x2bc345800110ce 0xd601a802f00e6 0x11b4047847902d9))) (q (q (w 0x10c42ca85b507ae 0x7b4110403d845e 0x226c0fc820105aa 0x21ac642826b049e) (w 0x6e45c08b69013a 0x21941bb8863048e 0x29442f803d10ba 0x219c42d8b690372)) (q (w 0x91c05780010432 0x25ec2c3880900e6 0x18e43d1858b0e8e 0xd601a858d0ffe) (w 0x164c61181031a05 0x5bc00082191aba 0x1cc05785870eba 0x36a01ac02f006a)))))) (q (q (q (q (q (w 0x8bc590403d8be6 0x168c040885b007a 0x1d742a487e6807b 0x63a039c5871012) (w 0x1d740408b09062e 0xf401780350b0e 0x1d3c3c7403d90b6 0x142421140a58fb2)) (q (w 0x40e14a8db0815f 0xd400080750079 0xf5201ec03508f6 0x1182089c98113c2) (w 0x1f4c0fc8613082a 0xac431c878910ba 0x219c42d885f07ba 0xf400080cb048e))) (q (q (w 0x38c4b541178b46 0x14414440e38642 0x2e14081405180be 0x17e1f881cb164a) (w 0x19fc4338d0d0839 0x1e44584831f0632 0x218402f859506ee 0x161c3ae85f300a2)) (q (w 0x16343ff858b0dd6 0xd4040803d10b6 0x20da028c117005e 0x20442d80510152) (w 0x17e039886280a3 0x144040885b10ca 0x1c0409b4051805e 0x206c10380e501ce)))) (q (q (q (w 0x4662c586eb0ae6 0x4be1f881cb0359 0x191c08186291529 0x16542d785c5090a) (w 0x2194029808d025e 0x217c1ee858d0ffe 0x91c4338b690eb2 0xd4000811700a2)) (q (w 0x14604f803d005e 0x19f425783671551 0x23604f80ca80a7 0x27e59289111889) (w 0x27c2ca8d0d12f9 0xc6433f82a705ee 0x1e4458481df062e 0x161c3ae85f306ee))) (q (q (w 0x16343ff858b0dd6 0x20442d86f510c2 0xd401e8051011a 0x1f1441b402f805e) (w 0x20401780a9032e 0x33c01a885b00a2 0xea017c2f50002 0x5bc478885b0a5e)) (q (w 0x401a8051005e 0x144017816f140a 0x281410c403b806a 0xbc0b7803b007b) (w 0xbe000803500a2 0x21ac42d80f510b9 0x46a01ac0010be6 0x319c1b9837103b2))))) (q (q (q (q (w 0x162c3a38a03133e 0xdcc103403b8562 0x6fc38c86d50e16 0x3942e9867103d6) (w 0x16243a8874701ce 0x29b42c58573118e 0x38ba028c2b10002 0x18c437409f817e)) (q (w 0x275c27287e880c7 0x91c536857300a2 0x442e82f50fc6 0x21bc435885b0562) (w 0x14601a802f0b4e 0x237440c85430215 0xddc4b4875d1372 0x1f8c4ea8063166a))) (q (q (w 0xac442e82f510de 0x142c4b4406390ca 0x2fc0318860817f 0x217417a886f0fc6) (w 0x142c2b7406390ca 0x21940318247017f 0x18e17a886f0fc6 0x133428e84470149)) (q (w 0x25a40ff89b90eba 0x20dc4ea8b3506ee 0x21bc31a85f30f8a 0x68410540a58562) (w 0x1b7438d872305fe 0x1cf43a78927002e 0xf1c3ae812d0256 0x211c1ba880505e6)))) (q (q (q (w 0x21bc2d385f3014a 0x123434840178562 0x2943e2887c814b 0x21740318017014b) (w 0xbd443787e310b6 0x5e0288001005e 0x1d6a028c43116a5 0x1d9c3a386eb0a8e)) (q (w 0x39c669406386ee 0x42e031858a81eb 0x417a8081117a 0xbc39a885b002e) (w 0x2224035889e802f 0x16f208bc02f0002 0x7dc30480e11276 0xbc10e8ce90c66))) (q (q (w 0x90c093868081c3 0x16ec57d802d1622 0x3842ed8c73053a 0x32016c02f002e) (w 0x30a44f4819904f2 0x10ac563828115ba 0xb6017802d164a 0x194c3358bed175d)) (q (w 0x216c06582b10eb2 0xbc01685950002 0x33c00b858d0fda 0x218a016c2f50002) (w 0x2242035c0fd00d6 0x35445040cb847e 0x32c2f9800101b6 0x1ac12340cb805a))))))) (q (q (q (q (q (q (w 0xbc000858d0fda 0x32c42d802d00d7 0x1ae035885a8197 0x32e01680cb0122) (w 0x33e6d48bed1529 0x21744328ac90f41 0x32c00b802d0002 0xe4450a402d805e)) (q (w 0x15243d040d58bb6 0xb6016885a81c3 0x401680d50eb1 0xb600b802f0196) (w 0x32e2c3875d04e1 0x1ecc18b8767060d 0x223c2a4852b1b52 0xa7400088891122))) (q (q (w 0x252c118823b0c52 0xb401780170042 0x45c2a487f081ab 0x3f600088a1113e) (w 0x38441f80d71349 0x373c45b40d78f42 0x1d74094881901ae 0xddc0718b8b055e)) (q (w 0x2c442ca80d501fa 0xa0c12d823b10c2 0x252c6cd81e517ae 0xbd4010829d0c52) (w 0x86016802f002e 0x1dfc3b984030d71 0x252c149829e81ab 0x5c01080350bb6)))) (q (q (q (w 0x32010c02d005e 0xc7c3904035813e 0x206c08c80490632 0x91c2f983770fa6) (w 0x422024c17b0a46 0xc6418f80f5040e 0x1d1c37587ed0762 0x1242c5858d0216)) (q (w 0x219415882470be6 0x88c2d3808110b6 0xb60178021005a 0x86016806b0041) (w 0x37ca016c1230621 0x4ec11a4049835e 0x5bc049406b84a6 0x216c08680810562))) (q (q (w 0x23412380170042 0x176c5be85928127 0x2340b7809301af 0x5e01780170042) (w 0x1cd2010c4b317a5 0xf5200bc02f002e 0x2e0058021050a 0x19d40f880ff1ac1)) (q (w 0x265c54f88ed0dd2 0x36c11e886710ca 0x1f743ae886b10ba 0xac431787cd0b0e) (w 0x8600b800110b6 0xddc40f83b50231 0x165c6e7885d10d6 0x91c158858d0fda))))) (q (q (q (q (w 0x219c42d85e1029e 0x5c000802110d2 0xbe00b88688043 0x21742c3875d0179) (w 0x23642d80210002 0x19ac4308b5d145d 0x28a049c653084a 0x28e17a800108fa)) (q (w 0x165c051809310c5 0x16343f68867005e 0x216c158808d0042 0x1fb41588bf6805f) (w 0x163c45240938b1a 0x228c453889d113e 0x19ac4c989d48147 0x24c32b86530936))) (q (q (w 0xac42c687ed19ea 0x23401780a301b6 0x5c000862f0f9a 0x4016402f90b6) (w 0x6f42e484c8811b 0x16bc45c8a0d0832 0x5141bb8a5505e2 0x165c32b885f1a1a)) (q (w 0x1f343ff85871012 0x1fb415882470c5e 0x21a4433886b0b1a 0x216c010808d10ba) (w 0x860008017005e 0x317c5d68637056d 0x228c45388a50546 0x25ec000888905ea)))) (q (q (q (w 0x1f342c687ff0b16 0xbe01080170c5e 0x1f7444a8a17112d 0xbc01080170b0e) (w 0x5c42588c8811b 0x24e046802f0042 0x28e15882030fa5 0xddc0dc8107048d)) (q (w 0x28c462809300c6 0x84017808d0562 0x162c4bd87470dd6 0x445e4021802e) (w 0xbe2d3803b05ea 0xddc30b8d2f0d65 0x36c2c3880910d6 0xbc2d3803b062e))) (q (q (w 0x86010885b0102 0xed408c8523021d 0x17840a78247103e 0x20443582b106ee) (w 0x216c00b800110d2 0x150c2c9402f8042 0x21ac031c377141a 0x216c017808110d2)) (q (w 0x161c404802102de 0xbe0488021802e 0xdcc07281b1139d 0x10c0d3824f06e2) (w 0x26bc1018c65108a 0xac407a897b10d2 0x91c00b858b0e8e 0x20442d886b04d6)))))) (q (q (q (q (q (w 0x324a010c02f0042 0x9ac40f402f84d6 0x219407988668087 0x2432046c86b048e) (w 0xbd40464093852a 0x25ba046c00100de 0xddc0b2890d095e 0x162c375810f16d2)) (q (w 0x91c28586990cd6 0x32542c387fb10d2 0x4037808110de 0x21ac00b802110b6) (w 0x1a443240a390ca 0x1bc42d808d0146 0x15942578aa880d3 0x71a046c90d0cfa))) (q (q (w 0x1f3c52585090a0e 0x3546e540a390c2 0x210441987cf011a 0x15242aa8dd310a6) (w 0x9bc07c85590aa2 0x1a2c3748b4900fe 0xddc31c87890f22 0xddc501831910d6)) (q (w 0x204054802100d2 0x236432801710b6 0xed403f82a90231 0x185c67d8549103e) (w 0x21ac123837702f6 0x1a4345886510d2 0x20400b802110b6 0x6dc1804069811a)))) (q (q (q (w 0x23664a807880ff 0x8443580f910d1 0x1a2c00b808110b6 0x18c434402180de) (w 0x29b44bf886b10ba 0x5bc034885b0002 0x1fa010c0170042 0x2cbc2ec406381ce)) (q (w 0x7f412e890e80d3 0x2a605b813680ff 0x195a05bc01702fd 0x265c03981770152) (w 0x694381886510ce 0x1f4c45c8207044a 0xc6418f83770f22 0x1bac42e8079062e))) (q (q (w 0x16343f682b10b16 0x2dc00b800110b6 0x34b438181368153 0xddc08c82f11172) (w 0x2174251814507ba 0x7c4329865710be 0x165c212814f08fe 0x443385e116d2)) (q (w 0x2a443482470042 0x18bc3e6858d0fda 0x2a642d82b1002e 0x2a7a05bc01701b1) (w 0x2dc03c83171a5e 0x216c15880810002 0x1e600b858d0fda 0x5bc05481790041))))) (q (q (q (q (w 0x98c001407980f2 0x267c17e83010706 0x1d1c2c3875d0772 0x110405140038b16) (w 0xc7c43181030186 0x2c2403983170632 0x234345886510d2 0x1e42d082f50102)) (q (w 0x5c2c388090eba 0x28da051c02110b6 0x2345848317052a 0x1d7403c80a30102) (w 0x236010885b0b0e 0x28e5b480cd19b9 0x217c05187b110c5 0x16845b4886708fe))) (q (q (w 0x840008869048e 0x154046801700f2 0x1e4000803c80ab 0x8402a808d02de) (w 0x1560668bd6807b 0x19e413d82231369 0x142c2e281e10d32 0x1fec31a81831b92)) (q (w 0x1e612d82470b0e 0x220c03c80a510c9 0x417a88bd10de 0x5c01085870eba) (w 0x222a03cc08100de 0xc940d888c703c2 0x1dbc2028712811b 0x28e12e8c2501d6)))) (q (q (q (w 0x1caa052cab105b9 0x1ee42cd801500c6 0x974131879f0dc2 0x42c5ca837718ea) (w 0x169c191885b0406 0x162c3758747007a 0x21a40408079048e 0x56437806f002e)) (q (w 0x278a031cad116d1 0x2e4c147853908d2 0x37c4838b1112b2 0x267c180852f04b6) (w 0x16ec04080011406 0x6bc2c587470bb6 0x8400b85a518e6 0x9642918015007a))) (q (q (w 0x31cc0368891047e 0x5401080170b4a 0x96401d406d807a 0x8404085a700da) (w 0x2bea01dc015007a 0x169401d801d00ea 0x5401e80170002 0x9cc6d5403b8042)) (q (w 0x20ac30a86b10a12 0x2b44668866b10c2 0x267c12d8a990cb2 0xf401087cf1406) (w 0x20243ae8081002a 0x5444882590b0e 0x1b601d8021007a 0x161c3ae8b090101)))))))) (q (q (q (q (q (q (q (w 0x8400a825900da 0x401d8063007a 0x26c00a8021007a 0x454122403b85ea) (w 0x36a451b83c1087a 0x169458885931292 0xec00a82f50002 0x30c40108017007a)) (q (w 0xec010803d002a 0x216200bc04f002b 0x6344234021802a 0x260407b83d48077) (w 0x13e25484fa807b 0xafa01fc337007d 0x209a031c0170002 0x1f14428880d0322))) (q (q (w 0xb7a036c00110ba 0x211c1ba83bb04d2 0x217442d801700da 0x1b600085870eba) (w 0x2164437816b04bd 0x18c0368865002a 0x21bc23d803e80df 0x54037885900c6)) (q (w 0x194c34789a2807f 0x1b841a987b90b32 0xcbc4bd87ed1a9e 0x162c2c6837106e6) (w 0x1be13588b51336 0x232c43185430099 0x219409c83770efa 0x21bc42d885d0e6a)))) (q (q (q (w 0x1d82026c001007e 0x21742f9873500de 0xfc2d3886f10b6 0x1e60008015002e) (w 0x232c2ee81591909 0x13409c8be506ee 0x1bc435807910ca 0x169c00b85f30e6a)) (q (w 0x217442d886f007e 0x136000801510b2 0x266c4bd83710191 0x21ac135858b116a) (w 0x1be43482030b4e 0x21bc01f81391051 0x1e4036886480f3 0xfc00b804d00de))) (q (q (w 0x442e885b002a 0x218c3e58710809b 0x5b426284470ba2 0x243466d894f1346) (w 0x1e54135845d08f2 0x4e42c387dd0c72 0x178419b8b6910ca 0x1cd4123886f0b4e)) (q (w 0x13400b885d007e 0x1b6000801510b2 0x1acc40a854d1a25 0x27541bb802516a2) (w 0x2024036816310c6 0x21bc2c3875d0ff6 0x5442c885d10b6 0xfc39a804d048e))))) (q (q (q (q (w 0x1d4026403f8002 0x401f886b009b 0xfe01f886b08f6 0x28c2036c54b0b79) (w 0x2aac44183770d1e 0x216c437886b04d6 0x161c3ee875d10ba 0x400b803f10d2)) (q (w 0x11ec000804d007f 0x24400b403f807e 0x3b46e6890c809b 0x5bc00f8e35001a) (w 0xcfc5b485e1003a 0x6c01a406f8eb2 0xfc01085e1003e 0x14242b040358002))) (q (q (w 0x11144a181330846 0x201c31c82370ce6 0x21946428577149a 0x117424f808106ee) (w 0x218c42d82470be6 0x3203cc04d006a 0x2a445bb800b0142 0x1bc01a80790b3e)) (q (w 0x8400f80170002 0x2e026801d007e 0x2c01ac0270101 0x2da2005c001009a) (w 0x1343ac833f0126 0x1be0008021007e 0x219c42a84150da5 0x21a41018021003e)))) (q (q (q (w 0x25ec4d9807b10b6 0xfc026801d0b16 0x2174435826b0016 0x6bc03680170002) (w 0x21ac13585a51116 0x21a4101800110ba 0x1bc42d80170016 0x4026885d004e)) (q (w 0x25c01e86d28017 0x9e00f847f08e2 0x105442a8b7b1061 0x7c23f800d004e) (w 0x31c01f401f8406 0x168402a40278016 0x15648a84fe807b 0xfc2d1822f00bd))) (q (q (w 0x2194000885d10b6 0x9c02f406d802e 0x217442d803f00da 0x7a013c8650002) (w 0x17c2c3875d0036 0x217401f800b0042 0x9c43488650002 0x17a00fc85b002e)) (q (w 0x2c013801f007a 0x442e885b007e 0x32c42e401f90ca 0xfc000885b003e) (w 0xddc08e401f8016 0x2c23d801e8043 0x2c0008074803f 0x400f8035003e)))))) (q (q (q (q (q (w 0x7e0d7888a8017 0x9e12980490469 0x9ac4cd8a2d1345 0xf62448738806b) (w 0xf5c2dd859502e1 0x20c04282c508ae 0x111c2e285d3004e 0x5c1358cdb1346)) (q (w 0x1f744b187870f2a 0x196c31c8239129e 0x217442d87350b0e 0x142c005885f0002) (w 0xfe026824710ca 0x353c195837119d9 0x80c4d186190ba6 0x258c00b826b19b6))) (q (q (w 0xfc434865b1342 0x217442d886f002a 0xfe03185a70002 0x156c0c386210e11) (w 0x9440883311866 0x220c1bb895316a2 0x1fec404801704d6 0x161c11c875d0fba)) (q (w 0x217442d804d10de 0xfc2c1809d0002 0x11944b18c42804b 0x18c00b8c7d0cb6) (w 0x442f80251686 0x2b32012c86b0016 0x150201fc2570482 0xc3c431849b086e)))) (q (q (q (w 0x18e43ca83dd1386 0xb8c0194049848e 0x12406f8315059a 0x5bc4f489ef007e) (w 0x219c2f0800b10be 0x5442c8759067e 0xce000800d0b46 0x218c20a813f16a5)) (q (w 0x21a41018b3f10aa 0x7400680670066 0x216c2f0800b10be 0x4433865b0fa2) (w 0x3c401881248067 0xcfc0b78033007f 0x13442c80010eb2 0x1a92019c025002a))) (q (q (w 0x38fc6c080370bda 0x178401980ed01a2 0x21640008759067e 0x5c0128015009a) (w 0xde55988648067 0x21a4306861519b5 0x16d40fc82030b2a 0x217c1ee885b1c52)) (q (w 0x12612380010016 0xa9c3e9824d1a6d 0x311202fc65b0f0e 0xc3c24d86a5014e) (w 0x23ec1ee831501be 0x17c12340638cb6 0x105402481af00c6 0x5c0198081006e))))) (q (q (q (q (w 0x26844b1878711f6 0x216c433833f0cb6 0x91c000885f0eb2 0x9400a804d10b2) (w 0x136424140338016 0x35740b98bab1b1a 0x5bc0008033006f 0x540268859004a)) (q (w 0x340c51c83d48067 0x2da413f833f07d6 0x940b7800b0002 0x12600a804d10b2) (w 0x326418a859517c1 0x38a40fc8ab480bf 0x218c24f805f035e 0x5bc6e683d503d2))) (q (q (w 0x258c00b833f003a 0x91c2c687ed0cb6 0x5442c8d850016 0x1d64012886b0066) (w 0x124000804d0bc2 0x1704135854a80bf 0x3402f83130102 0x21646c283fb002e)) (q (w 0x944358033002a 0x2c00087590092 0x30fa02fc04d003a 0x17840b7805f01da) (w 0x9400a8859067e 0x17e02680010eb2 0xc418a82e50599 0x5bc00481cd01e2)))) (q (q (q (w 0x170a004c01510b2 0x21a42d2820302be 0x361400483fb00be 0xcc00e865b12c6) (w 0x2c42d85e10092 0x43ac833f10d6 0x9400a804d10b2 0x854090405f802e)) (q (w 0x2a4465b81ad0576 0x7142cf886d089e 0x5442c816f0016 0x17042e28a1080c7) (w 0x25ec3ee8e29035e 0x21a410187d51356 0x32033c00110b6 0x16544318ba703d2))) (q (q (w 0xfec0338d330b02 0x217c00a8859003a 0x21a442d85e10016 0x18c01f804d0002) (w 0x361414a83d500e2 0x178419f801700be 0x5442c816f0eb2 0x134012886b0066)) (q (w 0x12401b80490002 0x2164012816f0002 0x2e62012c015009a 0x1e445e283771af6) (w 0x216455e885d10b6 0x1d74536897f002a 0x18e44a18d3f0b0e 0x21bc01287c510ca))))))) (q (q (q (q (q (q (w 0xce005800110be 0x33745cb86e310c1 0x6ec0788033004a 0x21bc01287c510ca) (w 0x8201bc01510b2 0x442e885b002a 0xcc6888abd0406 0x5442c803710b6)) (q (w 0x12f424680248067 0xdcc05d40338066 0x2134615832b065e 0x9a4437880d079e) (w 0x209c63e885f10ca 0x442e885b0016 0x1f14428880c806f 0x21740128017006e))) (q (q (w 0xce0008033104e 0x219469f85531059 0x97441386e110f6 0x250c195832f04d2) (w 0x9455c8a03109a 0x216c42e837510de 0x2144005800110be 0xcc42383751406)) (q (w 0x400b885b10ba 0xecc02588a88067 0x804041825103ce 0x2cc07486f9000a) (w 0x23843ca897b169a 0x540008ab90b16 0x6ec285800f048e 0x5442c886f10ca)))) (q (q (q (w 0x2c42f885d10b6 0x219c00b8033048e 0x87a002c1050002 0x1401bc7c510f6) (w 0xcc000885d004a 0x1d64246827e800b 0xcc0128005007f 0x2fc43740058002)) (q (w 0x80c00f8c988093 0x7400588690b4a 0x7dc2ca8210803f 0x189430a8223131a) (w 0x20540ba86b31592 0x2400f85f313aa 0xc5c1da832b065e 0x216c43786350092))) (q (q (w 0x161c404824710ba 0x21942f0858b0dd6 0x26012800116d2 0x217400483b1017d) (w 0x4437824710ca 0x97413189248013 0x1e7c0d182d7016a 0x774445401f908a)) (q (w 0xdcc1b883b31a9e 0x25ec2c488c7003e 0x1b7200fc2030b16 0x20c042871b016a) (w 0x247c0e088450f3e 0x7c1da83b1065e 0x142c0048d110406 0x216c437801510ca))))) (q (q (q (q (w 0x25ec2d3824710ba 0x2c000885f0b16 0x442e8025006e 0xfc00280170066) (w 0x1601280010066 0xcfc04c827d00a9 0x54a004c8371a0a 0x1d743c88b0904ba)) (q (w 0x2ae42c3832d1286 0x24000885d10b6 0x1400a8859002e 0x209a004c865004a) (w 0x161c3ae8b7b091a 0x442e885b004a 0x2600b8009003f 0xf5465e8d7f1b99))) (q (q (w 0x2b1c3f389810a86 0x7ba019cb09062e 0x2114178803f828a 0xcc4348997055a) (w 0x5dc41b88470312 0x974131831702a6 0xddc3c88b0910c6 0x216c01285a300e6)) (q (w 0x1d7400a885910ba 0x1f342c388090f52 0x15e4413800114da 0x196c3c38d0d002e) (w 0x219c005885f000a 0x16ca019c00910c2 0x52412485070cf6 0x1e4401087cf1612)))) (q (q (q (w 0x18d400a80170066 0x219c42e885b004a 0x1ea43ae88611a1a 0x196c47d80010b0e) (w 0x2192004c00b0012 0x2600b8009003e 0x1400480cb0049 0x26000885d10b6)) (q (w 0x140d989811c6d 0x37341ea401f804a 0x7c21b89811afe 0x5c2d1816f164a) (w 0x5442c8759067e 0x1400080090bc2 0x34bc6ca401f804a 0x21942c3880910c6))) (q (q (w 0x5442c8759067e 0x442e885b06ee 0x7c401f88448043 0x21a44cb82f1055a) (w 0x216c1bb8021003e 0x3434433885f10ba 0x40058a6d0f9a 0x5c0028009048e)) (q (w 0x240b7802502f2 0x1d6419f8da88017 0x5400488590002 0x35c00280250016) (w 0x2c002800902de 0x5e45b4400b804a 0x5e0b780250002 0x1d6419f84850205)))))) (q (q (q (q (q (w 0x864502801510b2 0x1400080170016 0x6004802502de 0xe7c000400586a2) (w 0x2005c85d0013 0xe4c0004015986e 0x7e1098000802f 0x2010c21b0001)) (q (w 0xdb400040258282 0xfe00282b88067 0x2024c3a50001 0xe54000404d86d6) (w 0x17e59d800080ab 0x2031c1430001 0x2a94000406799be 0x1be0028d3c80db))) (q (q (w 0x4d2038cdb90001 0x2ca40004073800a 0x206522800080f3 0x2048c0050db5) (w 0x1467e40939606 0x2666408000812f 0xa000c05b0001 0x1b2442c4003800a)) (q (w 0x21745288846800b 0x6b202dc86f0fc6 0x85c2c6409b9b32 0x217413580568143) (w 0x5432d896303f2 0x15e435800910b2 0xca053c0090339 0x1ba054c36f054e)))) (q (q (q (w 0x25a05ac2270e3e 0x204bc2290e3e 0x65d481f9015a 0x2de155831905f9) (w 0xc7c022809719b5 0x9ac05b824f04a6 0x219c42e81b90182 0x1d7443588590be6)) (q (w 0x196c4b185870fba 0x2ee00a858d0dca 0x2f64348a1710b9 0x542c387dd0176) (w 0x29205dc00910d6 0x32b434b8699080e 0x296191875d0ff6 0x1cb423f828b10bd))) (q (q (w 0xacc060c03303f2 0x1b9436c8927054e 0x974413836f0706 0x203450181d70b1a) (w 0x21740d681b9000a 0x54433886f0fc6 0x242d180bb0126 0xc7417e40c390b2)) (q (w 0x11c4e740c98556 0x17d451480130c3a 0x1a4c61540478e5a 0x6442f830108f6) (w 0xacc02389d107c2 0x6d44ef86530192 0x21a44cb81b91812 0x23ec43389d510de))))) (q (q (q (q (w 0x16343f686e50cb6 0x30c42c8047802a 0x315c59040c38176 0x1054231885f08f6) (w 0x219c39681f90c26 0x222c1b780008193 0x1d7405b82690776 0x1b9432d89630b0e)) (q (w 0x11fc413800b0b1a 0x22c430400183ae 0x2c8437487cf0226 0x442f872710ca) (w 0x24c0d6802b0022 0x18e43c480c90372 0x168c05d80c310ce 0x8c1804001802a))) (q (q (w 0x179c2c686e50002 0x24c43381ad0372 0x2ec06185a3002a 0x7840fe80688003) (w 0x1ff2008c89b0e5a 0x1594643853b0936 0x2c8443280770bf2 0x2f5c2368727082a)) (q (w 0x21a400a865b0fa2 0xae03d8867132e 0x121439381131641 0xac63e8d0d10c2) (w 0xf5c2028bbf0022 0x21a44cb8c0913be 0x163447d87ed10ce 0x18d400a80010cb6)))) (q (q (q (w 0x216405d80c30d16 0x2fc01b88648003 0x5743f1885d106e 0x2164123886f0012) (w 0x54433858d0dca 0x244cc87588057 0x24c0d6802b02f2 0x15ba015c16f0b46)) (q (w 0x1b943f1830109d6 0xde0dc82f10b1a 0x217c004847b00e9 0x219c01588691786) (w 0x54000824710b2 0x6ac67440018176 0xc7c05a824e8057 0x1a613588b51226))) (q (q (w 0x219c435885d0372 0x1d7400082d10012 0x5432d89630b0e 0x195a03ac8590be6) (w 0x274415983030166 0x9ac127889b0026 0x30242e5800910ba 0x21ac43489970372)) (q (w 0x23ec4b182d110ce 0x16343f686e50cb6 0x400a807510b2 0x1d60dc888a8027) (w 0x23fa045ca330cb5 0x20dc049cd9f1302 0x267c0fc8321089e 0x282059c01500ea))))))))) (q (q (q (q (q (q (q (w 0x20dc1908c3b0152 0x168c00a844f0126 0xc5c03088608143 0xacc18182fd01ca) (w 0x1cb423f885f0516 0x308441380a103f2 0xb442d180b304d2 0x1b940dc80130002)) (q (w 0x54433858d0fda 0x209a030c00910ba 0x308415382b30182 0x29c44938d91002e) (w 0x2174030886f00b6 0x24009800105a2 0x1b942c3875d0372 0x216400a88670b1a))) (q (q (w 0x8e011899e802f 0x30242e2800910ba 0x219c32d88fb10d2 0x4c00b8047002a) (w 0x98c12e8d8880c3 0x184004899710ba 0x416880470d16 0x196c47d80130c6a)) (q (w 0x5443381b9002e 0x24c3ac401390b2 0x33b200bc16f02f2 0x113c00b88bd0172) (w 0x16340fc89630dca 0x219c42e80750cb6 0x17cc42c85a3002a 0x11e00080130012)))) (q (q (q (w 0xf5c4378adb002d 0xbc401b807b10be 0x21a40dc889b1786 0x54004824710ce) (w 0x40098859008e 0x2fc06e886e802f 0xe3443d88650bc2 0x209c372830101be)) (q (w 0x6e413483b50b1a 0x54004886710ba 0x91c00e816f0002 0x4e00b801310b2) (w 0x42d180570055 0x2f443540018026 0x2400bc5870fba 0x5400080130057))) (q (q (w 0x4e33680a48003 0x218c278847b1591 0x4a43098c57082a 0x74201bc5a30002) (w 0xdc0fc807504d2 0x16a01bc867002a 0x79c01288610226 0x113c30984150876)) (q (w 0x44f4872d03f2 0x217c2c3875d0b46 0x219c55c87a3006e 0x11e004885d002a) (w 0x116202bc0ab09ed 0x21ec36f886502ae 0x15c02dc88701ca 0x18642f88671a1a))))) (q (q (q (q (w 0x113c30981130875 0x24e2d189e9009a 0x309417e82b30db9 0x21840498a71117a) (w 0x27dc041808500c2 0x2dc01b885f008e 0x1e8c4a188fb0dca 0x2ae432d858d0f2a)) (q (w 0x54433885d0372 0xde42c80090002 0x21ac0dc80b700d1 0x242f9886710ba) (w 0x196c4b185870eba 0x5401b858d0dca 0xacc4e8403790b2 0x4433681b50ca6))) (q (q (w 0x16343f68bbf0e5a 0x30240dc82f1080a 0x1da023c65b11f6 0x14cc020843f00ce) (w 0xc02020c47b00ba 0x4402387e30032 0x16343f68bbf0dca 0x30240dc82f1080a)) (q (w 0x102008c65b11f6 0x29c200cc46d15b6 0x117c2ff824b0046 0x4403d801910be) (w 0x17144cb87d10c6a 0xf5c32d88fb1812 0x219c0dc886905e2 0x285c435401190ba)))) (q (q (q (w 0x2442e80110033 0x161c3ee800110d2 0x4642c8015006e 0x8621b80210c1d) (w 0xbdc0fc8ba10ca5 0x1854355808b04a6 0xbc135899b116a 0x16343f6858b12f6)) (q (w 0x54435800b0047 0x1061e08244806f 0x18a44a5823b060d 0x1a940678317003e) (w 0x127c6b38650808f 0x4e131801280bb 0x35641fc804f07a9 0x49c02f804d001a))) (q (q (w 0x1364c08b110486 0x209c4328191108d 0xc844ec818114a2 0x13e00a858b0ece) (w 0x102023c5db008d 0x11c41b804f01be 0x162c3b3804d10c6 0x106008800910ba)) (q (w 0x334401286030065 0xdbc12d8847054e 0x30ec4cf8a510ae6 0x21742c587670642) (w 0x1c406740478012 0x29444138847009b 0x21742c58767101a 0x20dc027c2590012)))))) (q (q (q (q (q (w 0x218a023c015008e 0x16343f6804700ba 0x221a023c59510c2 0x218457d8047009e) (w 0x5400880370082 0x21740098a70809f 0x4e004886f0b0e 0x5401b8635009e)) (q (w 0x219201bc0110b4e 0x9ac0c88385027a 0x2442e80c51616 0x5463e85a70d16) (w 0x1d9c43580a70fba 0x4400a85870b16 0x2bec02d8046809f 0x20c63e804110c2))) (q (q (w 0x217c31c8943010a 0xdc0278011002a 0xdc02786350026 0xde00885a7002a) (w 0x10601b802b0029 0x4e31a82650025 0x169400885a70082 0x234201bc037002a)) (q (w 0x314011808100f6 0x542c5876710ba 0x21ac00480370862 0x1a417b8ce28047) (w 0x2c2c4cd83830d56 0x162c4bd8767005e 0x218401188630016 0xdc00a886b03ca)))) (q (q (q (w 0x2c12005c5f30022 0x351c31287c90796 0x1a5416c838b03c6 0x237c465840b0d62) (w 0x1eac3d6855912fe 0x2042858291108e 0x218443289d510de 0x79423d829d08ee)) (q (w 0x17cc00880370b4e 0x42011c00b0c6a 0x28d2017c03703ca 0x19ac00f8669082a) (w 0x2a6441b80cf0b2a 0x1de44378089033e 0x544328ac901de 0x4401b845d0b4e))) (q (q (w 0x218424f800b0be6 0x11ec0118863005e 0xac005c0370016 0x2c2d28013002a) (w 0x216400885a7002a 0x1342d2400b8092 0x11e45de401195f6 0x1940b44013804a)) (q (w 0x2d8c1ea80670962 0x17845b4801b02de 0x27c028401b8eb2 0x8e012800b003a) (w 0x7e00f80550065 0x1c42003c08f000d 0x2b407d828b0802 0x7c6a0402b804a))))) (q (q (q (q (w 0x296443882cb0f3a 0x345a98031082a 0x5bc34580270056 0x540058247003a) (w 0x2fa006c5c5004a 0x34013c86f117a 0x336c30a861f0042 0x250c4bd87dd0202)) (q (w 0x161c4d188690f12 0x91c40f86390b16 0x1d642f08b6910ca 0x5442e826b0016) (w 0x16545138650801b 0x218c24f801d13c6 0x2c123858d0fda 0x9ac00689a30b8a))) (q (q (w 0x5442f885d10d6 0x151414581608043 0x142c4a7866f01ca 0x21bc45e81470472) (w 0x161c3c487fb0042 0x34431849f0c72 0x2c123801d10b2 0x217c00a886b10ba)) (q (w 0x34a006c04910ca 0x4a401288630386 0x2010c247003a 0x2ddc00d402b8092) (w 0x4c01184270b4a 0x4e00585e116d2 0x4042b0861f015d 0x2934294804b0c7a)))) (q (q (q (w 0x9ac43285f31592 0x18e44a187a310ba 0x117400a85870fba 0x91c0098863093e) (w 0x1084293401b8016 0x39c2c28c1500e6 0xf5c27b857d01ca 0x169443480070392)) (q (w 0x5ec5b488590036 0x1e8c3ca885d10ca 0x218c24f80150c72 0x12400582470026) (w 0x2c0138246800f 0x34003804910ca 0x84015400790d6 0x2c006c5e110ca))) (q (q (w 0x3945d24013800e 0x3c4df8d830b0a 0x9403c804510c6 0x444d80750252) (w 0x21940c185e110b2 0x1e8c3ca885d04d6 0x91c00a886b0c72 0x117400388670016)) (q (w 0x1f8a000c0490026 0x21bc285856f0092 0x11fc123801d0022 0x45b485e10eb2) (w 0x2c00688650016 0x2c5b4800108fe 0x5cc01e8afe8003 0x31f40358aa0800f))))))) (q (q (q (q (q (q (w 0x9ac00080070322 0x25ec31c878910ba 0x21ac2c387dd0b16 0xb442f800b002a) (w 0x2162006c00b0002 0x1c0c88049010e 0x219c0058001002a 0x4005802d001a)) (q (w 0x2c0b7800102f2 0xf7402b40018012 0x2e0008734800f 0x267c006c25d0005) (w 0xa008c1b9001f 0x21aa009c3850372 0x20dc42c83211336 0x6e024801510ba))) (q (q (w 0xc844ec8ad1104d 0x6c42e883710b2 0x6e0008049002a 0x30ea00ec001018d) (w 0x20dc43383210026 0x217442c8001002a 0x1faa009c0490036 0x1f3400186ab1a86)) (q (w 0x22c4536825d014a 0x29c464d832d0b0e 0x20dc42c8d1110de 0x4c2ae80150b4e) (w 0xe42e80010092 0x400a800d0009 0x21bc0dc800d90b2 0x2174001885910ce)))) (q (q (q (w 0x12400a80130aba 0x52001c0090052 0x1b45a54007800e 0x400189010ae2) (w 0x6e2b380988027 0x21ac00a803510b9 0x8e4bc852a8043 0x19f43d488d50221)) (q (w 0x8c63e8cdd0a56 0x217c00080150ab2 0x197463e84f48047 0xd340d6801f00e2) (w 0x211c012801b0206 0x2194433885f0046 0xc00085251a1a 0x218400a8021003a))) (q (q (w 0x4e00580490026 0x217445e801110cd 0x2c00980150002 0x46590804910b2) (w 0x1a414a8a3710d5 0x258c18b88bd0632 0x161c32d800f0eba 0x216439a88670372)) (q (w 0x17cc000801510ba 0x26ea008c0490022 0x10c460f8063011e 0x2da40008219004a) (w 0x258404d40138022 0x14c00f83d50072 0x4001801b004a 0x1e1c48585408037))))) (q (q (q (q (w 0xc0c4b887430936 0x7c5dd801a803b 0x6e4001801d054e 0x3434012801510ce) (w 0x1ba00dc0010e6a 0x365c39187c312f6 0x25408f86dd0446 0x21400d80df01ca)) (q (w 0x21ac13585570106 0x2174123816f0be6 0x216439a88670372 0x40088219002a) (w 0x14940d6401b8006 0x217c00d80711332 0x410c80030026 0x4e432801116d2))) (q (q (w 0x365c04280e5023d 0x6e0008015000e 0xc641d880970d6d 0x36f4180401d863e) (w 0x226c022801b003a 0x6e4123826b049e 0x37c04a401b802a 0x1cd44338003000e)) (q (w 0x21ac6a580710002 0x1e4c3ff89630036 0x163432d897f0dca 0x17cc0098ac914da) (w 0x2da404e821902de 0x2174008824710b2 0x4e000873510ce 0xc04058807d0121)))) (q (q (q (w 0x1b942e78679124e 0x142c2c688c70b12 0x6e4009886f117a 0x217439a886510ce) (w 0x91c000801510b2 0x155c43340138022 0x357442f89f71416 0x5bc00a802d0016)) (q (w 0x4c3e28859048e 0x4410c80030092 0x24cc467400b8002 0x42d080cd1712) (w 0x4e0008ad08023 0x209c1348259133d 0x217400a80210026 0x54021886a8037))) (q (q (w 0x76005886910ba 0x444308a4b0f9d 0x1b842208b2110ca 0xc7c18c807f0206) (w 0x196c0078963062e 0x6c43381b9003a 0x5442e885910d2 0x2de2007c00b0002)) (q (w 0x9743e680a50d56 0x266c0d881b90492 0x1464d8a6d0b0e 0x216442e8015001a) (w 0x2c434886f117a 0x36024800f000b 0x21745b480130031 0x2c43485870fba)))))) (q (q (q (q (w 0x52007c015001a 0x337443540118086 0x3c2d080cd0022 0x21745b488690002) (w 0x21a2009c00b001a 0x1ca008c00b0022 0x128427283df0106 0x226420d800708ce)) (q (w 0x53c434885f0cce 0x29b44c580010432 0x16343ff87930dca 0x54123865b0f0e) (w 0x321400688630016 0x44435847f10ca 0x2174009800f10ce 0x1e006885916d2))) (q (q (w 0x28c67686ad129d 0x231c00080150a46 0x19e433b858d0f26 0x24a2007c50b0b12) (w 0x2c401f820501ce 0x6c46b6808d0602 0x16343728001002a 0x217400783968023)) (q (w 0x22f443280170c6a 0x2c00a800710de 0x242007c00d048e 0x1fc49383010162) (w 0x19e4008800f0372 0x196c2c486e512c6 0x219445e850b0b1a 0x2164003886f10ba)))) (q (q (w 0x3443482470002 0x1e024800b002a 0x9a40008c3100b1 0x54001803d104e) (w 0x31f41c3803a801b 0x34433889b109a 0x1401e882704d2 0x5442e885910d2)) (q (w 0x16003800b0006 0x1410c87c5002d 0x2c0018001002a 0x48049000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h55 h59 h61 h79 h95 h104 h108 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1037,Z1799,Z2732⟩,⟨⟨Z310,Z4044,Z310,Z310⟩,Z1211,(R u104 Z2051 104),Z3001⟩,⟨(R Z563 u79 79),(R (R Z1366 u31 31) u59 59),(R (R Z2220 u108 108) u123 123),Z3446⟩,⟨Z796,(R u62 Z1510 62),(R u63 Z2399 63),Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1075 u81 81),Z1872,(R u62 Z2768 62)⟩,⟨⟨(R Z377 u40 40),Z4070,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1232,Z2077,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z614 u108 108),Z1400,Z2249,Z3521⟩,⟨(R u18 Z890 18),(R u127 (R u95 Z1586 95) 127),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩⟩,⟨⟨⟨Z194,Z3935,Z194,Z194⟩,(R u82 Z1120 82),Z1905,(R u104 Z2897 104)⟩,⟨⟨(R u65 Z443 65),Z4137,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,(R Z2115 u97 97),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z654,Z1432,(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨(R Z941 u17 17),(R u95 Z1635 95),(R (R Z2645 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨Z244,(R (R Z3970 u15 15) u79 79),Z244,Z244⟩,Z1186,(R (R Z1979 u40 40) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨Z515,(R u82 Z1319 82),Z2170,Z3328⟩,⟨Z716,(R (R Z1473 u31 31) u61 61),Z2357,Z3616⟩,⟨(R u18 Z983 18),Z1765,Z2681,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u17 17),(R u104 (R u98 Z1826 98) 104),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z329,Z4050,Z329,Z329⟩,Z1215,(R u104 Z2055 104),(R (R Z3017 u114 114) u126 126)⟩,⟨Z572,Z1370,Z2228,Z3473⟩,⟨Z814,(R u62 Z1519 62),Z2458,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z1881,Z2783⟩,⟨⟨(R u104 Z398 104),Z4076,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1236,Z2091,(R u62 Z3194 62)⟩,⟨Z618,Z1406,(R Z2299 u61 61),Z3538⟩,⟨(R u82 Z907 82),(R u127 (R u95 Z1597 95) 127),Z2597,Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,(R u34 Z1923 34),Z2912⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1282 u81 81),(R u34 Z2122 34),(R u63 Z3271 63)⟩,⟨(R Z667 u79 79),Z1438,(R u62 Z2332 62),Z3582⟩,⟨Z961,(R Z1658 u128 128),Z2653,Z3800⟩⟩,⟨⟨⟨Z276,(R (R Z3976 u15 15) u79 79),Z276,Z276⟩,Z1190,(R u104 Z1985 104),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z533 u15 15),(R u82 Z1328 82),Z2177,Z3337⟩,⟨Z721,(R u95 Z1485 95),Z2368,Z3620⟩,⟨(R u82 Z999 82),Z1777,Z2692,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,(R u104 (R u98 Z1838 98) 104),(R Z2751 u125 125)⟩,⟨⟨Z336,Z4056,Z336,Z336⟩,Z1223,(R u104 Z2059 104),Z3087⟩,⟨Z593,(R u95 Z1379 95),Z2233,Z3493⟩,⟨Z818,Z1529,(R u104 Z2476 104),Z3716⟩⟩,⟨⟨⟨Z172,Z3912,Z172,Z172⟩,(R u82 Z1103 82),Z1892,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,Z2097,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z637,Z1413,Z2309,Z3543⟩,⟨Z922,Z1618,(R (R Z2616 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3952,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),(R u104 (R u98 Z1942 98) 104),(R (R Z2933 u59 59) u61 61)⟩,⟨Z486,Z1288,(R u34 Z2134 34),Z3317⟩,⟨Z674,Z1447,(R u62 Z2341 62),Z3591⟩,⟨(R Z966 u81 81),(R u98 Z1736 98),Z2664,Z3806⟩⟩,⟨⟨⟨Z288,Z4019,Z288,Z288⟩,Z1198,(R u104 Z2040 104),Z2969⟩,⟨Z546,(R u82 Z1334 82),(R Z2191 u59 59),Z3385⟩,⟨Z788,Z1501,(R Z2379 u126 126),Z3639⟩,⟨(R u82 Z1009 82),Z1782,(R Z2699 u114 114),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z1855,Z2757⟩,⟨⟨(R Z350 u79 79),Z4062,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1227,(R u104 Z2063 104),(R Z3094 u59 59)⟩,⟨Z603,Z1395,Z2241,Z3500⟩,⟨Z822,Z1540,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3726⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,(R u82 Z1113 82),(R Z1899 u97 97),(R (R Z2880 u40 40) u55 55)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1260 u17 17),Z2106,(R u63 Z3235 63)⟩,⟨Z650,Z1424,(R Z2324 u111 111),Z3560⟩,⟨Z935,(R Z1629 u31 31),Z2624,Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3964 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),(R u98 Z1949 98),Z2946⟩,⟨(R Z506 u66 66),(R u18 Z1299 18),(R u98 Z2160 98),Z3323⟩,⟨Z704,Z1464,(R u62 Z2345 62),Z3601⟩,⟨(R u18 Z971 18),Z1751,(R Z2673 u50 50),Z3816⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4035,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1202,(R u104 Z2044 104),(R u62 Z2978 62)⟩,⟨Z558,Z1344,Z2211,Z3427⟩,⟨Z792,Z1506,(R u63 Z2388 63),Z3651⟩,⟨Z1023,Z1792,(R (R Z2721 u55 55) u61 61),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,(R u34 Z1801 34),Z2733⟩,⟨⟨Z316,Z4045,Z316,Z316⟩,Z1212,(R u104 Z2052 104),Z3007⟩,⟨(R Z564 u79 79),(R (R Z1367 u31 31) u59 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3447⟩,⟨Z797,(R u62 Z1513 62),Z2435,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R Z1875 u33 33),(R u62 Z2773 62)⟩,⟨⟨(R Z378 u40 40),Z4073,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1233,Z2080,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z615 u108 108),Z1401,Z2276,Z3524⟩,⟨(R u18 Z891 18),(R u127 (R u95 Z1588 95) 127),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3936,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),(R u34 Z1910 34),(R u104 Z2901 104)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,(R Z2116 u97 97),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z663,Z1433,Z2329,Z3577⟩,⟨Z950,(R u95 Z1637 95),(R (R Z2646 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨Z249,(R (R Z3971 u15 15) u79 79),Z249,Z249⟩,Z1187,(R (R Z1982 u40 40) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨Z522,(R u82 Z1322 82),Z2171,Z3331⟩,⟨Z718,(R u95 Z1474 95),Z2359,Z3617⟩,⟨(R u18 Z985 18),Z1766,Z2682,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u17 17),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z330,Z4053,Z330,Z330⟩,Z1217,(R u104 Z2056 104),Z3071⟩,⟨Z575,(R u95 Z1372 95),Z2229,Z3488⟩,⟨Z815,(R u62 Z1520 62),(R Z2459 u40 40),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z1886,Z2789⟩,⟨⟨Z400,Z4077,Z400,Z400⟩,Z1239,Z2093,(R u62 Z3195 62)⟩,⟨Z624,Z1407,(R Z2300 u61 61),Z3539⟩,⟨(R u82 Z910 82),(R u95 (R Z1600 u79 79) 95),Z2598,Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,(R u104 (R u98 Z1932 98) 104),Z2920⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1285 u81 81),(R u34 Z2125 34),(R u63 Z3272 63)⟩,⟨(R Z668 u79 79),Z1439,Z2333,Z3585⟩,⟨Z962,(R u34 Z1719 34),Z2654,Z3801⟩⟩,⟨⟨⟨Z281,(R (R Z3977 u15 15) u79 79),Z281,Z281⟩,Z1191,(R u104 Z1991 104),Z2965⟩,⟨(R Z534 u15 15),(R u82 Z1329 82),Z2179,Z3339⟩,⟨Z722,(R u95 Z1487 95),Z2370,Z3632⟩,⟨(R u82 Z1000 82),Z1778,Z2693,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z342,Z4059,Z342,Z342⟩,Z1224,(R u104 Z2060 104),Z3091⟩,⟨Z594,(R u95 Z1384 95),Z2235,Z3495⟩,⟨Z819,Z1532,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨Z175,Z3913,Z175,Z175⟩,(R u82 Z1107 82),Z1893,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z421 1),Z4110,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,Z2100,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z638,Z1418,Z2311,Z3546⟩,⟨Z924,Z1620,(R (R Z2619 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3956,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),(R u104 (R u98 Z1943 98) 104),(R (R Z2934 u59 59) u61 61)⟩,⟨Z489,(R u18 Z1290 18),(R u98 Z2148 98),Z3318⟩,⟨Z678,Z1452,Z2342,Z3593⟩,⟨(R Z967 u81 81),(R u98 Z1739 98),Z2665,Z3808⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,Z1199,(R u104 Z2041 104),(R u62 Z2971 62)⟩,⟨Z547,Z1337,(R Z2193 u59 59),Z3397⟩,⟨Z789,Z1502,(R Z2380 u126 126),Z3641⟩,⟨(R u82 Z1011 82),Z1789,Z2700,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,Z1866,(R u62 Z2761 62)⟩,⟨⟨(R Z351 u79 79),Z4063,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1228,Z2064,(R Z3096 u59 59)⟩,⟨Z605,Z1397,Z2242,Z3505⟩,⟨Z823,(R Z1548 u126 126),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,(R u82 Z1114 82),(R Z1900 u97 97),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z651,Z1427,(R (R Z2325 u111 111) u125 125),Z3564⟩,⟨Z936,(R Z1630 u31 31),(R (R Z2641 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3965 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R u98 Z1950 98),Z2947⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),(R u98 Z2161 98),Z3324⟩,⟨Z707,(R (R Z1469 u31 31) u61 61),(R u62 Z2348 62),Z3613⟩,⟨(R u18 Z972 18),Z1752,Z2678,Z3823⟩⟩,⟨⟨⟨Z300,Z4038,Z300,Z300⟩,Z1205,(R u104 Z2045 104),(R Z2989 u50 50)⟩,⟨(R Z559 u79 79),Z1355,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3428⟩,⟨Z793,(R u62 Z1507 62),(R u63 Z2390 63),Z3661⟩,⟨Z1025,(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3866,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1039,(R u34 Z1802 34),Z2736⟩,⟨⟨Z319,Z4046,Z319,Z319⟩,Z1213,(R u104 Z2053 104),(R (R Z3012 u114 114) u126 126)⟩,⟨Z565,(R u95 Z1368 95),(R (R Z2222 u111 111) u123 123),Z3469⟩,⟨(R Z798 u15 15),(R u62 Z1515 62),Z2448,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R Z1877 u33 33),(R Z2776 u50 50)⟩,⟨⟨(R Z379 u40 40),Z4074,(R Z379 u40 40),(R Z379 u40 40)⟩,Z1234,(R Z2088 u33 33),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z616 u108 108),Z1403,Z2283,Z3525⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u127 (R u95 Z1592 95) 127),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3938,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,(R u34 Z1911 34),(R u104 Z2904 104)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,Z2117,(R u63 Z3269 63)⟩,⟨Z664,Z1436,Z2330,Z3578⟩,⟨Z952,(R u95 Z1638 95),Z2647,Z3794⟩⟩,⟨⟨⟨Z261,(R (R Z3972 u15 15) u79 79),Z261,Z261⟩,Z1188,(R (R Z1983 u40 40) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨Z528,(R u82 Z1323 82),Z2174,Z3333⟩,⟨Z719,(R u95 Z1476 95),Z2362,Z3618⟩,⟨(R u82 Z997 82),(R Z1769 u33 33),Z2690,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3875,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1048 u17 17),(R u98 Z1829 98),(R Z2749 u119 119)⟩,⟨⟨Z332,Z4054,Z332,Z332⟩,Z1218,(R u104 Z2057 104),Z3085⟩,⟨Z585,(R u95 Z1373 95),Z2230,Z3489⟩,⟨Z816,Z1521,(R Z2460 u40 40),Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z1887,Z2795⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,Z1242,Z2094,(R u62 Z3196 62)⟩,⟨Z626,Z1411,(R Z2302 u61 61),Z3540⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1606,Z2604,Z3760⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3949,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1141,(R u98 Z1936 98),Z2922⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R Z1286 u81 81),(R u34 Z2128 34),(R u63 Z3273 63)⟩,⟨(R Z670 u79 79),Z1440,(R u62 Z2335 62),Z3586⟩,⟨Z963,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3803⟩⟩,⟨⟨⟨Z282,(R (R Z3978 u15 15) u79 79),Z282,Z282⟩,Z1192,(R (R Z2010 u111 111) u119 119),(R u62 Z2966 62)⟩,⟨Z541,(R u82 Z1331 82),Z2181,Z3341⟩,⟨Z723,(R Z1498 u125 125),(R Z2376 u126 126),Z3633⟩,⟨(R u82 Z1007 82),Z1780,(R Z2696 u114 114),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,Z1852,Z2753⟩,⟨⟨Z345,Z4060,Z345,Z345⟩,Z1225,(R u104 Z2061 104),(R Z3092 u59 59)⟩,⟨Z597,(R Z1391 u123 123),Z2236,Z3496⟩,⟨Z820,Z1534,Z2488,Z3722⟩⟩,⟨⟨⟨Z176,Z3914,Z176,Z176⟩,(R u82 Z1108 82),Z1894,Z2859⟩,⟨⟨(R u1 Z423 1),Z4121,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,Z2102,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R Z639 u15 15),Z1420,Z2320,Z3553⟩,⟨Z926,Z1623,(R (R Z2620 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),(R u104 (R u98 Z1944 98) 104),(R (R Z2935 u59 59) u61 61)⟩,⟨Z497,(R u18 Z1293 18),(R u98 Z2151 98),Z3319⟩,⟨Z681,Z1453,(R u62 Z2343 62),Z3595⟩,⟨(R Z969 u81 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2670 u50 50),Z3809⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4030,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1200,(R u104 Z2042 104),(R u62 Z2972 62)⟩,⟨Z548,Z1341,(R Z2195 u59 59),Z3399⟩,⟨Z790,Z1503,(R Z2381 u126 126),Z3642⟩,⟨(R u82 Z1012 82),Z1790,Z2710,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1070 u81 81),Z1867,(R u62 Z2762 62)⟩,⟨⟨Z353,Z4067,Z353,Z353⟩,Z1230,Z2067,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z612,Z1398,Z2243,Z3506⟩,⟨(R Z824 u79 79),(R Z1551 u126 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3925,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),(R Z1901 u97 97),(R (R Z2883 u40 40) u55 55)⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,(R Z2112 u97 97),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z652,Z1428,(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z937,(R Z1631 u31 31),(R (R Z2642 u119 119) u123 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3966 u15 15) u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1184,Z1958,Z2948⟩,⟨(R Z510 u66 66),Z1311,(R u98 Z2163 98),Z3325⟩,⟨Z714,(R (R Z1470 u31 31) u61 61),(R u62 Z2349 62),Z3614⟩,⟨(R u18 Z974 18),Z1763,Z2679,Z3826⟩⟩,⟨⟨⟨Z303,Z4040,Z303,Z303⟩,Z1208,(R u104 Z2046 104),Z2994⟩,⟨(R Z560 u79 79),(R (R Z1363 u31 31) u59 59),(R (R Z2218 u108 108) u111 111),Z3437⟩,⟨Z794,Z1508,(R u63 Z2394 63),Z3663⟩,⟨Z1027,(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u34 Z1813 34),Z2745⟩,⟨⟨(R Z322 u15 15),Z4048,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1214,(R u104 Z2054 104),(R (R Z3016 u114 114) u126 126)⟩,⟨Z571,Z1369,Z2224,Z3471⟩,⟨(R Z799 u15 15),(R u62 Z1516 62),(R Z2456 u40 40),Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3897 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z1880,Z2782⟩,⟨⟨(R u104 Z392 104),Z4075,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1235,(R Z2089 u33 33),(R (R Z3123 u108 108) u128 128)⟩,⟨(R Z617 u108 108),Z1404,(R Z2297 u61 61),Z3536⟩,⟨(R u82 Z906 82),(R u127 (R u95 Z1594 95) 127),Z2594,Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3940 u15 15) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1280,(R u34 Z2119 34),(R u63 Z3270 63)⟩,⟨(R Z665 u79 79),Z1437,Z2331,Z3579⟩,⟨Z953,Z1649,Z2652,Z3799⟩⟩,⟨⟨⟨Z275,(R (R Z3975 u15 15) u79 79),Z275,Z275⟩,Z1189,(R Z1984 u55 55),(R Z2962 u123 123)⟩,⟨Z532,(R u82 Z1325 82),Z2175,Z3335⟩,⟨Z720,(R u95 Z1484 95),Z2364,Z3619⟩,⟨(R u82 Z998 82),(R Z1770 u33 33),Z2691,Z3832⟩⟩⟩,⟨⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z1053,(R u104 (R u98 Z1837 98) 104),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z333,Z4055,Z333,Z333⟩,Z1222,(R u104 Z2058 104),Z3086⟩,⟨Z588,Z1375,Z2231,Z3491⟩,⟨Z817,Z1528,(R Z2461 u40 40),Z3706⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,(R u18 Z1094 18),Z1888,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u1 Z417 1),Z4105,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2096,(R u62 Z3197 62)⟩,⟨Z628,Z1412,Z2307,Z3542⟩,⟨Z917,Z1617,(R (R Z2615 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3951,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1937 98),Z2932⟩,⟨Z471,(R Z1287 u81 81),(R u34 Z2131 34),(R u63 Z3274 63)⟩,⟨Z671,Z1441,(R u62 Z2339 62),Z3589⟩,⟨(R Z964 u81 81),(R u98 Z1735 98),Z2656,Z3805⟩⟩,⟨⟨⟨Z287,(R (R Z3979 u15 15) u79 79),Z287,Z287⟩,Z1197,(R u104 Z2039 104),Z2968⟩,⟨Z542,(R u82 Z1332 82),Z2183,Z3384⟩,⟨Z777,Z1500,(R Z2378 u126 126),Z3637⟩,⟨(R u82 Z1008 82),Z1781,(R Z2697 u114 114),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z1854,(R u62 Z2755 62)⟩,⟨⟨(R Z347 u79 79),Z4061,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1226,(R u104 Z2062 104),(R Z3093 u59 59)⟩,⟨Z599,Z1394,Z2240,Z3498⟩,⟨Z821,Z1538,Z2499,Z3724⟩⟩,⟨⟨⟨Z184,(R (R Z3919 u15 15) u79 79),Z184,Z184⟩,(R u82 Z1109 82),Z1898,Z2872⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1259 u17 17),Z2103,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R Z640 u15 15),Z1423,(R (R Z2323 u111 111) u125 125),Z3559⟩,⟨Z934,(R Z1628 u31 31),Z2623,Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3963 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u95 Z1166 95),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61)⟩,⟨Z498,(R u18 Z1297 18),(R u98 Z2152 98),Z3321⟩,⟨Z690,Z1455,Z2344,Z3596⟩,⟨Z970,Z1746,(R Z2671 u50 50),Z3813⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4034,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1201,(R u104 Z2043 104),(R u62 Z2977 62)⟩,⟨Z554,Z1343,(R Z2196 u59 59),Z3424⟩,⟨Z791,(R u62 Z1504 62),(R u63 Z2385 63),Z3644⟩,⟨Z1021,Z1791,Z2719,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u81 81),Z1868,(R u62 Z2767 62)⟩,⟨⟨Z361,Z4069,Z361,Z361⟩,Z1231,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z613 u108 108),Z1399,Z2247,Z3517⟩,⟨(R Z828 u79 79),(R u127 (R u95 Z1583 95) 127),Z2525,Z3737⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3930,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),(R Z1903 u97 97),(R (R Z2884 u40 40) u55 55)⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R Z2114 u97 97),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z653,Z1430,(R Z2327 u125 125),Z3574⟩,⟨(R Z940 u17 17),(R u95 Z1633 95),(R Z2644 u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3969 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1185,Z1971,Z2958⟩,⟨Z512,(R u82 Z1316 82),(R Z2166 u108 108),Z3327⟩,⟨Z715,(R (R Z1471 u31 31) u61 61),Z2356,Z3615⟩,⟨(R u18 Z981 18),Z1764,Z2680,Z3827⟩⟩,⟨⟨⟨Z307,Z4041,Z307,Z307⟩,Z1210,(R u104 Z2047 104),Z2995⟩,⟨(R Z561 u79 79),(R (R Z1364 u31 31) u59 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3445⟩,⟨Z795,(R u62 Z1509 62),(R u63 Z2396 63),Z3670⟩,⟨Z1032,(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
