import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2546396 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610002451) (lf 136904298930391) (lf 3309861)) (node (lf 6493974569610265067656) (lf 4228309039) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 10551960982613844508686) (lf 981897982156300426) (lf 68727060930605) (lf 136349106503696)) (node (lf 129205167055019) (lf 8855446076609906966728) (lf 1990839) (lf 136353804124246))) (node (node (lf 13355901063) (lf 1482901) (lf 120960977617050) (lf 3424567)) (node (lf 14161240211) (lf 56630151028807) (lf 57731273482311) (lf 3441003)) (node (lf 1482925) (lf 14027432077) (lf 70926084153393) (lf 100066027552796)) (node (lf 1417357) (lf 120410819158163) (lf 16712016089) (lf 131956831289446))) (node (node (lf 10403045515) (lf 1405189058262892584) (lf 68725718491165) (lf 3227973)) (node (lf 1269787) (lf 5436416071) (lf 66527500755017) (lf 3506547)) (node (lf 1035923583082487942) (lf 936862535504150670) (lf 63228563054643) (lf 117659958689846)) (node (lf 792729753094504590) (lf 14564368595) (lf 1056831) (lf 792729753094504590))) (node (node (lf 5301723147) (lf 1532085) (lf 9298154428528259072156) (lf 3408215)) (node (lf 120409073868947) (lf 50033081294923) (lf 1630362445917470762) (lf 3441023)) (node (lf 15637749897) (lf 123709085573325) (lf 68727597867093) (lf 136351925076026)) (node (lf 132503030849705) (lf 12617996332616565440534) (lf 3350935) (lf 132503030849705)))) (node (node (node (lf 9799024774) (lf 133603213615283) (lf 1117012018962530504) (lf 3162411)) (node (lf 7674638256168252850312) (lf 1515681) (lf 123709823844560) (lf 3342691)) (node (lf 2214830097) (lf 5436448843) (lf 132507057873101) (lf 1490998)) (node (lf 1053944579064430763) (lf 50033618231379) (lf 1117025763931635894) (lf 128657491050586))) (node (node (lf 109960827576454) (lf 30239992635415) (lf 53332555817045) (lf 3211577)) (node (lf 1237015) (lf 56630687883271) (lf 1612345848116068390) (lf 3178861)) (node (lf 56628003282983) (lf 44535523139599) (lf 13577380161131920359472) (lf 119857237147676)) (node (lf 26941189349415) (lf 133605092909203) (lf 2072701) (lf 131957099724906))) (node (node (lf 13624369291) (lf 16711622837) (lf 139103322218715) (lf 3342663)) (node (lf 6107144219) (lf 7047159881) (lf 13282196226605859799080) (lf 3375481)) (node (lf 7046766631) (lf 1712209) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 96218677297294) (lf 14832836821) (lf 8658067569) (lf 96218677297294))) (node (node (lf 81605370723237347941498886) (lf 12550840477) (lf 794719) (lf 3539287)) (node (lf 981886983818403978) (lf 50033081278475) (lf 130307900137643) (lf 1179664)) (node (lf 58827026571307) (lf 132505178595529) (lf 139104664576213) (lf 123159127523406)) (node (lf 16174686381) (lf 14430134471) (lf 3547567) (lf 16174686381)))) (node (node (node (lf 4764852231) (lf 1089971177462849682) (lf 12765570287955625000986) (lf 3457327)) (node (lf 5570224147) (lf 630857) (lf 1013430876934635680) (lf 3457383)) (node (lf 10805813393) (lf 7315529805) (lf 139104396091597) (lf 1785946)) (node (lf 7315234859) (lf 63228026216531) (lf 66528306077753) (lf 138553095848026))) (node (node (lf 2885804043) (lf 11437260579116744491030) (lf 68725718605909) (lf 3440955)) (node (lf 3691175943) (lf 127007486189767) (lf 15504007367) (lf 3375473)) (node (lf 56628003266567) (lf 100948774286038799349235726) (lf 132506789224625) (lf 131951865233436)) (node (lf 25841409253391) (lf 1089990970819895442) (lf 1711438235534524508) (lf 133057014022256))) (node (node (lf 1171471) (lf 32439015923739) (lf 139103053766861) (lf 3457359)) (node (lf 3959644179) (lf 13490512009) (lf 136905372803273) (lf 3219847)) (node (lf 11879653543) (lf 53331750412305) (lf 16309313747) (lf 113262180548666)) (node (lf 62125695688745) (lf 9003002018649834406036) (lf 8657969249) (lf 62125695688745))) (node (node (lf 113811198713999) (lf 2072757) (lf 6376054863) (lf 3490139)) (node (lf 8117288054694580748428) (lf 12175328519691929477130) (lf 129207784521898) (lf 113259361976336)) (node (lf 58827026554891) (lf 132505178595473) (lf 1135041812513849524) (lf 136353267253326)) (node (lf 16174686353) (lf 66526426882133) (lf 3359007) (lf 16174686353)))) (node (node (node (lf 10134610055) (lf 7852171315) (lf 121510733373595) (lf 3277107)) (node (lf 10403111059) (lf 1745101) (lf 194621209395299) (lf 3309929)) (node (lf 123156108116112) (lf 15906480331) (lf 1135039063399170220) (lf 1966192)) (node (lf 15906218155) (lf 12470404365078758055954) (lf 13872528070710125199416) (lf 133055940280416))) (node (node (lf 5033517067) (lf 1515577) (lf 53332555767837) (lf 3350935)) (node (lf 100065692762246) (lf 127007486173319) (lf 1908841) (lf 3359091)) (node (lf 96218610196615) (lf 114912858300615) (lf 132506722107568) (lf 100067235512366)) (node (lf 11142112669538808283150) (lf 7852433491) (lf 16980549853) (lf 138554706460786))) (node (node (lf 3154255887) (lf 11584834533905444192282) (lf 123709890928797) (lf 3162451)) (node (lf 6107389979) (lf 14564270217) (lf 1080992019110232232) (lf 3473789)) (node (lf 12416589993) (lf 62128917192777) (lf 2007157) (lf 126456320278586)) (node (lf 11879702701) (lf 47834326425623) (lf 3227907) (lf 11879702701))) (node (node (lf 927820697673220230) (lf 1135009372759752860) (lf 53332555735073) (lf 3375457)) (node (lf 1812127759) (lf 129207314800843) (lf 62129722712109) (lf 126453501706256)) (node (lf 102816082665643) (lf 132506252353737) (lf 2040023) (lf 126458199326806)) (node (lf 63225878454323) (lf 66526963769429) (lf 3490079) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 63225878437907) (lf 136904298930389) (lf 3326245)) (node (lf 7674566190327676371080) (lf 516151) (lf 123709890961569) (lf 3539297)) (node (lf 10551960982613844475918) (lf 1053955576194228362) (lf 13429788191944845393964) (lf 138548129792016)) (node (lf 129204361715851) (lf 8265082710607389065360) (lf 1892567) (lf 138552827412566))) (node (node (lf 13356032135) (lf 2007221) (lf 120960977551514) (lf 3506487)) (node (lf 14161436819) (lf 43435608825863) (lf 57731273482279) (lf 3457387)) (node (lf 12081004712) (lf 15906611405) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 1941677) (lf 133604958691475) (lf 16712016057) (lf 133056342933606))) (node (node (lf 11476787339) (lf 12416639157) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 1946378259) (lf 5973286983) (lf 66527500754985) (lf 3178869)) (node (lf 1035927981128999046) (lf 114363102478478) (lf 1666395641519816786) (lf 119858981978166)) (node (lf 96768768688294) (lf 14832804051) (lf 778303) (lf 96768768688294))) (node (node (lf 3154239495) (lf 1532077) (lf 6510338139) (lf 3424599)) (node (lf 120409073868939) (lf 58829174317131) (lf 1630362445917274154) (lf 3473791)) (node (lf 8560118009301034123400) (lf 132505178595533) (lf 68727597867061) (lf 138550948364346)) (node (lf 11879702673) (lf 119311441748167) (lf 3449251) (lf 11879702673)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 1794139) (lf 3309867)) (node (lf 7674638256168252833928) (lf 1450145) (lf 123709823844512) (lf 3359079)) (node (lf 6509830173) (lf 6241755211) (lf 132507057873069) (lf 1523770)) (node (lf 1053937981860438154) (lf 63227757764691) (lf 2039929) (lf 131956025983066))) (node (node (lf 109962438189190) (lf 11437260579666835947558) (lf 53332555817037) (lf 3309881)) (node (lf 3691175955) (lf 12027664488512367419398) (lf 1612345298024710182) (lf 3244397)) (node (lf 56628540153895) (lf 44535523106831) (lf 132507057856721) (lf 123155772080156)) (node (lf 26941189349391) (lf 133605361344659) (lf 68727329366109) (lf 133056611369066))) (node (node (lf 13624500363) (lf 16711622825) (lf 123709890977949) (lf 3342667)) (node (lf 50029725442067) (lf 14027399367) (lf 136905372803303) (lf 3424633)) (node (lf 3825606697) (lf 53331750412365) (lf 16443662563) (lf 131953610063926)) (node (lf 1450033) (lf 16443449557) (lf 8658067553) (lf 1450033))) (node (node (lf 113809185431691) (lf 16980074677) (lf 6376087639) (lf 3359067)) (node (lf 1286173) (lf 58829979607051) (lf 129758144512202) (lf 85771570872336)) (node (lf 58827831877675) (lf 114912858284177) (lf 139104933028053) (lf 126457662455886)) (node (lf 11879653521) (lf 972895731106496662) (lf 3383707) (lf 11879653521)))) (node (node (node (lf 4764917767) (lf 1089973376486105234) (lf 12765570287955624935450) (lf 3506479)) (node (lf 3422773267) (lf 178126521466952) (lf 63229100089443) (lf 3506535)) (node (lf 123705863938193) (lf 7315628109) (lf 139104396091565) (lf 1835104)) (node (lf 7315267629) (lf 50033618214931) (lf 70926621024345) (lf 126458870415456))) (node (node (lf 5033287691) (lf 12416639143) (lf 68725718605901) (lf 3473723)) (node (lf 5838659591) (lf 113812943986823) (lf 15504007335) (lf 3441009)) (node (lf 56628540137479) (lf 12322848423588720623630) (lf 132506990739664) (lf 133051376877596)) (node (lf 11142112670088899674150) (lf 1744981) (lf 1711438235534458972) (lf 136355548954736))) (node (node (lf 1140973579) (lf 1414164371814629418) (lf 121510733389981) (lf 3490127)) (node (lf 6107127827) (lf 14564335817) (lf 136905372803241) (lf 3375485)) (node (lf 12416524455) (lf 62127843434513) (lf 16309313715) (lf 117660227125306)) (node (lf 62125695688721) (lf 1761367) (lf 3162371) (lf 62125695688721))) (node (node (lf 113811198697611) (lf 1417373) (lf 778327) (lf 3539291)) (node (lf 2214813719) (lf 120410416455883) (lf 1941613) (lf 117657408552976)) (node (lf 58827831861259) (lf 132506252353741) (lf 1135043461982617780) (lf 138552290541646)) (node (lf 1466419) (lf 53332287348809) (lf 3408159) (lf 1466419)))) (node (node (node (lf 11208351879) (lf 7852204085) (lf 120410684874907) (lf 3309875)) (node (lf 12013723795) (lf 14228750536) (lf 15705358563) (lf 3342697)) (node (lf 160532187676712) (lf 13758980237) (lf 1974385) (lf 1982578)) (node (lf 1450157) (lf 12470512453668838203410) (lf 13872528070710125068344) (lf 136354475212896))) (node (node (lf 9597722763) (lf 66524279136309) (lf 68725987057741) (lf 3547567)) (node (lf 117657878806662) (lf 1035941177416278150) (lf 66528037642343) (lf 3391859)) (node (lf 127005338443943) (lf 114912858300559) (lf 1085497268139327664) (lf 123156980039726)) (node (lf 97318524510351) (lf 6241853525) (lf 16980484317) (lf 138555109113976))) (node (node (lf 5301739535) (lf 12550824107) (lf 139103322218701) (lf 3277139)) (node (lf 85232590957988797898440714) (lf 15638012041) (lf 1117020816129196200) (lf 3359103)) (node (lf 15637815465) (lf 53331750363153) (lf 68727597867123) (lf 128655343566906)) (node (lf 132503030849709) (lf 12617996333166656897094) (lf 3260675) (lf 132503030849709))) (node (node (lf 927837190347636870) (lf 4228341815) (lf 106390194929471084095537232) (lf 3408225)) (node (lf 10551816850932691550222) (lf 120410416439435) (lf 68726792478797) (lf 128652524994576)) (node (lf 129204361732267) (lf 123709085524113) (lf 2039991) (lf 128657222615126)) (node (lf 63225475784723) (lf 66526963769417) (lf 3522847) (lf 63225475784723))))) (node (node (node (node (lf 1204359) (lf 11289668611578937106450) (lf 136904298930377) (lf 3211559)) (node (lf 7674638247921714299016) (lf 516143) (lf 123709890896033) (lf 3162467)) (node (lf 10551960982613441822734) (lf 1053962173263995018) (lf 13429788193594314162220) (lf 1277980)) (node (lf 129205167022219) (lf 8855378520966094717072) (lf 1892535) (lf 123159932829786))) (node (node (lf 92918464454791) (lf 1499191) (lf 120410617757850) (lf 3522871)) (node (lf 7748434236364146507923) (lf 56630687948871) (lf 1612345848116297798) (lf 3506539)) (node (lf 1368103) (lf 15906480269) (lf 13577380161132188991536) (lf 113260167282716)) (node (lf 15906218125) (lf 133605361377491) (lf 16711884985) (lf 136354877866086))) (node (node (lf 13624270987) (lf 12416639145) (lf 123709890978005) (lf 3342661)) (node (lf 1946378251) (lf 7047028807) (lf 66528037642313) (lf 3309941)) (node (lf 3288670247) (lf 114363102445710) (lf 1666395641519816754) (lf 123157516910646)) (node (lf 96768768688270) (lf 16443416787) (lf 210015311609918) (lf 96768768688270))) (node (node (lf 5301723143) (lf 1532061) (lf 6510338135) (lf 3473751)) (node (lf 837755303000948874) (lf 58829979623499) (lf 1630361895557480490) (lf 3506559)) (node (lf 1400875) (lf 114912858316945) (lf 13724936101522781667380) (lf 117661569302606)) (node (lf 16174686383) (lf 14564384979) (lf 3482023) (lf 16174686383)))) (node (node (node (lf 1543626759) (lf 837769598330101906) (lf 50033349713947) (lf 3408175)) (node (lf 1812127763) (lf 12416589985) (lf 123709823778976) (lf 3408231)) (node (lf 6509830161) (lf 7315497035) (lf 139104127639757) (lf 1687630)) (node (lf 1053944578930204810) (lf 63228026200147) (lf 70926621122665) (lf 133055537627226))) (node (node (lf 1138699) (lf 11437260579666835947542) (lf 68725987057755) (lf 3359035)) (node (lf 5838659603) (lf 12027736546106405347334) (lf 15638257863) (lf 3342701)) (node (lf 30239724199943) (lf 43435743043599) (lf 132507057856689) (lf 126454307012636)) (node (lf 26941189316623) (lf 1089990970954121427) (lf 14020102025498824900700) (lf 136355146301546))) (node (node (lf 918828891648401546) (lf 1116994424628740264) (lf 139103053766869) (lf 3408207)) (node (lf 50029725442059) (lf 14564270279) (lf 132506789404873) (lf 3449251)) (node (lf 7046832169) (lf 53331750412361) (lf 16443662547) (lf 136351656640566)) (node (lf 26941189365777) (lf 14564368533) (lf 8658034801) (lf 26941189365777))) (node (node (lf 96216999387271) (lf 16980074653) (lf 6376087631) (lf 3391835)) (node (lf 51129505521691) (lf 12175256455500821782538) (lf 129758144512170) (lf 100065222246416)) (node (lf 32438747488267) (lf 132506252353743) (lf 136905641074869) (lf 128656685744206)) (node (lf 16174686377) (lf 1777753) (lf 3244303) (lf 16174686377)))) (node (node (node (lf 4765048839) (lf 1482805) (lf 12765570287405265141786) (lf 3522863)) (node (lf 5570256915) (lf 1679561) (lf 194620672491619) (lf 3178857)) (node (lf 15100813469) (lf 14027432139) (lf 1080994218401956012) (lf 1884262)) (node (lf 11879686315) (lf 63227757748243) (lf 70926620893241) (lf 128657893703776))) (node (node (lf 2885902347) (lf 12282290327) (lf 68725718605853) (lf 3506491)) (node (lf 5838921751) (lf 127008023109831) (lf 15503777959) (lf 3457393)) (node (lf 10847144907794660253702) (lf 12322848423588720590862) (lf 132506990739632) (lf 136349911810076)) (node (lf 11142112670088899674126) (lf 5973385299) (lf 139104664527069) (lf 138554572243056))) (node (node (lf 25839664226315) (lf 1414164371814629402) (lf 139103053766813) (lf 3539279)) (node (lf 3959644171) (lf 15638077641) (lf 132506789159081) (lf 3391869)) (node (lf 11342766217) (lf 62128917192781) (lf 133605898215603) (lf 119859250413626)) (node (lf 62125695672337) (lf 48934106587159) (lf 3187075) (lf 62125695672337))) (node (node (lf 113811198697607) (lf 2072749) (lf 778319) (lf 3342685)) (node (lf 2214813711) (lf 129206509478091) (lf 68727060930667) (lf 119856431841296)) (node (lf 10994520702001000833034) (lf 123709085556881) (lf 2040051) (lf 119861129461846)) (node (lf 32439284441139) (lf 66526963769431) (lf 3440927) (lf 32439284441139)))) (node (node (node (lf 13355835527) (lf 1482931) (lf 120960977617098) (lf 3326259)) (node (lf 14161207443) (lf 1630279) (lf 16242229475) (lf 3359083)) (node (lf 1417385) (lf 14832771277) (lf 62129722695761) (lf 2031736)) (node (lf 11879686285) (lf 120410953392339) (lf 13872528070709319761976) (lf 138553498501216))) (node (node (lf 11476770955) (lf 66524279136297) (lf 53332555702301) (lf 3178821)) (node (lf 117659959222418) (lf 1035945575462789254) (lf 62129454243913) (lf 3424627)) (node (lf 127005875364007) (lf 113813078204559) (lf 1990771) (lf 102266795671606)) (node (lf 97318524477583) (lf 7852466261) (lf 139104597410012) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 12550758555) (lf 123709890863261) (lf 3342675)) (node (lf 120407060603019) (lf 8560262142083443769480) (lf 1925227) (lf 3383707)) (node (lf 12416524425) (lf 62128917192721) (lf 66528306159701) (lf 131953878499386)) (node (lf 11879702697) (lf 12617996333166656897046) (lf 3293443) (lf 11879702697))) (node (node (lf 1187857) (lf 4228341807) (lf 106390194929471084095537184) (lf 3440993)) (node (lf 10551960966120767406094) (lf 129206509461643) (lf 68726792478765) (lf 131951059927056)) (node (lf 129205167038635) (lf 132505178546321) (lf 1990887) (lf 131955757547606)) (node (lf 32439284424723) (lf 123709622509781) (lf 3178789) (lf 32439284424723))))) (node (node (node (node (lf 1204363) (lf 11289920815357093109778) (lf 1008925627905638600) (lf 3309863)) (node (lf 7674638256168252850316) (lf 1515697) (lf 123709622460577) (lf 3309923)) (node (lf 1318945) (lf 1679437) (lf 139104396091627) (lf 1425454)) (node (lf 837765199746654346) (lf 1728595) (lf 1761463) (lf 126458467762266))) (node (node (lf 110512261177481) (lf 31339772698647) (lf 1810525) (lf 3178809)) (node (lf 116560313417877) (lf 47834057990151) (lf 1612345848116297766) (lf 3539307)) (node (lf 30239724216359) (lf 1695823) (lf 13577380161132188794928) (lf 117658213859356)) (node (lf 1433647) (lf 120410953375891) (lf 1121530463204868280) (lf 138553901154406))) (node (node (lf 11476885643) (lf 16711622839) (lf 123709890977997) (lf 3211591)) (node (lf 3959660571) (lf 5973352521) (lf 13282160193960348811304) (lf 3252619)) (node (lf 3825541159) (lf 113813011087502) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 96768768655502) (lf 14295916693) (lf 8658067577) (lf 96768768655502))) (node (node (lf 5301985295) (lf 2072763) (lf 6510338127) (lf 3490135)) (node (lf 981886983818403986) (lf 58829979639883) (lf 130307900334283) (lf 3539327)) (node (lf 32438747504683) (lf 123709085573321) (lf 13724936103172250435636) (lf 119860592590926)) (node (lf 132503030849681) (lf 14564384967) (lf 3514795) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 1089973376620331187) (lf 12765570287955625001034) (lf 3440943)) (node (lf 3422740499) (lf 12349472928) (lf 123709555343520) (lf 3424615)) (node (lf 53328528777233) (lf 6241787981) (lf 139104127639725) (lf 1753174)) (node (lf 3288703019) (lf 63227623530515) (lf 70926621122649) (lf 136354072559706))) (node (node (lf 1812062219) (lf 11437260579666835849238) (lf 53332555816989) (lf 3391803)) (node (lf 47832446984211) (lf 118211393167559) (lf 128108608413863) (lf 3285391)) (node (lf 56628540203047) (lf 12322848423588720623686) (lf 132507057660081) (lf 128653330300956)) (node (lf 34637770743847) (lf 1089988771796639890) (lf 1711438235534524524) (lf 138554169589866))) (node (node (lf 918828892453707914) (lf 1531963) (lf 121510733455517) (lf 3440975)) (node (lf 50031738724379) (lf 15638012103) (lf 132506789404841) (lf 3187075)) (node (lf 7046897705) (lf 62128917192783) (lf 134706483716307) (lf 138550679928886)) (node (lf 62125695688749) (lf 16443482325) (lf 8658034785) (lf 62125695688749))) (node (node (lf 113809185431687) (lf 1482909) (lf 778331) (lf 3473755)) (node (lf 10805813403) (lf 12175328513094859710474) (lf 129758144315562) (lf 102264245534736)) (node (lf 58827831894059) (lf 123709085573265) (lf 1117027414004367540) (lf 131955220676686)) (node (lf 132503030800529) (lf 53332287348821) (lf 3244315) (lf 132503030800529)))) (node (node (node (lf 9597689991) (lf 3825639475) (lf 121510733439179) (lf 3178801)) (node (lf 5570453523) (lf 1745097) (lf 194621209362531) (lf 3211625)) (node (lf 15100813457) (lf 14832738507) (lf 1135037413930401964) (lf 1917034)) (node (lf 1417387) (lf 63228026183699) (lf 13872528070710125199448) (lf 131956428636256))) (node (node (lf 5033385995) (lf 828762948696850582) (lf 68725987057749) (lf 3522875)) (node (lf 118209782145171) (lf 118211393151111) (lf 1044962122311188646) (lf 3482023)) (node (lf 100617059377319) (lf 12322848423038629232654) (lf 132506990543024) (lf 138548935098396)) (node (lf 11142112670088899641358) (lf 6241820755) (lf 16980549869) (lf 136355683172466))) (node (node (lf 1140973575) (lf 1414164371814563866) (lf 139103322218709) (lf 3244369)) (node (lf 6107127819) (lf 15638143177) (lf 1117024664621465768) (lf 3416479)) (node (lf 15637749927) (lf 62127843418129) (lf 1099011914909499570) (lf 123157785346106)) (node (lf 11216124826914660876304) (lf 48934106488855) (lf 3195139) (lf 11216124826914660876304))) (node (node (lf 783705509597364358) (lf 2072733) (lf 1843297) (lf 3318163)) (node (lf 2214780943) (lf 129207314784459) (lf 62129722712141) (lf 123154966773776)) (node (lf 10994736881380184383498) (lf 132505178579089) (lf 2040039) (lf 123159664394326)) (node (lf 63225610018867) (lf 66526426882121) (lf 3473695) (lf 63225610018867)))) (node (node (node (lf 11208417415) (lf 1515701) (lf 990912328639266970) (lf 3408183)) (node (lf 12013756563) (lf 47834058006599) (lf 1892455) (lf 3391851)) (node (lf 1482921) (lf 15906513101) (lf 62129722695729) (lf 2064508)) (node (lf 15906250925) (lf 133605361361107) (lf 16712114393) (lf 128658296356966))) (node (node (lf 13624254603) (lf 1405154423445291048) (lf 68725987057693) (lf 3195205)) (node (lf 117659959222406) (lf 1646665) (lf 62129454243881) (lf 3473779)) (node (lf 819750800968704134) (lf 114363102478534) (lf 64329148555315) (lf 113261912113206)) (node (lf 96218744414351) (lf 7852499029) (lf 1056863) (lf 96218744414351))) (node (node (lf 3154239499) (lf 102816283967642) (lf 139103322218653) (lf 3359063)) (node (lf 120409073885339) (lf 1663051) (lf 1630362445917470794) (lf 3408255)) (node (lf 15637881001) (lf 101553901283135817486237712) (lf 66528306159669) (lf 133053390143546)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 3326211) (lf 97318524493969))) (node (node (lf 114909770817679) (lf 516155) (lf 106390194929471084095471648) (lf 3490145)) (node (lf 10551960982613844508694) (lf 129207314768011) (lf 68727060930637) (lf 133050571571216)) (node (lf 102816082649227) (lf 132506252353681) (lf 1990871) (lf 133055269191766)) (node (lf 63225878470707) (lf 123709622509769) (lf 3195173) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cee37b81d30e75 0xd0a3dec2d30535 0x6d23dfc3470596 0x1b7434547c180b2) (w 0x1f0e36e85f08d17 0x1a3c3e2c6cd0c1d 0x1e4c25d879a8f8f 0x1f2e25d87148f93)) (q (w 0x1b2a3e6c04300ed 0x1b3435947cf8d9a 0x3643ab46b38d96 0x1f46366867c8d97) (w 0x165a3e9c4690901 0x3643ac47d58976 0x1f0c33c47d78f0e 0x17ac36d85c48fb3))) (q (q (w 0x1f7636e86788fb7 0x19e43efc6dd0db5 0x1f8e24087e18b8a 0x1be2316c6dd0c59) (w 0x1a423f2c7a106ba 0x1f9e25586918bca 0x1b223f4c0590df1 0x1f542e287df8fbe)) (q (w 0x1fb617c841c8fd7 0x1ac23f7c3150f79 0x1fce36d87f18dba 0xd961b2836b0535) (w 0x1aaa1b5c5e90bf5 0xa4c28186410d8e 0x1fd60c081c88a07 0x13aa3fbc12f0365)))) (q (q (q (w 0x17122a7c41d0a9e 0x17a437347f98dca 0x17da2fdc5fb0b8a 0xd123fdc6110d6e) (w 0x5440a147fd853a 0x4023ffc1c50392 0x5bc0da480181b2 0x201610580089007)) (q (w 0xa6a403c36f0689 0xaee16582bb06c6 0x20260e2804509dd 0x14ca405c7fb0201) (w 0xf043f7480d8a0e 0x108c210848b091a 0x9dc1328762901f 0x204e0bf80089023))) (q (q (w 0x205636a86d70cf5 0x1b4a40bc36d091d 0x1a0433f45eb8bd6 0x194635b86509033) (w 0x123a40dc1ed051d 0x1a04329481d86f2 0x48a40fc6130ca7 0x178c310482184e2)) (q (w 0x3f43ec847e8bc7 0x1b7433540fd88d2 0x1f662f386348cd7 0x17cc411c6d70c5d) (w 0x1f663ec8670904b 0x1912413c66b0da5 0x20a630182930bc2 0x115c415c3670535))))) (q (q (q (q (w 0x20b6245848f08b6 0x20aa417c2b5067d 0x1b842e2482b888e 0x116c22b829a8dc3) (w 0x114417984229063 0x20d62f286109067 0x39e074800701cd 0x188a074c3610535)) (q (w 0x188e2fc822f0bce 0x17d441bc6cd0cc5 0x197e36e865e9073 0x16f22f8c7f10be1) (w 0x20ee14d856f063e 0x171430886b70dc5 0x185241ec1b70c23 0x20dc32746158bd2))) (q (q (w 0x2106228829a907f 0x1d143a083f50e99 0x210e32f86788e83 0x17e2422c6d70da9) (w 0x19fc23f45f98bce 0x77409145e78bce 0x211e0ec81228cff 0x180a424c63d0525)) (q (w 0x108a2f0c11b0bc2 0x774423460385f6 0x17fe2ff811a908f 0x13ba425c1810385) (w 0x160c38a484d8302 0x187e411861e909f 0x1c52428c23104aa 0xde441848538926)))) (q (q (q (w 0x215e36b866c90ab 0x19442fb48598cc2 0x171c3cd485b866a 0x17443cd485d8b96) (w 0x173c3a6485f8b9a 0x1f1431048618e8a 0x1c7c2e487188c43 0xcfc02280768f8b)) (q (w 0xbec20e4863868a 0x1e8c1c8878690cb 0x14dc0cc81c290cf 0x12a2434c36d03b6) (w 0x124c3ca486b8976 0x1cac064878490db 0x6dc3fd810290df 0xaec29c4871850a))) (q (q (w 0x14d416a84da8577 0x7740e348738a6e 0x31c3964875826e 0x1a0437248778eb2) (w 0x21e62fd81028dcb 0x217c3cb85cf0f65 0xb4c16b853890bf 0x17962f286b490f7)) (q (w 0x1cac3ce84350f09 0x1b7636e869c8d6b 0x93243ec16f04ad 0x1af243fc11d0242) (w 0x220e31888818d9a 0xd141a383150609 0xf40218080910b 0x1a763f8869c807b)))))) (q (q (q (q (q (w 0x145a3f8c4f30a69 0x221e29c8535063e 0x136c29c488982be 0x145c14a831f1117) (w 0xc5c181488d90e6 0x1e1a447c421084a 0x1b4a448c743025e 0x17ac35c48938dba)) (q (w 0x16fc0ff85450b62 0x11a623487128bd7 0x167235cc21f04f1 0x1a7427148958d92) (w 0x22661a48344912f 0x6e244dc1950245 0x65c0c546218c42 0x1b3c2e9489d84be))) (q (q (w 0x46c00085fd113f 0x228e0b481711143 0x223a452c6d70d75 0x5bc0dc48a7874e) (w 0x1aec36b868c9153 0x1e942c187808d1b 0x15dc2bc87788d77 0x15e438746bb8d76)) (q (w 0x22b616f84de9157 0x22be2ba85790efd 0x22bc3db857f0f01 0x17542e98000915f) (w 0x175616582bc8ba7 0x8c2458c55b0a8d 0x187e0ff82530c3e 0x17561a385d50685)))) (q (q (q (w 0x18320cac1950319 0x22d631788b38dae 0x6560e48195038d 0x22de08e811f04f1) (w 0x84245cc16f0e15 0x224c27248bb843a 0x22fe1b4829a917b 0xe74191833f0a32)) (q (w 0xfa6212842307d2 0x16c22f4c5e90c6d 0x4bc25546378ab6 0x18b631686d29183) (w 0x13c2461c43f0b59 0x16ba462c0470092 0xbe41a348c789e6 0x13ac0cc83e89193))) (q (q (w 0x15fc24e82f909e2 0xb541c143e98b06 0x13c2465c5350a6e 0x14a2466c043008a) (w 0x13b2467c35d03a6 0x6040e248d18a0e 0x23561ae852891a7 0x1c3a46bc5070b79)) (q (w 0x5440a048d98b0e 0x15dc2ba849c91b7 0x16042c2849c91bb 0x2106226884091bf) (w 0x238607083a70849 0x1a8a471c0e10841 0x66c0e248e58d6e 0x5440e248e7832e))))) (q (q (q (q (w 0x23ae02381c891d3 0x23b62de82230add 0x138a477c1ff04a9 0x1b5c34f48f182de) (w 0x83610e820c91e7 0x145247ac3690689 0x124c272452f8a5e 0x1aec24988ae91ef)) (q (w 0x1af436686a0915f 0x94a350c54309be 0x133429946bd8bd2 0x1a7e459869e91f3) (w 0x48a32cc6cf0cb1 0x156c3b948b38a26 0x20ae222882a91f7 0x122247ec48b091e))) (q (q (w 0x72c0e348ff86da 0xb4416781629203 0x241627a85b29207 0x149a483c3a50849) (w 0x1b34347490989ea 0x1b3615a83468d1f 0xa6a485c4470535 0xabc19f490d8792)) (q (w 0x14dc0ad84da921f 0xffc14d49118a66 0xdb429b491387fa 0x245e202829a922b) (w 0xfaa48cc2cd0535 0x246e18b84171226 0x1932485c4451215 0x138a317c62f0dae)))) (q (q (q (w 0x1b6636c864d91ca 0x16f448ec1a30a29 0x3a61b380e8923f 0xa3a490c36d067d) (w 0x227c31e4923843e 0x228231ec2930002 0x15ca44fc1f503fa 0x11822b9c5b90446)) (q (w 0xa6a492c26704ca 0xc74245437986f2 0xa642048927891e 0xdec14d4929852a) (w 0x20a6414811a9257 0x24b624682d30915 0xaf2497c3cb0b79 0x9c14d49039206))) (q (q (w 0x24c61ae8480804f 0x24ce020801b0011 0x1bb249ac2f9067d 0x17ca39cc73900b2) (w 0xdd424649378dae 0x1f7c2cd4939822e 0x1f7e2ad859b8b8a 0x1b7a3f0c7e108f9)) (q (w 0x1714207893b90ae 0x15fc2c1849c927b 0xb84174863c927f 0xba60d185bc85c3) (w 0x108420e80490605 0x122c08983849283 0x250e14c82970912 0x14d24a2c3230a2d))))))) (q (q (q (q (q (q (w 0x13d426f494783da 0xf7c42184809293 0x36413f80fe9087 0x19b649b866c9297) (w 0xde248bc403122d 0x324209437986e6 0x67c4a2493785ce 0x19ba4a6c5390a66)) (q (w 0x139420786a30d6e 0x31c07f46a385ce 0x42438246b784fe 0x5c015494f8dd2) (w 0x104a00bc08b010e 0x23a40e44951885a 0x124020834291d3 0x150c34086c092a7))) (q (q (w 0x18e432546c18ce2 0xbbe00082ef0bbe 0x148a4aac50d09d5 0x48a4abc4bd06b2) (w 0x92c09149598a16 0x198c3e8847c92b7 0x1f461a684808cc7 0x1b962e286e50ccd)) (q (w 0x1b7c2e2495d87be 0x25860cc818692bf 0x1f824b1c43f0fc1 0x1b5c36f4965885a) (w 0x16b436ac5c50daa 0x191632282928daf 0xa3a36fc2450245 0x1b4c2d7496782ba)))) (q (q (q (w 0x14640cc84f092d3 0x1b6c3ee847a92d7 0x199e34086668db7 0x1f7605a828312b9) (w 0x1b9a014c02902c5 0x171412c81638bd2 0x189631d862492bb 0x18ee2e2822d0dce)) (q (w 0x25b61a1801d067d 0xa3a4b7c239051d 0x25c60f6853902be 0x8c24b9c36d12d9) (w 0x25b415e49758c4a 0x86c2b24977867e 0x25e605a80fe8acb 0x25ee191831f0911))) (q (q (w 0x12923f9c7f30b89 0x20dc1ee497d8976 0x1904149467d8cfa 0x25fe00d83448c83) (w 0x25da4c0c0d904b1 0x260e14d80e905ea 0x261617b84470839 0xa4a4c3c0d90825)) (q (w 0x64c28146438c86 0x12ac0a484c88a07 0x1b6c2e24149894a 0x262626981228db7) (w 0x19c21c4c38905c1 0x38c21246718d02 0x58e0b185c48d03 0xc024c5c0b50459))))) (q (q (q (q (w 0x263627684eb0096 0x16f20b1c16304a9 0x26462b4898f88ae 0x24ee2e2893b0821) (w 0x264e24683c9091d 0x224cac2a5065d 0x16c08049978136 0x16c42d81009333)) (q (w 0x15ce1e7857290b7 0x252a3eac5cd0fa9 0x118c4a8494b88de 0x24c62e8893092a3) (w 0x250a4bcc28312f1 0x9ec428494388b2 0x1196232884290a3 0x216a231c46312c9))) (q (q (w 0x1774000484388ea 0x177e2ef80008bbb 0x22ebc5d70001 0x176c00045d98bb2) (w 0x176e2fe811a8003 0xa4a08dc6010235 0x1b9c2e242938c7e 0x171637185c48bfb)) (q (w 0x1822300c6cf0d09 0x1b442eb46098d9e 0x17fe36885fe8baf 0x1762149c6d10525) (w 0x1b1c32045d98d8e 0x635780008c7f 0x190a2eec6770bb9 0x18e430e46418cee)))) (q (q (q (w 0x177e31c85de8c3b 0x25e2297c31f0a5d 0x9f443e463988e6 0x118e2e5846284fb) (w 0xcfa321c4730fb9 0x3e419b4677853a 0x20dc328841507c2 0x257c37085c510ae)) (q (w 0x1abe0cb81228d0b 0x222a363c2e71329 0x1b3e28b819f023a 0x33c12a46d19222) (w 0x1b9e19185368dc7 0x1f7626084c31051 0x216e00380a11139 0x48a43ec7f30a4d))) (q (q (w 0x177430d488b83da 0x25e6179897692cb 0x18e241fc83f066d 0x144448849958192) (w 0x267642c84149337 0xcfc4cfc0450609 0x67c28b49a1868a 0x263a4d1c5330a72)) (q (w 0x2b42ef498f923a 0x257a4d2c1030166 0x177c34449a790ae 0x12324d5c4971353) (w 0x11741ba89ad8226 0x26c6021818a935f 0x21f24d9c5df0cb9 0xc5420e487d89ea)))))) (q (q (q (q (q (w 0x26de2678122936b 0x26e63fc85f901fd 0x10424ddc39705c1 0x9244ad4827904e) (w 0x25be0e5896e92b7 0x26f606788270b61 0x11400182bd0689 0x66428c49bf860a)) (q (w 0x25ae4b584ea9383 0x26324e1c8a50a85 0x239433249c58a0e 0xa9424983db09be) (w 0x224e3c39105ce 0x106e20d895312da 0xbba4a9c3490919 0x10d44de42ef861a))) (q (q (w 0x27261378122937b 0x140628084ff1051 0x148a4e5c4fd1051 0x87c09147f38fe6) (w 0x177c32482ac939b 0x25ae17c896a855b 0x273e06484350821 0x13aa360c6c1081d)) (q (w 0xb9c49e49d1862e 0x1b6e1a786da927b 0x1ab24e9c5df0c91 0xf2449746ad8bc2) (w 0x16b24eac8ed125f 0x12542a249d789ea 0xb3c165853293b3 0x14dc16a853493b7)))) (q (q (q (w 0x277e0f8853893bb 0x15962cb85650b39 0x1676187830b065d 0x13aa4f0c6870929) (w 0x140a4f1c50905ee 0x12ec29185290626 0xc4c18584de8a07 0x16c440a847c93cb)) (q (w 0x275e2ad89d693cf 0x27a607182ff0845 0x181e2ee86070269 0x97a33ec67d08f9) (w 0xb5c40648bb9176 0x2841d749eb85a6 0xbdc4c289ed8846 0x12324f7c299088e))) (q (q (w 0xa941ed49f186f2 0x216e051885a93e7 0x122a4fac4ff0a45 0x268a4fbc9f107fa) (w 0x108a4fcc295099a 0x1c05089fb8606 0x12724fec941075e 0x141c406898d099a)) (q (w 0x114c227829a93ff 0x114e0f8828e889f 0x13ac27883231381 0x179e2f387f89383) (w 0xf8240ac8150b65 0x1ef2500c395015a 0x14ca3dec3c9063a 0x27b420e4a038a12))))) (q (q (q (q (w 0xbde17b895493db 0x150a4aac5df0c95 0x12a2502c6e11102 0x88c2b84a078972) (w 0x282e1bc880c9413 0x27ca1c6c38d1375 0xde450149bb8722 0x1b9637289ba93e7)) (q (w 0xbc2501c31d0535 0xa644f6495592aa 0x25da506c96b1382 0x1fb2507c33f059a) (w 0x8642b34a118782 0x1fb22b3c5430a92 0x11fa509c3cf078a 0x2692087c35d021e))) (q (q (w 0x283250ac101018a 0x113c2114a0d85f2 0xa6c28688ec942f 0x286602183428a1b) (w 0x106a508c3c91421 0xbe43f684230142 0x5432382aa8837 0x2082323c4a70526)) (q (w 0x4ac2534a1b84ea 0x2d4081412b8986 0x287616f83428987 0x109250fc3171219) (w 0x14ca510c3ab01c2 0xd8c45f4a238632 0xda426889a2917f 0x24bc14d4a258536)))) (q (q (q (w 0xd12513c50713d6 0x267e15a882f133e 0xd0c367c3190d9d 0x288c4d14a299222) (w 0x1b3e36789109447 0x97a515c4cf128d 0x19043624a2d8416 0xa6428888ec8d8b)) (q (w 0x28be17585de91db 0x247209fc151027d 0xf7248ec5bd063e 0xe441ed4a318722) (w 0x1f663ec82569467 0x245c200844713d9 0x1436418850c946b 0x268251bc2cd1341))) (q (q (w 0x28e614a82cd13d6 0x20c230ec61d0c89 0x28ee247848d080a 0x198251ec6530d49) (w 0x7a444546619386 0x28fe2f482569387 0x290614d83230a65 0x2502521c51312b5)) (q (w 0xd8448b4a458782 0x292622488fe948f 0x10fc40ac81508f9 0x293613081229497) (w 0x14024f3c43f13cd 0x18da280c5630ac2 0x158633d88450b82 0x97a2b1c0cf0821)))))))) (q (q (q (q (q (q (q (w 0xfe44144a4f8302 0x34406a85de94a3 0x34c06b85dc94a7 0x117422c829a94ab) (w 0x296610e825e94af 0x4fe00d81bd027d 0x48a0dec06d038d 0x2252dc26f04e6)) (q (w 0x1cc1a34a5d80ea 0x298601181c894bf 0x28621180a10839 0x298e20189f3122d) (w 0x29961e483c10841 0x299e24d85570b11 0x26ea534c92d0811 0x26ea41fc2a5107e))) (q (q (w 0x10224cec391133a 0xc641804a6b8796 0x1592536c4f109da 0xdbc24645658d8a) (w 0xd1418b89188d8b 0x1c40e349198686 0x58416d801694df 0x55c0a140178116)) (q (w 0x29ce09d81c294e3 0x13253ac2631499 0x402026c0f10342 0x15ba53bc0c908de) (w 0xd122b7c54d078a 0x108253cc2b700de 0x1a3c2534a7b9082 0x29fe1b4833e94fb)))) (q (q (q (w 0x21ca346c68d0a85 0xe0a540c11d03b6 0xf0c5014a83862a 0x632501c4250846) (w 0x6543ff8143023a 0x22ea542c7ff008e 0x26a424c4a8782fe 0x22d645a82569353)) (q (w 0x13aa544c3230a31 0x138a4b0c4f112c2 0xa742554a8b8d3e 0xd0c1658a02951b) (w 0xbe427842cb868e 0x4c409488a0951f 0x2a460e986ee8253 0x151a549c1ff0a8d))) (q (q (w 0x18540d94a95914a 0x2a660ff822a952f 0x14622dcc5b91411 0x20cc14d4a098346) (w 0xebc1e184229067 0x5b44504a9b8d02 0xf0c1d74a9d82ce 0x2a860978792953f)) (q (w 0xd1247ac2b311e9 0x268e1b489a3059e 0x9ee13d81f504a5 0x2a8e247845901d1) (w 0x246624789931231 0x20c2552c36f0d8a 0x28dc4184aa78562 0x291c2464aa98f7a))))) (q (q (q (q (w 0x2ab616782bc9557 0x84a557c4f50b5d 0xb3415e4213843a 0x2ace24985449563) (w 0x2ad6276831909e1 0x2ade03380590de1 0x6e255cc2a50669 0x19c43c46118c22)) (q (w 0x20f6097883c9577 0x1cc2550caa10e89 0xf7255ec7b512c6 0x10b438f4abf816a) (w 0x1c92561c7111583 0x1cc2562c751018e 0x11f2563c75d018e 0x142c2764ac9887e))) (q (q (w 0x2b361ae86e89597 0xcca567c5c90a45 0x28242764ad1869e 0x1af42fe4a09956a) (w 0x2b4e2ee860a8d7b 0x16043dc4ad582ea 0x24cc0e14ad78e9e 0xe444de4933838a)) (q (w 0x5640a981c2937b 0x144e2898a8095b3 0x143e0bd850f09d9 0x2a060ac81530381) (w 0x2b6e1a8835d0edd 0x2b76216842f0e6d 0x48a56fc50b10e5 0xde429c4ae18486)))) (q (q (q (w 0x2b96283853495c7 0x2b82573c1530285 0x10fc3c84ae1848a 0x1bfa56ecadd0e52) (w 0x1e32574c7030ab6 0x84412f4aeb8ab6 0x2bbe152873e95db 0x1d1a331c6631461)) (q (w 0xc840274af18926 0x19f2040c0810112 0x241a190c5c30b82 0xa0c384467d808a) (w 0x7640ee8a4c95e7 0x2bd60c08a6c949b 0x299a57bc18109e1 0x2b640914af98afa))) (q (q (w 0x2bf6131826115f7 0x2bfe14a829708c1 0x24b235acadd0d69 0x92c1474b0195fe) (w 0x109c1f6848a9607 0x70c0c08886960b 0x6f609c81bc960f 0x71a1bac3751255)) (q (w 0x48a495c019003e 0x2b2a584c1e103b6 0xd3c23f4b0b82f6 0x71c021818c961b) (w 0x54c08e8ad9161f 0x12ec2924b1182b2 0xa5c1bc89f89627 0x2c5611188d693f3)))))) (q (q (q (q (q (w 0x392265c4cb0a69 0xde42444b178092 0x2c6e1b881189633 0x104a334c6150cd1) (w 0xdf414d4b1d85ce 0x2c6e1b68b1a86fb 0x1a342524b1f8a6e 0x172427a87f28d1b)) (q (w 0x2c860b784e08fe7 0x6da591c2ff0011 0xbe41a14b25903e 0x1e742e787ba964f) (w 0x1f9c2e2485d90ba 0x236438447e78926 0x1c741fa87129653 0x2cb6122828e9657))) (q (q (w 0xa641c24b2f83ba 0x2cac3874b31852e 0x2cd617387ae9667 0x122259bc0430385) (w 0x4f44394b398692 0x4740cb81a30386 0x20260c188089677 0x2ada59bcb37038d)) (q (w 0x71a59ec36d06fe 0x268a59fc15b02ae 0xc143df49a3852a 0x134c4434305852a) (w 0x109c21086b49683 0x1d2c1a7873e9687 0x2d1e01f804e968b 0x203a5a4c0c70e41)))) (q (q (q (w 0xff40744b4b8896 0x244c2474b4d891a 0x2d46033873e969f 0x2d4e322805f0bbd) (w 0x16e20cfc19f0a5d 0x11bc4c343cf879e 0x16e62e489088a5f 0x241231bc5c70c6d)) (q (w 0x11cc55f49098b92 0x28c62358a30930f 0x1b1a49bc46d126d 0x11bc4e746c788da) (w 0x266623a8998939f 0x26ea400c46f1001 0x11cc50049bb88da 0x28e61698a389403))) (q (q (w 0x2c32261c4730985 0x11b43724abf8ba2 0x2b7e08e8ade8dcb 0x1faa586c11d1681) (w 0x171c3ef47eb8b9a 0x1a8e23686a28fbf 0x1b6a4bcc29512f1 0x11b44ce46db8ba2)) (q (w 0x269623989a4933b 0x1a1251ac4031469 0x1405f468588ea 0x17444ab40bd817a) (w 0x200613f8800817f 0x130a4abc46b1465 0x119c56844c38506 0x2afe2338abe9467))))) (q (q (q (q (w 0x2a1a4ebc5cd13ad 0x119c36d4a87800e 0x24f6236893c8db7 0x20fa4ffc29513fd) (w 0x11c44e3483f88e2 0x140e2e68502938f 0x2b462ec85ed00d1 0x2d063ce810b0e6d)) (q (w 0x2d56001800501c9 0x129a5abc4270841 0xbe41654b598926 0x20a627b882896b7) (w 0x12be01184af14e1 0x292e2e185c11495 0x12c0ccc1990319 0x2cdc0cc4b5d89d2))) (q (q (w 0x2bfc58c41998386 0x4940e34b5f926a 0xb9c41f4b6180a2 0xa3c1398ae096c7) (w 0x1dcc15287a696cb 0x8dc2c0821296cf 0x279a109c0050032 0x24224f3c5c30b82)) (q (w 0xaf25b4c67b108a 0x12c2ea4b6b860a 0x2dbe023893296db 0x8fe2ff8629047d) (w 0x17fe3d384bb0f75 0x123a314c2a50e19 0x2436494848d121a 0x13b4275804b030d)))) (q (q (q (w 0x1bdc1a98768830f 0x1efe17c87be96e3 0x2dce2768ab50a31 0x2dd63d184bb0f6d) (w 0xbf600182fd0ba9 0x1e643c28a310eed 0x1dfc2ad878296ef 0x2dee17384e496f3)) (q (w 0xcfa363c3490d8d 0x25ec4bb8b7d87ce 0xdb429b86d10d9e 0x140f2811700f2) (w 0x1b4c32f8b7696ff 0x2e062e085b31496 0x1ebc3b989c70f21 0x2b5e56b87a70f06))) (q (q (w 0x1ccc39789c70e51 0x2e0439687250e4e 0x223c29b84f315ae 0x2ccc5a1807100fe) (w 0x13542c08b7f0232 0x6045838b0d099e 0x48c12f8875026e 0x98c133826104ca)) (q (w 0x41c003828303ca 0x2dfe0bd81c295af 0x27405b8ad70e15 0x9fc05480990136) (w 0x91c59d409b95e6 0x7941478af315c2 0x2411a8b36816f 0x2dc04d81e51256))))))) (q (q (q (q (q (q (w 0xae16d802a846b 0x24ac04d82350171 0x13a04dc0b703ca 0x4dc53a40b7864a) (w 0x8d657981e50386 0x96c53a8137046d 0x26c11a817915c2 0x9fc385409b95e6)) (q (w 0xa204dc09b046b 0x13a419f852b06d2 0x14dc19d84ea8053 0xa6481802905b7) (w 0x26e04d82850e0d 0xc96147826315c1 0x2b5e3da855b0f61 0x2b8639a84350f1d))) (q (q (w 0x1d325c0c4350e21 0x12ec2cc4b838ab6 0x31406185de970b 0x170c2e0810e970f) (w 0x2e2617f8680821f 0x18da5c5c1e70389 0xe442e18435104e 0x2d5e1c38b56904f)) (q (w 0x2e362e386d50c6d 0x24525c7cb1b0a71 0x7745394b9183da 0x2e5607089329727) (w 0x2e5e1e784830b4d 0x2bea116c1ff0459 0x194c19b4afb843e 0x12c4834b998ff2)))) (q (q (q (w 0x11cc3874b9b808e 0x2e7e2be871a973b 0x11cc5d0c5830e1d 0x59445e86369747) (w 0x156c2f5870b04be 0x265c59485790e3a 0x246c20c82fb0032 0x109c19f834505be)) (q (w 0x124c1e984490e3e 0x2e8c38a857f0e36 0x2e7415789350e2e 0x11a422384450536) (w 0x17ae23787108833 0x15fc38d44198832 0x17aa4cbc55b1237 0x106623484191056))) (q (q (w 0x10645d1c4750e19 0x1dac097873e8833 0x2e9e0638728974b 0x200a5d4c1011002) (w 0x2a2e13f816f1516 0x1d643aa8b630ea5 0x1e1a5b1c75b0ebe 0xb9c3c24bab8926)) (q (w 0xa0439e4bad8ed2 0x16dc4a34baf84fe 0x1c5a5d8ca1b09a6 0x286c0f684d315ca) (w 0x1c3c173899c9767 0x1c342bc87110e36 0x3645d3499d8e2a 0x1d424cec99d174f))))) (q (q (q (q (w 0x1d643aa8753138e 0xf044a0899d0ebe 0x13cc28885bb080e 0xfb429a887b171e) (w 0x99c2bb85a70af2 0x2c0c2ba8ae504ee 0x2ecc50d81ed09a6 0x121c2d344079762)) (q (w 0x101c29a85390b6e 0x286c0f684d31606 0x14d24ceca43080f 0x101c2d1899d050e) (w 0x101e0b281c2850f 0x2d438745a3824a 0x1cf40b78748933b 0x290e2e787e2938f))) (q (q (w 0x71254cc27f1531 0x2e3e001801b031a 0x1c225d8c0c90e45 0x1fec4004bb3933a) (w 0x1ba25dac27f036a 0x207c1994bb780b2 0x1645da481f836a 0x2a5e54b85fc976b)) (q (w 0x17125dcc3710a71 0x8ba5ddc27f0b92 0x9fc0b14bbd816a 0x2efe0fe823082c7) (w 0x2f060a3821b0235 0x273a5e1c0670ed1 0x199c5bb4bc58cda 0x2a4e1c88a92978f)))) (q (q (q (w 0xccc15282e70f3d 0x4bc3cf4bc9866a 0x2f2e0db88030e92 0x104a5e6c4f51641) (w 0x23a438347d98fb2 0x2f4609c81c6979f 0x2f4e06c80590201 0x19025dac16f1769)) (q (w 0xd544fa4641886e 0x10ec21b864493eb 0x2f5e17f84f097ab 0x19023e8c3fb0fa1) (w 0x1a1c24b46418876 0x2f6e599859a97b3 0x164629285910b5d 0x28725eec3ab11c5))) (q (q (w 0x23942704a1d80a2 0x2f8617c896c97bf 0x2f8e03582fb0685 0x25ca5f2c0d50ba5) (w 0x2a443c497385f2 0x13d45ef8bba97cf 0x2fa61bf85369777 0x16ba51fca3f0bf9)) (q (w 0x2892449c4e11126 0x12e43f84a2592f2 0x2fae1b7848e8fe3 0x123c245845906e9) (w 0x112c08a880e97db 0x2fc61b0897897df 0x4125f9c1250381 0x2fd613f8257104a)))))) (q (q (q (q (q (w 0x1ddc1ae843f0bcd 0x174a5fbc5c908d2 0x27744204bf98162 0x2ff600d8a7097f7) (w 0x12225ffc27f0fb5 0x13445714c0181d2 0x27c4201848a9807 0x2f6e2348bda980b)) (q (w 0x2c42477c27f11dd 0x2e12603c15f15ca 0x17ec4cc4b858b9a 0x12ac16284c88bf7) (w 0xc8c14d44c9894e 0x14ea604c53710f6 0x7c45dc4017802e 0x6e407c82309817))) (q (q (w 0x2ac05888a0981b 0x2f960688be4981f 0x2fe24eccbc113b1 0x30242464bf98156) (w 0x304e0f88c119326 0x227a60ac447122d 0x59c0b6812d024e 0x306621685b0982f)) (q (w 0x306e13f816f0d79 0x207260ec87f0d71 0x245c2474c1f922e 0x116422e80e91843) (w 0x123c22e89169847 0x304440b4c25891a 0x17c2ee4c1186da 0x141c29b4c2780c6)))) (q (q (q (w 0x26b61bf89ac9853 0x3022615c1170d89 0x309c08d4c2d8792 0x30c61b68538985f) (w 0x294a619c8310915 0x11c1654c3580ca 0xdf261bc4f1119a 0x5bc129437786ee)) (q (w 0x301e0f08c0686fb 0x141261cc4930a91 0x23cc27246ad8d5a 0x123a61dc49312be) (w 0x302624689931812 0x23c261ec4d50535 0x287427148f185ce 0x30fe1bd8830943b))) (q (q (w 0x22d60b788b51005 0x3106399855b0e6d 0x81a458c3911161 0x10b43c7420792ca) (w 0x17bc06d49658f76 0x1fec0dc40db8bb2 0x1d40e345ef8206 0x310e0e387068ff7)) (q (w 0x72c0288125035a 0x81e0498206835b 0x11f4240835b17a9 0x311603988e886b7) (w 0x311e030806501b5 0x132e0d1819b0995 0xa7c1f9834d08c9 0x312602884c288cb))))) (q (q (q (q (w 0x1bf2625c0590dd5 0x1bc656d86f1069e 0x43e21f8561021d 0x198a2b0c06314a9) (w 0x7bc29c4663885a 0x40a0f7c37109a6 0xf542084c4d80ce 0x16437e4c4f8ce2)) (q (w 0xc240318b5298a3 0x104c53b8397076a 0x215c163836b0822 0x257c2f385fd0fc2) (w 0x26e2163c0c9085e 0x2d4e3f087f9189e 0x313e381842d0de9 0x314e39880c90f15))) (q (q (w 0x10e621e84390c89 0x26e221ec0d916a5 0x2c9455c4b5381b2 0x2b4c0bb4b25825e) (w 0x31560b78a3e95a7 0x315e3ba80b50e85 0x29da62cc0d30c79 0xc242094c5b8bf2)) (q (w 0x10ac4af85e710ae 0x317e231874e98bb 0x10f2630c0d90e79 0x10f63c787bb085a) (w 0x58a310c6210461 0xe342084c6383fe 0x13d43b7438d8826 0x68c4434c658eda)))) (q (q (q (w 0xe2c31e4c678a6a 0x26060b7898098d3 0xbae06b82eb0829 0x2d6244dc15b1135) (w 0x26ec3cf4c6b825e 0x2f4c37d49bb8eda 0x4343754bd38eb6 0x31c13e4c6d8216)) (q (w 0x1db2637c7610e6a 0x1ea2638c7511006 0x1d42639c75d02de 0x2a443ae4c7580ce) (w 0x31de06389989523 0x1caa5a4cb490e79 0x31c3754c798212 0x2f4c3c44c7b8dde))) (q (q (w 0x31f6085870497a7 0x1d8263fc5071455 0x1ba2640c78f01b2 0x11fc386835186a2) (w 0x3216133870a9907 0x1c12643c0590ddd 0x322e38f8c89887e 0x1dca646c43f0e69)) (q (w 0x1cc2647c725087e 0x1c32648c7b5087e 0x2b046414c9380ce 0x323664687ba9583) (w 0x1c2a64acbb70201 0x2c0a64bc705018e 0xa3a64cc1eb0222 0xd3c38c4c9b8222))))))))) (q (q (q (q (q (q (q (q (w 0x327e23f8c9d8e1a 0x48a650c10d0dd1 0x91440d4ca384c6 0x329663287729037) (w 0x1e0c3c08b790b61 0x32a60888452994f 0x32ae06080510595 0xa1455d8ac51371)) (q (w 0xefe1df8564995b 0xbf22b2c507030d 0x32be17c8961119a 0x1ed43c586630f61) (w 0x10942aa89c08cc7 0x109c2de45558846 0x32ce1a787e29963 0x22da560cac10e21))) (q (q (w 0x1e4264dc1eb1936 0x2f4a65ac76301b2 0x3643774bd3850a 0x40c07f80590dea) (w 0x31be63787ac996f 0x1faa65cc34f1921 0x2ccc3be877916f2 0x1f7c3d84cbb8f02)) (q (w 0x1f543964cbd8f6a 0x5bc3d74cbf9882 0x15ec3c04cc18ec6 0x32f43d94cc38b0e) (w 0x1bf457487d4998b 0x11f23f2c7010fca 0x1eac399843f16d2 0x6142784b698f72)))) (q (q (q (w 0x22563ed8894998f 0x2252664c2750245 0x32cc3b24ccb8976 0x133c4434ccd8efa) (w 0xefa667c11d03da 0x1fac364835506b2 0x12ec3ed8a430fc2 0x48c1378c7c877f)) (q (w 0xa3c0cd86e91936 0x3243aa4cd1820e 0x12ec4674cd38e46 0x2ccc4d2835a919f) (w 0x40406a85871652 0x1f6c3fc86790bf2 0x1c7c374810d00b2 0xa1423b82250e16))) (q (q (w 0x3356011814086b7 0xd6a66bc2f912c1 0x326c4e4435b8af6 0x32243f04c9b84e6) (w 0x1c7c6688c9b1666 0x161c03e828508ee 0x2c4a03ec57b06b6 0x1c0c37d86fd09ea)) (q (w 0x1ea456b8ab286b7 0x156c5574c898f62 0x1e843d387a30f3e 0x11dc2c38bda8f47) (w 0x1c6c2ad8239050a 0x91c38e871f0b02 0x160438d407d80fa 0x90c1228cc897b7))))) (q (q (q (q (w 0x1f613b807c9937 0x258262acc550e2d 0x161417c858705fa 0x1c342c2849d18aa) (w 0x17e4080805100ce 0x1c6c16387f90e22 0x31f414281a70b02 0x1c2c03e8705018e)) (q (w 0x1adc4a5872880fb 0x25862bd871c858f 0x1f262ac4f50dad 0x2cac5944cc984ca) (w 0x3324382843f0fc2 0x162c1428477044a 0x31f24b0c9610e3e 0x6d24b0c9611992))) (q (q (w 0xd74648480b9016 0x1b243f087e30fca 0x2fdc3c14c918fb6 0xfd4379877d0e4e) (w 0x2fde2c584771922 0x1f603e826712c1 0x1faa4b0c9090f15 0x18a44334c918ab6)) (q (w 0xaa190c32107be 0x69405b402b82c2 0x69613f8254816f 0x96212ac27f04ad) (w 0x9fc129425784fe 0x96613f86e284a7 0x2ae2314c27f1005 0x11bc175447188e2)))) (q (q (q (w 0x84e00d821285d7 0x1f42237c5c913e9 0x172c461446788ce 0x1f462e68b128dc7) (w 0x233a401c27f1169 0x9fc5d448678b9a 0x1f6613f87d8916b 0x20f2461c2971805)) (q (w 0x9fc4ae483d8502 0x257613f8bca919f 0x2aea235c46b1791 0x9fc51f49f588ea) (w 0x18861408620947f 0x17ea55cc46d1731 0x11cc50a447588ea 0x17ee1428c0c88e7))) (q (q (w 0x8b250ac2831779 0x173c233422d84fe 0x262e141898a88cf 0x2c7255dc5cb1831) (w 0x9fc1be4b1388da 0x15a62b4898e86fb 0x21f24c0c27f1301 0xa144fa487d8b92)) (q (w 0x27d61408b24931f 0x1e821c6c46d0719 0x1f92236c7b31912 0xa644fd47e586ba) (w 0xebe44783af0786 0x48a1e1c1eb1659 0x1e2a4fdc2751036 0x1e1c37a878f10ce)))))) (q (q (q (q (q (w 0x2c7627a879490cf 0x1da43c28bad107d 0x2c9603e8712907f 0x13f41c581f90fb9) (w 0x2c84502854509f6 0x1714472855b0926 0x1c7a1c5c6e11102 0x1f2c38c47dd8ab6)) (q (w 0x1f6c3ee86c90b2e 0x161438d871d050a 0x7cc12f870a8f97 0x151c0b280c1018e) (w 0x22041ea81b5192a 0x1b8443c883506d6 0x1640e985c50bfa 0x1c7c38c86e90ab6))) (q (q (w 0x1c3c14287050e36 0x21e21eac71d0f96 0x186c0008c270166 0x151410b82050c32) (w 0x5da2a3c6e11102 0x6e40db860b039a 0x2cc07c85dd0dd2 0x124c25084a307be)) (q (w 0x31c2c287150a8e 0x1c1464a80c3018a 0xdac41b859b0b2e 0x1b843ee86c9106a) (w 0x8943ed85c50bfa 0x2e320bbc71b050a 0x17e423986450882 0x1641fb83f10ff2)))) (q (q (q (w 0x26f438844418dd2 0x1c6c220871e88e7 0x1c3c14281770e0a 0x45408b871d02ef) (w 0x99c2c08107164a 0x17e464b8c948883 0x45408b84410ff2 0x11061428107164a)) (q (w 0x124c27081af094d 0x128e2138b38835f 0x1bea220c57b0881 0x151e0b78c7303a6) (w 0x1a2c36e81af0fb5 0x12ec27a87d10d62 0x24a41c2890c835f 0x186611a8b8c8c17))) (q (q (w 0x1de43be81af0ef5 0x2c143ef41af8f06 0x1c2c23987048c37 0x9fc4d344738ab6) (w 0x1f2e06787368d17 0x1d841c8868b0ac5 0x1cd43dd878f15c2 0x1a2e22283788ac7)) (q (w 0x123c29d82d71219 0x186e30d8618934f 0x26f644a87df0bfd 0x2e32582c4350e09) (w 0x1e6c3cc879d0d6a 0x1640848a76965b 0x1c0c3c887371673 0x2ce43994b99850a))))) (q (q (q (q (w 0x1cce14286ff0f1a 0x165c3d4838b0eb9 0x109c24583ed0faa 0xe2e38f8b8d0ab6) (w 0x186e38f82390c35 0xf56132894f07a9 0x11041ea83c314e9 0x12343f789ec87ab)) (q (w 0x1e8c1c581ae8f1b 0x66c24e8519030e 0x69c14785850396 0xa143ed86d30d92) (w 0xf54592871d1252 0xa1438e861b0882 0x1c6c22083d5164a 0x47446f81868337))) (q (q (w 0x5de4a78176835f 0x7c4220881b14b6 0x1c721c5c71d0336 0x68c4d3837f02ee) (w 0x248c14786df04e6 0x110403e87130716 0x4a20bbc57b0336 0x2a5c10181f900aa)) (q (w 0x5bc60d862909f2 0x1f4427981af0f2a 0x1bdc3c986b1106a 0xf0c2c287db0b8a) (w 0x1e5c3ab812304fe 0x1f40d3879b0f32 0x275202ac28f0396 0x1e1a03ec5151552)))) (q (q (q (w 0x4a61ef8a31054a 0x1c5c38a86c70e21 0x149a0cdc3ed091e 0x80e27985bb12a6) (w 0x1e2203ec07d1059 0x66c5b186291376 0x1f41428ab718e2 0x1c3c38c8203035e)) (q (w 0x1ac441b88350ca2 0x16143ed86e10b8a 0x1f61428929034e 0x27543058a11033d) (w 0x1234245892d0f1a 0x17e4399419b8892 0xa140cd807d0ff2 0x9d402a81cb04ee))) (q (q (w 0x99c138828f0786 0x5dc50d81770882 0x9c44fd81771936 0x1562bd844102ee) (w 0x1f62478a371219 0x1520bbc35308e1 0x24a403e40558b02 0x1cb4067878680fb)) (q (w 0x67e224848c8337 0x1f520d7c1dd0e0d 0x329a101c7d10d66 0x19ec32f88450642) (w 0x1e4a190cc9f0cf2 0x1ddc3cc8795107e 0x2744478b430642 0x46459980bb00e2))))))) (q (q (q (q (q (q (w 0x21e40548051020e 0x97411b80a91256 0x1440c6825b04ca 0x4dc43a8b370386) (w 0x6bc08e81070e0e 0xc8612280550b0a 0x1c7c38880c9104d 0x224a1c5c7050e36)) (q (w 0x1dec3bc84f50926 0x2de43c1877f0efa 0xe2e1c5887887ab 0x1c7c24988bd1211) (w 0x110638b87190e2a 0x1eac27a86d91211 0xb7c22087b90f62 0xe2c4718425084e))) (q (q (w 0x1084570438b87aa 0x1b743698909084e 0x1e9427a849309c2 0x1edc3dd87b30f5a) (w 0x24ac05d809d0716 0x96c12e82370152 0x21d40e1805102ca 0x45413c8707026e)) (q (w 0x1542c281af0642 0x91408e811f020e 0xc8602a81ae813b 0x1d5c3aa842d0c31) (w 0xe2e13f88110ebe 0x2ddc24087e50cc5 0x1f0c3e788370cf2 0x1af21eac1030bea)))) (q (q (q (w 0x2a4385823703e6 0x2ccc1c58cbb07aa 0x1d8413f843c8717 0x28341c5879b0f02) (w 0x9e4109811100f2 0x2cdc02881650302 0x1c1c09b81c70386 0x91408e811f020e)) (q (w 0x4dc425438b893a 0x45413c870707ab 0x47408f80550716 0x2762c28321013a) (w 0x1e4c27a855b0405 0x1e743cc87970f2a 0x1c6c4de8cbc8407 0x1e5c64887928643))) (q (q (w 0x1d5a1c5c79d0f32 0x16e221ec75307ea 0x26f45ba4441912e 0x156c38d4481912a) (w 0x13d438f45198e3e 0x1c6438b87150fa2 0x1c2c13f87db0d62 0x186e31b871e8c33)) (q (w 0x43c391465f8e36 0x1d7c3ae87570dde 0x1c4a087c27f0ec6 0x198e53a810f17ee) (w 0x1c8c1fa84f51495 0x1d4c3b1875d0eae 0x1e6233dc27f0eb6 0x1ace3f587dd16d2))))) (q (q (q (q (w 0x2ccc3598abd0f2d 0x19ec3ed86d30f46 0x19ee53a8a5b020e 0x1b4c3ed8b2b1495) (w 0x41c64687350b66 0x13d452d87bb0f36 0x1e043dd87b30f5a 0x156c4f3467b8cf6)) (q (w 0x1d7c3ab872307ea 0x9fc53a87530ec6 0x98c0c08b728d67 0x1c7c4b187128d7b) (w 0x1c643ed86c9197e 0x41c35981071666 0x28343b846b394b6 0x1edc6468563157e))) (q (q (w 0x1f6c33c87b30f02 0x296c2b1c76104fe 0x19ec35e86b30f36 0x1c1c2c28107093a) (w 0x8fa33dc09d00aa 0x52c574821b03aa 0x75613f84810fd6 0x1adc24983d712f9)) (q (w 0x1e0a11fc7050e36 0x1c5c11f8b79155e 0x1a3c3ed86d303aa 0x9fc3fc85f90dc2) (w 0x1f6c36987a30e32 0x29d430c870b04fe 0x283438641d58e3a 0x1c7c063847308ea)))) (q (q (q (w 0x9fc37487050e36 0x1c74385849d0e1e 0x16140eac1d514ea 0x27433d8115022e) (w 0x8da04ec107044a 0x14412d823f97ce 0x29d409b88750386 0x41c02a87070136)) (q (w 0x11ce1458289013a 0x1e6c3dd8c8d1029 0x1b4c62085ae8c33 0x8d438987db12c6) (w 0x186438f810709e6 0xa2c083887309e6 0x27423988b71666 0x1e4014818c8c33))) (q (q (w 0x21d40e18b370426 0x9bc1398123026e 0x127414586190222 0x15423987070b0a) (w 0x1b3a014c09d0512 0x240c03c89211636 0x135412d82371256 0x21d444381c3166e)) (q (w 0x29d42c283d5026e 0x45c08a828904c6 0x14642d743d583ca 0x3102239c7db0da6) (w 0x2bac2d985af086a 0x11cc38f45198b5e 0x21cc279809b0e3a 0x7941ea8585116e)))))) (q (q (q (q (q (w 0x27401481150e0e 0x2934192402980aa 0x27602a80290e0e 0x2ccc3318c6d0405) (w 0x31b45fb42038e3a 0x158a087c10f0716 0x80c087879b18da 0x78c0ee81cb093a)) (q (w 0x31e437b410f9666 0x1614087420398da 0x1eb46468904821f 0x1b4c240879b0f76) (w 0x127427687db198a 0x2ccc11a81970346 0xc9409e81c2864b 0xa3c13c8239032e))) (q (q (w 0x2724087c10f1246 0x43c5b281d903ba 0xa402a8707013a 0x4f602a8706821f) (w 0x7740f1894f03a9 0x1543838585044a 0x15438381dd14b6 0x109c36a865e83ab)) (q (w 0x8d419083ed0916 0x8e404e810f0e3a 0x161401481d5051e 0x7944918122813b) (w 0x1c1a087c81b0e0e 0x27408781e91676 0x1c1a014c0550052 0x12ec38c4055908e)))) (q (q (q (w 0x1e741fa8782813b 0xa62c0802883ab 0x8963d081d30df1 0xaaa014c5870051) (w 0x59412a43218c92 0x2b7c0914325838a 0x10d431b438b851a 0x11ce609848e87ab)) (q (w 0x1c8c377805914ed 0x161c09e44818eaa 0x158e1338028827b 0x70a30cc16504a5) (w 0x198e09b865f961e 0x332c38a467b83ba 0xaaa359c7190e3a 0x33343bb46c793a6))) (q (q (w 0x11c41a787128dab 0x14438a86d50e1a 0x4dc43a865314de 0x2ccc08381230ff2) (w 0x9c438c811903c6 0x158c09e8275046a 0x1b5601482770052 0x21240d683570a51)) (q (w 0xf5c05685d310d6 0x1e5a0d6c00d00a6 0xd5e3d9877d07ea 0x1c2c12981f3047d) (w 0x21d40e1805102ca 0x8e41458a1b026e 0x41c2fe85e90d66 0xa409e8563046a))))) (q (q (q (q (w 0x26e40d68100846b 0x31c2fc868f0bca 0x1ba43fc86e10b8a 0xfc438a84bb0e0a) (w 0x1c74387827f07ee 0x8d438c870b020e 0x158c36a8115022e 0x8d621e8760835b)) (q (w 0x4f413a8b2f0245 0x6b601481ad04e2 0x6b211fc1250329 0x1fc03c41ad8b0e) (w 0x84c2838c2905b6 0x4dc43a867b166e 0x48c087849d048a 0x79428982710b02))) (q (q (w 0x158c0d6813d034e 0x24c2014c5850052 0x23541ad410f821a 0x24cc33e413d8976) (w 0x11c20d6cb9b038a 0xbe40504213869e 0xbe44e080a086b7 0x10f6157883287af)) (q (w 0x144e3a88b530ecd 0x28620c1c18317ad 0xe4461c45638096 0x19f64cd829a8bcb) (w 0x15962b2819711a1 0xcfc14a83191221 0xd8c33e46b39342 0xc5436743638532)))) (q (q (q (w 0x1b6647381228dab 0xcfa36fc5bb17f5 0x1042ea4733917e 0xcec18040498092) (w 0xe561ca8c688eef 0x2f8a3bcc2df11ed 0x454246477d86e2 0x244c234477f8896)) (q (w 0x1c0718a9a8f03 0x1e8e2c38b9c8f07 0x1c1a3d8c125166d 0x1a7429147c3838a) (w 0x27b22dfc5bf09be 0x19f234ec2990632 0x10043e7c3fd07fe 0xb5c51147d186da))) (q (q (w 0x1f5650782f90d9e 0x2b1413e882501f5 0xe9c47147dd8ea2 0x244c18f89d48fcb) (w 0xe7407447ef8802 0x209e0c08706902b 0x2612419c88311dd 0x244a1f2c91307ca)) (q (w 0xf8c19f42f385e6 0x2e8c23482f3083a 0xf8e5ce84690912 0x264234811501c9) (w 0x16e42f880fa907f 0x89637c822500b2 0x71c0b281cb0881 0x13d411287070392)))))))) (q (q (q (q (q (q (q (w 0x16fa112c5c30f3e 0x12ec38b84f50926 0xdb41a48719044a 0x1c6c38f846906de) (w 0x2a43d180b9003e 0x1640e58c42844b 0xdac35880fb0b72 0x1c044a486a70dba)) (q (w 0x1ecc3dd87ad115e 0x26405c8225003e 0xcec19c83eb0152 0x108420e80c105be) (w 0xf4c1b787a30b86 0x41c1a483610f02 0x11a41f1836d0b06 0x11a41f188151746))) (q (q (w 0x20543f6401f9746 0x122c2bc801e8133 0xf8c04c83610f02 0x20fa00fc4691746) (w 0xfac432848b04ce 0x10843f7841d0672 0xf8c00f80e9073a 0x17ac5ce8ba308d2)) (q (w 0x26617a8912803f 0x20bc48885091225 0x2e647f83ff0132 0x7e5ce857f003d) (w 0x3a207dc2b90011 0x8961b683610ad2 0xd0200fc419003d 0xc5c4cf42b9882e)))) (q (q (q (w 0xe7c4a042f5905e 0x2645be43398532 0x2240ce804e87c7 0x9f439e40838106) (w 0x5fc3ff419d8e92 0x105e18a830284fb 0xce220ccc1d051d 0x59c44f44419216)) (q (w 0x15fc387416d82da 0xc7e18f84ea88d3 0x1ed22b4c16f0e2d 0x1e422dcc5cd0b8e) (w 0x25843c445bf8f96 0x17ae0cc85368b87 0x17c62e385c90f65 0x2d4c43c805b0de9))) (q (q (w 0x144e00f8513003e 0x1a9e00f80d90821 0x1a9a36ec05b0e05 0x1c4a353c94b0cda) (w 0x33c3ec47819942 0x1f2e17387a3803e 0x48c3ecc1ed1605 0x212e3368b12907f)) (q (w 0x184600f812f0c21 0x2442373c31d0dcd 0x123a18ec31d0646 0x4cc435437b86f6) (w 0x220e00f8bfe90cb 0x1eea449c1151849 0x2c743cb45b98b72 0x22be0ee8b02912f))))) (q (q (q (q (w 0x22f63b3834f0f15 0x3fa46ac1e7038d 0x2772311c01f0c46 0x5bc12b48f78a0e) (w 0x1dc42e6876e84af 0x1e3c2e6878a920b 0x1e3c2e787849257 0xdee08b837a9263)) (q (w 0x25863d285cd0f41 0x1c642e683530e01 0x1c4c2e7871c86a7 0x266e0f58b0292c7) (w 0x16e24cfc5c70e39 0x2f1424045b98be2 0x12063aa87630e46 0x18422f8c9cf0e49))) (q (q (w 0x4bc37649a780ce 0x212c08049bb8df2 0x3194270484b803e 0x1e724dec7730eda) (w 0x4bc3a54897912e 0x269c3a549c98f42 0x16c37749a78f42 0x1b8600f86e093a7)) (q (w 0x1f6a4eac0ab0bbd 0x7c49d47db803e 0xf5431682589277 0x3fe00f80fe87ab) (w 0xf6a081c01f0205 0x7c23e43db803e 0x40600f810088fb 0x104a082c01f0209)))) (q (q (q (w 0x7c2084413803e 0x103e00f840e8823 0x11ea23fc01f08fd 0x7c1ef447b803e) (w 0xf8600f83e087bf 0x10521eec01f07b9 0x7c1994415803e 0xcd600f83348667)) (q (w 0xcba198c01f0661 0x7c19b432f803e 0x18b600f8878866f 0x1f82438c01f10e1) (w 0x7c3ef47e1803e 0x1ade00f86b68fbf 0x166a31dc01f0c75 0x7c2fe459b803e))) (q (q (w 0x21e600f895e8bfb 0x17123fcc01f0ff1 0x7c36045c5803e 0x233e00f88ce8d83) (w 0x16724afc01f1371 0x7c3f1459d803e 0x1fce00f87f28fc7 0x28123f3c01f0fcd)) (q (w 0x7c2f349b9803e 0x1fae00f87ea8bcf 0x1b5a40fc01f103d 0x7c45a46d7803e) (w 0x277600f8b8c916b 0x290a0b1c01f02c5 0x7c5dd49e7803e 0x281600f8c1a93f7)))))) (q (q (q (q (q (w 0x2fd243ec01f10f9 0x7c61d4a19803e 0x290e00f8a96946f 0x27d241ec01f1079) (w 0x7c62e49f5803e 0x28fe00f8a3e9497 0x318a537c01f1905 0x7c1df4a97803e)) (q (w 0x2a6e00f8bd2877f 0x332a405c01f1015 0x7c62a4aa9803e 0x2af600f8b2c955f) (w 0x4a22f7c01f0bdd 0x7c1634129803e 0x2b7e00f8cb6858f 0x2b02564c01f1591))) (q (q (w 0x7c44a4ac1803e 0x2b8600f8cac912b 0x32ca014c01f0051 0x7c5a94aeb803e) (w 0x2c6e00f8c4c961f 0x1fe200fc01f021d 0xc644df410f98b6 0x26fe1b6853712ee)) (q (w 0x1c5258ec66707bd 0x7943834b25854a 0x2cbe21a87a2965b 0x1c6a310c12f0c41) (w 0x4946214b398aea 0x11c42548051167a 0xa941a486510d22 0x2d4e41c83e09677)))) (q (q (q (w 0x4740ac89450a75 0x2d9615283e082b3 0x30123eec7dd0ed9 0x230c4854b699216) (w 0xdac0814b758516 0x17041998b778caa 0x15e45d98ab70e1a 0xf1420e82df0af6)) (q (w 0x98c09184d30b4e 0xa9433283e096f3 0x1f7438a8b7d9676 0x250425c83870fbb) (w 0x65c0d18acb0a6a 0x17045bc870f04f2 0xa2c2bb88dd050e 0xa642bd85791766))) (q (q (w 0x2c642448349156e 0x41c08a811716ea 0xe1c0c387dc96f3 0xf4438784b90a56) (w 0x15b411082610b4e 0x69c55b8b790242 0x41c2bb88dd0b82 0x2ecc1458117022a)) (q (w 0x122458c857b0af2 0x9743ac412196ea 0x280c060893311de 0x194419982df0142) (w 0x40c2f985f71046 0x1dac37c874700b6 0x11c20c3c3490b82 0x2df23eec5c116ee))))) (q (q (q (q (w 0x169c1e884b9070e 0x239c091856d0442 0x1c3c45b87dd00a2 0xd2458c8115050e) (w 0x12240908707030e 0x15e45d988c316ea 0x15dc08381170516 0x1e20c3cb390af6)) (q (w 0x2c1c46989e90272 0x98c53a84d3161a 0x61c3864221850e 0x45c09087070442) (w 0x2dd447f8b750516 0xf3c29885a68243 0x4841478c05091e 0x2da2090cb390a7a))) (q (q (w 0x1a7448b4187880a 0x61c24384830a66 0x2ce429e81210b42 0x6c0a141218af2) (w 0xa240904187838a 0x301440e890a8443 0x48609085a50442 0x50c59b8079038d)) (q (w 0x65c53a8b8e8443 0x15dc0a1801b038a 0x6321e8c287161a 0x2cdc0e1819714ea) (w 0xf461438b0d07a2 0x121e1b9852b1319 0x1042295cba71431 0xe4406485f310ae)))) (q (q (q (w 0x1d54391873d132a 0x121c24484270a56 0x15e42d0870f1766 0x121e08381651672) (w 0xdb458f84e912ed 0x14ae53185a689d3 0x15b61f083910e21 0x49425486930cce)) (q (w 0x12e42438051038e 0x13a4386852b054a 0x15e43878bb30e2a 0xa3c08a82790446) (w 0x15dc24e88c3050e 0x14f409083d10302 0x233457a44879672 0x50c53888b71862))) (q (q (w 0x4540e181c50036 0xa1c4ad828f090e 0x4841e88577093a 0x7120a1cb390a7a) (w 0x14d4243c1c317fa 0xf440a1850b02f6 0xe442f841438aee 0xf463b287730ece)) (q (w 0x11ae173846b0ef5 0x11ac3c384710ee9 0x209453b446b8666 0x1dd4393875304b2) (w 0x1d541c8848084b3 0x12a609087108903 0x13a607f894b1761 0x2d9c15289cf0e59))))))) (q (q (q (q (q (q (w 0xf461c883d307a2 0x248421382df081d 0xfb414e83d111fe 0x215c41b8a3107c2) (w 0x15dc27485f30bea 0x48414385c10722 0x14ae08381151672 0x12a4295857b1765)) (q (w 0x2e92254c70f07a6 0x20d432881b9066a 0x15e4254452b8b82 0x11c41e887868953) (w 0x2e9442b86510a56 0x40c2f785f30bee 0x1c57643d18b82 0xf440b28a6d118a))) (q (q (w 0x30c429c8ab70692 0x98409184d3161a 0x45c08a81070516 0x15ec5d98121050e) (w 0x15e459c853d0952 0x40a1e8c57711ba 0x14ae0da86130bf2 0xf422d2c0590de9)) (q (w 0x15e438784a904c6 0x7940a143d18e0e 0x40a0a1c57b07a2 0x16408143d180b6) (w 0xb9c0b7881e8953 0x11fc18985268be3 0x1a4e1aa86790d62 0x1d961a5842b08fd)))) (q (q (q (w 0x14aa3eec0c70201 0x25431e452b80b2 0x206423d481f876e 0x11ee2e783f50ff2) (w 0x414461c36b0bf9 0x273e60b81b692ef 0x233a4f4c00716dd 0xc543bb4a6d82de)) (q (w 0xb4c16689348eef 0xa140e987c085a7 0x29de204897a8f83 0x2961d680a70149) (w 0x29e276850b1411 0xdcc4f984cf0cf9 0x282a1d6c2950532 0xe4420a450b987a))) (q (q (w 0x20ce4198a928cfb 0x1c1a4f9c4930f59 0x19b420a4a0b83c2 0x2a4e18b83008cdb) (w 0x402334c66907c1 0x2da32ac65506d6 0xfe1a18085007e 0x634001807316d9)) (q (w 0xc5b640b78312 0x26820c4c18b1362 0x70c38349b1954e 0x61e0c381c2954f) (w 0x19b6064866d1329 0x1c1a499c9330e0d 0x20e41ee49958392 0x155c46f8af89073))))) (q (q (q (q (w 0x2be622489fc95db 0xf6a58fc45b11d9 0x15ac2d346618cc2 0x207640e8c3296d3) (w 0x2db628885071281 0x1c1a5b7c8dd09d5 0x1a5c0a44b099612 0xb8c35f82930d22)) (q (w 0x1a842a185930592 0x124c152868d0cc2 0x20c424289fe8527 0x195419942e38892) (w 0x107453d82df0182 0x12241a483328b27 0x212c2fb84270ca2 0x40232ac2e70202))) (q (q (w 0x20f439e466180b2 0x1042346c95d0eb2 0x209412a46978722 0x1afe1c883e08d43) (w 0xb1e16384e90ea9 0x2632274c5791765 0x1e2412c4eb062a 0x199c1f0484b8036)) (q (w 0x2a5654a887892bb 0x10c420a82eb18b1 0xa9c14f88570866 0xb9c3428879127a) (w 0x45c1e18a1a85d7 0x4dc59b80788787 0xe44175413790ea 0x1a16033810485d7)))) (q (q (q (w 0x1054082832d07c1 0x2dd61b88536966f 0x6040f28afd051d 0x2dde17c842495fb) (w 0x11f2326c64d0b89 0x133c29c4b79885a 0x2df647285c4899f 0x17245c6c7db12d1)) (q (w 0x28c1084b9b89ea 0x2e8e1ae847e973b 0x24e419c892d0535 0x23425d4cc2b022e) (w 0x13345714bad8302 0x48a266c83108ae 0x4fc1a24bb19456 0xb9c326413f896e))) (q (q (w 0x40c0588b86896f 0x27a403c464d8202 0xb9c20a49e9838a 0x1d0c39f87490722) (w 0x160c1f386b29777 0xa6c4858a4487cf 0x1bb463b8720948b 0x2ef60838117022a)) (q (w 0x2916522890b0915 0x2a425e2c317067d 0x151e0db81b90a8e 0x2a461f783f30c89) (w 0xa3c08386a10201 0x10fc2f34bc984fe 0x120c16e4bcb8b96 0x1fe216ec4851062)))))) (q (q (q (q (q (w 0x2c761528483963a 0x1b5a18ac31513f9 0x141c4264bd38ab6 0x107458b8420909b) (w 0x2df65be84e4962f 0x255e4ab8c5707bd 0x2f5e3c580d90eb9 0x15d42a685730841)) (q (w 0x68c2dd89448ae7 0x25d64ba85fc97c7 0x233a5f3c1870e0d 0x7845394bf583fe) (w 0x1640e9883c94e7 0xf841da839a97ef 0x12742b24bfb87be 0x171c59c87b697fb))) (q (q (w 0x210450988d68f6f 0x13a1b4c369117e 0x13e044808b0076 0x223a045c2f9186d) (w 0x284e00380e110b6 0x20321c0c9430701 0x202a0adcc2902b6 0x5443fa4bff80b2)) (q (w 0x13b20a8c181038a 0x1143bb47f591ba 0x2d45a984c28eef 0x300e3de8c2c96a7) (w 0x21f253eca7d0dc1 0x21b43c9487d869e 0x1f845ab83dc90db 0x1afa5abc6e1106e)))) (q (q (q (w 0xc6c5a346bf854a 0x20b45238a3a8637 0x4a60948766968f 0x1bc63788b710f2d) (w 0x13b2606c52b0df1 0x230c4004c138302 0x2c3e13f8b0e9003 0x305e08b81e3051d)) (q (w 0x22124bbc28312ed 0x15ec0144c198046 0x12260ec5c11837 0x307457940498006) (w 0x198e3318122983b 0x1cee3cb873b10e1 0xf0e42f83c30b71 0x21c638c85cd0e39))) (q (q (w 0x30ce2bd8c2d9836 0x25fa61bc7dd0e09 0x6920a0c14119aa 0x25fe45a85f31046) (w 0x7cc3858ba7176e 0x41c08a828d046e 0x14e417c89831326 0xacc26d86cf1816)) (q (w 0xdb41a183450042 0xbe4230402190ba 0xa5414b89a3022a 0x2ac415e881711fe) (w 0xdb41a283430042 0x2bfc47f402190ba 0x7600e8ab1057a 0x1d7a230cba712fd))))) (q (q (q (q (w 0x96612c84610902 0x7cc11b82430715 0x1acc431801904b2 0xdb40a08707003a) (w 0x45408b810700a2 0x1edc3dc401990ba 0x96661b870a803b 0x1e9c3d78cc10ef1)) (q (w 0x31bc16785c7067e 0x32bc42e836d129a 0x9642f9882311e6 0x643ea88ff1216) (w 0xdb43838107022a 0x6642e801d00a2 0x1f5450f8a5b1601 0x6440b848d141e))) (q (q (w 0x21741b681410042 0x15ec2c288df1836 0x307438385870b02 0x217460d40199866) (w 0x206c08a801d8af6 0x666198019116e 0xa1c010c9630051 0xe2e0638bfe8283)) (q (w 0x62230c8df0ac9 0x14da0a0cc330282 0x914121836d1166 0xf9c51c84088903) (w 0xa34416819f1326 0xa361b682870902 0x67c2468a391061 0x218a240c36d105a)))) (q (q (q (w 0x29940ab8b551206 0x244c14d84db137e 0x30c429b85110b0a 0x9dc41888ff0516) (w 0x1184146836d050e 0x21ea288c481022e 0x2ed43bd45658516 0xdac45a47798de6)) (q (w 0x36433984108f6f 0x1c2c3bc83910f6e 0x2ed43d547798e0e 0x1c443bc875f0dfe) (w 0x1e2237fc70700a2 0x1edc54586730a5e 0x17a412b8a9a8ebf 0x364209867306d6))) (q (q (w 0xb7c385875f0b4a 0x8dc0f986ff0686 0x2ee1b687070176 0x2ec00380770609) (w 0x14e427988db0396 0x276c15882b3055e 0x292421389a1059e 0x144414a856511fe)) (q (w 0xa342408107022e 0x11840a0836d04ee 0x1c3461980190b02 0x2ee2e387708033) (w 0x914091823310d1 0x9d442e41418486 0x91401481230282 0x720a0c243048e)))))))))) (q (q (q (q (q (q (w 0x141c16d401d9436 0x15ec24e802910ba 0x47443a86630b02 0x7942c2801d023e) (w 0x22dc2838662803b 0x2d7a08fc1e5023e 0x136c14b887b059e 0x8ce1b68c310af6)) (q (w 0x286c119857b1119 0x45429b81a3023e 0xa3c2c2801d06da 0x640f2870d0282) (w 0x173438c40199866 0x15ec4cf8028803b 0x6600c82670e3e 0xa408fc99f0e3d))) (q (q (w 0x25041e289fc8283 0x9745ca423391da 0x90e61e8ae2846f 0x91622489131631) (w 0x29ea123c3f508f9 0x1e3212bc297073a 0x122c0cf83cb0fde 0xc160be8aca851b)) (q (w 0x2c6a1e5c5cb1591 0x11444764511850a 0x169614087f68acb 0x2de237fc5d11745) (w 0x9fc3ee475f8b96 0xc8e191869c8ef3 0x1f2a33dc11d0cf5 0x1744349469d886a)))) (q (q (q (w 0x1e36142880a8d27 0x2b7a2f7c2850bdd 0xdb405c47ab850a 0x188e14186228173) (w 0x56218ec2950639 0x9fc2f8415982be 0x14ae142852a8be3 0x2aba1f3c57907cd)) (q (w 0xa0c32647b78b92 0x1ee61e989568c9b 0x14621c0c2970701 0xa1460645198b8e) (w 0x4f62e7813c8f97 0x2aa22c9c8410b25 0xa0430847d58b9a 0x1f762e38bd28c23))) (q (q (w 0x6b23f7c5d115d5 0xa641c041ad800e 0x29e0c080a68703 0x269a09bc1dd026d) (w 0x15cc2ab4285850a 0xa9402d8b528ae7 0x202e03a8bd08fef 0x6e242ec0b516c9)) (q (w 0x122a34fc4e30d3e 0x31c5e44863822a 0xa4c393c16f0e4e 0x146c38b870b0e2a) (w 0x1c6c1c382770b0a 0x13cc14483b30052 0x16f43318707167a 0x8cc145827104ea))))) (q (q (q (q (w 0x250457c83c10912 0x64193858b0aca 0x1c9c3a942338892 0x2cec33283da8527) (w 0x1dea1d9c715054a 0x16342c783b30526 0x198c3838b3d0466 0x122413882890516)) (q (w 0x16140148af90782 0x25041c3827704ea 0xc9c2c585650892 0xe7412242338032) (w 0x99c119881c848b 0x25041228af90782 0x159400c83270892 0x2c542b742338b16))) (q (q (w 0x18bc129424591ae 0x11242e3871e8527 0xece38e80210052 0x1d822c7c2670281) (w 0x2b1c2e68735018e 0x1c042e686fc8cc7 0xa9400e8cc28ccb 0x1994421858512c2)) (q (w 0x170400c83530cc6 0x163c08a81070052 0x4da1a9c021022e 0x79458b8873000a) (w 0xc9c2838461048a 0x16142c783b30032 0x8cc38e41378282 0x45408b8353026e)))) (q (q (q (w 0x4de2c080210282 0xdcc1e08a271281 0x20ea119c19f13e2 0x8cc1e18b310b02) (w 0x67c2458271125a 0x5040148019064e 0x4de09b83b30042 0x9163c785c70f21)) (q (w 0xd4e38185c70e01 0xb8c24e8b151761 0x742838b1f138a 0x8400c832704ea) (w 0x2f6c29e8141026e 0x2e9c2b48254803b 0x14f424483ed16c6 0xdcc2dd853686e7))) (q (q (w 0x208c328846b0692 0x6412c85f30bee 0x8408a8107026e 0x19ec38381ed0b0a) (w 0x745ed814104ce 0x9d441085870b82 0x22e438b401d8282 0x173400e8718826f)) (q (w 0x1ba200ec0290e3a 0x45c00c801d00b6 0x171c3b140198042 0x9d40a0401d8ec2) (w 0x16fc2e387348043 0x502014c245019e 0x64010881b1042 0x1e2c0bb87868033)))))) (q (q (q (q (q (w 0x1cc2010c7750dea 0x1d820a0c7350b9a 0x30b21b9c75d0b9a 0xece2bd80198032) (w 0x1c121e1c1170dd1 0x1c3a230c71f1796 0x45c229456988e2 0x1e644368a7c88a7)) (q (w 0x2b0c23f45818f26 0x16fe63e87128b1f 0x19ee57a88cd02a1 0x209429b889b0a65) (w 0x1d42393cab50a12 0x22d23a9c76701b2 0x1c423bacba70d42 0x5ec0c3477b8192))) (q (q (w 0x22d4669810082f7 0x1400380788f33 0x208646181009037 0x81a41dcb350f21) (w 0x1c9c4e24843842e 0xccc5198b708e4f 0x21b651e833290d3 0x1dba43ac42d0ee5)) (q (w 0x21d43b3487b80ce 0x14941a78ca490eb 0x2a7c212489b8a52 0xffc24448b38846) (w 0x2d43a348b59222 0x49409789949187 0xf243de8a40919b 0x177403281028793)))) (q (q (q (w 0x30e06280c317f2 0xf6c4c38aef1185 0xd345ea43db87ba 0xe0223ec47d0fa6) (w 0x244c1b7837506fe 0xf521c0c9af169e 0xecc38443d583fe 0x1740e989f48f7b)) (q (w 0xb5429884d891b7 0x12f441487ac85ab 0x14a429384bb097e 0x13661738332897f) (w 0x2a4a293c4f5159d 0x2e9c6694531808a 0x1bec084872e9053 0x7ac013804e91bf))) (q (q (w 0x1cfc4cc86ec804f 0x257c3fc80b50bf2 0x240e0b78a3e809f 0x23ba4a0c1ed099d) (w 0x142a4abc5f31046 0x1d0a4b1c5071322 0x2cfc383497f98c2 0x191e32384a49323)) (q (w 0x260a057c0af177d 0x100e20184050aee 0x260e0a78147094d 0x267e3ad84930eb1) (w 0x16924d3caf10e91 0xb4c14d49af82de 0x24fc27842d39422 0x27d60dd8706937f))))) (q (q (q (q (w 0x1c1a508c653066d 0x20145274a2780ea 0xdc18489549473 0x141c4e889c48613) (w 0x113e22787ec92ab 0xa5c5ad839f16aa 0x136c16b88168fdb 0x22c438144d789ae)) (q (w 0x122a26dc6f50e02 0x2f1a458cc23148e 0x9f24e8c7f90fc6 0x144213ec00300e6) (w 0x21642084a3d97f2 0x16946138bd88823 0x125a42cc16f0c52 0x46c3008c270c22))) (q (q (w 0x21640e781d10bb6 0x1c1a300c16f179a 0x29344694859975e 0x290605a8ba091a7) (w 0x291e2e5842d0bcd 0x2f521c0c1130701 0x279e3f089e706b2 0x29264fb868b169d)) (q (w 0x245a532c3f50795 0x14aa53ec48b1272 0x19c3ba452b83a6 0x68400b4a8b82de) (w 0x242a00bc1230346 0x2a4e6028447183e 0x17dc41a89cf0715 0x22c66b49cf8ef2)))) (q (q (q (w 0x18b44728a1c9537 0x24420a4a1d8b8a 0x1fe433880d312be 0xa941fa83de953f) (w 0x12ce2598b0a9553 0x235a557c34f1795 0x55c32f4ab18dbe 0x2b459b4ac3823a)) (q (w 0x12c44243938726 0x12bc1a2404b868e 0x2b2e29c8ac9838e 0x2fea158c2b114fd) (w 0xd141714a7f8cba 0x27ac0dd82cf1632 0xa5c61488d1101a 0xb8e29684868377))) (q (w 0x1522296c0d90209 0x174c31f81fb071e 0x141435686a90d56 0x440c9814d0a3e) (w 0x6e452182c50066 0x1a442fe861516b2 0xc3443c88a50b8a 0xfdc49316fa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,72845455288060772175052945),(12,2031799),(14,1135043458022514746),(15,1585329197751664657),(16,6774919088359793276237139554197518),(19,524949448326667491403189420177),(20,76171477202652687275352091),(21,15637487750),(30,6494024117452704669832),(31,586846450401634976841080094856),(36,1035945575932190859),(37,8634058125027579355278),(38,544755278406032920444406988938),(39,510086307623607940699459420186),(42,12081045550),(62,614088989948012807706455433376),(64,435806883542358030672054009992),(65,515044717463179285298995609736),(69,1058470171944542347),(76,8670983143871089336523),(77,1974335),(78,131949516365927),(80,120960977551507),(82,40213568967689717743704510118698860691),(83,9298217483319410811053),(87,93694961032858202682998803),(91,70730646913613845308473515),(92,74962293205220159091564751),(93,1117005965943611470),(94,14362787991),(95,13577312604388663763017),(97,8215339093270601514815556004585499),(109,27202970889757340920266758),(115,119859250954395),(116,123709286916303),(125,1040445326731919498),(126,316941969902744220258340618254),(127,1288063580436119574),(128,1288063580436119566),(129,1288063580436086798),(130,1288063580033433614),(135,4722776344522744111118),(141,222104838832168),(143,16913465473),(144,1121528813467689089),(148,6937153602761000305435512970862614),(149,13208413748962376736809),(155,128655343083563),(158,61149599567608196705159238151102537776),(159,574474002033364376239985836209),(160,1117024659453255708),(161,1121528813467213953),(164,891425031574052344718489616454),(168,1058448728514699406),(172,76171219020328988810092713),(173,1139543212648169641),(177,70372704010266),(182,17833685210873310782750726),(187,100949475365900790123339790),(189,71032878224385271357874344),(193,1058470171944280203),(195,8486322025807343861928),(196,70730646913613844503167147),(202,8633913992245169733770),(204,8744810635517526139046),(205,8486484144393913065499),(206,94909310753744476157894682),(207,1139534415481405600),(210,172627285393434),(214,8966104026350548803723),(215,11879653422),(221,42041744306580179851222891077144273057),(222,792729753027223687),(234,9298167937122211668057),(247,1121528812259319953),(253,174245177230202167180350143428537725829158),(257,123155772473377),(259,34456525915544701768908806),(262,102266796662930),(265,100949475365906288218857486),(272,569514684466392652439331405958),(274,9335147004664445804751),(278,11437499272096421175318),(281,626470505961059946005140193440),(282,9150593984536695742522),(283,986391134543929499),(287,8633913992243559088167),(289,8892344070006086434985),(290,1135043460169998426),(291,106390195037559124419862560),(297,172627285393450),(298,172627285327898),(299,1139531116678127770),(300,10552375365458622414862),(317,1414162722278776874),(318,8486434621845811880075),(322,594280738806801738289658585130),(323,16980582641),(326,76473598085216232627986592),(329,184172157485098),(342,30830486416546749686562822),(344,1085494517682487497),(348,66801232157986431163744398),(349,72846340956976084891861126),(355,86446239720617420114886678),(357,986402131404865678),(361,1058466323519627468),(362,1049465171041722536),(365,72846488553454369823391887),(366,76473118393306922014220424),(368,27506161805062804009533446),(369,72846525437937515333279914),(372,139104597278893),(373,316950433232153379682829066302),(375,32947139645564275264667654),(377,8302021240799134081227),(378,70730683838633239379574991),(379,1139539913509396685),(382,8671005660219421343883),(386,1085496717980688557),(388,32039854998553744164143110),(394,4908922546521090517159659511070923),(397,111611974221965),(398,1117025214175879373),(399,1058470171273437386),(400,15052930516600733884422),(401,1090001416650145997),(402,11585348008040812994586),(407,1504246261309063238),(408,12322785372643846045710),(409,1504246261309063182),(410,1504246261309030414),(411,1504245711217672206),(412,8966171583096624423118),(424,79171347423311),(425,1135043455203942416),(427,9150666047630171045977),(429,1058466873409659027),(433,76473708761179823164465352),(434,116562259992721),(436,9335137998014544224463),(437,3547423),(441,1117024661466521658),(442,123709286916241),(443,132505379938449),(444,132506252378321),(445,123709555286161),(446,1414189110826254383),(448,123709487816849),(452,225331384349031170059056332806),(453,153522398298325593218313592849),(454,856689267197407851383156326406),(457,7018560560291902968517783527309331),(458,34759827421229969580310534),(470,76473708761182573151494313),(471,599233709255209296722970951818),(473,183),(479,21270163250965454835942610632910028832),(481,15100813328),(484,1085495068377948360),(485,12987070831177165439005),(487,16443654365),(488,10551893428619433918481),(490,37783396492986988307603485),(491,76171182131347190535807123),(493,103371644007166285533864018),(494,1540279456911474710),(495,1540279456911376406),(496,1540278906820018198),(497,8670983143871089344719),(498,1058469622188810455),(499,72846414689911934054695119),(500,9298217479472999424154),(513,9187537018329411272911),(515,96768768655403),(519,1558296054712647754),(520,1544785255830536218),(521,1558296054712582170),(522,1558295504352788506),(523,1053957225595887754),(524,76171477058551796005601436),(525,1058466873409667279),(540,1837521980522823709),(542,76472638732920062094139546),(544,73450877631245545411035336),(551,8670956118424497488029),(553,132506252148881),(560,9297861628023166976032),(561,4612122917624927993888),(562,38689205287875036433350678),(563,12987052816778052313120),(564,1990742),(565,827014676889565655717609332750),(566,7505115550093248009750285254524978),(567,13577366650333038387277),(568,12322888959833724805134),(569,1085491219214368913),(570,4722722301327215640593),(573,4464548965584940433470),(574,1010265462251925877840346210336),(575,12987084341976316379168),(576,1139543211977072800),(577,4722762847470307754006),(579,8597218666330316988586),(593,123709554401361),(596,10551816859179431411729),(599,128106460790951),(601,8892389116445774422183),(603,38689611206323248063561770),(607,500936854921891544670650188451273482043436),(609,1288077325875019790),(612,891425031574052344718489354278),(613,136905372786861),(614,9335137995815923720368),(615,1085494517749383337),(619,74961998034796980729086112),(620,12322906976431257542670),(621,7505115550092362133623752429551632),(628,16711598103),(640,37783396502006285545832488),(641,61147003124512628533347499552801423432),(645,76473450479738445022986409),(646,76473708765686172778922184),(647,1139539913509036205),(648,1288072927291637782),(649,4422075381112613579962085317804054),(652,940910601112730732725827215468),(659,13577366650333239771216),(661,4169175852932736925713),(662,10551947471816774303758),(663,1558296054712582203),(664,995415378242396303),(675,6125881982250684735367682497757198),(679,74055672631994579234283722),(682,623995230898868868974619549850),(688,1824007880018452495),(689,114363102224523),(690,9335169527061702992077),(691,921139219441970303187357958226),(692,12323388868188455952398),(694,12618554794363857715222),(695,136355885244596),(697,8966135553749245378714),(704,4908922549543589146268020377108518),(711,106394770266955611009318944),(712,7708226811946787259666526789640240),(713,5131991910937064201547980944441358),(717,4722911482202137542712),(718,1504253408134668358),(721,96768767647783),(722,11142297321521979711530),(732,138555110064257),(735,15033663521),(737,114856808354507320143347802),(738,28455206974),(745,213856219643910),(746,8486466158039661658246),(747,216055242899462),(748,218254266155014),(749,213308745809960),(750,222652312666118),(751,224851335921670),(752,224853617901608),(753,3449143),(754,111829881547431942942285874),(755,4722803382616404246560),(756,3547451),(757,72846414644858892733243558),(759,1734183115005916004366),(760,264946674421302480245042307086),(764,3514655),(765,767614100285683728870908674075),(766,28992077886),(767,9298276032309361516649),(768,4036845963303466798325424248478827722582646802),(769,990912328437547147),(771,30829305680793252013359110),(772,3186987),(773,614090803336724210853124243600),(776,4722830383870988599310),(778,3547439),(780,172634801659954),(781,1711506404987002972),(782,168780672630856),(783,34758904975928346160709654),(784,31131869222130632009891854),(785,2066283055127843782678),(786,3547447),(788,11142315338119512449038),(790,576494839311548430),(791,2744635),(795,1711436585998639196),(796,1288077325875019802),(797,4722645736836559159318),(798,3099395317538511470598),(799,218258695880776),(800,1824026575072108616),(801,576509136654090295),(802,224306009833544),(803,7261360160768925175141195976376392),(806,15090724712026558668814),(808,3481935),(809,3514703),(810,4564076983260720467598091093229582),(812,3187027),(815,8633913992795529773222),(816,10551816859179431444497),(817,9150666026735557943323),(818,1117024658647949328),(819,3514711),(820,1364638521352568854),(821,3383643),(822,27506272499037494252404765),(824,3514715),(827,114363102478407),(829,71032730812578761746538665),(830,12765664862997775466522),(831,98967926202540),(832,986403780672577675),(834,10551893428620440584214),(837,1085491220087267537),(838,6125867125761287662362824324538382),(839,3449191),(840,3481959),(841,15200626076826045120544),(843,12765664863547799822362),(846,37782879876059936313393181),(847,267427389981714202635886968846),(848,157783878352922),(849,32342381650910976496230442),(851,3394610782212584636438),(855,12080996520),(857,614091105900292572028834799814),(858,1135030266030686301),(859,1288061931168702486),(860,1135009373095297180),(861,8053899350),(862,9298240006267967332527),(863,103367400792108542871592982),(864,35063091961364546388115530),(866,1013430876330262673),(867,25994783138088232987738118),(869,1008908577555570715),(870,1040449725315760270),(871,623996742093032377856596467912),(872,623996742093032377856596476104),(874,623996742093032377856395141320),(875,4722929496601989447742),(876,98967791927438),(877,4169401060405654708286),(878,1134986279256711183),(879,1139543211708735664),(880,28186771518),(881,14020088509751603503133),(882,316947410474810426097557692478),(883,132505983885488),(888,1080987069696835665),(895,12987016787981905428497),(915,76473450479738995181469876),(921,1085484072322023622),(924,819750799357165583),(925,39881383564145352704094190535471972366),(928,9150593984536427307062),(937,981897980947316763),(943,12987070831177367224352),(946,106390194929469433955590176),(954,8043483010117646155790),(955,119860794843279),(956,1288061931168702478),(957,14629969947),(958,1085487920612253835),(959,123709756670109),(960,15033565217),(961,8929210537655118815371),(966,1771099123350495248398),(972,86446239720617420114886670),(977,3394610777814538207261),(981,86446239720610822038487062),(984,96768768434215),(987,4612208498113751253054),(988,103371201177185291808202822),(990,54),(991,1058466322848489614),(992,1360149213027319825),(993,96768432914478),(994,16913399937),(995,2941231),(996,9150621011627119288416),(997,569495943164133042764090966038),(998,783720353071489158),(999,626472622171585121259710243024),(1000,76473450457220447221768399),(1001,12987084341976047943712),(1002,4464621029226359275576),(1003,1035947773545725979),(1004,136905372278944),(1005,27717009470),(1006,4612231017211466842174),(1007,4612231017210124419128),(1008,4722803382616941117472),(1009,4722803380417380991008),(1010,990912328974688403),(1011,38689869460746876463071270),(1012,1035907085977903119),(1013,4464634545523806371902),(1014,601709891565230457882338771079),(1015,4169401058206027333664),(1016,132502963200105),(1017,4612194984016132833342),(1018,136905037275306),(1019,31133049957884130555592721),(1020,28723642430),(1021,932341891634348167),(1022,114363101986887),(1023,8486322025257252274310),(1024,4722776344524556075022),(1025,3947868970543292301326),(1026,1094477525801844870),(1027,1013423728900579470),(1028,1062978716488294539),(1029,932341891634372743),(1031,1013430877135569050),(1032,10537107514),(1033,842269349062525062),(1034,8302021239699354034383),(1035,1085491219751624864),(1036,3514721),(1037,113259563843727),(1038,1139543211977146528),(1039,28110587807869520008265734),(1040,576494839311581198),(1041,3416379),(1042,8707921672962785812686),(1043,129205167022126),(1044,119859250954267),(1045,1013431426891784399),(1046,1139534415280070816),(1047,1040449725382910154),(1048,139103322218696),(1049,35063091929836598069747738),(1050,3481903),(1051,3449175),(1052,1292581477406097430),(1053,9298212975317508284491),(1054,4722830383871055749134),(1055,1121528810447405216),(1056,139103053766856),(1057,34456525938062699905761286),(1058,3416445),(1059,12081045679),(1060,213310893555784),(1061,927833342124089482),(1062,9335137998013403193519),(1063,1761382),(1064,2176963526167573512214),(1065,126451555590243),(1066,1139543211977187537),(1067,3416411),(1068,102266796621887),(1069,1053958323832209555),(1070,12618036865013211848759),(1071,136355549806721),(1072,1117015865105063990),(1073,123709823844509),(1074,108203325476538536287461383),(1075,7464540824947335925644485429248047),(1076,827011653689239581708784320526),(1077,13208413754460270542886),(1078,1634850650502807566),(1079,1008926173768187931),(1080,16644964481),(1081,9150670557827942449320),(1082,9298140911124588765262),(1083,1035930179346415643),(1084,27918336062),(1085,1080977167783157775),(1086,37783101309056311812931632),(1087,136351858475181),(1088,3449203),(1089,27717009467),(1090,8634058125027579117706),(1091,9298244509318241452204),(1092,76171219020309195453202601),(1093,132503232192684),(1094,623996742093032377854448730280),(1095,8634062630277010899082),(1096,8486484158686758821927),(1097,136904298856605),(1098,4722911475605067776056),(1099,9298240005718076661856),(1100,113812742193233),(1101,61149599567608198992587028488545640496),(1102,8633918497494601515146),(1103,17833685210871661313736710),(1104,1918659564040838266886),(1105,32340684347767820887670790),(1106,3416435),(1107,70730241089747271422206090),(1108,91277847263391892178780174),(1109,2039894),(1110,1630414672786972770),(1111,136900943093920),(1112,9187491973536373014685),(1113,8929210537655118545042),(1114,614091105974079552172769075408),(1115,138550948733084),(1116,102261762416683),(1117,8929066404872709161106),(1118,8855419053355559501905),(1119,132505379938511),(1120,13208332681418425950255),(1121,1035927976699158551),(1122,129207784136843),(1123,1711498159119638644),(1124,1058466322848465038),(1125,72846488503903778604712080),(1126,765690008891220007),(1127,576493191252230170),(1129,129205167054990),(1130,1085463728604979342),(1131,1139544862318485724),(1132,1499222),(1133,279805581928444819058503049233),(1134,2040035),(1135,1053928084376207393),(1136,986406529451647123),(1137,990912328639144083),(1138,3481963),(1139,11745468558),(1140,96218677321870),(1141,788221204657979531),(1142,9335169527061703000269),(1143,1414193508872806426),(1144,109411771653779054783848495),(1145,3416427),(1146,1085481323139809415),(1147,1139543212648112304),(1148,1085497268072218825),(1149,9298086821201158496334),(1150,1013430327178813600),(1151,1085491220020134095),(1152,96218408665137),(1153,576519580135317530),(1154,1117024662808698958),(1155,1094495120404332698),(1156,1711436585461702748),(1157,123709890977992),(1158,9150598488137800417440),(1159,968388282987135177),(1160,9150670557827942711496),(1161,123709622509772),(1162,1085497267669557424),(1163,136904298930380),(1164,8302030243050049241230),(1165,1761394),(1166,9335151511563212128465),(1167,9335151511563212128460),(1168,1085491219147604166),(1169,12148146336),(1170,995415378645057723),(1171,123709555318944),(1172,1117016417008984224),(1173,1117024663614005338),(1174,123709823721632),(1175,139104060383445),(1176,1117015867520983130),(1177,792727003308638254),(1178,1058466322915647686),(1179,12765628834750780792861),(1180,123709823754385),(1181,4722780864068645797914),(1182,38689574245281106435366974),(1183,1859799),(1184,132506654998697),(1185,8855450584058294812829),(1186,1135037413930541228),(1187,132506990739625),(1188,13356005721448725102666),(1189,1288079525166710806),(1190,9298244509318241820880),(1191,10470162465),(1192,12765709902292852490266),(1193,123709823385681),(1194,76473450479738995382894798),(1195,1292596318933803034),(1196,1085497818096238760),(1197,16711622828),(1198,1932092074401251350),(1199,576494839311581206),(1200,1117024664419311718),(1201,76473524293741836055969961),(1202,9298276025712023183453),(1203,96768365953161),(1204,1855553423610380396),(1205,76171182131347190535807180),(1206,114363102478471),(1207,10737885233),(1208,132505111175328),(1209,8892389113150192607367),(1210,4722645736286467702806),(1211,576490990618198030),(1212,8486488679886492393677),(1213,130307229155533),(1214,13208413754460270772294),(1215,981886985562406939),(1216,11585037213481465954351),(1217,1612345298024603689),(1218,1058469622188753101),(1219,1540279456911474743),(1220,1121528814004240556),(1221,1396163716999209010),(1222,8707921672962785788108),(1223,576504186167099414),(1224,128104447197230),(1225,123709354016928),(1226,93469629595694),(1227,118205889585269),(1228,10551893428619433951249),(1229,136900540366993),(1230,14361747479),(1231,8634112156672665083962),(1232,8634058125577939419334),(1233,9298244509316563935374),(1234,123623216985053249566523402),(1235,8634112154473641828406),(1236,4206335084793312657414),(1237,4206317070394803175430),(1238,1085491220019650705),(1239,91277847448039477437923375),(1240,5132029055486026288220689879654604),(1241,186368428949510),(1242,990912328639324365),(1243,1085495618804547756),(1244,4722888963654916128830),(1245,8486322008206566809616),(1246,896344759624742151614636867626),(1247,129207046324394),(1248,9298240006267967611082),(1249,16174710961),(1250,76473450479738995181469900),(1251,8633913996085943459883),(1252,8855473083357954695207),(1253,309517956997911143298609086504),(1254,12416549032),(1255,10302713765688533360250552218615422990),(1256,40213690672051462512053153896113373206),(1257,837748700830187535),(1258,1842002485707882502),(1259,114852565094406983399596124),(1260,67133519155187911042231414372339908647),(1261,132506990485703),(1262,563016481593065534),(1263,132506722107537),(1264,222108463186019),(1265,1085496717980950733),(1266,1630361895557636173),(1267,8275540068723335074303942234456096),(1268,62266173752290751940788358),(1270,8929215044004330766538),(1271,8929282601297611768013),(1272,1085491220020101280),(1273,9150638968851158327395),(1274,97318255845422),(1275,1085491220020125856),(1276,9298244509318174744777),(1277,4612194984015730008106),(1278,599233709292125307270466224332),(1279,626470808782878213465190285513),(1280,1540294300318351379),(1281,986403230916870298),(1282,576519580135342127),(1283,1612416766616059942),(1284,1135039063265132714),(1285,132503030800430),(1286,623994928667413969166757707983),(1287,8486479672687237652682),(1288,1932087675817869326),(1289,8634062628076712738963),(1290,1396163716999208998),(1291,986399382491603098),(1292,265735469504053262),(1293,2072744),(1294,4219253743425422801922139166605334),(1295,121510599155912),(1296,1094495119531794579),(1297,9298244509318241714379),(1298,41875732783973988844894913459260096719),(1299,113809051148334),(1300,5111781311226121239401238533570702),(1301,132506990731433),(1302,1094477525197996179),(1303,15089918587487354241030),(1304,12618090910408166268950),(1305,12322934001327489499150),(1306,9187568543526937108682),(1307,38689869460746876731506730),(1308,73450914353572713774268550),(1309,1139547610023592096),(1310,117578587850947459390111754),(1311,70372703944730),(1312,15502598167),(1313,4722645732437975711782),(1314,70730462468690557802184864),(1315,4612122917624391122976),(1316,8892344073855115559072),(1317,38689205305888334693007386),(1318,12550807727),(1319,1058448728716075162),(1320,299610809242050439560963653672),(1321,224854087524358),(1322,222657211752454),(1323,123709890822301),(1324,102816485294234),(1325,1376413),(1326,932341339932188810),(1327,932356186829086859),(1328,896312544523829383),(1329,9187564045425740357849),(1330,106390084357094681826557981),(1331,614092012594657280801826586802),(1332,74961702841851407526166688),(1333,1117027412326662344),(1334,4722848400468722704410),(1335,106393072833234457305251872),(1336,1049465169229701254),(1337,1085494515534741673),(1338,1532072),(1339,74962145586225525290541256),(1340,968388282986668167),(1341,1139531116342476954),(1342,1121520017038639249),(1343,1010262439420710375717817466898),(1344,833262149740863630),(1345,8265082710607321956496),(1346,579425458483194356600140841094),(1347,8929066404873044705419),(1348,1135039063399309484),(1349,65892213035076882199339040),(1350,1612398074918617126),(1351,1058470171944542378),(1352,1837521980254511180),(1353,1121528813467689120),(1354,4722888963653842223154),(1355,576523978181894170),(1356,11437499272096421175334),(1357,8670987648569691291822),(1358,17833574512392270791196678),(1359,4722776351121827168275),(1360,8486511180284925698087),(1361,8302030247448095752349),(1362,1013423726350442638),(1363,96768433111086),(1364,103367622153040725921095702),(1365,9187491979584358441120),(1366,1049465171377447046),(1367,37783101264010418793480221),(1368,9335151512113035042992),(1369,13651113095330943262770),(1370,129207784546474),(1371,113259361722383),(1372,38688983890914605919617038),(1373,1711436585662947419),(1374,623996742129880823407181561918),(1375,12987016787981905813536),(1376,871585958027251672001020698656),(1377,8634125667475641458857),(1378,927843788289327131),(1379,1080966175620202523),(1380,70427603770432002836521102),(1381,72845455409661261185933454),(1382,79172421296209),(1384,23575750664013640577925126),(1385,32038674240282247750041606),(1386,17531121683048928624328710),(1387,9298249016208954138736),(1388,101716571013289),(1389,1080977166776803345),(1390,1135026963334570077),(1392,62266542601580736218923030),(1393,1085495068646342832),(1394,1139543212648366256),(1395,1035929631335964806),(1396,9298248963432396005392),(1398,74962403921718345767469234),(1401,1491007),(1402,71032730812578761746538634),(1403,1058470170803527855),(1405,101716571029674),(1406,1085496715363344544),(1408,9298172442926029996188),(1409,136901010202784),(1410,85770296336475),(1411,623994626140594960057253593254),(1412,132503232192558),(1414,9298280541963685331113),(1415,576510784042172438),(1416,1053944579802652841),(1417,12765628834750780792858),(1418,1139543212648267957),(1419,8117553796211801292946),(1420,1085491220020134100),(1422,38689426653311919024750614),(1424,13355929156955920621615),(1425,1058466322579603590),(1426,126449676312647),(1427,1058466322915647630),(1428,704566),(1429,136354474958935),(1430,16174686254),(1431,4612095886679368613917),(1432,1080981022584717456),(1433,136354475982937),(1436,2039922),(1438,1085491219280551951),(1439,128104850071694),(1440,1135030261869674529),(1441,9298167934925336166493),(1442,8855364996965891448886),(1443,1139547610023583904),(1444,837769596718465051),(1445,1013430323420307610),(1446,8302025744398761451680),(1447,1013428127618662560),(1448,927841582420713487),(1450,102265051635847),(1451,4442229027421021012352150330933270),(1452,13208386729564038815782),(1453,1058466322848104590),(1454,130305752514731),(1456,96768767614991),(1459,9298194954321929101383),(1460,9335174025162094452920),(1461,4746653365566915461945481910894726),(1462,76473450488742895968469198),(1463,136905037275338),(1465,9298240006267967209642),(1466,1085497266461343889),(1467,1058466323049865370),(1469,13355924648408021327914),(1470,4722848421910810181674),(1471,1058442681200779430),(1472,119855156797469),(1473,9150404784419448447030),(1474,13872496542763753201720),(1475,224852074258438),(1476,1058466323049701515),(1477,1085463728873414798),(1478,576529479565672510),(1479,70729023428980979902242951),(1480,1085497267669557417),(1481,127005338452137),(1482,8080516174183870578843),(1483,75264561540101164989087905),(1484,86447494243329625943932975),(1485,563013732679901246),(1486,1089987120515678387),(1487,1892466),(1488,1892438),(1490,8486430115490425069607),(1491,119857236893723),(1492,8966171585845470650513),(1493,8486484121854260568154),(1494,9335137998015013806255),(1497,14362787863),(1499,9664061455),(1500,1085495067438088337),(1501,7018293144695921571928420030791706),(1502,708169711263930805938530246710),(1504,1819518574713471015),(1505,1008919572671488015),(1506,995409880751382726),(1509,4612122911575868964893),(1511,93469830922286),(1512,792729753027199111),(1514,1837537373954220104),(1515,1080983769819512859),(1517,1499250),(1518,1094495670428459155),(1519,1914089222441812010),(1520,1058466322915647623),(1521,15906717917),(1522,213858971246598),(1523,8486322025807008301102),(1524,1085497267669303441),(1525,1013428677307007121),(1526,1013428674152865937),(1527,123709756252314),(1528,8486515704233438339277),(1529,792729753094307879),(1530,4722884429266077171738),(1531,4722875446256078282769),(1532,213858702778378),(1533,846853145309220564801958363154),(1534,76473487400253688972263598),(1536,1013430876934668495),(1537,132505983983792),(1538,1121528813467697312),(1539,9335137971074227364009),(1540,1085491219214500000),(1541,132506722099345),(1543,2029376059480614297610),(1544,1085491219147391136),(1545,1062978719843836079),(1546,1121520017106231513),(1547,123707407589521),(1548,70730204160208885702017159),(1550,63),(1552,1121520016233693344),(1554,1121520016233332893),(1555,222654258888719),(1556,1139543212648169648),(1557,123709823770769),(1559,1918673077040220094479),(1560,1085495068646301872),(1562,1842015682263474191),(1567,1139534415615631505),(1569,96768164479022),(1570,932341341543014539),(1571,27203745788116975902408719),(1572,1288108114348269600),(1573,702640709861343247),(1575,9298140877039728304144),(1576,1080943082922696719),(1577,1080983767806246939),(1579,981902378725490711),(1583,623976789503702350425024282656),(1587,1135039612953886896),(1589,108203104088588605979025455),(1590,85771571437601),(1594,927843781712404495),(1595,86441110967265246738358289),(1597,837755302261776400),(1598,10469777441),(1599,1139543212648358057),(1600,1117012566838542363),(1602,2072634),(1603,837748699420811279),(1605,138548934877277),(1606,9298275991627162722397),(1607,9298086840441269624910),(1609,13824811023),(1612,136900540342417),(1614,131955220553809),(1616,9664471073),(1617,12550832296),(1618,9298240005716868702286),(1620,132503500464273),(1621,986402131403825167),(1624,139104597409885),(1626,1135026965348057115),(1628,76171181775491893016797263),(1635,1058470170803527819),(1639,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546396,get4 s2546396 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546396 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c32076c0ed0c6d 0x454147430d87c6 0x25f21f1c705071f 0x17342e286910cee) (w 0xff438680e9183a 0x2e32282c4010e3a 0x1c7c279855b0b8e 0xd8e38e83631222)) (q (w 0x12fc0e581a9154d 0x5940c881250582 0x2df4253897d09be 0x1ac434888e50c8e) (w 0x17142af855d05be 0x12ec3f585050fb6 0x124c1b187190b9a 0xf4c38a857f0e36))) (q (q (w 0x100438e83ff07da 0x3a460e8913060e 0x160c38b83fd0e1a 0xff438680e9061a) (w 0x156c60e87ea861b 0x1c7438d850d0e3e 0xff41ff83ed0afe 0x22d21b1c4010e2a)) (q (w 0x1c641bc831d0a12 0xff4489840106c6 0x156c5cd431d8b06 0xf4c1418b2886c7) (w 0x1416133871e897f 0xfb425f87eb0ab6 0x1c6c200871d0e32 0x14262c187150afe)))) (q (q (q (w 0x178427c816b09c1 0x23944be82a10c8a 0x1a3c10d89830aba 0x1b8444a87eb0b8a) (w 0x124c284870b04fe 0x173425d857f0e36 0x244c18383ed0e32 0x1c54186831d0e2e)) (q (w 0xa86200871d0b06 0xde420085830f9d 0x20f2183c3fd0542 0x72c0f2870700ba) (w 0x14ea18ec3b30e12 0x12e4374831d118e 0x1b4c11c859708a6 0xa0c3ed859b0d92))) (q (q (w 0xc341f683b30e12 0xa841bc85830e2a 0xc1c38f85c707fa 0x1c7c4cb84010e3a) (w 0xa86200871d060e 0x176a183c9970e39 0x41c0e68171147a 0x174147883d0c22)) (q (w 0x1ba41d98709063a 0x109c2d841cd88a6 0x73438688ff061b 0xdac18382a10e0e) (w 0xa0c3ed86d30bfa 0x1c5438b871f0b8e 0x1c2438e823b047a 0x4020e6c2390766))))) (q (q (q (q (w 0x176c08d870d0186 0x13cc27e80511722 0x16bc3828107167e 0x994147812318ce) (w 0x98c0e681e504c2 0xc1c11c823d0476 0x1f6c36985fd06d6 0x171c1d987090506)) (q (w 0x30e38e87170e3e 0x16bc09184f3128d 0x166425c826304c2 0x1f6c36486d30186) (w 0x171c1d987090506 0x30e38f83070e3a 0x156c3ed84f312d1 0x15fc49f871b1826))) (q (q (w 0x1c24141871f0b8e 0xb7c4df41cd8b0e 0x174308833302ca 0x1c341a4837f0dd2) (w 0x194415080b90912 0x209205cc2830b8a 0x72c29b868b06da 0x13cc27681650b4a)) (q (w 0x1b4c05c84270b5a 0x24fc2fe87db0c2a 0xa0c38e871f0b8e 0x73438385870e12) (w 0x1c7438f89970e3a 0x1ba205cc7150186 0x45c386870518ee 0x122c47f8863020e)))) (q (q (q (w 0x1f6c1b586d3061a 0x1c7c2e382a10bfa 0x2e4385827f0e3a 0x15e438e871f132e) (w 0x19c449b40b98b06 0x276c27984df0d4a 0x124c22f8705084e 0x1c5c173871b0e2a)) (q (w 0x15fc1bc883113fe 0x2c6422487110e1a 0x2332061c0b90542 0x1a4425381171036) (w 0x24f4337858d02ca 0xec420786c10d46 0xb9c38d8493070e 0x45c1e886e8839b))) (q (q (w 0x24dc083867306d6 0x30c0e683eb0152 0x207438689ff0e2e 0x20c421383790e2a) (w 0x1c142bf84490e22 0x2e41508b1908be 0x2ca414185790e3a 0x3243c640c387a6)) (q (w 0x1440b281cb0e0e 0x141c27688f70376 0x30c15786b3068a 0x117c38887050af2) (w 0xde458c88310892 0xa8405c881d020e 0x1c2a061c57f093a 0x32406c870504da)))))) (q (q (q (q (q (w 0x1c444e287170caa 0x15fc24e881d020e 0x1ba402d809b0532 0x23fc386848906fe) (w 0xa8405c80c308ae 0x6ec1ce85928377 0x2074083809b00b6 0x23fc3868349052e)) (q (w 0x115c244837f0dd2 0x160c15080b90186 0x2e65ad870c8137 0x141429384a313ad) (w 0x1c5c3ed86b10da6 0x1c6c2e684bf0542 0x160c38a84bb0afe 0x30e04d87190e3a))) (q (q (w 0x99c35e8bf70e0d 0x160c49f87150186 0x1c742e683b30e12 0x1c6a061c09b0e32) (w 0x20c42bf871f13ba 0x45c1bd848b084e 0x1ba20ddc4bf0542 0x15e438e81bb0186)) (q (w 0x58e2e481628187 0x20c438883d50e3d 0x45c382848b1216 0xa8414b8b311286) (w 0x1c2c1d987090136 0x6ee2bc871d0186 0x1c7c38883d50e09 0xd9c416882b14ae)))) (q (q (q (w 0x30c38583b30e12 0x15fc38d85790e3a 0x1c1a0e6c2a10916 0x74c1298153080e) (w 0xa3c49186e9049a 0x7fc0e681bb06ea 0x1c2425f85fd0bd2 0x1ac429481cb0766)) (q (w 0x1c2c2bf871b1106 0x1c541a484bb0186 0x15e438e85cd0b06 0x61a0ddc09b0e32) (w 0x2fd4028816511d2 0x74c06387790e0e 0x45408b87050dd2 0x14a40e581bb020e))) (q (q (w 0x220c2fe86b106d6 0x1c5425d857f0e36 0x1c2c25f83490b06 0x26c38c85cd0186) (w 0xecc38485790e3a 0x14415783448377 0xdac38f87791062 0x12fc0ff85fd02c6)) (q (w 0x1c242bc871d0b9a 0x31c08384890766 0x1c2c24781150e0a 0x1c6415081bb0186) (w 0x1c320b1c91b0136 0x1ba4063816308ea 0x41c08a81170e0a 0x1c742e681bb091e))))) (q (q (q (q (w 0x12fc061870b0af2 0x30e150809b0e32 0x2a640b1c5a304a5 0x7fc31285e90377) (w 0x10a42158848839b 0x6a60d4825284ff 0x7fc0fa81fd0c01 0x1714502861511ca)) (q (w 0xa1c38c42838bfa 0xa862e785d10e3a 0x7fc54b80f30c75 0x1c2c57982391236) (w 0xa3c1d9870904ca 0x9cc137812303d6 0x41c13b871f0b96 0x1c4c63e87810e26))) (q (q (w 0x172c150871e860f 0xc363ff87068543 0x2e8218ecc9914b5 0xa5453b43b18c72) (w 0x16c39f42958a2a 0x16c3b843d58dda 0x17442f343fd8e02 0x1d12203cc9d0e32)) (q (w 0x1c4a215c74b0ba2 0x14ac37a44538542 0x4343cd44758f16 0x17443c244a38e02) (w 0xecc5d944bf8f16 0x142622489b08a0b 0x1bdc05a80590e75 0xe2a286c7451542)))) (q (q (q (w 0x1bb43a4873d02de 0xe2e42c87070e42 0x257c31680c7190d 0x309228ac62d1896) (w 0x207222cc45906f2 0x8ce22484810466 0x222228fc267026d 0x16e4131812303da)) (q (w 0x149c1258ca28a4f 0x1f12295c51f04c2 0xa3c28f82611386 0x2ec3b9451f8a56) (w 0x169c16a848e8177 0x228a295c28f079e 0x22e22aec20103ee 0x1f1228fc7170a3e))) (q (q (w 0x17343a6455f84ce 0x1c2a2c3c3b30e96 0x157e38b816f0abe 0x157c28f81430e25) (w 0x99c08f42a18542 0x132209bc1370542 0x31aa150c5d30d2a 0x1c3a28fc5a50f8e)) (q (w 0x1524255857907b2 0x1a3c30688a50926 0x169430785e30462 0x1d322afc12f0b82) (w 0x47a2c6c74f0b8e 0x30c38745938286 0x123422d80268b37 0x4243ba45a386ea))))))) (q (q (q (q (q (q (w 0x19940a083730b5b 0x2d409788508b63 0xdcc331870f12c2 0x15d42bf857d0b0e) (w 0xecc1338277041e 0xdce3e2821d03e6 0x14f410787d914e9 0x8741d981431672)) (q (w 0x253c12c458786e6 0x16361d9858c84b3 0x47a2dcc6210e29 0x112421045878b0e) (w 0x1d4432884d88b93 0x1dd42fb875b0eaa 0x4dc2e0894f04b2 0x172e1bf836d0692))) (q (q (w 0x15fc3848bb30b71 0x7cc2e584cf0766 0x27c4e181230b92 0x834051813704ee) (w 0xdcc1d98267041e 0x27e10e858704ea 0x16459e83c312e1 0x161c13a8123013e)) (q (w 0x1d8204fc21d06e6 0x114a106c7570b9e 0x25bc54c409f813e 0x18c441a85e30b4a) (w 0x4bc0ff82530c66 0x93443f8888843b 0x245439f43738766 0x68c39087430d3a)))) (q (q (q (w 0x48c3a78a5b1526 0x2ce41258717043a 0x114c09b83b306e6 0x1c2c0d1c21f0512) (w 0x8762298593051e 0x29d21b9cc031809 0xf0e131828f1112 0x8762298593043a)) (q (w 0x133e3d385c70f49 0x20fa2c3ca75199e 0x98c13085870286 0x16e60a189228b0f) (w 0x14ea1b9c373102d 0x13cc1a482731312 0x1a7447884d90e5a 0x16e41b9876b00ba))) (q (q (w 0x94c319865111ca 0x1e7c54981ff0f0e 0x1e9c37c87590e8e 0xecc0a18b390aee) (w 0x114c10e8587026e 0x1a843bc421d823e 0xdce02c80c70212 0x48c66781a30f4d)) (q (w 0xa3c49182731022 0x1366229821d022e 0x9e608e852704f1 0x5a293c3b3049a) (w 0xa3c26c85270fb2 0x8741bf81171246 0x45c49144d988a6 0xdfc08b80168a4f))))) (q (q (q (q (w 0x5e229821d0a4e 0x45c14787d904f1 0x5c229821d0a4e 0x1e940d1876084f3) (w 0x87408b828f0fb2 0x333c26c85c708a6 0x5e13c8265002e 0xb7c0d1c36d0685)) (q (w 0x1a7459780510ed6 0x9bc0cd872d1006 0x48c3d3879f0eb2 0x164c54981e903da) (w 0x15dc09b80170396 0x2244130819b88a6 0x7a40f681231526 0xecc22985770b26))) (q (q (w 0x1440d1421d802e 0x2cbc401873f05be 0x1cf439080cf0d3a 0x2a4c448826104de) (w 0x4bc3a489c30e9e 0x5c0e58593043a 0xecc2298577026e 0xa74490873e843b)) (q (w 0x12ac3a182df05ce 0x1d1c4d38a9309ca 0x9e659c83b30e92 0x169c20283c91809) (w 0x12e409182490446 0x66a111cb390a3e 0x88c54987870b0e 0x23cc34782790e2e)))) (q (q (q (w 0x8740d9860d0c1e 0x7a40f685c10aee 0x5c22981cb0b26 0x171c3d6419b826e) (w 0x7b453a421d8f5e 0x25342464223802e 0x1c6a13cc36d09ae 0x124c152846988d2)) (q (w 0x13661738b7b066e 0x12344fb83490ad1 0x123c16b85328a3f 0x147c345890b128a) (w 0x2ec02e84d9048a 0x184c479865304f2 0x7b426785a50c1a 0x4dc22981cb0b26))) (q (q (w 0x7c41a981e90b1a 0x7a60cd821d002e 0x295c12280291625 0x17c2014c4271216) (w 0x24a4522427992a6 0xa44fb8279048a 0x1740da860d10ae 0x72c2c985c1064e)) (q (w 0x5c0f88353026e 0x66c111801d043a 0x5e22981e913f2 0xa6c48582f51251) (w 0x2ec1b68993091a 0x66c0f489f9002e 0x19a200bc4530b26 0x1c2453385a5070e)))))) (q (q (q (q (q (w 0x16d415d81cb0f96 0xacc1678bb30e1e 0x142414e82af13b6 0x12044d08107022e) (w 0xa1c04f81370766 0x116c41884570892 0x5c42a870d002e 0x12041458c30803b)) (q (w 0x1f42014c70d002e 0x162202ec8ff0b06 0x2bb41748271136e 0x1742048a6b0782) (w 0xa438688ff05ae 0xa1c04f83b3003a 0x3fa00ec453002e 0x12e4605402992ae))) (q (q (w 0x27e43684e280bb 0x2ee30985f90f31 0x14ea0cdca1b002d 0x2f8c418837909aa) (w 0x66c0f6845308ae 0x25043ac41e9802e 0x27c34f8349025e 0x1cf43aa8c7505ce)) (q (w 0x4dc1d985c10eb6 0x8760cd801d064e 0x88e24681070ee9 0x1ca2122c8df0ee9) (w 0x27c17386f50b5a 0x88c1a4837f048a 0x7409b821d00ce 0x13cc13b826708a6)))) (q (q (q (w 0x27e00b81e90b7a 0x2ea10ec12f0f79 0x2a2c3ac40bb8b82 0x2ec0dc821d0f3e) (w 0x4dc2e089f1020e 0x27c2db80671456 0x7a40cd826704ee 0x7a600e8453002e)) (q (w 0x20a43ba86550eb5 0x2ec0dc88910b82 0x7a4497881d020e 0x27c2db8a2b00ce) (w 0x7409b83b30b82 0x9dc133819b08a6 0x26c5d9409f802e 0x2ee08383b30bde))) (q (q (w 0x94c43b81ff173d 0x26c5d9870b1432 0x4bc12c85f31046 0x2ec3de83b30b82) (w 0x27c119811700ce 0x7409b826704ee 0x1c6a00bc01708a6 0x99c1c5401d8882)) (q (w 0xecc3a586ed03a6 0x1d5a04dc017034e 0x1caa04fc75d0ba2 0x94a05dc7310ba2) (w 0x150459c419b913e 0x26ec0e989c883d3 0xecc2e081b9036a 0x157a10ec017026e))))) (q (q (q (q (w 0x17443d0422383fe 0x17443b742458f26 0x88c3f442598ed2 0x30fc53e42238e16) (w 0x26a13cc1171476 0xecc37680eb0212 0xecc215872104f2 0x1be204dc277002e)) (q (w 0x164111852118d6 0x1a442bb821d18a2 0x7fc1298633106a 0x26c1338017026e) (w 0x1bea04dc5750e36 0x321404d872f06e6 0x114c13c8277026e 0x42605a859a8137))) (q (q (w 0x1f1400b809b10e1 0x9244ac4017802e 0x205c493852b131a 0x15dc24e81210fb2) (w 0x298a04dcb390a7a 0x5c602809b0b42 0x1ba446d870c8137 0x9e45a387150692)) (q (w 0x1c643e285771476 0x1c24061870f0136 0x273c0d2409b8766 0x17cc3858823018e) (w 0x1640e984c304ce 0x1c1438c87c50e1e 0x170438480c30dd2 0x45408b81070766)))) (q (q (q (w 0x69204dc09b0286 0x26c08f412183f2 0x7e60f88be8826f 0x87604d8a1b023d) (w 0x5c04d8c7f10e1 0x2ff2111c137043a 0x21c41d6896304ce 0x26c10e81370446)) (q (w 0x5e2298017034e 0x1cd204dc0670a59 0x21c209bc72b0b9e 0x2dbc42f421d980e) (w 0x16ec22d86e7062e 0x9dc3ba820c8447 0x16c2159c05104ce 0x9dc15984570a16))) (q (q (w 0x2374028810704ce 0x13ac13882750246 0x217a159c5bb0446 0xacc15dc6df0892) (w 0xace2dd84eb11ba 0x9dc3bb8c290b61 0x217a174c05104ce 0xba422482f91196)) (q (w 0xa4c23842e98b76 0x964122870f03fe 0x15e4215809f0de2 0xecc22482f90aee) (w 0x19b2149c28704ce 0x10ac25f80bb0722 0x2f405242f58766 0x2438782f508ae)))))))) (q (q (q (q (q (q (q (w 0x14c403a857901ce 0x15d438d820f0526 0xacc16f82e9050e 0x9c413b83b300a2) (w 0x1c1c2dd880904ce 0x5941118107002e 0x12145648b9680eb 0xa2400b87070766)) (q (w 0x27c3d180ba814b 0xc042ba80a5097e 0x109c133827705be 0x5c38385bb1012) (w 0x29614381650446 0xcba05dc5bb16dd 0x7fc15282530c5e 0x1bc412c82450e1e))) (q (q (w 0x15dc2bc842b013e 0x15d422482f90e36 0xa1c05d82df014a 0x1d40b282670766) (w 0x217c59f8ae4814b 0x1c1c13882750246 0x30a443840bb802e 0x1d405280bb090a)) (q (w 0x217c19e82dc80eb 0x55415d85350a62 0x13b409188dd02ae 0x9d40e181c509de) (w 0x5c38385bb04e2 0x2f660b8452814b 0x1c1c14480a500ea 0x9d44ad4075802e)))) (q (q (q (w 0x16c2052c075051e 0x168c0e3816500a2 0x9d450d815315b2 0x1d4147826704ee) (w 0x5c38384570576 0x133443940e7814a 0x99c00b8707180e 0x1d414780e70b76)) (q (w 0x301c42f40e7814a 0xa3c05280e70246 0x9d400b870700ea 0x1c6a03ac26704e2) (w 0x33c41984eb0a96 0x99c10689310eee 0x217c28383b310c2 0x153c2b240a58ab2))) (q (q (w 0x2941b483831506 0x1fc42f850711ae 0x127416d8382814b 0x23dc2838c2911da) (w 0x1c3c0528136819f 0xa3c03f80cf0afe 0x30a460388f718fe 0x99c13b80bb10be)) (q (w 0x1c1c13a80750246 0x2c5a052c271002e 0x2cfc24e89c51036 0x2e444b181f90ade) (w 0x235c2838ae518fe 0x48c1338277075a 0x294138827500ea 0x29643880170e0e))))) (q (q (q (q (w 0x94c31a85f90985 0x2c0c08381c302ca 0x5c38382750246 0x1442bc870f04e2) (w 0x2942ba871b03fe 0x169c48b84528177 0x55c3fa8ab50b6e 0x9c409180bb037e)) (q (w 0x5c383827512b6 0x99c38580a511ba 0x1c1a05dc3b30e12 0x13a205ec017017a) (w 0x170430f40cf8766 0x3045ad875081cf 0x4de07f82c707a2 0x30020aac05b02ed))) (q (q (w 0x5543a8840316d2 0x1c5409b85f70ca2 0x1c3c2bb810704ee 0x39c377875d167e) (w 0x4940e28165019e 0x2f413380bb038e 0x256c2bc85750e36 0x9d403a81231606)) (q (w 0x9c42e080170e0e 0x39c04f80a5050e 0x71c0928267019e 0x1c6c05d81c502ca) (w 0x1c1c05282870aea 0x1d61d98709002e 0x1d404fc1dd1435 0x1c1a03ac0170e0e)))) (q (q (q (w 0x9c413a80170cfe 0x4945d38850814b 0x247c2de81990646 0x99c13b80170e0e) (w 0x1c6c0ff80a500ea 0x2e9c41987108177 0x300418a40bd84ee 0x167c24480bd13da)) (q (w 0x1c3c05d85590ad6 0x1c6c5cb8579019e 0x1d413385751586 0x286c581824b050e) (w 0x2ee00b8707014a 0x258433287f71209 0x1c1c40d81c4817b 0x32c435340cf802e))) (q (q (w 0x1534618892b052a 0x6345d980cf1586 0x1c1d583a90746 0x1d413382750766) (w 0x41c60b83870176 0x29400b8707051e 0x31145c78008819f 0x5c38380b70386)) (q (w 0x39e03a826704ea 0x261c23585950ee1 0x17d42fb88370ca2 0x2e9c38786390c46) (w 0x1441a484850672 0x714092853915c6 0x1d413b81c3090e 0xecc38780bd1766)))))) (q (q (q (q (q (w 0x305c052828f020e 0x1c1c05d857d070e 0x17e407f4137802e 0xce45d382550c6a) (w 0x59429c8ae3090a 0x39c05e81371586 0x9dc1d9870f1766 0x15f405d807504ce)) (q (w 0xa3c0838c17070e 0x2942e080170e0e 0x99c10e857f019e 0x5c38380bb1436) (w 0x1c1c1338b10817b 0x21c2067c075002e 0x7cc42840e78176 0x2db42ab8125174e))) (q (q (w 0x2ecc24285b70332 0x15fc61885390a6a 0x33c14780e71586 0xecc2be849b017a) (w 0x286c03a826704ee 0x2f605280170e0e 0x50408480c70051 0x33e0678a1a8053)) (q (w 0x1622014c5c10051 0x14d40cc813b0186 0xa3c08380291586 0x286c05e871b019e) (w 0x5c38383b30176 0x29403a826704ee 0x99c38587bd08a6 0x1f1203ac11f0053)))) (q (q (q (w 0x132c0c340a58052 0x50c14787d912b6 0x1c1c1d981e508a6 0xa43e28075002e) (w 0xa3c0cb895a8053 0x1c1c0f2802900ea 0x50c2294017802e 0x5e03a80a5002e)) (q (w 0x60452c81510db1 0x1d6516871a8053 0x2082052ca4f0e0d 0x16fa05dc01700ce) (w 0x5c3fc40bd84e6 0x39e1108706819f 0x5c1c8855b1371 0x10cc27f86d6823f))) (q (q (w 0x34c1c94137802e 0x5060ed8b7e8277 0x2fd40ff81b112e9 0x1c6a0a1c0170502) (w 0x82438d4151874a 0x60629e857082ef 0x1c6a0c6c8050e35 0x154c38d41998aa2)) (q (w 0x82629e821083f3 0x165a106c0170fa5 0x5c2cc420f802e 0x8761cf871a8423) (w 0x148a110c3ab0e35 0x5c2d94223802e 0x95600b8524848b 0x11fa12cc0170b5d))))) (q (q (q (q (w 0x14f42c44273802e 0x82e105871a8503 0x3f2149c0170a51 0x5c31640fd802e) (w 0xace483871a852b 0x1f8215dc53d0939 0x5c31d42db802e 0xba600b864285bb)) (q (w 0x17f217ac0170fb5 0x5c3704301802e 0xcbe00b8878862b 0x233a19cc0170b89) (w 0x5c4af4353802e 0xdce29e89fc86d3 0x1c6a1c1c53d13d9 0x14f44f7438b9442))) (q (q (w 0xe7e00b86e48727 0x28d21d1c0171105 0x14f450643a58a7a 0xeae00b87e28753) (w 0x2a1a1d6c53d1175 0x14f41e744038a7a 0x10ae00b87e6879f 0x179a219c53d15d1)) (q (w 0x14f456b4441802e 0x115e29e8b9688a7 0x281222dc0171571 0x2f7438d447f802e) (w 0x121600b8a368903 0x20f224ec0171485 0x5c4c744bf802e 0x133600b8a4a8997)))) (q (q (q (w 0x1192267c017147d 0x5c5374465802e 0x13a600b8a9689b3 0x2af21dfc017077d) (w 0x14f428c44ef8a7a 0x141e2aa871a89ff 0x11b2284c0171581 0x5c44a446d8a7a)) (q (w 0x146600b8ae08a17 0xc8a28fc017161d 0x14f42b243238a7a 0x6b60d6871a8a43) (w 0x1842291c53d0f05 0x5c49d4525802e 0x144e00b85128a4f 0x1d92142c0170509))) (q (q (w 0x14f41d74529802e 0x14ae00b868c875f 0x2fd2296cba90e35 0x5c58e4531802e) (w 0xbae00b82ea8a67 0x2df2087c017021d 0x5c25b453b802e 0x91e00b8246896f)) (q (w 0x25da2a5c01716ad 0x5c241454d802e 0x153e00b858e8907 0x1602146c53d0519) (w 0x2a522a8c0170a7a 0x15cc38d4553802e 0x155e29e88b28aab 0x29b2027c017009d))))))) (q (q (q (q (q (q (w 0x5c4004559802e 0x11f600b847c8abf 0x240a2b2c0171135 0x28e438d4569802e) (w 0x15be29e8b9c8ad7 0x1c6a112c2250e35 0x5c4f345718fda 0x5c29e89d08ae7)) (q (w 0x15d600b8a1c8a7b 0x7ea2bec017153d 0x5c2c841fb802e 0xa0e00b82828aff) (w 0xf0a00bc0170a29 0x307427743c383ca 0xce42498bde89df 0x30743b5876d0a2b))) (q (q (w 0x12dc5d584e08b03 0x1e3a25bc33911ca 0x9622c3c78507ea 0x10ac3ac453f8a7e) (w 0x12ec5ac45898eb6 0x163e02888988b1b 0x1d6c3ac8c6b0e79 0x15660ff85588b23)) (q (w 0x9622c9c0650209 0xf041c1459589e6 0x20dc18a4383883a 0x44c5f643c19462) (w 0x4545a688628227 0x11741b38b4e8b2f 0xd9e08a859714ae 0x224a22ecaa30915)))) (q (q (q (w 0xd022cbc1151162 0x2dd425785170632 0x1c40e383711772 0x166602c84be895f) (w 0x167e08e8179030d 0x15322d0c3f50fa9 0x104451841438286 0x7440db44118722)) (q (w 0x3dc5fc85db024e 0x11fc0b389d88b47 0x4b42ee868704a6 0x8c406a80d1025e) (w 0x18940ff814305ba 0xc5444083010bd2 0x16b407984e88b5b 0x16be41c81028b5b))) (q (q (w 0x9c614782710cfd 0x1e6a0ddc1ff0375 0x10d434b45b192ca 0x16d627a85148b67) (w 0x6ea2ccc1d30b31 0xae424441bb8472 0x16de4ae80ce8573 0x1eea254c4a90df5)) (q (w 0x313c13941d583aa 0x43437a45b98dee 0x137c0c88ad48b7b 0x1bec14187028323) (w 0x3a415c45c18dde 0xbec16542b9873a 0x1e5c0e989ae8b8b 0x1e5437b87930eae))))) (q (q (q (q (w 0xc0422086150e8a 0x171e1ae89c883a7 0x15fa138c27504e1 0x15fe11c828f0396) (w 0x21a21e1c2670785 0x172e3b486f700b6 0xed404a89b30735 0x19415285330b6e)) (q (w 0x25614a8369005e 0x4021cdc5df14fd 0x14da2e6c06101ae 0x112c248437786ee) (w 0xbe418f8be08923 0x284072431f92d6 0xb6404140e58846 0x173e17c82b285b3))) (q (q (w 0x1c422e8c37114f1 0x4740bd45db81b2 0x178640f83dc82f7 0x1c620efc1df0e0d) (w 0xbd433c854f159a 0x179e62f87448a9f 0xa7415a82e90e1d 0x17be49c8912856b)) (q (w 0x1586081856101fd 0xbc06980110559 0xa541b485b707e6 0x83a2f8c3910782) (w 0x129626084a50586 0x18f22fbc9551629 0x103c20a802f0b3a 0xfdc1f882e108b6)))) (q (q (q (w 0x1182170cc1d0722 0x33a1a8cc1d06a2 0x307418040cf983a 0x9fa1f8c36b0603) (w 0x17dc39343f797f2 0x7860f0853888b7 0x18e402880c10051 0x4cc2ee459d8986)) (q (w 0x2d44c582311782 0x124c3d445f7983a 0x180630c81c28bfb 0xd7a306c87b0a99) (w 0x2fe432b85cd00a6 0x3074214827f0c7e 0x6de60e81b680a7 0x6ca0dacc1d0369))) (q (q (w 0x30740dc41b3983a 0x3fe60e80fe8373 0x402081cc1d0205 0x30740824101983a) (w 0x8be60e822e820b 0x8c2115cc1d0455 0x307414a4231983a 0xb6e60e82da852b)) (q (w 0x118a1afcc1d0fbd 0x307416e4429983a 0xbd660e82f485bb 0xc52231cc1d0db5) (w 0x30741974315983a 0xce660e8338865f 0xda2307cc1d1349 0x30744cc4369983a)))))) (q (q (q (q (q (w 0xe7e60e839e8c23 0x1fca1d5cc1d0755 0x30742154613983a 0x110660e84408857) (w 0x121230fcc1d13b9 0x307424e4485983a 0x133660e84cc893b 0x1f521dfcc1d077d)) (q (w 0x30743db4621983a 0x142e60e850a8c47 0x149a316cc1d0fdd 0x30742894527983a) (w 0xb1e60e82c68a27 0x11ea1e8cc1d07a1 0x30742a3447b983a 0x18be60e87dc8a8f))) (q (q (w 0xbaa299cc1d0a65 0x307408742eb983a 0x18c660e8b9a821f 0x2ef229dcc1d0a75) (w 0x30745e54633983a 0x152e60e854a8c77 0x1182241cc1d0905 0x30742a84461983a)) (q (w 0x154e60e85528aa3 0x101a027cc1d009d 0x30740574407983a 0x157e60e855e815f) (w 0x15ca31ecc1d0cc1 0x307429e4573983a 0x15d660e85748a7b 0x2aba2becc1d0af9)))) (q (q (q (w 0x307404d463f983a 0xa0e60e82828137 0x5a321cc1d10f9 0x307409b4017983a) (w 0x7ee60e81fa826f 0x47a05dcc1d0175 0x307409d411f983a 0xd8e60e83628277)) (q (w 0x16d22d0cc1d0b41 0x30742db45b5983a 0xf0660e83c08b6f 0x291a0e9cc1d03a5) (w 0x30743424655983a 0x164e60e85928caf 0x12da28acc1d0a29 0x307445444b7983a))) (q (q (w 0x162660e85888cc3 0x168a254cc1d0951 0x30742d645a3983a 0x170660e85c08b5b) (w 0x2522d7cc1d0b5d 0x30742e64095983a 0x153e60e854e8b9b 0x15822f3cc1d0bcd)) (q (w 0x30742f84561983a 0xc04312822e8be3 0x1d2c38389c90cc7 0x19a61d983ac8ccb) (w 0x3012319c3b30c65 0x2e3c32f445988b2 0x13fe2d484fe8cbf 0x4f2053c50f014d))))) (q (q (q (q (w 0x474013413d8a36 0x4762598140804f 0x144a0a0c3b30831 0x1242ab4419849e) (w 0x2f6c17d800707a6 0x151a259c58511b2 0x2a12287c05100d6 0x9f449f82cb0116)) (q (w 0x12cc17d80030d9a 0x23ac165451380e6 0x144c2ea8a5f096a 0x1ce17d800300e6) (w 0x1bb225ac0b50b6d 0x144e3a587450dfe 0x1c1a2a3c5c10df9 0x9143ce450d8a1a))) (q (q (w 0x1ac3c04585912e 0xf1c53445c18b8a 0x107c07888630b2e 0x171401d82fb0896) (w 0x1ac4a785c1020e 0x112c4a7403b8b8a 0x107c40a848c81e3 0x41c01d85c101e2)) (q (w 0xee2e2806b05f6 0xec02885050529 0x242c415890f0b8a 0x74a1e3c2fb0c06) (w 0x1ccc19f8349075a 0xe74021806b000e 0x109c2c182bb0116 0xf1c17d82b30846)))) (q (q (q (w 0x1cc38385c50076 0x171c2a3433f8966 0x19a40e9850f0b0a 0x10c03580070a26) (w 0x20641e3803b0b8a 0x1b4c1808615019e 0x1c1c15d808b05ea 0x12cc17d82b300e6)) (q (w 0x14ac0e586e680d7 0x1ac1d683010c2a 0xcfc21e82af0536 0x109c2c182bb0116) (w 0x1c1c25980070846 0x1714021805100e6 0x10941ce82fb0566 0x2cac2d7404385f6))) (q (q (w 0xec0288b391766 0x1714259870f078e 0xe1c02180070aae 0xa5201dc2fb084a) (w 0x26fc17e4043816a 0xec020804705f6 0x26ec21586f8808f 0x33c2fc863d0df6)) (q (w 0x80c2ea829d1236 0xc3be83470346 0x37406084b305f6 0x1c1c023803b0082) (w 0x2ecc1b4406b80e6 0xec06081d39236 0x13dc17642b38966 0x177c590853b0c96))))))))) (q (q (q (q (q (q (q (q (w 0x1d243a589c70e7a 0x23cc05a80ad134e 0x3040ce42ed865e 0xec07183010bd2) (w 0x1cc38380470966 0x12f4190842a833b 0x1d642c8812f0bbe 0x1c5c17ec5590eba)) (q (w 0x34176819d0156 0xda42fc868f0202 0xc9c15980cf062a 0x1c1c060802d0816) (w 0x38c023806b00e6 0x1220cec4b30076 0x1c2a024c03b1236 0x1c2438780b50286))) (q (q (w 0x12cc03987070182 0xace01d80e30092 0x4bc17e82010461 0x15343ac875b00c6) (w 0x1a3c18086250286 0x4842d142ed862a 0xbf4295875b039e 0xbb405580b101ee)) (q (w 0x17a434782b307a6 0x12418083150c2a 0x1ac0ce87090e32 0x12cc0168327008e) (w 0x38c06080730e0e 0x3742df402d8076 0xdbc4a740478076 0x1041a180dd008e)))) (q (q (q (w 0x1cf2023c2fb0076 0x12638389c7099e 0x124035c0b506d1 0x11c07180c100e6) (w 0xbec01686cd0e1e 0x11e259803b0082 0xd1c02384b10115 0xbec01d8041005a)) (q (w 0xb41ad8008805b 0x10619583de8077 0x2dea023c1510841 0xce2024c2e70322) (w 0x1c32039cb590d22 0xc3c40f408b8176 0x1b446a40f78582 0xa945008c4680db))) (q (q (w 0x199c06741218d7e 0x94c01a81a482a3 0x14e40af824c8323 0x6760f2828f1246) (w 0xace38981e31941 0x1452173c387089d 0x2b9c0e341fb83f6 0xbb61d981e3182e)) (q (w 0x33a17dc1250855 0xfda17ec2a51422 0x17e440c85cd08ce 0xcae31a88ee8643) (w 0x341cb8a2f0c89 0xda429384cd0826 0x33c33880c9021e 0xccc1858440867f))))) (q (q (q (q (w 0xcce06786530696 0x14c08080650719 0x18ba029c3690202 0xd3c029435b885a) (w 0x19c42fc834b069a 0x7c40a04053819e 0xe5e3128230871b 0xf1e1d985ad0e11)) (q (w 0x1c4a183c477060d 0x20bc26b43d38186 0x10041e48a1f03da 0x205c4fb8c0907fe) (w 0x5b426743c986da 0x5b618085e9034a 0xc020d2cb050c3d 0xdea1cbcaa1072e))) (q (q (w 0x17bc24543f787fe 0xc1e18383d287ff 0x50e0a18c750a99 0x1cc21e9c43f0c5d) (w 0x1c1a200c7970216 0x1c438341c18382 0x10f60f38706883f 0x140411184790489)) (q (w 0x11ec2d58222887f 0x8f4107843f06b2 0x142c42286b10d92 0x83e1fa832f05ea) (w 0x1894028823f0461 0xda211fc301052a 0x44215443f81a6 0xdc29d444f801e)))) (q (q (q (w 0x7fc1184479806a 0x52c0a381b288f7 0x12c60ff870a8367 0x1e1a0bcc1790e0d) (w 0x167438344b3812a 0xa54333804089af 0x1c1a020c3ab019e 0x14cc38a40298052)) (q (w 0xbc18785e08a03 0xb6c33382c10022 0x33c2418369052a 0xb061e0853d0f0a) (w 0x4416d80f70755 0xf741b48295005e 0x1da41ef80cf0cce 0x3de06785330cce))) (q (q (w 0x3dc3b580410f25 0x3de0088ad08083 0x5ea094c3c10251 0x1c1a0bdc3b303b2) (w 0x1b2c3c241d995ee 0x143e1e886ee8a17 0x167a23dc0b508f5 0x230c2f841db83b6)) (q (w 0x18b43d045138f0e 0x1a4c1ca452b8ed6 0x14f61ac83aa872b 0x49428a87f100e5) (w 0x3b42d9407382ca 0x161631c8bba8aaf 0x1d322c8c3f5077d 0xdda1dfc747077e)))))) (q (q (q (q (q (w 0xfd41fe41e783ce 0x91c3b84377852a 0xddc02043fd957e 0x1e9404a877086ef) (w 0x167e02083f50b3b 0x26e3c3809b0eb1 0x104a2d1c2830f11 0x1d3a2d5c4410652)) (q (w 0x16ac2d8842d0642 0x33c2fc810106d2 0x16ae08487088643 0x9ca2d6cbc51341) (w 0x29ea139c34b0876 0x23dc14d8ab1078a 0xa8c198434b8a42 0x17743208065069a))) (q (q (w 0xb7c2a484950d0e 0x109c2108423070e 0x3bc07242a389ba 0xbe4224882d0846) (w 0xff43d940ef805a 0xfe423e4331848e 0xd3613984670c8a 0x152a1fec0b10205)) (q (w 0xda221dc3690182 0x275223ec295186a 0x8c223ec47d0162 0x2d421d45af84a2) (w 0x171638783f50b83 0x67a2e3c4cb0e19 0x1124119828d123a 0xe0c06e8416851b)))) (q (q (q (w 0x112c246848b1696 0x67e112819e81bb 0x1c1a112c4b70b01 0x184080438397e6) (w 0x119c1fc8502882f 0xd3e1a7862d157e 0x33c33880d90641 0x5ac27e84e08643)) (q (w 0x13862ed870a896f 0x11a22f0c8bf0689 0x246c5d945ef816a 0x180e1f686208be3) (w 0x68a0f3c1e70e0d 0x68e1b689a30d9e 0xc262388309066d 0x2ddc5ad822114b9))) (q (q (w 0x1440804337805a 0x1afc05982e088e3 0x17e41cf82a50276 0x33c33886670ca6) (w 0xd14028810485c3 0x140a1cfc29d07b2 0x88a148c291061e 0xf82111c4f7061e)) (q (w 0xbf615282fd081a 0xf8403080970735 0x199c2fc81050b26 0xdd41f68490861f) (w 0x10841c3821d07ba 0x1c3c08380c101e6 0x2fea1cdc44b060e 0xc2432e864f106e))))) (q (q (q (q (w 0x3cc07a80d114a6 0x3ce183870f054a 0x22f45eb80530edd 0x19d4199844280a7) (w 0xf6603283fc8613 0xc221fec9c10845 0x51c30343098776 0x18142e38134881b)) (q (w 0x11ec00781470bae 0xda42f1802f01a2 0x7fc16e8315052a 0x160c387870b016a) (w 0xdec4854135893e 0x4d438444918916 0x3045f741358766 0x140e1b4851909ef))) (q (q (w 0x2e7a248c1170921 0x1d7c45e4135826a 0xc7437a420d841a 0x105a163c94b058e) (w 0x1e441a6847d14a6 0xbd433c83210f1e 0x10ea18ec0cf0bf2 0x1034118432187ea)) (q (w 0x10360ff822d01a2 0x199c2b680110e16 0xbc18a85e3019e 0x142c1fa82c0882f) (w 0x201a2ebc70f06d2 0x105c3d5856d053a 0x32042c1870f0bae 0xda42fc866700a2)))) (q (q (q (w 0x4d424f80cf052a 0x163c1d544179482 0x12c411f458f852a 0xda402880c116b6) (w 0x163a258c02d052a 0x12c409a458f856a 0x2eda258ca41082e 0x151a2ebc3ed0922)) (q (w 0x201c1c3836d0b92 0x175c15a8987068a 0x1640608b5b0e26 0xa541b4866700a2) (w 0x160c3878135019e 0x12c43838a41082e 0x151e3158240856b 0x8d423fc1ff08fd))) (q (q (w 0x2d6c38b858f08ee 0xa541b480510182 0x290420b8583026a 0x15dc15a84b10e0e) (w 0x8d63138240826b 0x4d65cf81350f79 0x14ea15ac51f0e21 0xda220bc16f1356)) (q (w 0x1adc382447789c2 0xf8e11c83e28963 0x147e1b6811500f9 0x41c1c982d311f9) (w 0xf1c09a45d7860e 0x23f44858aaa8c0b 0x1c2c30287068c0f 0x41c159828e8c0b))))))) (q (q (q (q (q (q (w 0x7fc16e82390c5f 0x1c3c1d98709016a 0x181409a8635860e 0x2d2c38246058e16) (w 0x41c27480c1018e 0xd7a320c3b30e12 0x1ac436984f50afe 0xa341f682f50ec6)) (q (w 0x1d742eb88fd0eb6 0x181432081070ec2 0x48a146c577026a 0x2f61258249017a) (w 0xa34124c5db09d1 0x1c12125c3b30e12 0x20b422e87630aae 0x1d843aa83c107da))) (q (q (w 0x33c36986710496 0x1c2405a810705ea 0x4d4183870f0766 0x2a92125c605051a) (w 0x165c41443c180e2 0x1814385824b09d2 0x92e1d98709051a 0xc0430a8a9d0369)) (q (w 0x125410d8544851b 0x1a240d48629051a 0x11ec096812714a6 0x178c44086150bd2) (w 0xc0416e80f501a2 0x127c0ff8143062a 0x1c3c1d98709016a 0x50e1258135060e)))) (q (q (q (w 0xa9c4c3830b103d 0x199c1748463053e 0x1c2a0d4c037019e 0x18d438541438286) (w 0xa360a18707026a 0xa7e2488c1514f9 0xd2419a8a5b0e49 0x77424183ed091e)) (q (w 0x11ec206828f002a 0x3d406380d50472 0x13a416e86530bc6 0x2d408380cf062a) (w 0x7fc38383070e1e 0xe12153c3b30e12 0x3c4185c48d125a 0xa340a182a6866b))) (q (q (w 0x1c2c125849f026a 0x177434489d88287 0x94c0688a5302ce 0x7fc274837d0322) (w 0xc042f483151102 0x7fc05a82dd025a 0x1c3c18a85e308f6 0x6461d98709060e)) (q (w 0x64438381e50c01 0x178c2f4847b024a 0xc1c38783150602 0x92e1d9870903fe) (w 0x109c38880d90821 0xdb440b848d07da 0xc1c38780b5020e 0x92a146c3b30e12))))) (q (q (q (q (w 0x1c2c0a18135093e 0x73c096819a826b 0x3540da8661028a 0xc042f4861501ea) (w 0x168c65a414382de 0x9dc0a2c0d917ae 0x142a0cdc3b30e12 0x1dca125c0d90b7a)) (q (w 0xa9e30686570506 0x108c22a81430801 0x1984096841705be 0x30407a80d501a2) (w 0x1c320a1c3010c2a 0x51415342dd8cae 0x1c3c06785f9016a 0x66c41442a7860e))) (q (q (w 0x178c0b182308337 0x58e18085e9062a 0x2d42a680510649 0xc1c38783010bd2) (w 0x2e7a192c3b30e12 0x195c3b64135826a 0x17e405a8145054e 0x516183870f019e)) (q (w 0x1d3a153c82905b9 0x1d243a589c713f6 0xd021bec47f134e 0x1441b2808305a2) (w 0x1de4226884108a2 0x1bb413b872101ca 0x1d2c27287c105be 0x33c2fc816f134e)))) (q (q (q (w 0xcbc47983010c2a 0xb41d9813506fa 0x4bc13b872c8107 0x7fc2ac85fb018e) (w 0xc542f1816f0106 0x4d41be83010c2a 0x44437c40838766 0x2724097872d0f82)) (q (w 0x7fc2ac85fb018e 0x1c5c0b780830f7a 0xc0430a83150bc6 0x1c82041c1350766) (w 0x2d443bc80e584ee 0x19c18442d18766 0x2e9423e852b157e 0x35455089c9025e))) (q (q (w 0x7fc2ac85fb018e 0x19e40b7808305a2 0x178c06785f90746 0x16a41808615062a) (w 0xecc09a871706fa 0x4bc23d40838816 0xc1c38787090322 0x25fc2b441918766)) (q (w 0x22442fd42d18766 0xb440ff85591302 0x18542f481910106 0xecc18a83010bc6) (w 0x20e38b816f026a 0x8c2141c2830f4d 0x4bc0e881cf113e 0xb4606a8283135e)))))) (q (q (q (q (q (w 0xc840d9827b0a8d 0xb443cb8665184e 0x178c38b816f0766 0xc042f48615062a) (w 0x18c31c80d1016a 0x1c1c06785f90986 0x7440e7889e84f7 0x4bc1188ac7039f)) (q (w 0x9ec13b872d135e 0x130c35b80d500c6 0x1c5c3de80b50c72 0x1c1c041891b0e1e) (w 0xc542f180cf0bf2 0x74609a83010c2a 0x5bc29282830f41 0x9ec07a856884f7))) (q (q (w 0x50a13dc3b30e12 0x15a40b780f50a4a 0xecc0e8870904f6 0x1c1c0418717026a) (w 0x50e31c84688107 0x1c1c041819b0ad1 0x29843ff40838e2e 0x4d438a419b868e)) (q (w 0x15141dc839883a3 0x74424982838a92 0x2d40588a530cba 0x36418a888105a3) (w 0x1452184c1ff01a2 0x15145e084f902d6 0x3c2ee840d0926 0xc2414a822d0462)))) (q (q (q (w 0xc5444085e3034e 0xc260ff80d101aa 0x12dc2a285f71155 0x1e843da846d0926) (w 0x22042f181ff0612 0x4d419788f3062a 0x912184c0d101aa 0x138c16f8423084e)) (q (w 0xcbc47982f50da6 0x17dc318436589ea 0x178c1b2825102d6 0x30406880d5062a) (w 0xd9459c81d486cb 0x1c4c05a854b0e2e 0x2ce41ab41d58182 0x2d42a581d103aa))) (q (q (w 0x1c5c184891b0e1e 0x3043de80830e26 0x1b4c5ea85c283ab 0x21ac640430985ea) (w 0xa5402b8011058e 0xc2452980b10266 0x2f5c65a84f5017e 0x1c5c06c81d50fae)) (q (w 0x17e417a86b10e26 0x1ef418a868f019e 0x214c14141d5826a 0x14c40b980010cb6) (w 0x2204205891b03fe 0x1aea000c70f062a 0x10b4311891b0ab6 0x5ce3c387a70f42))))) (q (q (q (q (w 0x2f5455f86ff00d1 0x1a62ec85df0bda 0x1a4019803109c5 0x1ac433c84f5017e) (w 0x40419788f305ea 0x1c5c38f80cf0bf2 0x2c40558713034e 0xd0c02942c786d2)) (q (w 0x195416f891b0692 0xb1c3da878b12a2 0x2c4028800102e6 0xda4080870f0156) (w 0x1c4c38b81d50c72 0x33c33885f90106 0x21da000c1350f7a 0x191a029c13504ee))) (q (q (w 0x5ac188851d0bee 0x139426f8441157e 0x108415f82df084e 0xe1c1dc8a7b084a) (w 0x7fc24985490a8a 0x1a3c2f182f50cf2 0xcbc47983151102 0x2794250822282d7)) (q (w 0x19d437f8bfb0886 0x19e45298ad10cba 0x33c33382f50d62 0x354063832f11e6) (w 0x5ce06c809501a2 0x16dc0f482770e69 0x4cc15482310956 0x75618a868f0bc6)))) (q (q (q (w 0x152c0ea83ef02e5 0x1c3c05a84c30642 0x33c2fc816b1236 0x31c06880d50b52) (w 0x9dc563416b8182 0x14e0d3805302d6 0x14e02982771051 0x18e438784e91235)) (q (w 0x33c2fc800100a6 0x20c38987170f7a 0x14e05e862e8003 0x18bc11c85a10e3a) (w 0x1c5438c83070e1e 0x4d404180010e26 0x1dac1518abe8003 0xaec0ff83fd05f2))) (q (q (w 0x1e8406880d50182 0x33c32982f50cf2 0x20e3d383151102 0x2ce43d2891b0b89) (w 0x2f609a83b30e8e 0x21dc05e82770105 0x4d43eb83b30e8e 0x20e00081350f26)) (q (w 0xc042f481ff0c31 0x4d415d817b16e6 0x2f61d987090002 0x173c0238427080d) (w 0x2d419b859e808f 0x4d459c80470e1e 0xfec1fc8646808f 0x294c34485730932)))))))) (q (q (q (q (q (q (w 0x11bc18a868f063a 0x5ae17a86b10976 0x4cc14a801110d5 0x4618a868f0162) (w 0x294c0b58a910ae5 0x320425d846f0022 0x13740238bd7196a 0x1ac404180d90182)) (q (w 0x405e8b3905ea 0x461d987090766 0x21241aa82910881 0x89c5c28621077a) (w 0x294c32482ab10d6 0x2c438e834f17f2 0x1ac433c85a901aa 0xc5434782f50d92))) (q (q (w 0x49404f81c6817b 0x2f414a823100a2 0x7fc18a85e309ba 0x95c14d82bf0e32) (w 0x304041870f0af2 0x4d415d801105ee 0x854120409f8002 0x71c5f288470c4e)) (q (w 0x144092800f028e 0x130c23d898b0642 0x17e40ff809f016a 0x39418a85e3019e) (w 0x1c4400880c70766 0x1d041df400f81b2 0x1644640409f8e96 0x1c3c04f804717ae)))) (q (q (q (w 0x16a4007891b1672 0x409a83b30022 0x3e04180d90182 0x1d140ff861916e5) (w 0x5ec15d82770766 0xc042f480c70e56 0x1445ad87688023 0x1c3c05a84c3012a)) (q (w 0x33c2fc80111236 0xecc00787450a16 0x3640608001026a 0x13a4384400f8106) (w 0xecc0e983b3001e 0x17bc1b4400f801e 0xbc451987188023 0x1c341998a530c96))) (q (q (w 0x33c32980f90162 0x2e94118404781aa 0x137402340838996 0xaec54d80830816) (w 0xc542f181ff0002 0xecc09a800f0e0e 0x1c1c0008a9b0116 0x92409a82bb001e)) (q (w 0x9440e785a4808f 0x2d6c041876b0ede 0xa54265805100c6 0x178c06080d50bde) (w 0x50c1808615062a 0x50a045c0cf0bf2 0xecc023808b0bb6 0x33c2fc87070002))))) (q (q (q (q (w 0x3e3898135001e 0x1ef2023c3fb0a79 0xf1c383400f801e 0x28ca04fc6350117) (w 0x1e943b583f50352 0x84c38640bd8f42 0x33c32983070e1e 0xd5c299876e81cb)) (q (w 0x1c3c05a80bd01ca 0xc1c06786530e12 0x30419b80f50766 0xc3c0b140bd9672) (w 0x128c3b881e3054a 0x1c24183870f016a 0x2d9a072c0cf0766 0x1c3c25d820f04ee))) (q (q (w 0x1dbc1d983070e12 0xfd455482e90e4a 0x199c085871501ca 0xc1c38780b5019e) (w 0x16da072c3b30e12 0x175414e8b5505ce 0xbe45ad87bf1192 0x153402880e50267)) (q (w 0xc1c38780b5017a 0x2ce420583b30e12 0x409a800f013e 0x4bc2d78524817b) (w 0x2d407a81d101cb 0x178c38387090e1e 0x3c18380bd062a 0x12ec12041478766)))) (q (q (q (w 0x26a431584a71306 0x8bc05781f5184e 0x18343b58ba50462 0xc5434785e30766) (w 0x18c06785f90cae 0x4cc05a854d00be 0x1c1c0a3854d00a2 0x426e809f017a)) (q (w 0xc1c38780b5026a 0x27e1d9800f0e12 0xea41fe82df0b95 0x58c13880c103c6) (w 0x8b4383823909d2 0x41c15d81ff0322 0x1e5c384870f016a 0xc542f180cf0ca6))) (q (q (w 0x219205ec3b3060e 0xc1c38780f3054a 0x3cc19b876881e7 0x3ce20584dd0182) (w 0xc3c37b81e302c5 0x194c05a82a502aa 0x24041494133819e 0x23242ea83490046)) (q (w 0x4cc3b482f9164e 0x1f24079854d00a2 0x1c3c05a8b390f36 0x1ac43c9840b0e12) (w 0xc1c18a868f05ea 0x3d407240238766 0x396183870f016a 0x2f0c4d48a8d1191)))))) (q (q (q (q (q (w 0x1534028806300be 0xe5c55081fd01ca 0x1a3c05e80230e0e 0x1e4c3cb83150bc6) (w 0x4d400084dd013e 0x1c24183870f016a 0x92a011c3b3001e 0x1c1c274816303c6)) (q (w 0x1c3c05a81ff0322 0xc542f180230e12 0x27e1d9800f060e 0x133a011c0230bb5) (w 0xacc05ec1c502ca 0x1c3c05a854d00a2 0x3ce1d98709060e 0x2bc4d4898302d9))) (q (q (w 0x1c5409780af845e 0x1c1c099c06300be 0x27c011854d01e6 0x137418a85e30d1e) (w 0x1c3c05a81350002 0x3c1d98709060e 0xa6c2b882bc8003 0xb42007c7bf1192)) (q (w 0x8e06880d903fe 0x8c11f87b10461 0x79418a85e31102 0x438b802383fe) (w 0x3ce0b28352813f 0x17e40808051038a 0x7940ff809f0656 0xdda04fc7bd0002)))) (q (q (q (w 0x17bc48d870f1672 0x2da0a3c135013e 0x1440e288e71236 0x4d40f28147052a) (w 0x1ef4000809f0bde 0x1440798b8a813f 0x8c19585f90202 0x2c4452d402383fe)) (q (w 0x1cc5c540b79952 0x1c843bc805111aa 0x1d1c06785f9016e 0x79409a83b30046) (w 0x8e465487048047 0x14446a8125045e 0x1ce18a82950bc6 0x1c61b880711595))) (q (q (w 0x4406385ef00e5 0x404f80230f7a 0x2ce438040238e2e 0x16448d870f0642) (w 0x17e42f782950f56 0x1ce383847f019e 0x52c38783210469 0x246c0fa822f17ca)) (q (w 0x1d4c0418ba5135e 0xc542f183b30ed6 0x17e428883010c2a 0x17bc14a8063019e) (w 0x15d204fc13508fe 0x27c1b88b7509e6 0x7c423f816f0bde 0x17e423f80730286))))) (q (q (q (w 0x8c3de8707019e 0x70a011c0010e2e 0x94c0b281c51096 0x60c2bc834b07d2) (w 0x1c3c38881ff03ca 0x3040118001016a 0xaec18085e901b2 0x2d841184073826a)) (q (w 0x27e18a85e3052a 0x8e40c38ca9116d 0xecc12981cd02ca 0x7fc2f481e5026a) (w 0xa1c1a5845a816f 0x27c0398071016e 0x8c1d982bb03fe 0xc04060800103ca))) (w 0x73826a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131956429242427),(7,4766935775472798587275838187749490),(8,62675854032922),(11,6862891436129814577174),(12,2031799),(14,70730462468694406227099762),(15,1585329197751664657),(16,6774919088359793276237139554197518),(17,8634085135073692573728),(19,64080743203937252887724177),(20,1058448727105191982),(21,15637487750),(22,14698537099),(29,1058466873409659014),(30,6494024117452704669832),(31,586846450401634976841080094856),(32,69521499696976107013406742),(33,47832447057934),(35,544997683828957216),(36,60149737269758787654810196241998233606),(37,8634058125027579355278),(38,544755278406032920444406988938),(39,7600878292671192629274),(41,136904231477281),(42,12081045550),(46,132505043869801),(52,479138344104267963209567688571807458213894),(53,47832447057946),(54,1085463728604979335),(56,8892262988718240293009),(57,4543720317807336132585029491752987),(58,842266599142613106),(62,614088989948012807706455433376),(64,435806883542358030672054009992),(65,6288116491816483679071804720414742),(69,95665229619233),(74,34458186293667916167774230),(76,8670983143871089336523),(77,708171223749483500168295079958),(78,131949516365927),(80,120960977551507),(82,1058448728715903022),(83,1058470169796796589),(87,267915721981715240694497969927100761551934231538647046),(92,1058466319291236430),(93,43433863675930),(94,792729751214579738),(95,13577312604388663763017),(97,1843415),(103,428),(109,27202970889757340920266758),(110,579423948543549079409344618611),(114,93695551315155562946371611),(115,569514684466392648589430013998),(116,123709286916303),(118,114852565094406978030247963),(119,76473229073770265968238778),(120,1013431426891251745),(123,23576673127319215200657418),(125,1040445326731919498),(126,29319845686869884164816910),(127,157232310468630),(128,157232310468622),(129,157232310435854),(130,157231907782670),(132,15099944983),(135,50029926785038),(137,123709554925713),(141,222104838832168),(142,1085496718316134573),(143,4612231017210795745367),(144,56826829551951518652948248394123624463),(148,846820508149536170096974290966),(149,13208413748962376736809),(153,3992255378889580842010320433770816052524138511),(154,1892538),(155,563013732679770189),(157,104584702257691367991533587),(158,7464550726651088202417856934846512),(159,574474002033364376239985836209),(160,9298276008123595751580),(162,41875550224951558840994896020261691425),(164,891425031574052344718489616454),(168,343),(170,12322934004626561294353),(172,76171219020328988810092713),(173,1139543212648169641),(177,6494042076319836422166),(187,102816485367922),(188,102815948431406),(189,129208052736173),(192,1135041810500321395),(193,1058470171944280203),(195,8486322025807343861928),(196,70730646913613844503167147),(198,842271545871089778),(200,1396179110363258913),(202,8633913992245169733770),(204,15235440754),(205,69520872489714885332385934),(206,9150670542431558426784),(207,76473192180282117944770674),(209,623996742093032377857737351310),(210,702630269467648091),(214,8080642274973436698738),(215,11879653422),(217,1360118426701742121),(218,1360113478899417102),(219,1360113478899384334),(220,1360112928808026126),(221,777520043248326983419626479671),(222,792729753027223687),(224,792727004046802990),(236,1058470170803527726),(237,8892366574258851537069),(239,97318121644078),(240,1085495067505189033),(243,1085497266796634158),(247,1121528812259319953),(252,15235178610),(253,307043890308155370335036063782),(257,123155772473377),(259,34456525915544701768908806),(260,819754100241612915),(261,102816350888050),(262,871582331249792817666055667744),(264,1693419988130267192),(270,120410819158130),(272,120410684416114),(274,579425459663894030720105799722),(277,1396146674501828646),(278,11437499272096421175318),(279,1396146674501730326),(280,1396146124410372118),(281,1139543211977171104),(283,986391134543929499),(287,579412159893152001696259637270),(289,8892344070006086434985),(290,208915598770268),(291,12987052816778924843040),(298,1657386792527921200),(300,208915598835820),(313,12987070831176561827872),(316,139104932864145),(317,76171182108763760718372897),(318,8486434621845811880075),(319,1747449987975569480),(320,1117019165787865203),(321,916177787546131378791088799762),(322,72544035498868367010684970),(323,16980582641),(326,72846082648513103012519969),(330,2147663886),(335,1121520016971530385),(336,59485386977857125768418501220448157702),(339,86446239810705911645069334),(342,30830486416546749686562822),(344,1085494517682487497),(346,119850727112726),(348,557139214337006854426701906062),(349,15436898419),(352,554663031952743786334015193110),(357,986402131404865678),(361,1058466323519627468),(362,1049465171041722536),(364,4401797928711388312316342732701834),(365,53332488683552),(366,1288142746279952406),(368,4464630036425815547983),(369,72846525437937515333279914),(372,48384350666807),(373,4612203991214515216463),(374,8486515680039551484038),(375,32947139645564275264667654),(377,8302021240799134081227),(378,413),(381,752164366870962246),(382,846782120068754462747490697230),(384,432),(386,1085496717980688557),(387,1761313),(389,72543851202616101191286928),(390,8486322022506594091054),(394,420),(397,111611974221965),(399,76171182131347190535807111),(400,8080218893171848118294),(401,1067473522573025395),(402,792729745644331034),(407,416),(408,871584749913088770774127009824),(410,594279229014937612811603410977),(412,424),(415,2332742052908194906570832765779997),(422,123323420671536547729367072),(424,9297861653862831218720),(427,9150666047630171045977),(429,4612231017211466883163),(431,563016481593032760),(433,563016481593237611),(435,123709488226461),(436,2147696662),(437,3547423),(441,579422437386274564424498511987),(442,123709286916241),(444,132506252378321),(445,123709555286161),(448,123709487816849),(449,792727002435403815),(452,225331384349031170059056332806),(453,986399381619105906),(454,76171477306251973460459665),(455,123707407597725),(457,8670983144970533838963),(458,560804450630298467830773527373399300587526),(461,846818997028934480070602661915),(463,86445870880273606357082138),(466,9187491979034602586227),(469,53332220182560),(470,6899902032168378056819),(471,579422134970316159343226077299),(472,1288156490712219674),(473,183),(480,1013423727357198481),(481,1085496165607530656),(484,1085491219684516000),(485,12987070831177165439005),(487,16443482227),(488,1288072926284922897),(489,4612231017211466883101),(490,927841588460568591),(491,76171182131347190535807123),(492,1288072927828508679),(493,103371644007166285533864018),(494,1540279456911474710),(495,1540279456911376406),(496,1540278906820018198),(497,123706869751836),(498,1058469622188810455),(499,72846414689911934054695119),(504,287),(507,123709488177297),(511,1013430876867133585),(513,6899902034917157068915),(515,1080977166776893472),(519,1558296054712647754),(520,34760011924706101771321366),(521,1558296054712582170),(522,1558295504352788506),(524,8043708236829399711766),(525,1058466873409667279),(527,113809185431598),(532,563003285842886688),(533,517972787932479526),(537,9297807598024261525520),(540,1837521980522823709),(541,8080110801832988901398),(542,132503030603822),(543,50029926727699),(544,53332488618016),(551,517972787932028935),(553,9298239943588489093232),(555,75264192573692291899990131),(556,1121528813467205789),(558,1013428677307007133),(560,1134992874514546720),(562,3579060206902842753046),(563,12987052816778052313120),(564,933974),(565,827014676889565655717609332750),(566,7505115550093174195750185911320626),(568,157239759601690),(569,1085491219214368913),(570,594277110627219172277757411350),(571,119859249938454),(572,58830448975883),(576,990912327095312498),(578,517972787932512298),(579,8597218666330316988586),(584,123709756735633),(590,26391433527334),(594,113652235457531251960594505),(596,86446829827249105673650198),(599,5111763977948954719381432126767249),(600,1288115259294613526),(601,569518308734706944349917413398),(602,47834259308599),(603,13356005718149585920045),(607,463901001410535438),(609,1288077325875019790),(612,891425031574052344718489354278),(613,43433863675926),(614,436899196801646618),(619,86446866914381592246206496),(620,12987435648586110173216),(621,7505115550092362133623752429551632),(624,14631256091),(628,63225878470682),(631,76171477229708371712434272),(635,123709756252187),(639,114855996346436178429239404),(640,1035876298645954582),(641,68010157955070956834914326),(642,1753111),(643,623994324019964650324212531314),(644,106394770266998495117058080),(646,4868347825001033473641364408950816),(647,86445058939803186887917590),(649,4665494005707380626330798604795936),(650,517973337956999210),(652,7600896313664087523350),(655,614091105900270054031100600477),(656,9335169526510470668403),(657,8080637785668265795699),(658,463901001343385614),(659,50583642456090),(660,12986944727088460570656),(662,8634089657373205602418),(663,1558296054712582203),(665,463919145969901590),(669,58830449360938),(671,14020088509201847705651),(678,30238314774542),(679,9298239996916614832160),(680,70730646958599258543751206),(681,63779392602162),(682,8338914725095779025010),(686,284758549830683712087677796358),(687,50031738748942),(688,14943150779229098213398),(689,114363102224523),(690,7464550728467797728579036809797680),(691,921139219441970303187357958226),(692,58827831894042),(693,71031291772857637833588850),(694,12618554794363857715222),(695,950359589014364275),(698,62871780058454819286024214),(702,50032745381907),(704,70730646877534465519370282),(706,57494912166266088324436146942078353434),(707,9150593986729276547159),(708,70730646787462470421659686),(710,108203325485551235583762470),(711,69823103471688896651460630),(713,1288072925882269703),(714,208923115102324),(715,136904298848413),(716,508963386433069073),(717,1843286),(718,5030607096387792982256306088050710),(719,41210733378200633430070590747286175766),(722,11142297321521979711530),(725,15100985367),(726,8634071641874446803142),(728,9298276029017134923869),(729,104576695600647841765367834),(730,4612203994514123972650),(731,47834259308566),(732,871585958248666644077842006032),(735,15033663521),(736,8080110801832989089824),(739,113252852039702),(740,1139534415481421978),(742,1288079526508888075),(744,1085485721588998279),(745,213856219643910),(746,8486466158039661658246),(747,8670983144970063339553),(749,14630215707),(750,222652312666118),(751,224851335921670),(752,1085484072321990798),(753,3449143),(754,111829881547431942942285874),(755,76170591596771825752129568),(756,3547451),(757,72846414644858892733243558),(759,7650861079),(760,12214747159),(764,3514655),(766,8855491060922825105507),(767,9298276032309361516649),(769,977347647177023544),(771,9187491979033931481248),(772,3186987),(773,614090803336724210853124243600),(775,15090724729618744590346),(776,1288072926284955665),(777,563012083009781840),(778,3547439),(780,172634801659954),(781,1711506404987002972),(782,168780672630856),(783,68727597850716),(784,544997684231733304),(786,3547447),(790,508960090113040416),(791,123157651775521),(793,10552551008594010005558),(795,1711436585998639196),(796,1288077325875019802),(797,563003285104230429),(798,1288055334098911249),(799,4612194978516896579613),(801,4612194984015663063088),(806,15090724712026558668814),(808,3481935),(809,3514703),(810,563003285842821152),(811,1288072927291588630),(812,3187027),(815,8633913992795529773191),(816,11142315338119445266446),(817,30790016876566),(819,3514711),(821,3383643),(824,3514715),(829,71032730812578761746538665),(830,12765664862997775466522),(832,986403780672577675),(837,1085491220087267537),(839,3449191),(840,3481959),(855,12080996520),(857,614091105900292572028834799814),(858,1135030266030686301),(860,1135009373095297180),(862,9298240006267967332527),(863,103367400792108542871592982),(866,1013430876330262673),(867,25994783138088232987738118),(872,623996742093032377856596476104),(874,623996742093032377856395141320),(878,1134986279256711183),(879,1139543211708735664),(881,14020088509751603503133),(924,819750799357165583),(928,9150593984536427307062),(937,981897980947316763),(955,119860794843279),(956,1288061931168702478),(957,14629969947),(959,123709756670109),(960,15033565217),(988,103371201177185291808202822),(990,54),(992,1360149213027319825),(993,96768432914478),(998,783720353071489158),(1003,1035947773545725979),(1010,990912328974688403),(1018,136905037275306),(1021,932341891634348167),(1022,114363101986887),(1023,8486322025257252274310),(1029,932341891634372743),(1031,1013430877135569050),(1033,842269349062525062),(1035,1085491219751624864),(1036,3514721),(1037,113259563843727),(1039,28110587807869520008265734),(1043,129205167022126),(1044,119859250954267),(1045,1013431426891784399),(1050,3481903),(1051,3449175),(1053,9298212975317508284491),(1057,34456525938062699905761286),(1059,12081045679),(1060,213310893555784),(1062,9335137998013403193519),(1063,1761382),(1067,3416411),(1069,1053958323832209555),(1070,12618036865013211848759),(1075,7464540824947335925644485429248047),(1079,1008926173768187931),(1082,9298140911124588765262),(1083,1035930179346415643),(1088,3449203),(1090,8634058125027579117706),(1091,9298244509318241452204),(1093,132503232192684),(1094,623996742093032377854448730280),(1095,8634062630277010899082),(1096,8486484158686758821927),(1099,9298240005718076661856),(1102,8633918497494601515146),(1104,1918659564040838266886),(1105,32340684347767820887670790),(1107,70730241089747271422206090),(1109,2039894),(1110,1630414672786972770),(1111,136900943093920),(1119,132505379938511),(1120,13208332681418425950255),(1121,1035927976699158551),(1122,129207784136843),(1124,1058466322848465038),(1129,129205167054990),(1134,2040035),(1136,986406529451647123),(1137,990912328639144083),(1138,3481963),(1139,11745468558),(1145,3416427),(1146,1085481323139809415),(1148,1085497268072218825),(1149,9298086821201158496334),(1150,1013430327178813600),(1156,1711436585461702748),(1157,123709890977992),(1158,9150598488137800417440),(1163,136904298930380),(1164,8302030243050049241230),(1165,1761394),(1169,12148146336),(1170,995415378645057723),(1172,1117016417008984224),(1174,123709823721632),(1177,792727003308638254),(1178,1058466322915647686),(1187,132506990739625),(1188,13356005721448725102666),(1190,9298244509318241820880),(1191,10470162465),(1192,12765709902292852490266),(1203,96768365953161),(1205,76171182131347190535807180),(1206,114363102478471),(1209,8892389113150192607367),(1212,8486488679886492393677),(1213,130307229155533),(1214,13208413754460270772294),(1217,1612345298024603689),(1218,1058469622188753101),(1219,1540279456911474743),(1224,128104447197230),(1225,123709354016928),(1226,93469629595694),(1229,136900540366993),(1230,14361747479),(1231,8634112156672665083962),(1233,9298244509316563935374),(1235,8634112154473641828406),(1236,4206335084793312657414),(1238,1085491220019650705),(1242,990912328639324365),(1245,8486322008206566809616),(1246,896344759624742151614636867626),(1248,9298240006267967611082),(1249,16174710961),(1251,8633913996085943459883),(1252,8855473083357954695207),(1253,309517956997911143298609086504),(1254,12416549032),(1257,837748700830187535),(1259,114852565094406983399596124),(1263,132506722107537),(1264,222108463186019),(1265,1085496717980950733),(1268,62266173752290751940788358),(1272,1085491220020101280),(1273,9150638968851158327395),(1274,97318255845422),(1275,1085491220020125856),(1281,986403230916870298),(1283,1612416766616059942),(1284,1135039063265132714),(1285,132503030800430),(1287,8486479672687237652682),(1289,8634062628076712738963),(1290,1396163716999208998),(1291,986399382491603098),(1292,265735469504053262),(1297,9298244509318241714379),(1298,41875732783973988844894913459260096719),(1299,113809051148334),(1300,5111781311226121239401238533570702),(1304,12618090910408166268950),(1305,12322934001327489499150),(1312,15502598167),(1316,8892344073855115559072),(1318,12550807727),(1320,299610809242050439560963653672),(1321,224854087524358),(1322,222657211752454),(1323,123709890822301),(1324,102816485294234),(1325,1376413),(1330,106390084357094681826557981),(1336,1049465169229701254),(1337,1085494515534741673),(1338,1532072),(1340,968388282986668167),(1344,833262149740863630),(1348,1135039063399309484),(1351,1058470171944542378),(1352,1837521980254511180),(1353,1121528813467689120),(1356,11437499272096421175334),(1357,8670987648569691291822),(1360,8486511180284925698087),(1362,1013423726350442638),(1363,96768433111086),(1366,1049465171377447046),(1369,13651113095330943262770),(1370,129207784546474),(1371,113259361722383),(1373,1711436585662947419),(1375,12987016787981905813536),(1378,927843788289327131),(1381,72845455409661261185933454),(1384,23575750664013640577925126),(1385,32038674240282247750041606),(1386,17531121683048928624328710),(1388,101716571013289),(1389,1080977166776803345),(1390,1135026963334570077),(1402,71032730812578761746538634),(1405,101716571029674),(1406,1085496715363344544),(1408,9298172442926029996188),(1411,623994626140594960057253593254),(1412,132503232192558),(1414,9298280541963685331113),(1416,1053944579802652841),(1425,1058466322579603590),(1426,126449676312647),(1427,1058466322915647630),(1430,16174686254),(1433,136354475982937),(1436,2039922),(1440,1135030261869674529),(1441,9298167934925336166493),(1442,8855364996965891448886),(1444,837769596718465051),(1448,927841582420713487),(1453,1058466322848104590),(1454,130305752514731),(1461,4746653365566915461945481910894726),(1466,1085497266461343889),(1472,119855156797469),(1473,9150404784419448447030),(1475,224852074258438),(1476,1058466323049701515),(1481,127005338452137),(1482,8080516174183870578843),(1484,86447494243329625943932975),(1487,1892466),(1494,9335137998015013806255),(1497,14362787863),(1499,9664061455),(1500,1085495067438088337),(1505,1008919572671488015),(1511,93469830922286),(1512,792729753027199111),(1514,1837537373954220104),(1517,1499250),(1522,213858971246598),(1523,8486322025807008301102),(1525,1013428677307007121),(1527,123709756252314),(1528,8486515704233438339277),(1529,792729753094307879),(1532,213858702778378),(1541,132506722099345),(1543,2029376059480614297610),(1544,1085491219147391136),(1545,1062978719843836079),(1547,123707407589521),(1548,70730204160208885702017159),(1552,1121520016233693344),(1555,222654258888719),(1557,123709823770769),(1559,1918673077040220094479),(1560,1085495068646301872),(1569,96768164479022),(1572,1288108114348269600),(1576,1080943082922696719),(1577,1080983767806246939),(1579,981902378725490711),(1587,1135039612953886896),(1589,108203104088588605979025455),(1590,85771571437601),(1594,927843781712404495),(1597,837755302261776400),(1598,10469777441),(1600,1117012566838542363),(1605,138548934877277),(1606,9298275991627162722397),(1607,9298086840441269624910),(1609,13824811023),(1612,136900540342417),(1618,9298240005716868702286),(1621,986402131403825167),(1628,76171181775491893016797263),(1635,1058470170803527819),(1639,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546396 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6c1a485870755 0x1c3c028859f1596 0x17bc59c891b052a 0x79401183b300e6) (w 0x36406081350002 0x1cc00884e900e7 0xedc16d40118f7a 0x86c2a98399076a)) (q (w 0x2a640b3814b0236 0x12540978525097e 0x1774344865d0506 0x7fc05880f914a6) (w 0x178c06880d501b2 0x2242039c3151102 0x1c1c04182311536 0x20c05a80728107))) (q (q (w 0x137406c83150bc6 0x13a40ff82bb0e0e 0x4d401180110766 0x1bd402e84a680e7) (w 0x1763eb87531122 0xa5402884cb0171 0x18c02c89a900ba 0xecc18a82950d1e)) (q (w 0x30426584dd026a 0x1c1c06c80d501a2 0x8c00880730bde 0x1cc2f783690002) (w 0x4638983b30e12 0x1c3c05a81e502c5 0x22c1d98709060e 0x8e1d9870903fe)))) (q (q (q (w 0x61a02ec0010022 0x18bc4918b110d5e 0x41c09a83b303ca 0x75c24b84b680e7) (w 0x294c3d386170d12 0x49c096827717ca 0x3940da866110ee 0x178c0b7870901ea)) (q (w 0x23cc1808615062a 0x15a409a83b3065e 0x146c38b80730e0e 0x174008810d0002) (w 0x2ccc299870c80e7 0x14c38a878100e2 0xc1c38780b503ca 0x1c52038c3b30e12))) (q (q (w 0x1c2418a85e301ca 0x4d403887070766 0x4ca041c0110002 0xc542a685e30d1e) (w 0x1c24183870f016a 0x1c438380830766 0x4d402e807309ba 0x1c2c38980110002)) (q (w 0x2c405586c68003 0x18c2ae4011816a 0xc542f182950462 0x8c4421822e80bb) (w 0x1c6017812f00c6 0x12fc01a818f15a5 0x2ac05880f90a4a 0x40401b8a32806b))))) (q (q (q (q (w 0x1c4081403780c2 0x1861b5862501fe 0x1cf4038c1090001 0x25ec4b540738766) (w 0x20e17c84eb01de 0x20c1d283e50501 0xaec00083b305f2 0x1c43844083826a)) (q (w 0x11da04fc3b30117 0xda2041c09f0106 0x1ef42ed80b780e2 0x2ecc02882948173) (w 0xecc5f8800f01a3 0x4041891b026a 0x3c28282b4801f 0x3e041870b1236))) (q (q (w 0x8c409286190391 0x17a418a85e303fe 0x1c2414a80510602 0x41d985030e0e) (w 0x1c5404a87248107 0x31c48d870f17de 0x102c09a83690182 0xad4041c0830002)) (q (w 0x3e385800f013e 0xb3c03b81e51861 0x111c48582d306f6 0x25cc59389350836) (w 0x18ca03bc36d005a 0x424524873f07e2 0x1c2c04183b31766 0x1dc09a82bb13c6)))) (q (q (q (w 0x11a206ac001001e 0x4d43ac8751012a 0x400780770816 0x27c04180d5013e) (w 0x3e007800100ee 0x1c2a03bc09f06d1 0x3e00780838172 0x11ca04ac10906d1)) (q (w 0x138427440b986fe 0x1c2400085d70e16 0x1bba06ac3b3001e 0x14cc0aa83ed0922) (w 0x43ac875d0ea2 0x194c384870f016a 0x4d41d98307019e 0x308416a85a681df))) (q (q (w 0x77418583cf122e 0x1c1c0b18c170502 0x7fc11681910472 0x41c000839301de) (w 0x1894384870f016a 0x3c18380d50602 0x1d42079c1350766 0x4363ac87550d7e)) (q (w 0x3d406c80210ea5 0x8e438384e9182e 0x3cc086822d0322 0xc0432986670c4a) (w 0x4d400080d5019e 0x1c24183870f016a 0x1c2a06ac3b3001e 0x3c00085d7051a)))))) (q (q (q (q (q (w 0x4549828081e7 0xecc0078307020e 0x432096c0d5026a 0x3cc096802302a2) (w 0x1c3c05a813501aa 0xecc0078709060e 0x23f45f882d28047 0x211c137894e81ab)) (q (w 0x3642a68051017a 0x1c3c05a83c10e22 0xc1c06a83b30e12 0x3943c340f3820e) (w 0xf7c1ee852f073e 0x283c1f6842705be 0x41c1b78beb1856 0x1c24183870f016a))) (q (q (w 0x26ec057410d8766 0x17c03180590df2 0x43438880d90a9a 0x189434780f30e0e) (w 0xc542fc86670ce2 0x2d426e80cf0602 0x3541d987090e1e 0x1c52057c107060e)) (q (w 0x7741f187190c42 0x1c2a06ac0eb14b6 0x40078023015e 0xfb428040af826a) (w 0x2d400084910e1a 0xecc18387090e1e 0x3c424540eb826a 0x261419a40f3820e)))) (q (q (q (w 0x3cc1f683dd070e 0x2d4083800101d6 0x33c33387090e1e 0xecc0078307015e) (w 0x195c1cd887681d7 0x124438683ed0a66 0x1c2438780b50002 0xc1c06786670bf2)) (q (w 0x1cb2079c1350766 0x30406380e517de 0x40798ab70a9a 0x3bc384870f016a) (w 0xecc18383010c4a 0x2d744a340c7826a 0x57c56c821d083a 0x248c09183790d16))) (q (q (w 0x7940bd819d051e 0x454981350766 0x1532079c00f020e 0x2e455b894f09ee) (w 0x407580f30e0e 0xc1c38780b5020e 0x8c1d9800f0e12 0x180c08940eb815e)) (q (w 0x153441487d71902 0x6f4176871900a2 0x78c11c821f0246 0x1c3c05a8001182e) (w 0xecc0078709060e 0x2ce409a817b01d6 0xe2429740f38046 0xafc21385930a4e))))) (q (q (q (q (w 0x182c18580d90276 0x41c49487110e1a 0x17e4183870f016a 0x43606786710cce) (w 0x459c80f30e16 0x8c1d9800f0e12 0x26a011c0af01d6 0x44c38683ed0a66)) (q (w 0x26e06785f9016a 0x1c2438780b5054d 0x2bc06785f901d6 0x3ce1d9800f060e) (w 0x1f5c3a982fd0041 0x3cc04d8ab70a9a 0x1c2438780b50002 0x33c333865301d6))) (q (q (w 0xecc0078307015e 0x8c3834021826a 0x14450c40218042 0x1c440e3816501b2) (w 0x248c091815315b2 0x7940bd870b051e 0xc1c38780b5026a 0x8407583b30e12)) (q (w 0x1d52011c00f020e 0x1f5c3a982fd01ca 0xc042a686670c4a 0x8c3838ab7019e) (w 0x2bc07580210172 0x2d409a81070002 0x3c38483070e1e 0x304026400f8766)))) (q (q (q (w 0xd84010c3cd06d2 0x3a401683c100e2 0x454225848d0916 0xe0438740238002) (w 0x1c41e885330dde 0x122c1f680230ea2 0x33c2fc81150896 0x1cf409a87590002)) (q (w 0x13e445640238766 0x260c14e811b068e 0x1774103899f0b12 0x85c60b86ef00ae) (w 0x654092822f0472 0xa5404980c500a2 0xb4038823f06d2 0xc5434783010c4a))) (q (q (w 0x1d64000832f11e6 0x1d6c1d9873d026a 0x239c32f404d801e 0x1bbc02881e305da) (w 0x1d4403883d1052a 0x1d740118723009a 0x4d406785f90e7a 0x8e00083b3001e)) (q (w 0x1c2403884f706d1 0xf02026c3b30002 0x1c42584057822e 0xecc38480cf0bf2) (w 0x1c72011c04d0046 0xfb448b894f01aa 0x41c02b88fd17e2 0x6ec296404d860e))))))) (q (q (q (q (q (q (w 0x17a43128c1703c6 0x15c4da830a80af 0x12341f68987070e 0x33c33383010916) (w 0xa7c0f1814080af 0x15c2258449129e 0x1c3c384804d01de 0x40118107060e)) (q (w 0x8e00781350766 0x30ac49480210811 0x11741b38071125a 0x1c2408a844b0b2e) (w 0x8601683b30002 0xa5400b80511549 0x841d9808b0002 0x271c3e086ec809b))) (q (q (w 0x45c00b80710e96 0xc0430a8021009a 0x1c1c1d9800f0002 0x9ec38b404d8046) (w 0x18943858191033e 0x4d400780010602 0x8c383804d020e 0x40388502809b)) (q (w 0x1c2402680230e0e 0x64406340578766 0x1c1c026805701de 0x8e18086250046) (w 0x30ac22382d91215 0x14408b836f17d6 0xb40008295002e 0xb5c4a640178042)))) (q (q (q (w 0x2a4c119848d121a 0x861b683c911fa 0x30c456581bf090d 0x4d41d981e50bd6) (w 0x136000836d001e 0x1c439087390ef1 0xdb43bf801700e6 0x17e43838021022e)) (q (w 0x3c011804d019e 0x45c4a780010766 0x3c1b6877f0042 0x7200bc0010046) (w 0x27dc49689f101ba 0x401181150896 0x50200ec00f002e 0x2d24080402183ca))) (q (q (w 0x1c1c28c8ab70212 0x2a4c119838d0042 0x5c06785f90046 0x8600e80010766) (w 0xda456283d118f5 0x1cfa026c0cf0bf2 0x134084873d0c66 0x33c2fc8021022e)) (q (w 0x7400083b3002e 0x2a4c119838c802f 0x7400b8107129e 0x1f200bc0010046) (w 0x8608a801d86de 0x221402580030ffd 0x2edc38340038766 0x3642a680510006))))) (q (q (q (q (w 0xa7438580210e22 0x4241f6870f05d2 0x4542cb845d06ce 0x5c00083b30e12) (w 0x1da001c00f026a 0x8600b80031052 0xd0416f84130e21 0xfb421382e9053a)) (q (w 0x41c1b78beb1856 0x5c414854d00a2 0x19c43878709016a 0x41d98307019e) (w 0xe0018021129e 0x5c1c08bb308ed 0x1d4a010c0010766 0x27c07f84190a1e))) (q (q (w 0x17e400180170042 0x1f5c1924021819e 0x1c1c299870b03c6 0x44c04d870d07da) (w 0x2d409a8003002e 0x1c2401083070e1e 0x2ce2011c0010766 0x1c4408680d909d2)) (q (w 0x1c2401080230e16 0xc00b80010766 0x8441480b68043 0x8e1d98709002e) (w 0x1ae4117819717e5 0x13660b81e30472 0x134383814518e9 0x153402883010c4a)))) (q (q (q (w 0xc1c414870f016a 0x3c00083b30e12 0x2a0401e8080809b 0x9d410f824d02ba) (w 0xa9c3838c1703c6 0x41c001804d04f2 0x153402880cf0bf2 0x84414870f016a)) (q (w 0x8c3848307002e 0x8c4a780010766 0x87c12640038042 0x26b4147845f02b2) (w 0x11641d9837f03e2 0xd9c28f4021822a 0x274a011c11508b2 0xf638682950832))) (q (q (w 0x3d43eb82fd0ea5 0x1c2a026c3070e1e 0x2adc38381e5017a 0x1342a6805100af) (w 0x33c333803d0e22 0x1c2408480210046 0x41d9800f026a 0x2010c003002e)) (q (w 0x283a011c0030172 0x12342d68919067a 0xf61b683c9102e 0x5c01088290129) (w 0xf542af404d8002 0x8c026873d0e86 0x5c001803d0766 0x8e09a800f0002)))))) (q (q (q (q (q (w 0xa3c0ae81a11399 0xdfc0f88089010e 0x2d42a6805100ae 0x8c183870f0e12) (w 0xecc0078135007a 0x8441480030002 0x5c0414001802e 0x1c52000c001020e)) (q (w 0x18b43da40038a4a 0x21d42d883f5041a 0x23ec559400f8662 0x1c7a00bc76b0ee2) (w 0x322c26c40218c76 0xf61a8870c8047 0x1c1a026c84f1665 0x1014303405783c6))) (q (q (w 0x4e4383407191fa 0x1de0d387cc80e7 0x1c1a03ec1a70315 0x6fc383408382fe) (w 0x1ee0d3807a810f 0x1c1a044c1a710b5 0x2c1c383408b8806 0x26e56c8706812b)) (q (w 0x1c1a04fcaf50e0d 0x2f4438340af949a 0x2f657d8706816f 0x1c1a062cb950e0d) (w 0x60c38340c7835a 0x3660d3889c81ab 0x62206ec4870e0d 0x29c38340e5834e)))) (q (q (q (w 0x3a657e8706814f 0x1c1a075c9e90e0d 0x2eb438340ef9826 0x3d6426870681e7) (w 0x1c1a086c1a71425 0x8dc383411394e6 0x4ce4058706825b 0x1c1a09ac67b0e0d)) (q (w 0x4743834139837a 0x4ee2b58706823b 0x1c1a0a0c27d0e0d 0x234c38341438d7a) (w 0x51e3fd8706828b 0x1c1a0a5c2e30e0d 0x76c38341559026 0x576257870682b3))) (q (q (w 0x1c1a0afc3c30e0d 0x69c286416383c2 0x5ae176870682cf 0x1c1a0b6cb930e0d) (w 0x5ec383406d80da 0x5ce0cd870682df 0x1c1a029c0530e0d 0x22bc383417b8782)) (q (w 0x60e183870e82ff 0x220c3cb2d154d 0x270401d4189944e 0x8c201dc2f9063e) (w 0x17f43d0418b825e 0x6562bc899c8323 0xd0c14e8a071445 0x28920cdc8bf0bc2))))) (q (q (q (q (w 0x2dac442419d917e 0x1ad422084ee833f 0x69e24287148343 0x6a62b68b250e19) (w 0x4a606786670251 0x50a0d6c24f0001 0x6d615d800104ce 0x141a0ddc2670001)) (q (w 0x1cc09d80a505fe 0x48c0d78aa7018a 0x4413826304c2 0x6220dec1b50376) (w 0x50417c81730716 0xaec5ed8001104e 0x6fe00082f903b2 0x20e1c26d0001))) (q (q (w 0x193421c41c584ba 0x20e3cabf065a 0x23840c441c984ca 0x25f416f829d068e) (w 0xce434884930a76 0x626000808302ca 0x6243d384f507a5 0x1e942da87ba8313)) (q (w 0xfd42e0874e839b 0x7340c4870f14ca 0x6260b282f50cf2 0x13ec27e84a514a1) (w 0x114c1e5812b03ee 0x1ed40c8846d0a2a 0x6243a587a10f66 0x1c5c38981c90e0a)))) (q (q (q (w 0x1a4417a86c90cf2 0x59418a88810672 0x73e18382808313 0x71c3a741898312) (w 0x16d44de853b12fa 0xdac17a86790926 0xce447286910602 0x18fc3b54047808e)) (q (w 0x11e02381c78f4e 0x18ec29d83290c99 0x1dbc3da8191069a 0xbd433c80470e96) (w 0x1eca023c30106d6 0x42c02341d1839a 0x1c4c0e4870503a2 0x6260c481650e2e))) (q (q (w 0x74e3c988970a29 0x2a9c20f81cb0279 0x4f62c68125132a 0x4f40eac3630f4d) (w 0xbd435887190e3a 0x2b520ebc3390d22 0x40414a808d08f2 0x72c0c781c100a2)) (q (w 0x25f42b28125002a 0x1ac424984bb0b1a 0x1a44180836b05ea 0x11c0e381ad0672) (w 0x1b8c1fc89ca802b 0x119c1e5812b03ee 0x644236845304e6 0x1d2c3b787a10f6a)))))))) (q (q (q (q (q (q (q (w 0xbd43698679002a 0xc5444083390d22 0x1ecc6468abe802b 0x1c1408580150ee2) (w 0x1c5c38981d70392 0x6ec0c482f50cf2 0x32ac2614047837a 0x16d416f874f0c72)) (q (w 0x15d20c4c70f090a 0x1cb427a863b0692 0x7240c487a71186 0x1c4c38b830106d6) (w 0x15e4133870f037a 0x14c38c8001008e 0x1543e14189808e 0x3040288a590383))) (q (q (w 0x71e00086390986 0x1c3c0c481650e12 0x14c180836b0af2 0x18fc3964189808e) (w 0x1c7c0ebc5b50ed6 0x6ec0e4871902ca 0x6f438980530e2e 0x1b0a0ecc189008e)) (q (w 0xe1c1b4856717f2 0xb7c211841d0182 0x124c21383bb0a76 0x1e9c3168abf006e) (w 0xbd433c874f0ee6 0xce4328830106d6 0x75e0eb83151102 0x97c045856f111d)))) (q (q (q (w 0x1a20edc00114b2 0x3439080698156 0x18fc034873e83bb 0x1cb2006c00d03ba) (w 0x3405f83590c76 0x19e40eb803109ea 0x1c7c38c82f50d62 0x76c060810106d2)) (q (w 0x6240ec81c90376 0xdac38b871300a6 0x11c2c581bd0602 0xc60e98794801b) (w 0x2023c1770001 0x9ac000406984c2 0x626134800082ef 0x20bec17d0001))) (q (q (w 0x209c0004185830a 0x6360c6800083a7 0x2071c0e30001 0x37c00040e181c2) (w 0x75e12f800081bf 0x5d20ecc1ad0409 0x5e40004175835a 0x20e041800082f3)) (q (w 0x20eec2630001 0x96c00041e18416 0x796492800083c7 0x2044c0890001) (w 0x1d400041e991c6 0x7c6340800080eb 0x20faca750001 0x254000408b8116))))) (q (q (q (q (w 0x27e04f8000812b 0x2057c0af0001 0x31400041fd9712 0x7fe2408000818b) (w 0x206dc1ad01b5 0x36400042058a46 0x81e663800081b3 0x2052c0a50001)) (q (w 0x3a400040a7814e 0x3be077800081d3 0x2079c0f30001 0x43400040f581ea) (w 0x82e3f28000821b 0x2096c12d0001 0xc14000420d875a 0x4d609a8000841f))) (q (q (w 0x209dc13b0001 0x50c00041418282 0x5160a280008287 0x2109ca590001) (w 0x564000415582aa 0x57e0af800082b3 0x210ac8e10001 0x135c00040298052)) (q (w 0x1260d680488003 0xd2090c1ad0241 0x6b40304035835a 0x6b65e7812280c3) (w 0x23c04889a70a91 0x2ecc14a408f8156 0x2ae10981c08123 0x155210dc2df02e5)))) (q (q (q (w 0x6360aa818d0442 0x1a409181af0266 0x1c8210fc08302f2 0x88e3a6874f14ca) (w 0x30448d870f0c72 0xdac38981c9043e 0x126c17a83010cf2 0x2ce40dd800d037a)) (q (w 0xc842ce41bd801a 0x4e60ef8138843f 0x1c4c20580b5043d 0x6f448d870f0e12) (w 0x6f60068b39001a 0x2406f8a270155 0x7fc0e3802d0446 0x2ae38e8247084e))) (q (q (w 0x1c3c05581c70e89 0xc0433c836b1236 0x6ec0de800d05ea 0xe0a055c00d1672) (w 0x3448d41bd80a2 0xfd405a8040838f 0x1c3c384871d0e26 0x130c0de82308083)) (q (w 0x6f6312836b016a 0x2ac0e38b390081 0x72463e400d801a 0x36389800d0083) (w 0x32055c41f18d9 0x36006857b0032 0x6ec0e4815d0231 0x660ac8b2d02be)))))) (q (q (q (q (q (w 0x1dc208cc1d3001a 0x1d041fa87a510ba 0x108a0aec70f07b6 0x48c1818a0b0dbe) (w 0x20c0e981770a42 0x285c36a829a838f 0x48c5058c6709aa 0x74c447839d0312)) (q (w 0x7fe0ac81c70106 0x269c3a78b830a85 0x8b60348122843f 0x7fc11681390045) (w 0x5741d38009038e 0xbd406786790cce 0x1c4c08c888f070e 0x74c041800d02b2))) (q (q (w 0x466596888c8047 0xa6a011c1c50045 0x289c45f88f512f2 0x4e40a8815c8273) (w 0x88410e87130012 0x20c0068555070e 0x74c24d80231236 0x27cc3d24023838a)) (q (w 0x8e0f180228273 0x4b60eb8b2d0259 0x206c4ef807f01d1 0x1bda0e3c029041a) (w 0xf41b587690c22 0x37c062843d0602 0x3cc0a581c70182 0x8c00682bb01de)))) (q (q (q (w 0x664103403d837e 0x1cc09d8b2303fa 0x2c240918aa71266 0xf4096804703c2) (w 0xf6011800d02b2 0x109406e833b02c5 0x28c5848123035a 0x8340ed821303ae)) (q (w 0x2cb406240a382b2 0x8c01e80a3018b 0x574389403d801a 0x1140f8838702a2) (w 0x1cc0048141018e 0x2c240918aa70f86 0xf4096804703c2 0x8e00681590046))) (q (q (w 0x57c08380e90019 0x8e0068023020e 0x52c06281d3038d 0x2ce40e981bf0fea) (w 0x154201ec023001a 0x310c092818908c2 0xd2450184b90676 0x2c3429b85350246)) (q (w 0x1c5a022cb3902b2 0x27d416582df034e 0xa5c14c8517008a 0x28c0b28287033a) (w 0x2ce401e857902b2 0x1c22022c00d0046 0x1c3c02280c100d6 0x8c02980230af2))))) (q (q (q (q (w 0x28418c8372808b 0x282c26986df0a6a 0x2ce42bc81770246 0x79c191829a808f) (w 0x2c3463380e709a2 0x223c1d08047000a 0x2ce42bc808b075e 0x8c0068b2d02b2)) (q (w 0x1b2023c03d008a 0x1cfc00482a505f6 0xda431c88c30e92 0x384180836b009e) (w 0x1c3c02380c101c6 0x8c0068b390af2 0x8c029803d008a 0x30640a3400d8766))) (q (q (w 0xfe419f4023944e 0x18dc16d879107f6 0x72401ecadd0e0a 0x1c5c0e882f50da6) (w 0x50c0b28031001a 0xd6a022c1bb0576 0x11e3c387a709ea 0x13e3a385b50e9d)) (q (w 0x112035c1c90e09 0x50c0b280310082 0x1422018c2bb0376 0x315c09440418222) (w 0x60c0ae83f50722 0x4f40234045860e 0x114c55d87b4808f 0x1c5c38980470f16)))) (q (q (q (w 0x1a4438e82bb0286 0xbd435886d30672 0x50c00a806a808f 0x1c4c022871d0576) (w 0x50c06786670e2e 0xc4023871d0576 0x88a00ac00d0376 0x246c387819f1892)) (q (w 0x48c0d780230392 0x5e40a0800d00d2 0xc041b5801503a6 0xc60dd82f50cf2) (w 0x8c0cf81c90155 0x74c0348123035e 0x34018830702f2 0x289c0e040318282))) (q (q (w 0x11603a82130012 0x50402280310e25 0x19543a74031802a 0x11a2023cb450e86) (w 0xbd433c8015001e 0x3e018800d0376 0x3c00ac1c90b7d 0xc60e2800f8e26)) (q (w 0x1a40ee84710359 0x3c060830106d6 0x27a007c0150062 0x19f462b4031918a) (w 0x1c3c06783690ce2 0xe441ca878a80db 0x8c14e81cb0b6e 0xfcc0cf88850016))))))) (q (q (q (q (q (q (w 0x130c1608051005e 0xc041b582f5016a 0x1334548801e805f 0x2cc3a58ad10bbe) (w 0x4040198c57015a 0x1c3c03680ff0c72 0xbd433c830106d6 0xc4045809e803f)) (q (w 0x1b60e187248063 0x2c41ae863b01b5 0x40414a86f5011a 0xb7c0b98051083e) (w 0x16d44a481650072 0x1e1c3c487910926 0xc041b587430f16 0xaec0a1833911ca))) (q (q (w 0x4434a81488073 0xb9430e407397f2 0xfcc1f7821903b2 0x179c2f289490a86) (w 0x1d2c3a489a70e9e 0x144c1c8802f01a6 0xe42bc870f003e 0xce44728141064e)) (q (w 0xaec0a183151102 0x2ce40dd800f001a 0x15f4024401f801e 0x124c01b83d9005f) (w 0x1e9c3d787731076 0xaec0a187b50f22 0x33c329830106d6 0x5d201cc33911ca)))) (q (q (q (w 0x2fc0c788490c12 0x16d427a8643086e 0x1e241398abf006e 0xdac3b3878b0f0e) (w 0xbd435886790602 0x160201bc0cf0ca6 0xca407b4049994a 0x34c06b840f07c2)) (q (w 0x16141c880b50986 0x10b456d85790e1e 0x19c401c80370caa 0x33c023836b0cce) (w 0x2ce415d81430602 0x3c00681bb003e 0xde2598766803f 0x1c4c0078053003d))) (q (q (w 0x18e40e1886e801f 0x7e3a285790e1e 0x56a01cc1b51671 0x5dc09181ad0eee) (w 0x14e2023c1d301ea 0x52c59681450eee 0x74c15d84ed09e2 0xd2405a80fc80a7)) (q (w 0x14e40288add0e1e 0x51406e81c91236 0x56402381d3165a 0x14c0a080450182) (w 0x1d6006800f03a6 0x4044a880510435 0x1a0c33c836b0cd6 0x10b448d870f048e))))) (q (q (q (q (w 0x30438880750e9e 0x11c0a08053008a 0x1c74006800f02b2 0xaa42e9404583a6) (w 0xfcc216827f0f4e 0xf8420780d301ae 0x1c441c8867d1462 0x17cc2fa8857106e)) (q (w 0x13c416f80b50002 0x1c3c38481d311ba 0x11c0228b390af2 0x1c4c006800f02b2) (w 0x408380e88003 0xaec0184001801e 0x7e407580a48063 0x14e400d813500fe))) (q (q (w 0x51407480dd17ce 0xc40e98b2d030e 0x6007800d0002 0x1d0c3a0842f05b5) (w 0xf438e40458e42 0xbd436987170392 0xf600680010376 0x11e5968b0d03e9)) (q (w 0x3a029c10702bd 0x11200cc0010032 0x246c4c8870f1892 0x57c08c8041110e) (w 0xc041b58159165a 0x6ec01e82f50cf2 0x400c800f001a 0x2e1c34d403d8e26)))) (q (q (q (w 0x124c23281210292 0x315c26183d9054a 0x1d0c3b387870f12 0x161419c86910cce) (w 0x19c4180836b0e1e 0x1943074041819e 0x14a41ed8a910bbe 0x34c06b80c900da)) (q (w 0xbd433c80410722 0xdac38785850cce 0x7c06786710602 0xdac2c5851b0af2) (w 0xba00fcb390602 0x1e9c3d7883b0926 0xdac2e6833911ca 0x7c023402f8602))) (q (q (w 0x64007800d007a 0x3c00080530002 0x5fc09140018766 0x1440548294801b) (w 0x242c157834507d6 0x85410582f31056 0x5541408001074e 0x1d3c0848294801f)) (q (w 0x172436984270c6e 0x1442b782f50842 0x1c74109830d03ae 0x1082007c001001e) (w 0xadc1a282b91056 0x289c14082cb05e6 0x552007c001001e 0x90a00cc1d3114e)))))) (q (q (q (q (q (w 0x17242228a8903be 0xe9c105812300f2 0xa455a80ef014e 0x640ed820d0426) (w 0xaec00082810116 0x15405b4019801e 0x30c000401f8246 0x8340e983af007b)) (q (w 0x64002800f0116 0x111410e8420801f 0x7f40cc80d48033 0x6c02a8aa68083) (w 0xa410980410276 0x20c0c6401b83a6 0xc040de87088083 0x246c022c0550e1e))) (q (q (w 0x1040eb81f30426 0x6e007801b0936 0x5e400fc069003d 0x3c48d80d10036) (w 0x7cc10980448037 0x3c48d801b03ae 0x122404c8280801f 0x374618401b8b76)) (q (w 0x6c0a18b090083 0x13c407782130eee 0xaec0e980310052 0xa608787108037) (w 0x1e1c3c885b50f11 0x1162d583688063 0x14e1b387050192 0xe4402884c3043d)))) (q (q (q (w 0x33c2fc870f033e 0xc2032c3151102 0x594000871900a6 0x59438c803100ca) (w 0x400d81bb0106 0x2ecc2b64053801e 0x12c14e82b70e1e 0x33c3338053144e)) (q (w 0x12e000800f0036 0x2ab428b83e712f5 0x21c4fa80950a6e 0xdb40d186b3144e) (w 0x4007801b0096 0x1c82025c1bb02f2 0x2d40d440538212 0xf43878391043e))) (q (q (w 0xc5444080cf0cce 0x6ec38c80310096 0x3c000801b02ca 0x221c03c8990807b) (w 0x57c5968119022e 0x22340ab8c4280cb 0x19401e406d910e 0x12c0dd808302f2)) (q (w 0xf600780010036 0x1e7a018c0310f15 0x1c3c17587ad05c2 0xc4005802f0186) (w 0xbe00d81650092 0x17e4081802900a5 0x1b40288053819e 0xbc0af8b2d022a))))) (q (q (q (q (w 0x5e40dd804b007a 0x6e000800f0036 0x2f9c04d838f00a5 0xbe1868051015e) (w 0xbe01780050419 0x6e00780010036 0x246c01180d1033d 0x1baa011c08303a6)) (q (w 0x1c34028805b02d6 0xdc14a83690192 0x72448d870f1766 0x1a409181af0046) (w 0x4007801b02f2 0x7c48d80d0801f 0x3e0bc801b001e 0x1c2418081bd0b35))) (q (q (w 0x402a81d703e6 0x1d2a007c00f0426 0x1be200dc749009e 0x1bf400fc6fb0b6a) (w 0xd8c3a540238dba 0xde3a687490e9e 0x3c06080450001 0x48c0d7828e801f)) (q (w 0x74c0b78069017a 0x3a01ec00f020e 0x5ec4a7404b839e 0x400781070392) (w 0x1560e4894e809f 0x48c4a78375004d 0x1a400c880f088e 0x6608381dd0392)))) (q (q (q (w 0xd2423580511885 0x1c34147890d02a6 0x48c06781af0ca6 0x7240ee80191602) (w 0x41c00080690376 0xf4027800f060e 0x15c3e140198096 0x41402881c500aa)) (q (w 0x60c06785f9016a 0x64060800f0e12 0x52c02081c6801f 0x74c01c80ef165a) (w 0x6615d800f0002 0x115c0c083c503d1 0x4cc4c885a702aa 0x7d414580690512))) (q (q (w 0xa5402881bb00e2 0x15e42828bf1122e 0x1a400640278002 0xf44011400d82f2) (w 0x3408b8109052a 0x6ec023801b0092 0x59401380cf0bf2 0x8e00c800f0002)) (q (w 0x10845538a7108ad 0x142b7828b0512 0x83410981d700e2 0x3c000802303b6) (w 0x16d439740238032 0x314c06487370e5a 0xc400d810906d2 0x340dd8115008e))))))))) (q (q (q (q (q (q (q (w 0x36007800102ca 0xba013c1dd0245 0x400c8023001a 0x112006c00f1672) (w 0x6000800d0182 0x41c034817f004d 0x1c72000c00f0002 0xecc000400d86c6)) (q (w 0x3e26d86f28003 0x12d200cc1cd0f59 0x1ee42c387410722 0x8e06786670e1e) (w 0x29438b800d0e3d 0x45cf81bb0e32 0x109c4eb400d83c6 0x5b41098026805f))) (q (q (w 0x7d2006c00d0002 0x3400081bb199e 0xd12018c1d3004f 0x4740914039895a) (w 0x400681130426 0x360e280270062 0x34000816d03e9 0x26ea000c0010aee)) (q (w 0x2adc0dc89c90f82 0x212006c339106a 0x9e012806f03d6 0x2e6443380c912a1) (w 0x25b416f831b004e 0x1ad408584410692 0x19c42fc870509de 0x9e17a86b1019e)))) (q (q (q (w 0x18da018c36f14f1 0x2e6401ec71d1702 0x9c14080310083 0x33c17a85f90da6) (w 0x72400481230e0a 0xaec0c2817d0076 0x682013c1bb0002 0xb4183834906de)) (q (w 0x77406c80e50ac6 0xb402040318392 0x17e40e480d90e0a 0xc417a86d3019e) (w 0x6ec0008209004e 0x1ad430d871c804f 0xc60e482f50da6 0x264c4e0831703c9))) (q (q (w 0xc408b836f0d8a 0x1c12018c2bb07ae 0x17e40e48b99007a 0xc417a86d3019e) (w 0x1f2018c2bb07ae 0x9c003803103ba 0x323a013c1bb0002 0x8620380211972)) (q (w 0x1d14018cbc30a49 0x8638280210f26 0x1c2408580310f25 0x14a010c7050042) (w 0xc1c1fb83ff1216 0x45c040828100a2 0x40f580250042 0x61401381bb02ca))))) (q (q (q (q (w 0x240e4817d0246 0x594013800d030a 0x7543cf40258002 0xa1403380190a4a) (w 0x4012801b0092 0x6601381bb02ca 0x202010c0210001 0x1ec010811712ce)) (q (w 0x48c0f58005000e 0x7240b2800d02fa 0x40dd80270032 0x1e9c27a8224800f) (w 0xa1403385250f3e 0x1c00d810d0092 0x59400080270032 0x1dec38240078376))) (q (q (w 0x266c5d9810706d2 0x32c17740199932 0x16cc2078245019a 0x1c1423a8391086a) (w 0x2c5cc894f1766 0x13740b280090392 0x17e43878327030a 0xbd436980cf0ce2)) (q (w 0x6ec01d85790032 0x1c0be81230576 0x153c0b340098002 0x1c3c00085970f02) (w 0xe4421a840e8017 0x253c5d9870508ea 0x175416f800b1732 0x64004800500ee)))) (q (q (q (w 0x1c3c06785f90ce2 0x415d803b0af2 0x48c00381bb02ca 0x2ecc2e3400582fa) (w 0x344cd81070af2 0x40be8123000a 0x392002c00702ca 0x7a004c579032e)) (q (w 0x1a005cc5100b2 0x2600080050012 0x15e40868205075d 0x13d4271822505be) (w 0x19c292879f0f4e 0x23940048049050a 0x1c002801b0672 0x1600081650376))) (q (q (w 0x1e0dd82bb1411 0x242438f4009800a 0xbd4369800d8e2e 0x7a4213800c8033) (w 0x11b404482f50da6 0x3600083151102 0x2a9200cc6b50031 0x14400c801b822e)) (q (w 0x742df40198052 0x3400c8107060e 0x7cc23681c90e0a 0x2418a88810376) (w 0x3600281d7041a 0x661b181a50f11 0x763d285990e01 0x1e9c3d785ff18d5)))))) (q (q (q (q (q (w 0x187c21381e8803f 0x3400e801f0032 0x2240f9803708da 0x6ec0e4820d03ae) (w 0x220419c8691000a 0x360008009062a 0x11b438e8019003d 0x75c08681f3006e)) (q (w 0x1a440dd81c9041a 0x3418a88810672 0x2600280010012 0x1d3c3d38bb30315) (w 0x3638c89090af2 0x266c08b87171686 0xc542f182f50da6 0x2ecc25440198112))) (q (q (w 0x109c2bc894f001a 0x1b4c06785f903d2 0x418a85e305ea 0x8c40d8800a801b) (w 0x253c5d987090122 0x2e6418a85e30af2 0x2240f98019001a 0x77410681d70246)) (q (w 0x33c2fc81bb0392 0x40028009000e 0x1e0d88230800b 0x2614a80350201) (w 0x17440e4802b007d 0x1c0c1b88b751816 0x58401f400b8ee6 0xdc45ba8123001b)))) (q (q (q (w 0x1ba400cc1c91772 0x14402c81cb1926 0xce441a85250b4a 0x13fc380401d8002) (w 0x48c0f6800b0032 0x324c17c800b89e6 0x724028806700b2 0x59400484f109da)) (q (w 0x83c26e8001003a 0xbd436980cf0bf2 0x1dac00c86f8803b 0x4028806700b2) (w 0x13b200cc12303da 0x6400181650b2a 0x743d287a70ab6 0x83c00082f50da6))) (q (q (w 0xa040dd87090576 0x17e40044003800a 0x8ec1154009819e 0x303c02e401983ee) (w 0x4ac0fd817102d2 0x1a443d784930856 0x178c09780190672 0x4ac08d401d862a)) (q (w 0x5c40b484930bba 0x1494004808f0162 0x220419c8691052a 0xc542f1812f0032) (w 0xb40f980d8803f 0xdc424985b90a8a 0xa6436887170692 0x20640cd89a30346))))) (q (q (q (q (w 0x220419c8691019e 0x30ba010c001062a 0x228c28a849d0326 0x5c24982010256) (w 0x19c02c80210eda 0x156c00f805100c6 0xce43488019003a 0x4bc18a88810bc6)) (q (w 0x5c415040178002 0x149404780b1029a 0xc544408295097e 0xce4348812f094e) (w 0x1dc46058700803b 0x12e400e806700b2 0x5c09c87ad094e 0xce4348851b025e))) (q (q (w 0x29541cc40178002 0x131c34a86990cb2 0x8442a983b50592 0x49c113822906be) (w 0x2c42ad82f50d92 0x8f40a68210803f 0x640db81b91146 0x40404780b1003e)) (q (w 0x33c2fc82950986 0xce441a82f50d92 0x1e7c18a88810bc6 0xdc451440198ab6) (w 0x1643b586f91346 0x1e9c00c805100ce 0x146c00080170f4a 0x661b887fc802f)))) (q (q (q (w 0x113c27e80331141 0x7e29285150a76 0x187c12c8313103d 0x4c4009842a8043) (w 0xa5408084790042 0x129436980cf0bf2 0xbd436483390d22 0x1d145ea861e8027)) (q (w 0x17c5a881a30bbe 0x25c009805100c6 0x2e0c3a48545094a 0x87c3a789a70e9a) (w 0x1a4444080170e8e 0xbd419c83150d92 0x6ec00280010006 0x1dcc0f787028007))) (q (q (w 0x13cc29f40138246 0x6cc26989470992 0x75c34c81650246 0x8c404981f3184e) (w 0x1c3c05a8639142a 0x4bc2c5851b0af2 0xbd436980cf0bf2 0x178c19c8691106a)) (q (w 0x6541184017862a 0x418a85e3025e 0xaac0a78a148043 0x230425384c9058a) (w 0x16dc4554025825e 0x16400b8012804f 0x426e800900ce 0xc10781bb0e2a))))))) (q (q (q (q (q (q (w 0x72009c2bb000a 0x9a004c0090926 0x124c2a086fb0032 0x177c34c8649004a) (w 0x6540108201184e 0xce4348858b0a36 0x18c02883150bc6 0x402c805f00ce)) (q (w 0x260c451801e802f 0x8bc1188093042e 0x10ac162807306d2 0x1db43b9849318d6) (w 0x18c033805f002e 0x162c28d812f0012 0xc542f183390d22 0x4c38a80098002))) (q (q (w 0x1c2400280030376 0x774445828e8007 0x41c097822f0472 0x178c0c18709016a) (w 0x1438a8001062a 0x42001c0690006 0x2a3c0054005858a 0x324c0e281c909da)) (q (w 0x83c31c81950e1e 0xbd436982bb00d2 0x14431e83690176 0x406785f90202) (w 0x2dd2005c0030182 0x302c0e48371001a 0x48c4e1873f0dda 0x18f408080510016)))) (q (q (q (w 0x83c00180c10176 0x33c2fc80690576 0x714504400b8002 0x6ec001800b0576) (w 0x1c0426080108017 0x1c5c1b88c6b0856 0x244d1812f0da2 0xce4348819b0532)) (q (w 0x42004c001025e 0x36635842b097a 0x6444608005094d 0x4609783390d22) (w 0x44097800d0e2d 0x2ec19c86910012 0x17c02883690c7a 0x30406785f90202))) (q (q (w 0x4001800b0e2a 0x31ac002842a8013 0x1c5409780090eda 0xda405d83390d22) (w 0x33c2fc810100be 0x400180c10016 0xec2002c7090376 0xa52004c30106d6)) (q (w 0x10c387400b9482 0x466498000801b 0x3600685830009 0x38407d40118022) (w 0xab2009cb5b1192 0x8c2c382c3087e 0x278200bc70f0582 0x1c0437a811f0ac2))))) (q (q (q (q (w 0x160c38780170036 0x17e406080f916b6 0xc9c24f80cf0012 0x18c02f80510e3e) (w 0x6ec008800b00b2 0x142bb84dd0002 0xd240d585748033 0x1ac427a861304aa)) (q (w 0x1c271401d85ea 0xb2c06c82df03e6 0x18940288001005a 0x1e19788f30602) (w 0x4dc2e984311091 0x1bd410089d7098a 0x6c00787010866 0x7427a8007002e))) (q (q (w 0x18c02f8327093e 0xc5444082f50da6 0x16438b85770182 0x160c028800901f2) (w 0x4438f800b0032 0x1e00080050376 0x6c3cb83570b1d 0x3e42bb800718a2)) (q (w 0x2c02885830012 0x1e00280110002 0x302a004c02d0025 0x16437483710072) (w 0x14000800d00a2 0xecc38480070022 0x1c7407682dc800b 0x6ec0e487050e3e)))) (q (q (q (w 0x33c17a85f90da6 0x140c18709016a 0x1532003c5770002 0x60c38480b51926) (w 0x1c00180c10002 0x1c5a003c3b3000a 0x1534028800906c6 0xbd43cd86d301da)) (q (w 0x1c643828b410216 0xecc38480b50376 0x1c2bb80050306 0xbc38e40098392) (w 0x253c3698c2b0e3e 0x72417a87170e32 0x1c2bb80090bae 0x7d2004c0050376))) (q (q (w 0x1e4a005c1071336 0x42c550879b0b1a 0x1c5c101800b0e0a 0x2e18a868f0766) (w 0x1c5438e809d18d5 0x1a3c00580710e2e 0xec06f8719062a 0x1c2400482bb0006)) (q (w 0x41c00083b30376 0xd1a004c007000a 0x153420a805105be 0x16dc14e80cf0ce2) (w 0x2d438883910192 0x1ac0c183b30e12 0x2600280070012 0xac447c84e7027d)))))) (q (q (q (w 0xecc18385770a3e 0x295c16b82cd1822 0x41c40b836d091a 0x2c06080028017) (w 0x3c44a787110822 0x123405a83ed084e 0x1c241b688170172 0x1c00483b3002a)) (q (w 0xe0028183020e 0xc5cf40059672 0x1c540308300800f 0x1e1a004c0030002) (w 0x1e9c02687930852 0x18421d87928017 0x246c3878bb31666 0x1400083010006))) (q (q (w 0x182006c3b3000e 0xc04006800b0be2 0x140dd80030002 0x22002c3b3000e) (w 0xecc00380050b56 0x198a002c3b30e12 0x48c0f5828f0472 0x1c540ee812f00d2)) (w 0x1c240838001129e 0xecc00283071766 0xe48003173e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h55 h59 h61 h76 h79 h94 h95 h96 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546396 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1251,Z2255,Z3495⟩,⟨Z400,(R u63 Z1571 63),Z2460,Z3763⟩,⟨(R u15 Z748 15),(R Z1900 u97 97),Z2768,Z3916⟩,⟨Z1064,Z2058,(R u127 (R u123 Z3057 123) 127),Z4122⟩⟩,⟨⟨(R u65 Z129 65),(R u94 (R u82 Z1331 82) 94),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨(R u65 Z450 65),Z1752,Z2597,Z3805⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z2877,Z3944⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2097,(R u123 Z3105 123),Z4154⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1420 u12 12) u32 32),Z2349,Z3635⟩,⟨Z618,(R u34 Z1800 34),Z2655,Z3840⟩,⟨(R Z966 u81 81),(R Z2006 u111 111),Z2932,Z4039⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),(R u63 Z3236 63),(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z315 15),(R u96 (R u94 Z1527 94) 96),Z2380,Z3718⟩,⟨Z663,Z1854,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u82 Z1012 82),Z2039,Z2977,Z4063⟩,⟨Z1215,(R Z2196 u59 59),Z3328,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1268,(R Z2273 u76 76),Z3517⟩,⟨Z404,(R u96 (R u94 Z1644 94) 96),(R (R Z2482 u111 111) u128 128),Z3774⟩,⟨(R u15 Z779 15),(R u34 Z1906 34),Z2782,(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z1071 u81 81),Z2065,(R u123 Z3068 123),Z4128⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1355,Z2330,Z3582⟩,⟨Z512,Z1766,(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨Z924,Z1962,(R Z2884 u55 55),Z3951⟩,⟨Z1130,Z2106,Z3177,Z4158⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1433 96),Z2358,Z3651⟩,⟨(R u15 Z622 15),(R u34 Z1813 34),(R Z2673 u50 50),Z3858⟩,⟨(R u18 Z974 18),Z2011,(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),(R u63 Z3266 63),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z323,(R u94 Z1532 94),(R u63 (R u15 Z2392 15) 63),Z3724⟩,⟨(R Z668 u79 79),Z1867,Z2736,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1027,Z2043,Z2997,Z4105⟩,⟨(R u96 Z1223 96),(R u123 Z2210 123),Z3339,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1285 u81 81),(R Z2299 u61 61),Z3540⟩,⟨(R u1 Z421 1),(R u34 Z1719 34),(R Z2487 u128 128),Z3789⟩,⟨(R u96 Z817 96),(R u34 Z1917 34),Z2793,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u18 Z1083 18),Z2076,Z3086,Z4132⟩⟩,⟨⟨(R u1 Z206 1),(R Z1367 u59 59),Z2335,Z3593⟩,⟨(R u15 Z529 15),Z1778,(R u123 Z2634 123),Z3826⟩,⟨Z936,Z1980,Z2904,Z3957⟩,⟨Z1141,(R Z2115 u97 97),(R (R Z3200 u30 30) u61 61),Z4162⟩⟩,⟨⟨Z300,Z1464,Z2363,Z3684⟩,⟨(R u15 Z630 15),(R u98 Z1829 98),Z2690,Z3868⟩,⟨(R u82 Z997 82),Z2020,(R u123 Z2952 123),Z4053⟩,⟨Z1189,Z2166,(R u63 Z3272 63),Z1189⟩⟩,⟨⟨Z336,(R u96 (R u94 Z1539 94) 96),(R u63 Z2399 63),Z3739⟩,⟨Z719,(R Z1877 u33 33),(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨Z1039,Z2047,(R Z3016 u114 114),Z4112⟩,⟨(R u96 Z1228 96),Z2226,Z3460,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1297 18),Z2311,Z3559⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3799⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1937 98),(R Z2805 u114 114),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u82 Z1109 82),(R Z2086 u33 33),(R Z3093 u59 59),Z4138⟩⟩,⟨⟨(R u1 Z213 1),Z1394,Z2342,Z3613⟩,⟨(R (R Z559 u76 76) u79 79),Z1791,Z2647,Z3833⟩,⟨Z949,Z1985,(R (R Z2910 u119 119) u128 128),Z4017⟩,⟨(R Z1155 u55 55),(R u34 Z2125 34),(R u94 Z3222 94),Z4166⟩⟩,⟨⟨(R u15 Z308 15),(R Z1473 u61 61),Z2368,Z3697⟩,⟨(R u15 Z634 15),(R u98 Z1840 98),(R Z2696 u114 114),Z3877⟩,⟨(R u82 Z1007 82),Z2028,Z2965,Z4059⟩,⟨(R u96 Z1210 96),Z2185,Z3321,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z348 u79 79),(R u94 Z1551 94),Z2450,Z3758⟩,⟨(R u15 Z735 15),Z1892,Z2757,Z3912⟩,⟨Z1051,Z2054,(R u127 (R u123 Z3050 123) 127),Z4118⟩,⟨Z1242,Z2235,Z3465,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1254,Z2261,Z3496⟩,⟨Z401,(R u63 (R u15 Z1572 15) 63),Z2474,Z3764⟩,⟨(R u15 Z749 15),(R Z1901 u97 97),(R Z2778 u50 50),Z3917⟩,⟨Z1065,Z2059,(R u127 (R u123 Z3061 123) 127),Z4123⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1332 82) 94),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R u65 Z452 65),Z1753,Z2598,Z3806⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1948 98),(R Z2880 u55 55),Z3945⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2100,(R u123 Z3106 123),Z4155⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1421 96),Z2354,Z3639⟩,⟨(R u15 Z619 15),(R u34 Z1801 34),Z2656,Z3842⟩,⟨(R Z967 u81 81),(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4040⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),(R u63 Z3246 63),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z317 15),(R u96 (R u94 Z1528 94) 96),(R u63 Z2385 63),Z3719⟩,⟨Z664,Z1855,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨Z1021,Z2040,Z2978,Z4064⟩,⟨(R u96 Z1216 96),Z2198,Z3333,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨Z88,Z1280,Z2276,Z3524⟩,⟨Z405,(R u96 (R u94 Z1646 94) 96),(R (R Z2484 u111 111) u128 128),Z3784⟩,⟨(R u15 Z781 15),(R u34 Z1910 34),Z2783,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z1072 u81 81),Z2067,Z3071,Z4129⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1363 u59 59),Z2331,Z3586⟩,⟨(R u15 Z524 15),(R Z1768 u33 33),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨Z926,Z1965,Z2897,Z3952⟩,⟨Z1132,Z2109,Z3194,Z4159⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1438 96),Z2359,Z3670⟩,⟨Z625,(R u98 Z1826 98),Z2678,Z3860⟩,⟨(R u18 Z981 18),Z2013,(R u123 Z2940 123),Z4046⟩,⟨Z1182,(R u98 Z2157 98),(R u63 Z3267 63),Z1182⟩⟩,⟨⟨Z330,(R u94 Z1533 94),(R u63 Z2394 63),Z3733⟩,⟨Z671,Z1872,(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨Z1032,Z2044,Z3003,Z4108⟩,⟨(R u96 Z1225 96),(R Z2218 u111 111),Z3341,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1286 u81 81),(R Z2300 u61 61),Z3542⟩,⟨(R u1 Z423 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3791⟩,⟨Z818,(R u34 Z1922 34),Z2794,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u18 Z1089 18),Z2077,Z3088,Z4135⟩⟩,⟨⟨(R u1 Z207 1),(R u123 Z1376 123),Z2337,Z3594⟩,⟨(R u15 Z530 15),Z1779,(R u123 Z2635 123),Z3828⟩,⟨Z937,(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128),Z3958⟩,⟨(R Z1151 u55 55),Z2117,(R (R Z3201 u30 30) u61 61),Z4163⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1469 u30 30) u61 61),Z2364,Z3686⟩,⟨(R u15 Z631 15),(R u98 Z1836 98),Z2691,Z3873⟩,⟨(R u82 Z998 82),Z2021,(R u123 Z2953 123),Z4054⟩,⟨Z1192,Z2170,Z3317,Z1192⟩⟩,⟨⟨Z342,(R u96 (R u94 Z1540 94) 96),(R u63 (R u15 Z2401 15) 63),Z3741⟩,⟨(R u15 Z725 15),Z1880,Z2753,Z3907⟩,⟨Z1043,Z2051,(R Z3017 u114 114),Z4113⟩,⟨Z1235,Z2228,Z3462,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1303 18),Z2320,Z3560⟩,⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3800⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1938 98),Z2859,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2089 u33 33),(R Z3094 u59 59),Z4139⟩⟩,⟨⟨(R u65 Z221 65),Z1398,Z2343,Z3620⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1795 u97 97),Z2652,Z3835⟩,⟨Z950,Z1988,(R Z2911 u128 128),Z4025⟩,⟨Z1158,(R u34 Z2128 34),(R u94 Z3223 94),Z4167⟩⟩,⟨⟨(R u15 Z309 15),(R u94 Z1478 94),Z2369,Z3703⟩,⟨Z643,(R u98 Z1841 98),(R Z2697 u114 114),Z3880⟩,⟨(R u82 Z1009 82),Z2029,Z2966,Z4060⟩,⟨Z1212,(R Z2191 u59 59),Z3323,Z1212⟩⟩,⟨⟨(R Z352 u79 79),(R u63 Z1566 63),Z2456,Z3759⟩,⟨(R u15 Z745 15),Z1893,Z2761,Z3913⟩,⟨Z1053,Z2055,(R u127 (R u123 Z3051 123) 127),Z4119⟩,⟨Z1245,Z2240,Z3467,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1256 u17 17),Z2266,Z3500⟩,⟨Z402,(R u63 (R u15 Z1573 15) 63),Z2476,Z3765⟩,⟨(R u15 Z750 15),(R Z1903 u97 97),(R Z2779 u50 50),(R (R Z3918 u12 12) u76 76)⟩,⟨Z1069,Z2060,(R u127 (R u123 Z3062 123) 127),Z4124⟩⟩,⟨⟨Z173,Z1341,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z455,Z1763,(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨Z917,(R u98 Z1950 98),(R Z2881 u55 55),Z3949⟩,⟨(R u82 Z1121 82),Z2102,(R u123 Z3107 123),Z4156⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1425 96),Z2356,Z3641⟩,⟨(R u15 Z620 15),(R u34 Z1802 34),Z2664,Z3848⟩,⟨(R u18 Z971 18),(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4041⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z318 15),(R u96 (R u94 Z1529 94) 96),(R u63 Z2388 63),Z3721⟩,⟨(R Z665 u79 79),Z1860,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z1023,Z2041,(R Z2990 u50 50),Z4103⟩,⟨(R u96 Z1217 96),(R u123 Z2199 123),Z3335,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1282 u81 81),Z2294,Z3538⟩,⟨(R u1 Z417 1),(R u96 Z1649 96),(R (R Z2485 u111 111) u128 128),Z3786⟩,⟨(R u15 Z786 15),(R u34 Z1911 34),Z2787,(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z1074 u81 81),Z2070,Z3082,Z4130⟩⟩,⟨⟨Z194,(R Z1364 u59 59),Z2332,Z3589⟩,⟨(R u15 Z525 15),(R Z1769 u33 33),(R u123 Z2628 123),Z3817⟩,⟨Z934,Z1971,Z2898,Z3955⟩,⟨Z1135,(R Z2111 u97 97),(R Z3198 u61 61),Z4160⟩⟩,⟨⟨(R Z296 u66 66),(R Z1444 u76 76),Z2361,Z3682⟩,⟨Z627,(R u98 Z1827 98),Z2679,Z3861⟩,⟨(R u18 Z983 18),Z2016,(R u123 Z2941 123),Z4048⟩,⟨Z1185,(R u98 Z2158 98),(R u63 Z3269 63),Z1185⟩⟩,⟨⟨Z332,(R u94 Z1536 94),(R u63 Z2396 63),Z3735⟩,⟨Z675,(R Z1874 u33 33),(R (R Z2748 u119 119) u125 125),Z3901⟩,⟨Z1037,Z2045,Z3007,Z4109⟩,⟨(R u96 Z1226 96),Z2223,Z3385,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1288,(R Z2302 u61 61),Z3543⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3793⟩,⟨(R u96 Z819 96),(R u98 Z1932 98),(R Z2802 u114 114),(R (R Z3934 u12 12) u76 76)⟩,⟨(R u82 Z1103 82),Z2080,Z3090,Z4136⟩⟩,⟨⟨(R u1 Z211 1),(R u123 Z1387 123),Z2339,Z3595⟩,⟨(R u15 Z531 15),Z1789,(R u123 Z2640 123),Z3829⟩,⟨(R Z940 u17 17),(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128),Z3959⟩,⟨(R Z1153 u55 55),(R u34 Z2119 34),Z3220,Z4164⟩⟩,⟨⟨Z303,(R (R Z1470 u30 30) u61 61),Z2365,Z3688⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),Z2692,Z3874⟩,⟨(R u82 Z999 82),Z2025,Z2958,Z4055⟩,⟨Z1198,Z2174,Z3318,Z1198⟩⟩,⟨⟨Z345,(R u96 (R u94 Z1541 94) 96),(R u63 (R u15 Z2402 15) 63),Z3749⟩,⟨(R u15 Z726 15),Z1881,Z2755,Z3908⟩,⟨(R Z1044 u17 17),Z2052,(R u127 (R u123 Z3045 123) 127),Z4114⟩,⟨Z1236,Z2229,Z3463,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u94 (R u82 Z1319 82) 94),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨(R u65 Z447 65),Z1746,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3801⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z2871,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u82 Z1114 82),Z2091,(R Z3096 u59 59),Z4140⟩⟩,⟨⟨(R u65 Z226 65),Z1403,Z2344,Z3632⟩,⟨(R (R Z561 u76 76) u79 79),(R Z1796 u97 97),Z2653,Z3837⟩,⟨Z961,Z1997,Z2912,Z4034⟩,⟨Z1161,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),Z1161⟩⟩,⟨⟨Z310,(R u94 Z1481 94),Z2370,Z3706⟩,⟨Z653,Z1850,Z2700,Z3881⟩,⟨(R u82 Z1010 82),Z2031,Z2968,Z4061⟩,⟨(R u96 Z1213 96),(R Z2193 u59 59),Z3325,(R u96 Z1213 96)⟩⟩,⟨⟨Z353,(R u63 Z1568 63),Z2458,Z3760⟩,⟨(R u15 Z746 15),Z1894,Z2762,Z3914⟩,⟨Z1058,Z2056,(R u127 (R u123 Z3055 123) 127),Z4120⟩,⟨Z1247,Z2250,Z3488,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1260 u17 17),(R Z2271 u76 76),Z3505⟩,⟨Z403,(R u96 (R u94 Z1643 94) 96),Z2479,Z3773⟩,⟨Z777,Z1905,Z2781,(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z1070 u81 81),Z2064,(R u127 (R u123 Z3063 123) 127),Z4127⟩⟩,⟨⟨Z186,Z1349,Z2329,Z3581⟩,⟨(R (R Z511 u66 66) u76 76),Z1764,(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨Z922,Z1958,(R Z2883 u55 55),Z3950⟩,⟨Z1129,Z2103,(R Z3123 u128 128),Z4157⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1427 96),Z2357,Z3644⟩,⟨(R u15 Z621 15),(R u34 Z1810 34),(R Z2670 u50 50),Z3854⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),(R u63 Z3265 63),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z320 15),(R u96 (R u94 Z1530 94) 96),(R u63 Z2390 63),Z3722⟩,⟨(R Z667 u79 79),Z1866,Z2732,Z3886⟩,⟨Z1025,Z2042,(R Z2991 u50 50),Z4104⟩,⟨Z1218,(R u123 Z2204 123),Z3337,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1283 u81 81),(R Z2297 u61 61),Z3539⟩,⟨(R u1 Z420 1),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2486 u111 111) u128 128),Z3787⟩,⟨Z792,(R u34 Z1916 34),Z2788,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u18 Z1077 18),Z2074,Z3083,Z4131⟩⟩,⟨⟨(R u1 Z205 1),(R Z1366 u59 59),Z2333,Z3591⟩,⟨Z528,Z1777,Z2630,Z3823⟩,⟨Z935,(R Z1979 u55 55),Z2901,Z3956⟩,⟨Z1140,(R Z2114 u97 97),(R (R Z3199 u30 30) u61 61),Z4161⟩⟩,⟨⟨(R Z298 u66 66),Z1447,Z2362,Z3683⟩,⟨Z628,(R u98 Z1828 98),Z2680,Z3866⟩,⟨(R u18 Z985 18),Z2019,Z2946,Z4049⟩,⟨Z1186,(R u98 Z2160 98),(R u63 Z3270 63),Z1186⟩⟩,⟨⟨Z333,(R u96 (R u94 Z1538 94) 96),(R u63 (R u15 Z2398 15) 63),Z3738⟩,⟨(R u94 Z700 94),(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3902⟩,⟨Z1038,Z2046,(R Z3015 u114 114),Z4110⟩,⟨Z1227,Z2224,Z3445,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1290 18),Z2307,Z3545⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3794⟩,⟨(R u96 Z823 96),(R u98 Z1936 98),(R Z2804 u114 114),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2083,(R Z3092 u59 59),Z4137⟩⟩,⟨⟨(R u1 Z212 1),(R Z1388 u95 95),Z2341,Z3596⟩,⟨Z554,Z1790,(R Z2643 u119 119),Z3830⟩,⟨Z948,(R Z1984 u55 55),(R (R Z2909 u119 119) u128 128),Z3960⟩,⟨(R Z1154 u55 55),(R u34 Z2122 34),(R u94 Z3221 94),Z4165⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1471 u30 30) u61 61),Z2367,Z3691⟩,⟨(R u15 Z633 15),(R u98 Z1839 98),(R Z2695 u114 114),Z3875⟩,⟨(R u82 Z1000 82),Z2027,(R Z2963 u125 125),Z4056⟩,⟨(R Z1208 u32 32),Z2179,Z3319,(R Z1208 u32 32)⟩⟩,⟨⟨(R Z347 u79 79),(R u96 (R u94 Z1542 94) 96),Z2435,Z3756⟩,⟨(R u15 Z729 15),Z1886,Z2756,Z3909⟩,⟨(R Z1048 u17 17),Z2053,(R u127 (R u123 Z3049 123) 127),Z4115⟩,⟨Z1239,Z2231,Z3464,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u94 (R u82 Z1325 82) 94),(R Z2324 u111 111),Z3574⟩,⟨(R u65 Z449 65),Z1751,Z2594,Z3803⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2872,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u82 Z1115 82),Z2096,(R u123 Z3100 123),Z4153⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1415 u12 12) u32 32),Z2345,Z3633⟩,⟨(R (R Z563 u76 76) u79 79),Z1799,Z2654,Z3839⟩,⟨(R Z964 u81 81),(R (R Z2005 u111 111) u119 119),Z2921,Z4038⟩,⟨Z1167,(R u34 Z2134 34),(R u63 Z3235 63),Z1167⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1499 u95 95) u125 125),Z2371,Z3716⟩,⟨Z654,Z1852,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u82 Z1011 82),Z2034,Z2969,Z4062⟩,⟨Z1214,(R Z2195 u59 59),Z3327,Z1214⟩⟩,⟨⟨Z388,(R u63 (R u15 Z1569 15) 63),Z2459,Z3762⟩,⟨(R u15 Z747 15),Z1898,Z2767,Z3915⟩,⟨Z1063,Z2057,(R u127 (R u123 Z3056 123) 127),Z4121⟩,⟨Z1248,Z2254,Z3489,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
