import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (lf 106113677910173) (lf 118211393151111) (lf 67627280851019)) (node (node (lf 918828892453707914) (lf 138548129792016) (lf 918828892453707914) (lf 918828892453707914)) (lf 129205167038635) (lf 12322848423588720590862) (lf 16443662563)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 14832836821) (lf 16980549853)) (node (lf 102815008792731) (lf 12550824107) (lf 14832738461) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 15638012103) (lf 68727060930667)) (node (node (lf 87420906365063) (lf 113260167282716) (lf 87420906365063) (lf 87420906365063)) (lf 1417387) (lf 5436465169) (lf 66528305913909)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 63225878437907) (lf 14564384919) (lf 8658034753)) (node (lf 85837127537679366701088780) (lf 12953428125) (lf 1859683) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (lf 3288670247) (lf 15772262603) (lf 139104396091597)) (node (node (lf 7600842271574581174410) (lf 105564793733166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11142112669538808283150) (lf 941365585509941392) (lf 136355684073686)) (node (lf 963857191877664902) (lf 1515701) (lf 103972048106303450790821912) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 11806492703664705503264) (lf 1612345298024710182) (lf 3424585))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 14027432139) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446959) (lf 16309215443) (lf 8389615675)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 14161633435) (lf 3473695)) (node (lf 18144022437905) (lf 47834058006599) (lf 66528037642313) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (lf 88521223381137) (lf 1035945575462789254) (lf 13355992207901063921706)) (node (node (lf 43431850270727) (lf 105563317338136) (lf 43431850270727) (lf 43431850270727)) (lf 129205167022219) (lf 114912858267791) (lf 16309313747)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 9003002018649834406036) (lf 1056863)) (node (lf 12550643867) (lf 102816283967642) (lf 778327) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (lf 56628003266567) (lf 14027399305) (lf 68726792478765)) (node (node (lf 113810124972175) (lf 131951865233436) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 7583965257) (lf 139104664576181)) (node (node (lf 47830836371475) (lf 138554169589866) (lf 47830836371475) (lf 47830836371475)) (lf 133603213615283) (lf 972895731106496662) (lf 3162371)) (node (lf 86322065875085) (lf 16979959965) (lf 133606435250403) (lf 3506497))) (node (node (node (lf 900803498022609030) (lf 3219847) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825606697) (lf 129206509461643) (lf 1135039063399416012)) (node (node (lf 82209907429036952849072140) (lf 1523770) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96218744414351) (lf 1728595) (lf 66527500640313)) (node (lf 48929945346057) (lf 1515577) (lf 119311441666201) (lf 3326221)) (node (lf 88521357582479) (lf 12953460897) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 11476787339) (lf 83572547584016) (lf 11476787339) (lf 11476787339)) (lf 32438747504683) (lf 14832771277) (lf 132506990739664)) (node (node (lf 7674638256168252850312) (lf 133053390143546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672337) (lf 1744981) (lf 13946297033705831350330)) (node (lf 7969822190145161576584) (lf 1116998273120764072) (lf 14765605018) (lf 3195173)) (node (lf 4362346527) (lf 47834057990151) (lf 13282196226605859799080) (lf 3490135)))) (node (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (lf 725166411895472272) (lf 7047028807) (lf 130307900137643)) (node (node (lf 25840603750411) (lf 128653061865496) (lf 25840603750411) (lf 25840603750411)) (lf 1053944578930204810) (lf 936862535504150670) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 131955757547606) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 12617996333166656897046) (lf 778303)) (node (lf 10671579275) (lf 16980123835) (lf 6376054815) (lf 3326259))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 8560262142083443769480) (lf 13429734148749316948012)) (node (node (lf 113811198697611) (lf 105563719991326) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 132505178595533) (lf 1135041812513849524)) (node (node (lf 87421443301523) (lf 138554706460786) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 8120901719) (lf 3260675)) (node (lf 10537312397) (lf 4362592315) (lf 1892455) (lf 3195205))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 5436448843) (lf 1974385)) (node (node (lf 114908697059469) (lf 1884262) (lf 114908697059469) (lf 114908697059469)) (lf 96768768688270) (lf 63227757748243) (lf 13872528070709319761976)) (node (lf 101715094462613) (lf 35737953443865) (lf 1117012018962530504) (lf 3211543)) (node (lf 87971601793174) (lf 696393) (lf 1044962122311188646) (lf 3457359))) (node (node (node (lf 13624500363) (lf 1179664) (lf 13624500363) (lf 13624500363)) (lf 58827831894059) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 6241853525) (lf 68727732019293)) (node (lf 17044376608779) (lf 1531963) (lf 6241820701) (lf 3326245)) (node (lf 35736342732817) (lf 12027736546106405347334) (lf 136905372803273) (lf 3244381)))) (node (node (node (node (lf 4765048839) (lf 3359083) (lf 4765048839) (lf 4765048839)) (lf 434221) (lf 5973286921) (lf 129758144315562)) (node (node (lf 43433863667727) (lf 86871887822876) (lf 43433863667727) (lf 43433863667727)) (lf 3288702989) (lf 1712209) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 14564384979) (lf 1056893)) (node (lf 6862900449933387776138) (lf 16980074669) (lf 12987084340327049003040) (lf 3391803))) (node (node (node (lf 9740205152083657170950) (lf 3424627) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 126455515512999) (lf 1486230763086635018) (lf 132507057873101)) (node (node (lf 113811198828687) (lf 131951999451166) (lf 113811198828687) (lf 113811198828687)) (lf 25841409253391) (lf 132505178595473) (lf 2040023)) (node (lf 118208171532435) (lf 7852204085) (lf 5973385241) (lf 3350935)) (node (lf 1302559) (lf 4228341791) (lf 56631493189671) (lf 3342661))) (node (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 6241787981) (lf 13577380161132188991568)) (node (node (lf 97317584773263) (lf 2031736) (lf 97317584773263) (lf 97317584773263)) (lf 35737416622125) (lf 118211795902611) (lf 136905641107641)) (node (lf 119309428007063) (lf 11511056563710483300376) (lf 1117012018828214424) (lf 3490077)) (node (lf 1318945) (lf 1745097) (lf 62129454243881) (lf 3260753))) (node (node (node (lf 9887797121271134789642) (lf 126453501706256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 10994736881380184383498) (lf 44535523106831) (lf 13651140117479000129618)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 14564368595) (lf 14020102025499227619420)) (node (lf 32437673615371) (lf 11585104751532957909034) (lf 12839492372788570325020) (lf 3309867)) (node (lf 4362346521) (lf 113812943986823) (lf 1080992019110232232) (lf 3408225))))) (node (node (node (node (node (lf 141838208024582) (lf 3539297) (lf 141838208024582) (lf 141838208024582)) (lf 88521357598865) (lf 127007486173319) (lf 67627280850987)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (lf 102816082649227) (lf 12322848423038629232654) (lf 16443662547)) (node (node (lf 12013723795) (lf 128656685744206) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 16443449557) (lf 16980484317)) (node (lf 10671595675) (lf 12550824091) (lf 16980353181) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (lf 12081004712) (lf 13490512009) (lf 62129722712141)) (node (node (lf 96216999387271) (lf 117658213859356) (lf 96216999387271) (lf 96216999387271)) (lf 15906218155) (lf 62127843434513) (lf 13724936101522781667380)) (node (node (lf 47830433718291) (lf 131957099724906) (lf 47830433718291) (lf 47830433718291)) (lf 1378133375302656018) (lf 14430134471) (lf 1056881)) (node (lf 10478164982626875818004) (lf 16980123821) (lf 63229100089443) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (lf 3825541159) (lf 13758980235) (lf 139104396091565)) (node (node (lf 7600842271574581174406) (lf 113261375242286) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 97318524510375) (lf 1080978823360118928) (lf 2039929)) (node (lf 963857191810515078) (lf 12416622741) (lf 136903762043093) (lf 3547567)) (node (lf 86441664369572064459407374) (lf 96718788228421268019740704) (lf 15638257891) (lf 3162443))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 14832738507) (lf 132507057856689)) (node (node (lf 7674566190327676371080) (lf 126456320278586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688721) (lf 14430134419) (lf 8255332459)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 14765670602) (lf 3490079)) (node (lf 2214846489) (lf 56630151028807) (lf 66528037642281) (lf 3359063)))) (node (node (node (node (lf 9799024774) (lf 3408231) (lf 9799024774) (lf 9799024774)) (lf 106113677893785) (lf 1646665) (lf 13355992207901063725098)) (node (node (lf 25840603766799) (lf 113259898847256) (lf 25840603766799) (lf 25840603766799)) (lf 837765199746654346) (lf 113813078204559) (lf 16309313715)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 1761367) (lf 1056831)) (node (lf 102815008776339) (lf 12953542837) (lf 778319) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (lf 1324083581899038726) (lf 15638143177) (lf 68727060930637)) (node (node (lf 113811198713999) (lf 136349911810076) (lf 113811198713999) (lf 113811198713999)) (lf 1417357) (lf 5436416017) (lf 139104933028053)) (node (node (lf 47830836371463) (lf 136355548954736) (lf 47830836371463) (lf 47830836371463)) (lf 133603213598867) (lf 1777753) (lf 3187075)) (node (lf 10537361549) (lf 1135012671697354924) (lf 15705358563) (lf 3522881))) (node (node (node (lf 900812294115631238) (lf 3244411) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 15772246155) (lf 1080994218401956012)) (node (node (lf 82209907429036952849072136) (lf 1572928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 792729753094504590) (lf 63227757764691) (lf 13872528070710125199448)) (node (lf 48932092846103) (lf 35737953542169) (lf 136903762043033) (lf 3244303)) (node (lf 87421577519247) (lf 106115288670369) (lf 15504007367) (lf 3457357))) (node (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (lf 25841543503883) (lf 15906513101) (lf 132506990739632)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 5973385299) (lf 2072701)) (node (lf 7969822190145161560200) (lf 1116998273120764056) (lf 14094516378) (lf 3227941)) (node (lf 18143888220177) (lf 56630151012359) (lf 136905372803303) (lf 3539287)))) (node (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (lf 864779649745649816) (lf 5973352521) (lf 129207851638955)) (node (node (lf 43432789794827) (lf 131951596797976) (lf 43432789794827) (lf 43432789794827)) (lf 1053944579064422538) (lf 114363102478478) (lf 2007157)) (node (node (lf 86321931657363) (lf 133055269191766) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 12617996333166656798742) (lf 1720445434587758654)) (node (lf 12550660251) (lf 12550840477) (lf 6375989279) (lf 3391797))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 13745036271623) (lf 13745036271623)) (lf 127004935774343) (lf 1663051) (lf 13429788191944845393964)) (node (node (lf 96217938911367) (lf 113260301500446) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349415) (lf 114912858316945) (lf 1135043461982617780)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 3825639475) (lf 5973401625) (lf 3285391)) (node (lf 14832345237) (lf 4362592303) (lf 57731273482311) (lf 3227973))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (lf 12416524455) (lf 6241755211) (lf 62129722695729)) (node (node (lf 88520417992841) (lf 1917034) (lf 88520417992841) (lf 88520417992841)) (lf 96768768655502) (lf 1522263958689046546) (lf 16712114361)) (node (lf 119307280507029) (lf 66524816023593) (lf 977398781112287384) (lf 3326231)) (node (lf 87971601793166) (lf 696397) (lf 1908841) (lf 3490127))) (node (node (node (lf 15944059559947) (lf 102264245534736) (lf 15944059559947) (lf 15944059559947)) (lf 58827026554891) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645356941328) (lf 5973385237) (lf 68727329366109)) (node (lf 32437673631771) (lf 34638576115739) (lf 8389369933) (lf 3162407)) (node (lf 2214830097) (lf 12027736550504451858438) (lf 136905372803241) (lf 3277149)))) (node (node (node (node (lf 9597689991) (lf 3391851) (lf 9597689991) (lf 9597689991)) (lf 160532187676712) (lf 99135754527527676485877768) (lf 1062978719843958954)) (node (node (lf 81605370723237347941498886) (lf 1277980) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315267629) (lf 5436465229) (lf 68727329415221)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439150206995) (lf 119311441748119) (lf 8658067521)) (node (lf 1286173) (lf 16980074653) (lf 12987084340327048937504) (lf 3473723))) (node (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (lf 126455112851590) (lf 1486246156249423882) (lf 132507057873069)) (node (node (lf 6420178585566483398790) (lf 136350046027806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11142112670088899674150) (lf 132505178579089) (lf 1990887)) (node (lf 118208171532423) (lf 11363716797751741530132) (lf 8120901705) (lf 3416479)) (node (lf 17044242358287) (lf 4228243487) (lf 1612345848116297798) (lf 3162439))) (node (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 5436448781) (lf 13577380161132188991536)) (node (node (lf 114909770817679) (lf 2064508) (lf 114909770817679) (lf 114909770817679)) (lf 26941189365777) (lf 16309199059) (lf 1121530463204868280)) (node (lf 119307280490633) (lf 106115288703129) (lf 14832787659) (lf 3522845)) (node (lf 18144022470681) (lf 1745101) (lf 66527500755017) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 128652524994576) (lf 86321394720907) (lf 86321394720907)) (lf 102816082665643) (lf 43435743043599) (lf 13651140117479000129586)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 14832804051) (lf 14020102025499227553884)) (node (lf 10404224881745549475850) (lf 11585104751532957909018) (lf 16980353237) (lf 3359023)) (node (lf 4362346513) (lf 118210990497927) (lf 1117020816129196200) (lf 3440993))))) (node (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (lf 106113677910169) (lf 963883583378350214) (lf 67627146567755)) (node (node (lf 17043571204107) (lf 86871619387416) (lf 17043571204107) (lf 17043571204107)) (lf 129205167055019) (lf 114912858300615) (lf 134706483716307)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 16443482325) (lf 139104597410012)) (node (lf 10537361555) (lf 12550758555) (lf 139103053652125) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 14564335817) (lf 62129722712109)) (node (node (lf 113809185431687) (lf 126454307012636) (lf 113809185431687) (lf 113809185431687)) (lf 1450157) (lf 7583965261) (lf 139104933028083)) (node (node (lf 17044108140551) (lf 133056611369066) (lf 17044108140551) (lf 17044108140551)) (lf 1378164161628233746) (lf 14430134423) (lf 8657969217)) (node (lf 10478164982626875817996) (lf 16980123805) (lf 194620672491619) (lf 3440961))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (lf 2751782921) (lf 15772278987) (lf 132507057627309)) (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (lf 97318524510351) (lf 1080978823360086160) (lf 66528306077785)) (node (lf 1253401) (lf 1482901) (lf 119311441764505) (lf 3383707)) (node (lf 88521357615255) (lf 12953526449) (lf 128108608643239) (lf 3244363))) (node (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 15906480331) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 128655343566906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 16309182611) (lf 8255332411)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 120960373571738) (lf 3522847)) (node (lf 35736342749201) (lf 56630687899719) (lf 13282160193960348811304) (lf 3424599)))) (node (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 5436416071) (lf 13355992207350703931434)) (node (node (lf 43432789811215) (lf 117657945423896) (lf 43432789811215) (lf 43432789811215)) (lf 1053944579064430763) (lf 114363102478534) (lf 16309182643)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 48934106488855) (lf 1007711)) (node (lf 10671579283) (lf 12953542829) (lf 778271) (lf 3277107))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (lf 1324114368224616454) (lf 14564270217) (lf 68727060930605)) (node (node (lf 96217938911371) (lf 138548935098396) (lf 96217938911371) (lf 96217938911371)) (lf 1941677) (lf 7583965201) (lf 139104933028021)) (node (node (lf 10256524826167014998022) (lf 138554572243056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 102266662445202) (lf 5973401685) (lf 3195139)) (node (lf 121506840682645) (lf 1135009372759752860) (lf 16242229475) (lf 3547567))) (node (node (node (lf 900812294652502150) (lf 3277179) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 1053955576194228362) (lf 1135037413930401964)) (node (node (lf 82209907429036952849055752) (lf 1687630) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96768768688294) (lf 47834460741651) (lf 13872528070710125199416)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 136903762026649) (lf 3490065)) (node (lf 720663361889681550) (lf 106115221553312) (lf 15504007335) (lf 3359055))) (node (node (node (lf 11476885643) (lf 86871082516496) (lf 11476885643) (lf 11476885643)) (lf 58827026571307) (lf 14027432077) (lf 132506990543024)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 6241820755) (lf 68727732084845)) (node (lf 1269787) (lf 1116994424494424216) (lf 1810525) (lf 3260709)) (node (lf 35736342732825) (lf 56630687883271) (lf 132506789404873) (lf 3211609)))) (node (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (lf 864779649745649808) (lf 7047094345) (lf 129758144512202)) (node (node (lf 25840603750407) (lf 133051108442136) (lf 25840603750407) (lf 25840603750407)) (lf 1417261) (lf 114363102445710) (lf 68727597867123)) (node (node (lf 117108257235091) (lf 136353804124246) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 12617996332616565440534) (lf 8658067577)) (node (lf 12550627475) (lf 16980074677) (lf 6241787937) (lf 3326265))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427527) (lf 58829174317131) (lf 13429788193594314162220)) (node (node (lf 113810124955783) (lf 126454441230366) (lf 113810124955783) (lf 113810124955783)) (lf 26941189349391) (lf 132505178595529) (lf 2040051)) (node (lf 87421443301511) (lf 7852171315) (lf 66526426882073) (lf 3293443)) (node (lf 14832345229) (lf 4362592287) (lf 57731273482279) (lf 3260741))) (node (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (lf 11342766217) (lf 7315497035) (lf 62129722499121)) (node (node (lf 97316511015049) (lf 1966192) (lf 97316511015049) (lf 97316511015049)) (lf 96218677297294) (lf 1522279351851835410) (lf 16712016057)) (node (lf 101715631349911) (lf 66524816023577) (lf 1117012018962530456) (lf 3522841)) (node (lf 87971601760398) (lf 178126521466952) (lf 66528037642343) (lf 3539279))) (node (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (lf 58827831861259) (lf 1695823) (lf 64329148555347)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 7852499029) (lf 114852675792889672658419804)) (node (lf 32437539397651) (lf 32439015923739) (lf 6241755165) (lf 3211559)) (node (lf 4362346525) (lf 118211393167559) (lf 132506789159081) (lf 3318163)))) (node (node (node (node (lf 10134560903) (lf 3457387) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 14027399367) (lf 129207784521898)) (node (node (lf 87420906365067) (lf 102265050841116) (lf 87420906365067) (lf 87420906365067)) (lf 7315234829) (lf 5436465225) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878454323) (lf 14564384967) (lf 8658034801)) (node (lf 51129237069837) (lf 12953493661) (lf 12987084340326780502048) (lf 3522875))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (lf 126455515504774) (lf 13893214411) (lf 139104127639757)) (node (node (lf 7600770206283894702214) (lf 138549069316126) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11142112670088899674126) (lf 132505178546321) (lf 1990871)) (node (lf 963857191877664914) (lf 1482931) (lf 5973286937) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 1612345848116297766) (lf 3211591))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 7315628109) (lf 13577380161132188794928)) (node (node (lf 114910844559501) (lf 105565599039546) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 14295916691) (lf 8389615731)) (node (lf 119309428007061) (lf 136902151184565) (lf 14832787611) (lf 3359007)) (node (lf 35736342749213) (lf 14228750536) (lf 66527500754985) (lf 3277139))) (node (node (node (lf 112710479126669) (lf 131951059927056) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 12322848423588720623686) (lf 13651140117478999998514)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 16443416787) (lf 139104664527069)) (node (lf 87421711769747) (lf 11585104751532957843482) (lf 14832803997) (lf 3408175)) (node (lf 88521357631641) (lf 127007083520135) (lf 1117024664621220008) (lf 3473761))))) (node (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (lf 106113677910161) (lf 1035941177416278150) (lf 13355992207901063921738)) (node (node (lf 43431850270731) (lf 1245208) (lf 43431850270731) (lf 43431850270731)) (lf 129204361715851) (lf 114912858300559) (lf 134706483585203)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 14832803989) (lf 1056891)) (node (lf 10537361547) (lf 102816351084699) (lf 1135028616360984732) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 15638077641) (lf 68726792478797)) (node (node (lf 96217938927759) (lf 128653330300956) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 5436448785) (lf 139104664576213)) (node (node (lf 47830836387863) (lf 136355146301546) (lf 47830836387863) (lf 47830836387863)) (lf 102816485367955) (lf 14430036119) (lf 1056833)) (node (lf 10478164982626875768844) (lf 16980025501) (lf 194621209395299) (lf 3473729))) (node (node (node (lf 756688309946753158) (lf 3187075) (lf 756688309946753158) (lf 756688309946753158)) (lf 7046766631) (lf 13893197963) (lf 139104127393965)) (node (node (lf 82209907356971112272592904) (lf 133052584837166) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 97318524477583) (lf 1080978823225868432) (lf 66528305946681)) (node (lf 13745439023113) (lf 2007221) (lf 136903762043081) (lf 3211529)) (node (lf 88521357615247) (lf 12953526433) (lf 15638257831) (lf 3293515))) (node (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 13758980237) (lf 132506789224625)) (node (node (lf 7674638256168252850316) (lf 131953878499386) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 1089988771796639890) (lf 8255266875)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 14765670554) (lf 3178789)) (node (lf 2214846481) (lf 56630687948871) (lf 13282196222757367775272) (lf 3473751)))) (node (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (lf 106113677861009) (lf 5973286983) (lf 130307900334251)) (node (node (lf 43433863553039) (lf 126454038577176) (lf 43433863553039) (lf 43433863553039)) (lf 1053937981860438154) (lf 936862535504150670) (lf 133605898215603)) (node (node (lf 46732801122323) (lf 128657222615126) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 12617996333166656897094) (lf 1007679)) (node (lf 102815008776331) (lf 12953542813) (lf 6376054863) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218610196615) (lf 15638012041) (lf 62129722466349)) (node (node (lf 113810124955787) (lf 1294366) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 101553901283135817486237712) (lf 1117027414004367540)) (node (node (lf 10256777027746147745798) (lf 136355683172466) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 133052988022930) (lf 5973401673) (lf 3227907)) (node (lf 14832378013) (lf 1135012671294636188) (lf 16242262243) (lf 3178821))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (lf 7046766601) (lf 1679437) (lf 1135039063399170220)) (node (node (lf 79724190736521) (lf 1753174) (lf 79724190736521) (lf 79724190736521)) (lf 792729753094504590) (lf 63227623530515) (lf 13872528070710125068344)) (node (lf 84122774184073) (lf 66524279119897) (lf 136903761928345) (lf 3522833)) (node (lf 720663361889681550) (lf 630857) (lf 15503777959) (lf 3440975))) (node (node (node (lf 13624369291) (lf 95667175669776) (lf 13624369291) (lf 13624369291)) (lf 58827831877675) (lf 15906611405) (lf 132506722107568)) (node (node (lf 1812127763) (lf 113262583201856) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 7852433491) (lf 68727732084829)) (node (lf 17044376608787) (lf 1116998273120665752) (lf 8389369941) (lf 3309861)) (node (lf 2214830105) (lf 12027664488512367419398) (lf 132506789404841) (lf 3178845)))) (node (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (lf 864779649611399312) (lf 7047159881) (lf 129758144512170)) (node (node (lf 43432789794823) (lf 138548666662936) (lf 43432789794823) (lf 43432789794823)) (lf 3288703019) (lf 113813011087502) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 119311441748167) (lf 8658067569)) (node (lf 12550627467) (lf 12550774941) (lf 12987084340327049003088) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (lf 95668787273862) (lf 58829174300683) (lf 139104396091627)) (node (node (lf 113811198697607) (lf 128653464518686) (lf 113811198697607) (lf 113811198697607)) (lf 26941189316623) (lf 114912858284177) (lf 2040039)) (node (lf 118208171548823) (lf 3825639445) (lf 8120901717) (lf 3326211)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 57731273252903) (lf 3293509))) (node (node (node (lf 1812062219) (lf 3506557) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 5167996941) (lf 62129454063665)) (node (node (lf 114908697059465) (lf 1982578) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 14430150867) (lf 136905641238745)) (node (lf 119307817394327) (lf 66524279021593) (lf 1117012018962432152) (lf 3244315)) (node (lf 87421510402190) (lf 1679561) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 42333143965709) (lf 113259361976336) (lf 42333143965709) (lf 42333143965709)) (lf 10994520702001000833034) (lf 44535523139655) (lf 64329148555315)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 102762974726248130400632852) (lf 14020102025499227619436)) (node (lf 32437673615379) (lf 67623924883483) (lf 8389369885) (lf 3162411)) (node (lf 2214797329) (lf 127007486189767) (lf 136904835670185) (lf 3375457)))) (node (node (node (node (lf 11208302727) (lf 3506539) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 14564270279) (lf 1941613)) (node (node (lf 113809185431691) (lf 105563585773596) (lf 113809185431691) (lf 113809185431691)) (lf 11879686315) (lf 7583965263) (lf 68727597867061)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 63225475784723) (lf 119311441649815) (lf 1056889)) (node (lf 10477894764999764770828) (lf 16980123829) (lf 12987084339227268874272) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (lf 1384489) (lf 129206509478091) (lf 139104127639725)) (node (node (lf 7600842263877932630150) (lf 1425454) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11142112670088899641358) (lf 1080978823360118984) (lf 1892567)) (node (lf 963853893275631750) (lf 12148170901) (lf 8120901657) (lf 3482023)) (node (lf 86441664369572614550798350) (lf 11806492703664705568800) (lf 1612345848116068390) (lf 3342663))) (node (node (node (lf 5033385995) (lf 3408255) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 100344827939109294114947084) (lf 13577380161131920359472)) (node (node (lf 114910844690577) (lf 113262180548666) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622097) (lf 133604958691475) (lf 8389615723)) (node (lf 119309428072601) (lf 136901614280857) (lf 14832722075) (lf 3440927)) (node (lf 2214846493) (lf 1630279) (lf 57731273269289) (lf 3342675))) (node (node (node (lf 918828891648401546) (lf 136349106503696) (lf 918828891648401546) (lf 918828891648401546)) (lf 102815948431499) (lf 12322848423588720623630) (lf 13651140116928103333938)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 14295916693) (lf 16980549869)) (node (lf 87421711769739) (lf 94905178124557991190806554) (lf 16980353229) (lf 3440943)) (node (lf 88521357631633) (lf 127008023109831) (lf 1925227) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230617182ef1181 0x230443782e110e9 0x23062c5847c90df 0x10941ee4935893e) (w 0x125c20e8492926f 0x24ee04582bc9273 0x1d7249ec85d1011 0x24fe3d0875d90ba)) (q (w 0x223a4a0c5d511a1 0x1e82447c5d50a7e 0x24fc1e0494390ba 0x24ac29f8892928b) (w 0x2ac25984929127 0x1eae3a187aa928f 0x1d8c1e187410f51 0x252e42188409293))) (q (q (w 0x15241ee494d8f4a 0x254642e877a929f 0x1fea4a9c3b3117d 0x16744aac8411086) (w 0x16724acc6cf12af 0x1b2a4adc1e90b1a 0x1d743fb495d8baa 0x1d1442d871292bf)) (q (w 0x1cf442086ce92c3 0x210642e87f68e7b 0x1fdc4b1c85d10b5 0x259e2ce89658e26) (w 0x1e5a4b4c93d107d 0x12b443c496b90ba 0x12b4436496d9236 0x1cfc407496f9172)))) (q (q (q (w 0x20fa4b8c5c1101f 0x2574389896392c6 0x25d64a1877a92e7 0x24da4bbc4450ac5) (w 0x25ee24a897988c2 0x216c4bec85d1055 0x12cc25b83dc92ff 0x26063a187648967)) (q (w 0x18cc3d9883d1045 0x20043a6463387aa 0xb524c1c8310e9b 0x25444154985850a) (w 0x262617083c2930f 0x219a432c8650e25 0x1d963b287130e86 0x262e3c0882f0ec1))) (q (q (w 0x16724c6c13503a9 0x23224c7c4ad03ee 0x25ec24b49918762 0x264e13882bc92f7) (w 0x16744cac6c90cbd 0x1e843fb882b0786 0x2666195800a932f 0x1d9c3c5c8470f15)) (q (w 0x17ea4cdc21b064a 0x1bda4cec4210b92 0x1324cfc7150d3e 0x25f440449a1803e) (w 0xb4403586189013 0x262e4c581be9347 0x86a4d2c96b0f41 0x19a23b6c7330eda))))) (q (q (q (q (w 0x18dc30a49a78c6e 0x1ccc3da83d49353 0xd6e1ad82228e67 0x1fe23dac2830015) (w 0x7524d5c85110a6 0x4dc46749ad826e 0x74a4d8c1d1135f 0x2b400549b38172)) (q (w 0x22fc05c88cc936b 0x26d64da88be936f 0xe741d083610445 0x26ee1d883c09373) (w 0x1ea44dec8010ffd 0x1f4641787d0937f 0x1f4a4e0c30f0799 0x270e3c187d39002))) (q (q (w 0x166a4e2c39f0445 0x214c3d149c792be 0x61c00549c990a2 0x214c3cc49cb830a) (w 0x5f40bf800a939b 0xf5439c87b8939f 0xffc24649d18ee2 0x2756271800a93a7)) (q (w 0xd6a430c8610e25 0x10f42b4435b86c2 0x15144a749d78afe 0x253e272800a8a8b) (w 0xafc3c0c73f0f01 0x2bc00549d98f4e 0x162c2c488ff13b7 0x744098813713bb)))) (q (q (q (w 0x15aa4efc20503a6 0x64400549d593aa 0x1b3a4f1c18d13c3 0x210c3f249e5929a) (w 0x144c4f3c75f0fcb 0x1f8e42e87e293d3 0xf74357846b0e09 0x1e163a1878493d7)) (q (w 0x23624f6c57f07b9 0x27c646789ef8a62 0x21424f9c7e30fed 0x1d043b149f590a6) (w 0x1d043ff859a8ec7 0x27de17d82228e83 0xa9446488bf0716 0x2bc0e949f9879a))) (q (q (w 0xd6a4fec18f13f7 0xbd411149ff871a 0x280e4ff88c89403 0x281646689fd0015) (w 0xf52503c6dd0df1 0x1ce43b84a098f5e 0xcdc3dc87398436 0x4142b3433787aa)) (q (w 0x282e05681d28ee3 0x62c506c13103a1 0x2802508c00b141f 0x1da410d4a0185f6) (w 0x63c0c5800a8ed3 0x284650888c89427 0x75a50ac9bf0781 0x16244704a178326)))))) (q (q (q (q (q (w 0x286614282cc91c3 0x63c50dc0ad03ad 0x232c1d989b6943b 0x28861428618943f) (w 0x167a511c0b903ad 0x27641e04a259356 0x28a60c681d0944f 0x1f32515c5890b35)) (q (w 0x28be3fb8a2d90ba 0x1f443b04a318902 0x2362519c4810ec3 0x1c9c4654a358e3e) (w 0x141c0d9811c946f 0x27a40e041b3868a 0x6ce07d81b28a0f 0x216a4f4c4470ac5))) (q (q (w 0x250e38983c11286 0x25261da89490381 0xb4219fc33f0239 0x17ea51cc0b10506) (w 0x28ee336866b084e 0x238c45a81731149 0x1d963b281c0947b 0x28fe391871f1255)) (q (w 0x2906212842b0cdd 0x125c2128461098d 0x1cfc4164a43892a 0x12d42f68430948b) (w 0xa841568618948f 0xf641ed84c69493 0x2936015800a9497 0x278240cc85d1031)))) (q (q (q (w 0x100c24a4a4f8262 0x294e138837c94a3 0xdae1b7821f06d5 0xdb610e822106d9) (w 0x15aa1b7c2df0785 0x20e252ac4330992 0x217441a48399086 0x295e30f866a90bb)) (q (w 0x19bc335846b0c99 0x296e0fe81d094b3 0x118c2264a5d826e 0x2e452fc5670ad6) (w 0x298e2c488ce94c3 0xba532c2590629 0x6340054a678802 0x29ae05a800a94d3))) (q (q (w 0x15dc50389c9077d 0x29b62a285289393 0x4cc2b5843d0916 0x7d44e44a6f89c6) (w 0xf724e4c7110e12 0x100424b4a7189ae 0x22ba53ac00b14e7 0x2d44ed4a778b1a)) (q (w 0x161c280852893b7 0x15ac2b3843d0916 0x29e609c818d09c6 0x1b4253dc3410759) (w 0x162c4664a7d907e 0x2a0609c800a94ff 0x75c2238a838276 0x126424a4a858ad6))))) (q (q (q (q (w 0x1afc35e891c950f 0x243435d8912923b 0x4ec4f0491d923a 0x2a260ea81d30202) (w 0x63453c820103a1 0x2bc05a800b0272 0x75c2928a849517 0x290c2b08528950b)) (q (w 0x2a3e35c88ce951b 0xa3a548c29f0445 0x2a561c48a938542 0x2a5e1c480691525) (w 0x1d9c54cc8470e51 0x9cc54dc21b0006 0x1a5c3674a9d84da 0x20de4298836953f))) (q (q (w 0x19ea550c4e314bd 0x1e8418c8745106a 0x159c0d683c30216 0x29e40fd82df03a2) (w 0x232c0c6813909c6 0x1a542d188710016 0x2bc05480b51516 0x26dc46c88d111ae)) (q (w 0x236c46688af11a6 0x1c2435c86bf0d7a 0x16342c587110e1a 0xc6613882c0835b) (w 0x6b62c481ad119d 0x245241ac6730d81 0x243253cc91f0d7e 0x243653c86b70d72)))) (q (q (q (w 0x29e635a86b91225 0x29e449786bd1229 0x29e635e88d6925f 0x29bc4434aa3919e) (w 0x2c465818d06aa 0x236405a80af1516 0x2a2e35c88af119a 0x25d615e89750781)) (q (w 0x16242c68a8b119d 0xa0d6c1ad0b16 0x1022394c72b0e52 0x2409f472b883a) (w 0x1cf442a4a8b800a 0x60c10081d28e7b 0xa4c1c6828e954b 0x2a9e54581d68527))) (q (q (w 0x2aa601685cf0475 0x75a555c02b0929 0x2a9a3b8c18d0ee2 0x1cac2494aad8322) (w 0xa7c148472b892e 0x2ac6429877c955f 0x2abe16a8aaf05a5 0xdf2559c4fb0b0d)) (q (w 0x1c241df89a5934a 0x272255ac7110e1a 0x2ad4474889d0d2a 0x236444388cb06aa) (w 0x298c35e86b911b6 0x27261508290913b 0x37c10b83031485 0x158429489c905a2))))))) (q (q (q (q (q (q (w 0x2c2008497092a 0x6440c9818d0306 0x6b45448a85038a 0x10a402741c594c6) (w 0xeb2027c23914ce 0x13a214c21d043e 0x1254214813b0972 0x64c0c6800b0802)) (q (w 0x71453186bf0322 0x2a12027c1ad154a 0x2a32214ca63035a 0x10045448497040e) (w 0x634027800b0276 0x298c0d684290322 0x22fc13888c8809f 0x2a240ec889d11a6))) (q (q (w 0x6b40b681930306 0x2a1402781c514c6 0x29b2027ca63035a 0x100424b843d0ac2) (w 0x75c0c8818d0016 0x298c0d6804f026e 0x6b60c98566809f 0x13e53b804f14fd)) (q (w 0x193c0e2c4b507b9 0x148c26b846f091a 0x2a214c56b0ad2 0x1d0c3ce489d8202) (w 0x1c242bb86f88e87 0x2d44ea479d8e1a 0x111430a49d5888a 0x299e2d086149487)))) (q (q (q (w 0x29ca536c11f03ad 0x634145800b0172 0xa8c214819300da 0x2a362d684450c2a) (w 0x19cc46786bf119a 0x29dc2c4858b009e 0x124c05a89dc956b 0x11bc32783dd096a)) (q (w 0x136c34486150546 0x11142b5856909ca 0x299c2dd49dd809e 0x1e7437d86c50c3e) (w 0x1fdc427880b0b3e 0x7543a2873b03b2 0xac24c87970f32 0x125c249837d07be))) (q (q (w 0x2c45180b50aee 0x1b40c6818311c2 0x11144ee816d0326 0x1c2448b88ff1226) (w 0x162c02787110e1a 0x24bc48e826714ee 0x241a3cbc589156a 0x13c3cb86bd151a)) (q (w 0x24742d88a770b16 0x2a8a3cbc589156a 0x111453f47998b12 0x1afc2d6861d0f3b) (w 0x19cc3cb804f14c6 0x2d40ea404f8f32 0x1e6622284968f2f 0x187430a82a30851))))) (q (q (q (q (w 0x1afc35e85ad088a 0x19b421384c08853 0x1ac30e480b8cd6 0xb8c32f48e180d2) (w 0x24763848907895a 0x185a4eec5d50da1 0x25f43e64a678c6e 0x25f639f87a68f9b)) (q (w 0xb4a546c6930e09 0xa141684ab5805a 0x20b64be882c956f 0x27524bec6370e09) (w 0x29d24eaca85015e 0x27540c8818d038e 0x29d621786da93ab 0x233255cca8f11b1))) (q (q (w 0x162c2c488cf13aa 0x18524eaca770f3a 0x2cc0054abb8e06 0x64c0c6828b157b) (w 0x2a240348a8303a2 0x16b430e86150c7e 0x74a544c6bd0d7e 0x233a55fc06d00d2)) (q (w 0x1e740278a771512 0x16b23cec58913aa 0x27b24eac6b70d6a 0x2a262b189ed8af6) (w 0x148c1fd89e30ad5 0x2b0e271856a9583 0x2b1e0058ac5832a 0x2b262c189cb0acd)))) (q (q (q (w 0x2a3633c861f1519 0x2a5e54b8395065d 0x2a565c1950acd 0x27b44f44acd8802) (w 0x111c24b852307ea 0x158c1fa89ec959f 0x20bc40e4ad1892e 0x1c1256ac79b15a7)) (q (w 0xa941684ad7868e 0x9441684ad98542 0x944014823a95b7 0x2b4256ec2d105aa) (w 0xb52568c4970a46 0x2b865578adf80da 0x15ec2bf8ac107b9 0x148c53b804f0ac6))) (q (q (w 0x1c141a386ae9583 0x157c1ed84650d5f 0x1ae43ce804f089a 0x2b34571c06f0d7a) (w 0x75c560806f031a 0xdf2560ca770a4e 0x2b36138860b15aa 0xa4433282d1118e)) (q (w 0x1c1430f82ad0c96 0x2a0c29489790a06 0x1c44386892511d2 0x64c0b686bd0f3a) (w 0x125421e804f14ee 0x1bc2af856115c6 0x294a463cac10866 0xb4439f88bf0f36)))))) (q (q (q (q (q (w 0x181c1488665103a 0x1c1430f82ad0c96 0x168c29489790a06 0x234c46888c91506) (w 0x2b8c21e8495118e 0x1bc0c9855f0ac2 0x13c388870d02da 0x2b0435f8a770f3a)) (q (w 0x2a1453f473f8866 0x214c40d479b94ee 0x1cfe39f879a903b 0x2b0439f849714fd) (w 0x1e6e27e84e68e7f 0x192a463c4b50929 0x4c400549798cca 0x1cfc5314a83826a))) (q (q (w 0x298e2d1860c8e7f 0x243648685a3125d 0x19a2497c74306f1 0x261c15e4a858bda) (w 0x2b0612a85d0930f 0x183415e8ab11035 0x2472558c7110e1a 0x24343a285d51056)) (q (w 0xb8c15e8ab10ef6 0xe4410b490d8e22 0x284c1cd81d114de 0x4e453f88c90152) (w 0x1cfc53b804f000e 0x276c53f491d919e 0x2a5e35e8a9694ff 0x2bc54b858b11bd)))) (q (q (q (w 0x1e74027800b00ce 0xe2256ac73f14ee 0x2d446f4ae38326 0x1cfc53b8ad50b16) (w 0x2b540c98a9695ab 0x1cfc53b879d009e 0x2a45378216952f 0x15ac2b38463089a)) (q (w 0x744004873f0f3a 0x2b5653b88cf0272 0x233c158891d152d 0x2a5e30f8606923b) (w 0x1e7446982711239 0x2b963ce88d2923b 0x182c4b6861f0cd1 0x1cec3fb881b0b3e))) (q (q (w 0x1c243bd877d0e8a 0x19bc48d459f8e1a 0x167c15e82d705c6 0x1c4443c89ed0856) (w 0x15b439f8083009e 0xb5c337459f8a56 0x10ac55888d50e13 0x21c42ac85a3121a)) (q (w 0x167c56a89df1546 0x247435f86b90106 0x1c56481d103b2 0x2a4027857b0866) (w 0x11342458529090e 0x243ce856708c6 0x29dc09c856b0e7e 0x63457288cf09c6))))) (q (q (q (q (w 0x1cfc53b8a7f14ee 0x1cee42387da8b3f 0x162c4db47458f5e 0x167e39f8a770b3e) (w 0x167a39fc8470f85 0x2af4461459f8b12 0x744033818d14d6 0x11142b5477b83aa)) (q (w 0x1e7605a898c8efb 0x1f0e46282df10f9 0x1f0a3edc2b105c2 0x188437d47c390de) (w 0x2d401481d69037 0x230e2b081d690f3 0x1972462c4e10ad5 0x210c406490d8c42))) (q (q (w 0x24761ff8496901b 0x17024c6c50107b9 0xfd424649df8b46 0x19b412e85fa94ef) (w 0x10b41ee4a7f8cd2 0x107c1ee4ab18a06 0x2b5619e832e9593 0x2a343034ae58712)) (q (w 0x1c14156864a951b 0x2ba605c849695cf 0x1eba575c3410799 0x1ebe1ea80031532) (w 0x1aca196c33d0659 0x88a359c701068e 0x2740e94a9984b2 0x27464e8821a95db)))) (q (q (q (w 0x158a577c5030e09 0x1141ee4af189f2 0x2bce50a8598808b 0x75257ac4ad0b39) (w 0x20044184af7815e 0x15fc22085689063 0x19c012800a95f3 0x2bf6222848c95f7)) (q (w 0x22fc57fc08b10e1 0x15ac23185669603 0x164409381bc9607 0x1c4c4b186ce960b) (w 0x1662583c69512c7 0xd5c0a6496592ca 0x1afc2d64035806a 0xab4382414d8d7a))) (q (q (w 0x158c037844c9613 0x27941df4b0b8ace 0xdd433f49e58e42 0x184c1c44b0d8c1a) (w 0x19aa587c1930ad6 0x18843034b11861e 0x17ac3374b138dbe 0x144c4f9859c962b)) (q (w 0xb5c2e9866e962f 0xd541e186d11633 0x2c764af859c9637 0x2c7e04684a1037e) (w 0x2c861dc81730379 0x175429f89570da1 0x39c00d804c92af 0x2b6c16a404d81d6)))))))) (q (q (q (q (q (q (q (w 0x1bc033849295b7 0x2c9631e86149647 0x1ffa593c20303a9 0x12a432c47ff9062) (w 0x60c0e948318bae 0x1674517847c9653 0x2c7658e81bc9657 0x1672596c49f0cb1)) (q (w 0x217c3894b2f893a 0x2cce151828a9663 0x217a59ac57712c9 0x2146389885110a6) (w 0x1ee41ea485f8dea 0x2cde42786f68f73 0x210642d88410b2d 0x127c32c88090b75))) (q (q (w 0x20043f448098baa 0x216e3a188668fd3 0xf321bfc71306fe 0x7640e94b3986b6) (w 0x124c013848c9677 0x19643ff8596967b 0x2d0604080e6967f 0xc3c33782610799)) (q (w 0x24d43e686589687 0x2cf42044b45893e 0x127c32e4b47891a 0x1a8e19c86a29693) (w 0x16ea4bfc97f0e25 0x1f942884b4b8baa 0x1ecc1ea4b4d8ff6 0x1a9635287048f67)))) (q (q (q (w 0xf525a7c43f168d 0xa6c31947b78f6e 0x2d4e4aa86ca96a3 0x16ec2e082470bd1) (w 0x21064208712848f 0x16723a2c74507a9 0x65c2b54a319462 0x216e42d871296ab)) (q (w 0xdea5abc57b0e09 0xc2c111485b90b6 0x40c0e84b598622 0x2d761f3893496b7) (w 0x2d7e1c082a10515 0x19a25b0c1030015 0x2340df4b638bd6 0x23451981be96cb))) (q (q (w 0x268612a89a09467 0x1f0a19fc0fd067d 0x141435947c3877a 0x257638e895c8d67) (w 0x267a4adc72712b5 0xfdc523499f8dc2 0x263e391898e948f 0x2bd2556c0af1559)) (q (w 0x1b845294af58e46 0x2d163918b4494a7 0x2bca58bc589162d 0x162c5954af38e4e) (w 0x2c7e2c98b1e9657 0x202258ec58d1639 0x1c8c59f48098e46 0x28ce2c98a32967f))))) (q (q (q (q (w 0x265a4abc71f12ad 0x1cd400149978e42 0x1cde39b80028e6b 0xa396c72d0005) (w 0x1cc4001472f8e5e 0x1cc63b3821a8007 0x86a3b3c76b0435 0x1e4c19d421b8ede)) (q (w 0xf563d883d48677 0x117a20dc7c10835 0x1f8427b445f8f96 0x1dae42586e889ef) (w 0x1c4a374c84d0dd1 0x218c389476f90ce 0xcee429833a8e27 0x106a27bc85309ed))) (q (q (w 0x20bc22f441b9086 0x1d66400875888bf 0x1d523a7c7ad0e9d 0x1eb43ad47558f5a) (w 0x1e4e42387ba8eb7 0x1dda3b9c8470ee5 0x21243964777908e 0x1da642487688e5b)) (q (w 0x20121eac84907a9 0x20f439747ad907a 0x1d9e41e87668e5f 0x1f623d8c83d0f65) (w 0x20a400147b39052 0x1eee3fa87c68007 0x1eda39ac7f50e69 0x1e7c3a447b78fea)))) (q (q (q (w 0x1d4e3cf87528e93 0x1e523c8c79f0f21 0x1e7c39b47958f3e 0x1e7e12b899c8e6f) (w 0x294a3e0c46b12f1 0x79c58f47c7876e 0x176c2ee89d08f97 0x240838a948fb3)) (q (w 0x1fd64b087a08fc3 0x1972400c7ab0781 0xc3c111480592fe 0x10f45a343098612) (w 0x20be3208a7e9053 0x6fa41ec6430445 0x211e24188438ec2 0x19a433782a90c99))) (q (q (w 0x4ac09487369093 0x18c0db484b8382 0xa3a031c17f03a6 0xe241c6884d80d2) (w 0x2534368485383a6 0xb5c2e988638786 0x1f7a433c66d0cd2 0x210c23f49798e6e)) (q (w 0x2012421c08d0946 0x18421c48058c42 0x21943b181bc80c3 0x2241f58480933b) (w 0x2c7e3d583be94a7 0x2d9e1ae83630445 0x18525b4c7f5077d 0xa8c3274b6b8c3e)))))) (q (q (q (q (q (w 0x18545b7c61d16db 0x2dce04e800a96e3 0x1edc40a4b758142 0x205e39b881696ef) (w 0x20925bccb1f0fd5 0x1792412c6310f6e 0x15a25bdc7691026 0x2840ea4b7d888a)) (q (w 0x2e0659e800a96ff 0x7525c1c04b02cd 0xe741114b859556 0x2e2618682a5170f) (w 0x18ae316862b13a1 0x189c5c5c62913a1 0x2e3e3108658971b 0x15a25c8c6ab15cd))) (q (q (w 0x2e562198b9382da 0x2dc25cbc6ab0e09 0x20b432f4b71888a 0x4c1f94b998786) (w 0x2e7604b87ae9737 0x1792420c49f1081 0x1ce441345e5849a 0x2bbe2808aee904f)) (q (w 0x7e41df4b9f8d5e 0x18c641186309743 0x2e8e210841d0cd1 0x2e9633684270cd5) (w 0x2e6e23f8b9b08f9 0x18525d3c3130cdd 0x1a8c3684ba98b52 0x114c23e46a38d96)))) (q (q (q (w 0x8ac2e04bab88b2 0x16c0088736975b 0x13525d7c48108fa 0x2ec6287851301e6) (w 0x3cc26a8baf0fbd 0x11325d9c50f0a26 0x9441114bb588ca 0x1b2c2f286ce976f)) (q (w 0xe7c18682228bcb 0x1ec43f885789773 0x19e407c84d28fe3 0x110430a4bbb8cf6) (w 0x16c21d4bbd8c72 0x2d425dfc48108fa 0x175432c865f08ba 0x1174229860696a3))) (q (q (w 0x1be44d585989783 0xefc4df85989787 0x8de1288236978b 0x65c5e3c44b0ad1) (w 0xe241cc828e9793 0x2f36038844c9797 0x8aa5a6cb4d0b31 0x10ac4d347738ee6)) (q (w 0x1dcc3984bcf884a 0x2f4612982228ee7 0x139a5e9c7a10785 0x26ea5eac569020e) (w 0x1b1c37c4bd78fea 0x1f8608487e097b3 0x6ce0b481b302d5 0x2f6e1eb85ed1091))))) (q (q (q (q (w 0x15a25eec4330ad1 0x240838bdf889a 0x25825f0cb0b09ce 0x3ec08e4be38dca) (w 0x88a07dc16902d6 0x2f341c44be58732 0x2f925e6c1930ad2 0x15f41ee4be5872a)) (q (w 0xc4c1e64be78b02 0x18742378b6c97d3 0x1cfc5044b6d8c2a 0x1d044324beb977e) (w 0x179e5bb85e68e83 0x15925bbc6f30c0d 0x26ac37d45178a2e 0x2fbe2bb859b17db))) (q (q (w 0x15a426484331519 0x4241974a8d8ace 0x1344094851497e3 0x2fd631c861497e7) (w 0xf725fbc5f107b9 0xf722a1c5470a86 0xf322a3c54f0a9a 0x11a449b4bf986ca)) (q (w 0x2f542b149378a02 0x2fee1b3822297ab 0x52606581490381 0x2eea0c2c1850acd) (w 0x91c1f3847716ee 0x1cdc27687b896ef 0x2c962208b2497fb 0x25c5ffc7370f91)))) (q (q (q (w 0x2fcc2408bbf0126 0x20e433c4c0187ce 0x17dc1114c0390c2 0x301e24c866e980b) (w 0x158a604c6bb0b55 0x2e1a605c46f08ca 0x26f440f4c0d8742 0x304623483dc981f)) (q (w 0x2e3a5c9c56d1725 0x2ffc21d4b8f893e 0x2a40ff81d297ff 0x305605481d29827) (w 0x305e246841f168d 0x2f5260cc4f912ed 0x10fc1ee4c1b887a 0xbc43b48788983b))) (q (q (w 0x29404f800a85e3 0x141427e89768f13 0x2e465c883dc983f 0xf7260dc3db1835) (w 0x59a5cbc9ed172e 0x3086204802b0042 0x166c611c7ff0cb9 0x309e5f38568984b)) (q (w 0x1444287801707e1 0x2f3c57785509853 0x140460c4c2b8c6e 0x2fd621f8bf49833) (w 0x1662616c695140d 0xf543de495592aa 0x2ee61838bb88f7b 0x1ce2617c3a31389))))))) (q (q (q (q (q (q (w 0x1252618c2e705da 0x118c4c64c338f12 0x13940ca856a986b 0x30e62328668986f) (w 0x21220e2c4b10389 0x30ee1ee84b50be2 0x2d3a53bc4b514ed 0x2bbc1ee4b4f87ae)) (q (w 0x19ba5e7c637179e 0xf6c2a84c3d84b2 0x10ac2a84c3f87ae 0x30e661c88489883) (w 0xe22621c5ef1621 0xe0c2b34c458656 0x311e35384db0d22 0x1672624c7b71075))) (q (q (w 0x313632c8c4b8ffe 0x2122627c5310b39 0x10f42dd8c518ba6 0x314e24a849307be) (w 0x125a62ac3df150d 0x13742b34c578806 0x316e13a860c98b3 0x167262ec4e50309)) (q (w 0x19043574b5396a6 0xd3439c4c5f87b6 0x1b4432b83c298c3 0x26f44a587a10b3a) (w 0x318e432886112c2 0x2bd43ffc7ff0cbd 0xe841114c65895a 0x197a633c39d1686)))) (q (q (q (w 0x111c0054c698baa 0x31b63a1837c98d7 0x19a2637c3210e51 0x1b5e32087050dae) (w 0x31c62bb8bed0b31 0x2bd2639c38b0445 0x88a611c4ad1846 0x2d72183c30d060e)) (q (w 0x7cc5e14c758866 0x2c8c44e4c778aee 0x1cf639e8a06913b 0x1b42503c70b0d2a) (w 0xd5e38585e306ae 0x1c2c25485e10cbd 0x31ee22288d298f3 0xb4c45f4c7d8dbe))) (q (q (w 0x2ede19e8bb698ff 0x226c640c57711b5 0x321627088d69907 0xa6422d84f3066d) (w 0xa660d281a30492 0x1b8419bc1931191 0x13ce1aa88d888b7 0x226a643c137110d)) (q (w 0xa141c44c8983e6 0x32360c1889a9917 0x321a647c0290015 0x321e46c89f10a7e) (w 0x3232648c53f11b1 0x178c3154c938aee 0xa241c445e38bc2 0x221c29988ce992b))))) (q (q (q (q (w 0x206a64bc1310272 0xd545e2481b8dbe 0xe4c1114bc58a7e 0x5e439b4c99872e) (w 0xd341df4c9b82ee 0xb6416e8730993b 0x1b844d289ba993f 0x328614288be934b)) (q (w 0x86a651c34b077d 0x15aa652c2d905ba 0x13244578ca78326 0x25842878991076a) (w 0x285c4574ca98fc6 0x2352655c991076a 0x32b655b8305093e 0x5b4657c33d0711))) (q (q (w 0x232c65581e5037e 0xbe418189810446 0x128c24188d50faa 0x9446568871011a) (w 0x285c45782d5156e 0x27c255bc28515ba 0x21c2656c8d70d6a 0x1adc46c4cb18942)) (q (w 0x32d635b88d09967 0x8de01282c7046d 0xb32163c4650921 0xc141684cb78b8e) (w 0x32ee05588be9973 0xb4a65ec21502c1 0x2dc0054cbf8cce 0x63409881d69983)))) (q (q (q (w 0x171e2e38cbe9987 0xb5265fc0b1092d 0x8ec16a4cc58b9e 0xb416a4cc795b6) (w 0x332e17788709993 0x41e2b481070ac5 0xb4a283c1270a0d 0x13e42b34ccd860a)) (q (w 0x2e424a4ccf8a02 0x20c219848299a3 0x144c08f8cab1952 0x32a6516852b07ce) (w 0x107c669c02b0811 0x233450f8cd11956 0xed44578953077a 0x7642b6859899ab))) (q (q (w 0x47c26481d10ace 0x32a4289850f0fee 0xed445781930a56 0x1202654c3e71322) (w 0x75c04180a71962 0x30fc55b8bcc99af 0x120c35a868d0106 0x41421984e708fa)) (q (w 0x11d466785670ad2 0x21c255bc19319ae 0x7ec5e6c1d3014e 0x2adc2b6859903b2) (w 0x1f9c3f187d10fee 0x1c3c385852b1952 0x26440c989530e22 0x142c2d883b5115e)))))) (q (q (q (q (q (w 0x10946694ab787ce 0x287c66a8cab12f6 0xef42858ab7119a 0x22bc4c88193199e) (w 0x85a55bc5b1076a 0x7442a280a7035e 0x1484581856703ae 0x88a654c1930a32)) (q (w 0xe5416482c504ca 0x161c08483890732 0x11fc21985690ad6 0x57c2ce87f7145a) (w 0x1284215842d03fa 0x14ac2a88c3f0aaa 0x7640418193199e 0x2cc4da80a710e2))) (q (q (w 0x64c0eb81d1136e 0x15ac142844c82bf 0x4141c48b031957 0x2b405989b50206) (w 0x1552669c1930172 0x57c66981d302ae 0x233c55b88d10d6e 0xef40c98ccf1952)) (q (w 0xecc4c887110e16 0x55e1da88af12a6 0x1b020afc3950445 0x88a55bc5ab0d22) (w 0x19ac46a4ca985fe 0x3356517847e99a7 0x15562aa83d90aad 0x2f5a2abcc490d45)))) (q (q (q (w 0x323c5574bd78dc2 0x1dec4db8193031a 0x1e744e7477b917e 0x226c45788871826) (w 0x7640fa81e903f2 0x323e4e78c129893 0xc3466bc3610799 0x221a66dcc0d19b3)) (q (w 0x323c4578cdb03c6 0x323e62488cb03b2 0x2a40e98a4f03a9 0x77c44388af149f) (w 0x764647889b03de 0x77c606889a991f 0x76466c879d115e 0x31266478c491196))) (q (q (w 0x22bc44d81831825 0x312444381e303de 0x12542318ac89827 0x1afc4f84ac98926) (w 0x2ae2647c6b71893 0x218a66dc53f0a66 0x16fa431c2e10baa 0x1324b4c6d112d2)) (q (w 0x1360758263085e 0x33760158527027d 0x111446483b70ef5 0x337424b806f0326) (w 0x404649845b12ca 0x1c6423a81d503a6 0x8ea027c6eb009e 0x252c4ae477b84ae))))) (q (q (q (q (w 0x165c59f87fb0dda 0x1bb62ea870d0e46 0x1c365d485a916dd 0xb3259fc2070799) (w 0xe346394b6f8462 0x31ce152866c9753 0x22fc4db80a71961 0x21c405488cc99bf)) (q (w 0x1fa670c4ad093e 0x235a03fc1b70556 0x128c4384ce38d76 0xfdc1ee4ce591aa) (w 0x185a674c9d719cf 0x19c0054ceb93aa 0x33be0f9889899db 0x123e20080a5091d))) (q (q (w 0x33c620080a50929 0x206a679c9ed0acd 0x1232512c4ad144a 0x1d9c3e24cf5896a) (w 0x199415182d099ef 0xbe451d4cf98c9a 0x1e1415e4cfb843a 0x2434138898699fb)) (q (w 0x33b60118cec930f 0x159a67fc4610981 0x75a680c3dd0a02 0xeba681c139031a) (w 0x13ec6084d05867a 0xa42608c56b0ad2 0x2abc663823b043a 0x342631486f69a0f)))) (q (q (q (w 0x2b92514c1391451 0x2c0c6804d0b8506 0x343620e8c109a03 0x124c1ff8071198d) (w 0x4ec0ea4d0f892a 0x344e0f889ba9a23 0x34561c4838b065d 0x2cce30e8b330c29)) (q (w 0x124a68bc13903a1 0x74a686c4971a1a 0x111430e4d198322 0x8a41138a9a9a37) (w 0x347e13888d29a3b 0xfba690c2e310e5 0x20dc33e43ef8f7a 0xaee3c282ba8cfb))) (q (q (w 0xf723dec2ad0c9d 0x4140eb4d2393ae 0x160c2b44d25831a 0x13ec2b44d278306) (w 0x139a694cb5509ce 0xfe44634d2b89f6 0xf7426d8cf2918f 0x1a5429f873c9a5b)) (q (w 0x34be05a8a508e7b 0x1022698c5a30c11 0x107c2044d338842 0x1cc03a8a9a8813) (w 0x1d62f8866880e7 0x34d630b84650c39 0x34de047809910d9 0x34dc459808b10ed))))))))) (q (q (q (q (q (q (q (q (w 0x34e6251865e9a6f 0x313269dc9531195 0x22ba626c723093e 0x2643b24d3d8776) (w 0x127c66a859c9a7f 0x7a44574cd58e46 0x22826a1c8cb1a83 0x351646f88b302e6)) (q (w 0x239c45c81731151 0x35262bb85989a8f 0x22fa6a5c63b0c2d 0x127c23f4d4d9a7a) (w 0x2cb63918b2c9a9f 0x1ef669a87bd0c2d 0x22c2497c92f0edd 0x1de26a8c8ef0132))) (q (q (w 0x26d213bc2770e6a 0xac40e881d3026a 0x4d405981d48ef3 0x1de63bc89e11aa7) (w 0x22fa4f0c18d1419 0x2352501ca03076e 0x29244694d558cda 0xb4457d82cc9aaf)) (q (w 0x35661dc88c895f7 0x356e6ac8a0d115d 0x356c56c80b31369 0x356e6ac88af0562) (w 0xd6c6ad82a115f5 0x280c6ac88af040a 0xd6c6ad818d13fe 0x356445782051406)))) (q (q (q (w 0x22ba1e2c3c513fe 0xed44574a039ab2 0x88a6aec8cb1ab7 0xf146ae4d5f84f6) (w 0x358e1e288ca9ac3 0x1b3a6b2c0ad1579 0x94c166495592aa 0x80c5bf4d6784b2)) (q (w 0x18fe31f86169ad3 0xb5c5b74d6b84fa 0x234413085d09adb 0xb241f385af0446) (w 0xe24467828504f6 0x15ac61b810909c6 0x120423f83df0866 0x35be1a080830e22))) (q (q (w 0xe244f8827b17f5 0x15b42b3810909c6 0x28b43fb859b0b3a 0x337c4da83411ade) (w 0x75c0ec80b3143e 0xf14388870b03a2 0x23244a983b31ac2 0x2a621e2cd630762)) (q (w 0xa0c168834115b2 0x254c46489b50016 0x35841e281350262 0xf166b183b30762) (w 0x254e12c82530595 0x358c1d883371ac1 0x12b44824a1f878a 0xb8c6114a998942))))) (q (q (q (q (w 0x220a6b1c7110e16 0x255a6b7c8ab0a7e 0x12845184d718946 0x255a518c7110e16) (w 0x35ce0fb8957895a 0x28926bac9911195 0x234c46d88711926 0x8ea649c70b11aa)) (q (w 0x254c16a8d778d7e 0x4e409d800b00da 0xedc45f81d503a6 0x35e631b866a92a7) (w 0x254c0598a291369 0xb424a9c3b7117e 0x94c6bb4d7b8166 0x35d41e58d7b059a))) (q (q (w 0x35de1db88bf12a6 0x234a39ec5770e79 0x19ac6bc861f1a62 0x20644a586d10ba6) (w 0x1c3c38587f70ff6 0x23343cf8cd09a63 0x337c250866f05a6 0x236a3cfc8bf0932)) (q (w 0x1e7c2ce8d310e7a 0x2a8c468895711aa 0x14fc6bb82670d7e 0xf2c103889b10e2) (w 0x23644a981d90402 0x1c4438583b7110e 0x35d42858a1f0692 0x94c11d43cb8d72)))) (q (q (q (w 0x1cf616882cd0166 0x23223cfc17d1a2d 0x62c68b43cb8796 0x287c35c836a92a7) (w 0x255e12982d286d7 0x75a607cc0f0c19 0x34c609d8d178166 0x2c2718a611a05)) (q (w 0xa1414181931a62 0x35de54081d694c3 0x2556388870b12a9 0x7421b5c3c706d5) (w 0xf2c1b5813b0326 0xd0419783889af7 0x63c0e980690d7a 0xdac4a98d7b0016))) (q (q (w 0x1a4446b436b8796 0x254e1f388cc8797 0x35ee1f386bb11a1 0x2026bec3e711a1) (w 0x11b607080e908da 0xf2a6bfc1931a99 0x15b43598613140e 0x2b2c2b5838910a6)) (q (w 0x2d9c08288d90a6a 0xe3409f8b6111b6 0x74c54580230722 0xd2469d8d7f03a2) (w 0x221c6a6836b119e 0x1a468a43cb943e 0x2d32503cd3b0016 0x23126c0c7110e16)))))) (q (q (q (q (q (w 0x1a345aa4d8380d6 0x1a40358a070712 0x7440e980230012 0x1df44294a079a9a) (w 0x2c5b080bf020a 0x2ea41e6830d140e 0x34ec0e881d30046 0x21c21e5c3cb1a9a)) (q (w 0x35fc1e54853811e 0xf2c6a988868797 0x221c6b089f8940f 0x35741e582b106e2) (w 0x2842503ca071ac3 0x1ed416840ad815a 0x284c1e581cd0262 0x2b61b883cb015a))) (q (q (w 0x3f4111825b02c1 0x4c41528389067a 0xf2c15882c5136a 0xe2219eca13078a) (w 0x2c14182d5176e 0xcf40e6813115b2 0xf2c5098887015a 0x74a056cd61140e)) (q (w 0x7360c983cb1aca 0x2ada19ec2850c39 0x16bc2e843c58d76 0x359c1114a078d76) (w 0xe2c5e883cc9423 0x7340c581d2976f 0x35860828a5e97a3 0xe241428d7f83a2)))) (q (q (q (w 0x7340c58d858012 0x2f461e58bd10172 0x235a6bfc0091afd 0x2d6c5e84d878b46) (w 0xb320e6c1cd0316 0xf325dbc38d176e 0xcac46b4bd186c6 0x1a742f187fe9b13)) (q (w 0x12b463b8c23131e 0xe2c6ae4c7783d6 0x178c6694d8b839a 0x252c37d86d10c3e) (w 0x1a7c3fc87fb13ea 0x15dc4aa85990d3a 0x1c44387870b0a7e 0xb341428a5892ab))) (q (q (w 0x76c4aa88d899a7 0x2ea444d8bd104c2 0x35740568349071e 0xac41b889f9039a) (w 0x2b60e68d5d0796 0x2b44aac39111b5 0x362c50081cd1aba 0x2b60e68d5d0796)) (q (w 0xb2a0e6c1cd115e 0xb2e17e822f0146 0xf2e011802905a5 0x27e617f82f90445) (w 0x15a26c5c7170ded 0xe26c6c44b030e 0x1312007c419001e 0x91a01cc4c307ae))))) (q (q (q (q (w 0x127c2cd44c387ce 0xb4c0348290898b 0x94c10e8d671b1f 0x175432d4d9184b2) (w 0xccc07883229b27 0x365e1a3897c9b2b 0x25826ccc5eb0cd5 0x19843824d9b8dc6)) (q (w 0x367e25c82109b3b 0x159a6d0c4bd07b9 0x9c43044da38312 0x369e225800a9b4b) (w 0x124a6d4c6e10e25 0x2ac2494dab888a 0xf342f5836c9b5b 0x1c7c4994daf8cd6))) (q (q (w 0x25c43894db18e32 0x5924b8c6e30b46 0x336c4434db3943e 0x236429a88869b6b) (w 0x245429f888c9b6f 0x14cc47f488d9b6e 0x1a416648ff9116 0x321c53a804a9b73)) (q (w 0xd141a38db302d6 0x354c50f852b0446 0xf3417d82f50602 0xdc445f8d75040a) (w 0x22bc6da8a1f076e 0x2c468743b98772 0x268e14389a294eb 0xb4a687cdb905a5)))) (q (q (q (w 0x27126d9c25d04ae 0x2716557822f15b2 0x159a6dac5f314b1 0xf842f34db98ada) (w 0x235424f88cc8bcf 0x36f603280809b77 0x226a6dfc2670c31 0x5dc68e4dc182e6)) (q (w 0x371604c88cc9b87 0x23326e3c5831135 0xaa43e0485390a6 0x2b60568d588553) (w 0x3a3e0c20f19b1 0x1a9c5ab400f848a 0x2d5e38d89ba848b 0x1d2486c7171219))) (q (q (w 0x1c546164cd9896a 0x206e38b881a985b 0x280a6acc1351ad1 0x164c5b24d659aca) (w 0x2fce2c88bf296cb 0x328a64ec7151939 0x162c6264ca38762 0x131639184c4989b)) (q (w 0x2e826b4c6e71b49 0x1c8c5c74ba18e4e 0x26961d889a4971f 0x2b2253ac00514e9) (w 0x6346bf4ac98a02 0x369610e8db49aff 0x25ca2f3c3e70bcd 0x1c5458349738e3a))))))) (q (q (q (q (q (q (w 0x20a61eb8828960f 0x210a420c7231081 0x1b845f748438b26 0x2f1638f8bc497df) (w 0x311a611c7231845 0xecc4ba4c478af6 0xec61d88bd692eb 0x141a512c7231449)) (q (w 0x1c7c5a945078b22 0x16462c8884a96a7 0x2c32425c3b310c5 0x1c8443348638dca) (w 0x2c363908b7890cf 0x2a3258dc7211635 0x164c6004a8d8dc6 0x30400280c296f3))) (q (q (w 0x4f400381408183 0x4f639188308187 0x13120a0c58b1a9d 0x1c6c4d244c58b16) (w 0x26962c58cd49063 0x342a5ebc9371591 0x1b745834c018012 0x21062c58840960f)) (q (w 0x2f125f7c71917dd 0x1c6c1d84bc583f2 0x212e392884a8763 0x2d424c3c717130d) (w 0x1b9c4a14b518e3a 0x1284047848099ab 0x16b2685c58907ce 0x6626a7c5cd0d16)))) (q (q (q (w 0x15aa6dac005000e 0x338c4684dc9831a 0x13242198dc89b97 0x12043e787e50a1e) (w 0x235c35d88d107ce 0x372655187110772 0x1c4438581d90b39 0xbec6064dcd8772)) (q (w 0x221c44d8a1f079a 0x1c2c2ce81f703e6 0x35d46e683b90e22 0xedc45f80a710e2) (w 0x1fdc6e7c3711406 0x7bc594889a9ba3 0x21c46068c889ba7 0x287c1e6830105f6))) (q (q (w 0x37442ce8dd3110e 0x1c4438587f71b9a 0xedc45f8d750772 0x1de26e8c3711406) (w 0x22fc501877993c2 0x23326e9c371076e 0x13c468861518ea 0x234c35b89d5151e)) (q (w 0x236c63b862111b2 0x1c2c606839f1136 0x88c1988a030e1e 0x308c30f82f505f6) (w 0xee416b888703ee 0x235418088710e22 0x35d41db88bf0606 0x37445168dd306e2))))) (q (q (q (q (w 0x31d601481d4809f 0x255c63bcad90445 0x35d402783cd0682 0x13e1b883b7117e) (w 0xe4382843113d9 0x1a4c34a8b1111b6 0x17443678dc90c1e 0x2dbc6c888d90aaa)) (q (w 0x9841b1825304be 0x11fc6ba83b90e16 0x234450f834907be 0x280c1b588cf07ce) (w 0x28b4388848106e2 0x97e1db88bf1ba2 0x23545f786211aad 0xe8c44d8daf11b6))) (q (q (w 0x97c1118c0d055a 0x233c0fb83e711a2 0x287c1b58341110e 0x359405c8d75079a) (w 0x22fc05388710902 0x1c44041847f0866 0xedc4db8dd1145a 0x1fec4a583711406)) (q (w 0x2a6a12fc04f1b9e 0xcc1278055053a 0xcc40fb80cb0192 0x88c443865d0cbe) (w 0xbd417d8dd311aa 0x291412f82d70606 0x21c440187fd0e9e 0x29c6e7847f01da)))) (q (q (q (w 0x13c04189b71aca 0x280c6ba87110e16 0x28b41db88bf06e2 0x32d446c40339ba2) (w 0x93e2228aae809f 0x1c4404483e90901 0x2c5c0418a6c8113 0x235212fc70b1462)) (q (w 0x86c31783c91016 0x6941b9867b0d32 0x282403b845f0c3e 0x235c46c84cb006a) (w 0x1aec2d28b030d6e 0x76442e870f0bfe 0x81c4388205110e 0x1d543fe82011136))) (q (q (w 0xcc6e688030eb6 0x23441b88a031aea 0x37443f18511100e 0x297c6dc83b90e22) (w 0x75c3948735023e 0x20c043847b1a4a 0x3744516808908ea 0xf9c1f080ed0012)) (q (w 0x81c438818d04be 0x280c01981d91aea 0x236214ec3b906e2 0x13dc35b8dc90d2e) (w 0x221c1dc85710222 0x1fe4100889b040a 0x280c6ba80331b9a 0x28b4388847f06e2)))))) (q (q (q (q (q (w 0x51c0d3436b9ba2 0x28242298457018e 0x81444381d90e52 0x80444d820710e2) (w 0x3734401875b0e9e 0xdc46ba8a030066 0x3744516871108fe 0x41c2b681a0834f)) (q (w 0x17c02a80c7028e 0x2954288836b034e 0x234414e847f0866 0x63412f83e107ce) (w 0x1f8c1dc871101da 0x226c102888703b2 0x200c3ad874f0402 0x81c43880891b9a))) (q (q (w 0xdc45018d750066 0x236202acdd1145a 0xcc435b807306ae 0xc0c50080cd11aa) (w 0xbc169803105ae 0x23440c8800b046a 0x48c1ef83e703ae 0x1c44288850f023e)) (q (w 0x221c0ec87e30772 0x1d3c100889b040a 0x37343fd894b1006 0xcc10388710112) (w 0x35946e88a2d1aea 0x280c1db88bf00aa 0xf24169403186e2 0xedc45f823500e7)))) (q (q (q (w 0x31e1b88d750066 0x2efc5d584570349 0x80444d81d90bfe 0xcc6e688030eb6) (w 0x11f41b88d751406 0x37445168baf0f92 0x4440d140cd8e22 0x234c21a8a090ae2)) (q (w 0x11f40438729019a 0x23441f38a31162e 0x5b40c8800b018e 0x7641dc87110e16) (w 0x80444d8205110e 0x2246e688030eb6 0x35d4019820710e2 0x35946e88a2d1406))) (q (q (w 0xedc45f837100aa 0x4fc06388d0819b 0x33412f81d707ce 0x142c10281d90772) (w 0x35d4019820710e2 0xedc45f80551aca 0x235a066c3711406 0x134428981119af6)) (q (w 0x1c4401880cd0246 0x221c6e887e30772 0x35d45018033040a 0x168c5d6403186e2) (w 0x2c06388d10bbe 0x2ecc5df825f0322 0x2ebc39687c90eea 0x2c5c20d80870246))))) (q (q (q (q (w 0xf4401b83e11462 0x1546b28031079e 0xee4388870b0112 0x1f8c51683b7117e) (w 0x221c0ec8dd1127a 0x1fec1038871040a 0x35d450180331b9a 0x11ac260403186e2)) (q (w 0x2354181866f0cd6 0xf8c20d85d30bae 0x233a02ac40b08ea 0x33601880c78d7e) (w 0x221c01b805511a2 0x37343fd8871040a 0x35d45018033040e 0xedc45f83b906e2))) (q (q (w 0x5d4086819e806f 0x23442ea8ab880ab 0xc0c46a865f019a 0xedc45f870b05ae) (w 0xcc6e687fd148a 0x3361b880311aea 0x2a6a086cdb30445 0x1dc23f8055010e)) (q (w 0xba410d87b708aa 0x294c69c8c4d0d2e 0xd5c2ea895d069e 0x1afc46c88d11ae2) (w 0x1c443858a8f1546 0x7646e88a2d0772 0x81c4388205110e 0x200c3ad82011136)))) (q (q (q (w 0x1fec4a587fd148a 0x35d450180331b9a 0xdc01888cf06e2 0x11a44f583ac806f) (w 0x2e94336821f07b6 0x15651d8cfb1016 0x2a3413381c705a1 0x18dc46985a30c12)) (q (w 0x187c5f788db0e06 0x2a8c35f88d100aa 0x1c4438786bd151e 0x7646e8885d1032) (w 0xcc100889b040e 0xc446780cd08ea 0x23541b88a031aea 0xc61db88bf006e))) (q (q (w 0x16f201bc5d511a9 0x31a446a40558b46 0x1de38582d70606 0x27146498cf91475) (w 0x2ba424a8445087a 0xee4016822f10f2 0x1dc169820703b2 0x1ff452288d911a2)) (q (w 0x23346ba80331b9a 0xedc01889b7117e 0x3432043c3711406 0x278c68380cd888a) (w 0x1aec55680870247 0xcc10286bd0d6a 0xdc450189b71aea 0xedc45f8031119a)))))))) (q (q (q (q (q (q (q (w 0x2b3c681800a828f 0xe7c111822f1406 0x1b0456c8c2d11b6 0x37343fc89f511b2) (w 0x51c46b8d750066 0xdc450189b705a6 0xedc45f8031119a 0x111453188d282eb)) (q (w 0x48c0168ae90866 0x99c0ba86b9155a 0x206438782d305a2 0x35d401982051ba2) (w 0x23341b88a03136e 0x235c1db88bf0062 0x324a091c8d1028e 0x8ec30b8879138a))) (q (q (w 0x81c0ec83b90586 0x197430f82fb136e 0x1c2c16b830311aa 0x81401888cd155a) (w 0x234403b88d90d72 0xcc6e687fd148a 0x280c6ba83b7117e 0x290c557417586e2)) (q (w 0x1ae430f8aad02ea 0x1dc46a88d90cba 0x16b409182d70606 0x2914102870b11a2) (w 0x35d40198dcd0ffa 0x23341b88a03136e 0x51c1db88bf0062 0x19742e58b6a80ef)))) (q (q (q (w 0xc0c22288d5092e 0x1c2c1698aaf05ae 0x26dc6e687fd148a 0x233455683b7117e) (w 0x35d401982050062 0xdc450180770d7e 0x189431189d08247 0x88c63c865d0662)) (q (w 0xb5c18182f511aa 0x8c43fe8a450e16 0x173c574844511a6 0x21c41028887006a) (w 0x1d5435b88d9040e 0x14442658dcd1006 0x8d44f181d7023e 0x22fc01981d91aea))) (q (q (w 0x23341db89b70246 0x1f8c1b88a030062 0x235c1dc87111ba2 0x1dc35f88cf028e) (w 0x51c4e482d0828f 0x48c2e78ae9088a 0x81403b86bf155a 0x280c4db8d750066)) (q (w 0x22fc01888cd06e2 0x2ab40054077876e 0x48e50186bf046a 0xa44016844515d1) (w 0x2ab20a3ca030016 0x27540ba419f959e 0x48c0a3808705a2 0x67c00588bf15b2))))) (q (q (q (q (w 0x814466857711b6 0xcc100889b0ee2 0xedc01889b71aea 0xdc450180770ada) (w 0xcc01889b700e6 0x280c1db88bf1aea 0x12b446a403186e2 0xb4c180830310e2)) (q (w 0xc041818ce48067 0x22fc0198d7480e7 0xce0188371076e 0x32c203bc49f0061) (w 0x36cc1118aeb040e 0x19b433782d10546 0x35d4039807711aa 0xdc450183b7117e))) (q (q (w 0x1dea039c0310932 0x21c203bc02d0b92 0x48e1038087895a 0xf34575825318ed) (w 0x35d433788d50246 0xedc45f849500ee 0x1cc46680310932 0x51e01983711406)) (q (w 0x48c0ea889d03a5 0xb40a3830311aa 0xcc03988cd092a 0x22fc1b88a031aea) (w 0x337c0188499076e 0xedc1b88a030062 0x1c3c3858c708063 0x128444040338e22)))) (q (q (q (w 0x128445040739216 0xa8c148414790d6 0x67e308807102eb 0x5d20d0c93d0b7d) (w 0x6820bac2cd1a1e 0x36c33641a18ba6 0x1fe44fa881a8347 0x69e038872a834b)) (q (w 0xa2a0e3c17f03a5 0x94e30b861500e2 0x2aaa12fc0b5118d 0x34d4327429d816e) (w 0x112439542c38c2e 0x147424642e9800a 0x1a7434f8b8a869f 0x1be437d83e3086a))) (q (q (w 0x28b44fa848108fe 0x12842cd87f70ff2 0x1c44387870b0aee 0x166c30f8bec86af) (w 0xb321b5c4a10cd6 0x32ac168437384fa 0x84425d80db0972 0x280c08281010012)) (q (w 0x2d4c3498ab6875b 0x174c2f788d913e2 0xe241428a591b4a 0x4cc1c683911752) (w 0xc0c3888499075a 0x76408281030202 0x27c401943ad9406 0xe445d488db0be6)))))) (q (q (q (q (q (w 0x324401943b78266 0xe445d488db0be6 0x187c1db88870067 0x226c1d6866f0cda) (w 0xe3c50181d90606 0x231419743ad9406 0x2bec035838b0712 0x2c0a1828305a2)) (q (w 0xc0c1e583ad1406 0xdaa1d6c8af015a 0x28e468788cd04ae 0xdae388870f0e16) (w 0x235c2d584df0d21 0x30b41428381038a 0x36cc46c82cd017a 0x19b462185f304ae))) (q (q (w 0x1bec349861f0cd6 0x2c387870b0df2 0x82c44d857706d6 0x21c45d4839111b6) (w 0x2b40ec8a03041e 0xf721dbc303115e 0x59c07f81151816 0x19bc33682630bea)) (q (w 0x16642cd852b0932 0x2c1db8857137a 0xdac1d687110e16 0x236c105889b0aee) (w 0x21c450f8ba90722 0x2b40ec8a03041e 0x23421b5c303115e 0x234c46688d906ae)))) (q (q (q (w 0x20c05b85f30bde 0xb341698cd3050a 0x236c11f836b045e 0xe44438889b1752) (w 0xc0c107820b071a 0x22bc50180ad03b2 0x2b41c78210847f 0x28c4578a03047e)) (q (w 0x2ea4181822f05a6 0x11c404043579406 0xeb605580e486d7 0x36ca1dbc38f1405) (w 0xcc5d4861f0346 0x2b40ec83030422 0x226c11f88871406 0xe4452c4033915e))) (q (q (w 0x280c13d83030066 0x2962019ca03071e 0xe445d4838d04ae 0xc0c01982cd1406) (w 0x19bc12b8ba88067 0x22bc05680db0347 0xcc14282d1059a 0xe221dcc3031406)) (q (w 0xb3403388e11a9e 0xcc142830305a2 0x367c0d143cf9406 0xedc1dc83cf017a) (w 0xcc14282cd05a2 0xc0c501823f06ae 0xce6a688af015a 0x1ac2056c9830195))))) (q (q (q (q (w 0x336c61141a389fa 0x8fe1058871110e 0x125a1abc68d11ad 0x23621dcc0b7156a) (w 0xfa646b83cf8d2a 0x2dc62b441b8dea 0x21c42568c248893 0x1c4438582d70602)) (q (w 0x117e0ca8c4488af 0x8bc2d684718016 0x88c16689a316de 0x7341c6838b0792) (w 0x280c14286171aba 0x187c31088d31a9a 0x11ee6ae803311aa 0x15dc37d89ab0989))) (q (q (w 0x1c3c385838f1136 0x11ec46a81cd03b2 0x23345018d5d0066 0x35741e481cc88fb) (w 0x117c2d644df9406 0xb0c111800b16de 0xb441c6838b016e 0x1bac23e84df1472)) (q (w 0x35740198a031a9a 0xb4405b847088bf 0x11c66a68a031472 0x280a23ecd8711a5) (w 0x10cc2b544df832a 0x280c2b68aca89ef 0x206427b8b128b7f 0x4242df881b109e)))) (q (q (q (w 0x11c423e84df0712 0x117c469803311aa 0x28e416880b70016 0xe2c1118b6f11a2) (w 0x35345018d5d071a 0x764388823e88e3 0xb5c23d803311aa 0x280c0e68d4d0602)) (q (w 0x15dc22b423f9aba 0x11ec01988d503b2 0x35346ae8a03039a 0x8fe238823f1136) (w 0x1cda1dbc3b71ab9 0x23620b7c17102de 0x69426244578d72 0xedc44d8577034b))) (q (q (w 0x117c469823f119a 0x235450181cd03b2 0x21c211fcd5d0066 0x233424c84ad1b5a) (w 0x182c262859b0866 0x213c42b8819137a 0x1c44387870b1036 0xcc46a81cd03b2)) (q (w 0x234c133847b1aba 0x3534501823f050a 0xede5ee860a847f 0x15dc22fc38f1135) (w 0x8fe5018d5d047e 0x15a2092c1250e6d 0x36cc36d44718312 0x11f62258b5488f7))))))) (q (q (q (q (q (q (w 0x1ee226fc0a305a9 0x1a7c4e844f79862 0x17261fc84908b7f 0x36e22ebc2e310d9) (w 0x214461645df8992 0x19ba307c7150dba 0xbec5b7462f9b3e 0x1a360ca8afa8c9f)) (q (w 0x2d1a358c3e71765 0xa1432746c1888a 0x1c461a08a108deb 0x1d6e03680711189) (w 0x19ac33786410981 0x8f405c8d0690a3 0x2144108804904ca 0x12600480071af2))) (q (q (w 0x13e402484b91615 0x1b6c520854707ba 0x19bc37f86410e06 0xe941c886b70cd6) (w 0xc3c2f98bd11af2 0x1bfc5884049985e 0x1b6c2a78850913b 0x17cc5e88211113a)) (q (w 0x260e1d28c2f061e 0x19ac37f85470db5 0x8444c1866f0962 0x17cc1878bd1074a) (w 0x1b9c5664983985e 0x22fc46488d30062 0x10cc148816d15f6 0x13e42b189e90ace)))) (q (q (q (w 0x1c0c36d86b90aa6 0x12d4335861f0dfe 0x35e41d183910cde 0x2f444c182050092) (w 0x126617830f0be6 0x214636d8a4110a1 0x23224c1c6e706f9 0x227442849b78062)) (q (w 0x30bc2f9830f0092 0x30bc2f9889c8093 0x154c27c8b0a90a3 0x290431786410e06) (w 0xe9436d86b90cd6 0x124103820f1af2 0x30bc18785f317a2 0x1261d18b6710a2))) (q (q (w 0x18be37286e311c9 0x1d02428cd1f1191 0x7bc434489d8e3e 0x1c7c4b349c583e6) (w 0x9414882d093d3 0x49c46749eb800a 0x28464578a01910e 0x270e15e89c308fd)) (q (w 0x287e30f84330c15 0x19fa15dc2bb0edd 0x12e43374a3981ee 0x211e2c988469487) (w 0x294e01887171b51 0x18fa42dc03110b5 0x8c0e8463f8502 0x298e17083c094ab))))) (q (q (q (q (w 0x252616f808b1291 0x1f6e3ed886f11ed 0x35a2437c99311a5 0x29c65c4a6d8c42) (w 0x2ad61f38480955b 0x2ade31b83130cd9 0x1eda566c22f05a5 0xd545d04ae98ade)) (q (w 0x15cc2b787b896cf 0x2e2e225861c96d7 0x2ba2597c53b165d 0x6245be4ae98ae6) (w 0x2e86264867896fb 0x29425d6c4e51595 0x29c0e94bb3814a 0x18ce22e863297db))) (q (q (w 0x2012605cad30c11 0x14ec31548058dbe 0x2dc5574c258a6e 0x31c60e28b3c98af) (w 0x2cf2576c17f15d9 0x111c2494c79888a 0x15aa649c09f1923 0x32ae27286910c26)) (q (w 0x18c2658c1790e51 0x302c52946318ece 0x1dba529c6e10c42 0x7a45b44c6d98da) (w 0x174c52b458d8b1a 0x11de23b85ba94af 0x13da669c5ef1af1 0x2e944f644f7894a)))) (q (q (q (w 0x1dee012877a99cb 0x17a266bc20519ad 0x33e62de85c10822 0x32c2681c3131485) (w 0x9c44974cb182ee 0x1aac0e2492f8062 0x169434c867a9a0f 0x1cd268fc8070436)) (q (w 0x19b269ac0950122 0x1b46864d4f8c6e 0x15026abc61d11c2 0x2fda2a0c3d50fda) (w 0x1916336866f0c8a 0x19143f6c4bb1b41 0x2a1625e8a848c8b 0x1832413c8270c69))) (q (q (w 0x2fde2d18b31103a 0x2f8a6b2c2e10761 0x17d41ee4be38062 0x361e25088cc9ae3) (w 0x166c29884a11211 0x17bc5214d9f8b32 0x36a64cc88d69b43 0x36b61c482a1075d)) (q (w 0x5ee397875702f5 0x32923abc6df12c9 0x2dc1694daf8e6a 0x88c2f988d49b93) (w 0x373e2f9866e9b9b 0x12426e8c2df10e1 0x2bec45f4dd387be 0x375e17583c29bab)))))) (q (q (q (q (q (w 0x22fa6ecc04301c9 0xa1426f4ddb95b2 0x1916185864489bf 0x21aa6eec0b705a9) (w 0x14c443f4ddf8116 0x313a6cfcd9f0b32 0x313a6f0c8ab028e 0x37842bb893300e6)) (q (w 0x17ac46a4c4f9b3e 0x10bc0254d9f91a2 0x21dc24f887c8097 0x8fc46d442f9532) (w 0x12b4298892a847f 0x235a54cc59b0b32 0x1b7c46d4de18652 0x17cc188866e9bc7))) (q (q (w 0xbdc1684de58972 0x371445742f784f6 0x13ce27988869b8b 0x250a6f3c0990381) (w 0x307430a4de985c2 0x37ae4bf865e983b 0x4be097872d0ea1 0x301a3a8cdd10781)) (q (w 0x18445da4dd18ba6 0xb845a44bb580e2 0x23bc04788749693 0x13144df89889bdb) (w 0x37c639488209bdf 0x1ee26f9c7b71949 0x1ce46fac5750ae2 0x37de1a9834d05b2)))) (q (q (q (w 0x3682377c6ef13c9 0x17d45214da18622 0x1c946f44df98622 0x28b43f186b09bd3) (w 0x37f602c87349bf7 0x289a6ffc937036d 0x7d44a14a278766 0xab452c4e018e4e)) (q (w 0xaac0db4e038cd6 0x18f460e4e058756 0x205c2f44c1d87ba 0x381e26587ae8bd3) (w 0x2492704c1df113d 0x249631788e90dce 0x243e48986e3121d 0x244e46986e71191))) (q (q (w 0x382e47586e7124d 0x38360ef81e710d5 0x23922ebc5d71171 0x1b7c4764e0f8dc2) (w 0x1b9c4694e118dce 0x239c13889229c27 0x22dc36f88bc9c2b 0x38661078be89c2f)) (q (w 0x33be7068cef10d9 0x26da690cd2111cd 0x35341028e0d839a 0x232437088da9c37) (w 0x1b9437089309c3b 0x23b436e88e89263 0x168c6b448e99262 0x7a40f188889263))))) (q (q (q (q (w 0x7a40fc88849c3f 0x78c0ef88829c43 0x22140f788989c47 0x18dc62148859c46) (w 0x222c29f89089c47 0x21fc29f88689c4b 0x16642cd8e250942 0x26043a781489c4f)) (q (w 0x220c0fb886a8293 0x22c43949c5938a 0x225c29f893290e7 0x38ae2bb88aa9c53) (w 0x38b645085771215 0x38be49685771151 0x38c644b8533122d 0x2f42715ce2b1265))) (q (q (w 0x224a719c30d041a 0x16642cd8e25093e 0x38d6120822c9127 0x2fa2707ce111c1d) (w 0x13d42ab4be9841a 0x94e31b82529c6f 0x15a42b5868f16d9 0x384470789289c73)) (q (w 0x384624f89669c1f 0x38ba71dc3db0ab1 0x61c2b24e2f893e 0x269604c89a49c7b) (w 0x29f271fc2890c39 0x39062ea8a7d92c2 0xc3c721c5ef14b1 0x12a471b4e45843a)))) (q (q (q (w 0x25944b9883f094a 0x38de2ea896113d2 0x25fe171897f1a71 0x37aa483c5d5120d) (w 0x12b44864d398baa 0x31961718c64921b 0xaf2546c5a31519 0x2db45ea498b9316)) (q (w 0x5ea6f5c3db0882 0x51a0bdc05d01de 0x22a20a3c0730aee 0x10ba723c86b095a) (w 0x228a724c499092a 0xa2a451c8830a66 0x27468c428b957e 0x346600380be957f))) (q (q (w 0xdaa725c0af03ad 0xac43ed42af855e 0x1f6e70d8d3a86d7 0xdf21bdc03106f5) (w 0xc41bc437d8062 0x264e018899286f3 0x2ad24c1c0311305 0x7fc5764ab58b1e)) (q (w 0x2626392898895db 0x364a2c5c58b165d 0xecc1b74b2f8e3a 0x241e38e890686df) (w 0x261a6c9c6e10df5 0x1b9c49749878062 0x25260f28948925f 0x25621bfc03106fd)))))))))) (q (q (q (q (q (w 0xc443749598e3e 0x1636393858c90df 0x34fa6f7c7271bdd 0xc463645938b26) (w 0x2a662c48a9898db 0x1d5a66ac03119a9 0x162462747578e32 0x5260f081488b13)) (q (w 0x37ea0f0cdab18a5 0x8144d64c4f8b1e 0xce0198d5c935b 0x2622676c10119d9) (w 0x1c7c2c549898766 0x2d263928b488b17 0x1632402c7171009 0xecc6f7458d876a))) (q (q (w 0x164e1dd85929a7f 0x2fda6f5cbbd1bd5 0x163c3584bf78dc6 0x1ac6250847e8b1f) (w 0x2f7a6f7c4a11569 0x297c27384fb07b6 0x37ee1ef879897bf 0x21ea70dc1271641)) (q (w 0x38561388e1505c6 0x1592726caed0015 0x76c4564e4f80d6 0x128c55a4e51917a) (w 0x128e25189869ca7 0x245a4c3c1070015 0x1b7449649178a62 0x186416284929cab)))) (q (q (q (w 0x18ae3158d8a9caf 0x158a251c2e30945 0x5cc1bd44e189c2 0x363e6c782cc9b17) (w 0x244272cc6e511cd 0xf32488c92b0a62 0x278c0e94e5b85f6 0xb4457d8d829cbb)) (q (w 0x127c55a475b8eb6 0x360e1aa884a95f7 0x388670f8e211161 0x283a6e9c4991ba5) (w 0x29c5934a0f8406 0x398622281069cbf 0x398e2228b6d020d 0x348a732c187184d))) (q (q (w 0x99c4ba43f587ea 0x15b45a64d238712 0x2d362b585690992 0x2cca625cc4b0cbd) (w 0x38244584e67888a 0x2e2e1438b8a9c13 0x39a647a86e311f1 0x38240fa81e91131)) (q (w 0x39ae2c185669c13 0x39b647981e91169 0x37f610d80111bf9 0x1fd61d987f506dd) (w 0xf726ebc3531bad 0xa84533482f905e 0x12c44174e6f84a6 0x18ec67d4e7187b6))))) (q (w 0x2f0e34a8bc29ce7 0x3392546ca8d11e9 0x288c2264ce58e06 0x2a3447c4a1b9436) (w 0x1b8c44a4a8d91e6 0x8959122 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,1188999232510689289),(24,516155),(25,16174530623),(26,693282995252667918627511648273),(27,131949516365927),(28,131955422773392),(34,954875282531164297),(36,139104932995265),(37,1049431081818857606),(38,70427603630808318149271692),(39,983142),(42,13208386729564038815782),(48,1486230763086635051),(49,8117288055794293702795),(57,1135020365459718225),(58,1121528814205796553),(59,15637995687),(63,544755278406032920444406988938),(67,9664602193),(68,100948516031621766676881415),(86,111526358554691710335696904),(96,927837191354318991),(97,117658348617879),(99,1892438),(102,129206509060238),(125,534854176828936409132123234440),(131,14765605011),(134,1049437680969285774),(136,62678001901639),(145,869283249439776849),(146,15089576277628300705802),(151,3172948079714691530758),(158,1657386792527913033),(160,1504264403250921486),(163,9298086840444423741521),(164,71946372038738822674740844661039046670),(166,1859799),(171,14563156031),(175,139100771680424),(183,1841989291971141638),(186,8744810635517526139046),(189,2140015982729259835398),(194,120960373203091),(207,130305752514731),(208,1860114746121437222),(209,1135041812513841332),(210,4612194984015327518752),(211,69521130766643865874161798),(214,120960373448863),(217,8154433759264942268552),(226,132505379938511),(227,720663362090942603),(230,12550668351),(240,886441239347235504525260152930),(269,222104838832168),(283,11879637135),(287,16912728127),(290,139104530301141),(291,891425031574052344718489616454),(295,62569401380916734968578186),(297,76473450479738993033724076),(303,1085481323139948679),(315,17531121683048928624328710),(325,6862972516324592582815),(329,1053948427355119754),(332,47189460052425859838996917693020610586),(334,936862533691826311),(340,130307833077937),(343,130302598029450),(349,316949525762822731989730541606),(353,9298240006267967209642),(355,8744693553474032943246),(357,788223404620783751),(372,8671005660219421343883),(376,33851841631294956146851856),(379,842269349196734606),(387,106114953126033),(388,132504104632497),(396,91277847263391892178780174),(406,12483715218),(411,10671579194),(413,15385107005820423782420),(414,1058470170803527855),(415,116560246309013),(423,977399330599723210),(427,14161436786),(429,106115288629401),(437,1080969473349263407),(438,136351858401432),(439,96718788228417968880746513),(441,1058442681200779430),(444,1414197357163462698),(445,1414197357163462682),(446,1414197357163397146),(447,38690127656592922642825242),(470,62871780364736984255660168),(472,4612109392530448449568),(475,109415903936137792586604586),(476,932356185352691847),(482,74962403921718345767469234),(485,96768768532615),(487,136347831410803),(490,216059672625224),(500,136355683213429),(503,25995004526041467670028294),(506,9335020891779043483802),(516,1035947225669755014),(525,940909392186505777087557501020),(532,1135036313143730330),(535,131955220938833),(548,1040445326933483655),(555,1761400),(557,87421577306235),(559,12953542684),(566,435806883542358030672054009992),(568,120959836577949),(571,108202698242201285848326219),(573,75264635254997322713866382),(574,129206710657163),(583,7933036814230610911367),(593,309519165923708230582120095758),(601,116562259992721),(609,7302553858654636807933867944697928),(610,1585329197416046624),(623,8670811983992216232071),(624,133605428486346),(633,136349642924089),(635,34155253821948813988233265),(643,217903743633626957657296543758),(651,8117544791762399715482),(672,36271058496239748084465688),(673,136903762043084),(674,119311441690777),(675,136903761952921),(682,136354006220952),(683,62476312257366017395436919340032163912),(708,7140032177226189398194074075979808),(709,1585333594590093344),(710,67074571829279),(711,6937411062853300203674309803769935),(712,1012721393541556220450100592650),(713,38690127589032329954451478),(719,95),(735,309521584144304868660324171816),(739,8892380109248801398926),(740,7674777890850203615367),(747,8855148803289835233310),(751,10335526995),(753,37783396483989687744757812),(754,7627077366491404415415201427030088),(755,297137346941367964621597106216),(756,297139463225581012236298698758),(775,4612231017210527318078),(789,7707625171273973757992912927752232),(791,128655343706227),(792,33853944816841031007174696),(793,37480722275694266527842348),(799,1139539913509134509),(802,1121528812594897041),(807,1040437628540108969),(830,15385134060407697850418),(838,842269899086971035),(849,7627107077052457967525339046019156),(850,1139547611231781084),(855,9335169527061367455956),(856,12322848423038628798478),(857,16645005533),(864,8671005660219488985288),(875,76473745654662473696542925),(884,14757953772949051621434),(886,309522188754919247798531194960),(887,2535605770279560540633779604488224),(890,8671010152272834715817),(900,132506722107441),(902,76171292834334579537576138),(904,101716571029674),(905,1909596618937319486),(916,213856219643910),(917,8486466158039661658246),(918,216055242899462),(919,218254266155014),(920,213308745809960),(921,220457719136328),(922,222652312666118),(923,224851335921670),(924,224853617901608),(925,3187027),(926,8486335536606225973407),(927,3187019),(928,38690127656611066598113312),(929,3547451),(930,186372858675272),(932,3350797),(934,3514641),(935,3547409),(936,96719378807960052919820320),(937,3350807),(938,3547417),(939,37782879889577883967406112),(940,3514653),(941,8966085990511495233675),(942,3383583),(944,2744607),(945,3514655),(946,316949525762822723192563613710),(947,218256548134952),(948,216057524879400),(949,14610379820359375208506),(950,220455571390504),(951,1945625415956283454),(952,120956950569102),(953,1918668573440592896006),(955,3186987),(956,96218006151321),(957,128108541042831),(958,129206710821018),(960,3481903),(962,3547439),(964,113809252556943),(965,3186995),(968,3350835),(969,3187015),(970,3350841),(971,932333094467453063),(972,129206509420686),(973,1103514963975757970),(974,932333094467477639),(975,968361891486474387),(981,3547457),(982,3252579),(983,3099395317538511470598),(984,218258695880776),(985,3285329),(986,842269349062525062),(987,222656742391880),(988,224306009833544),(989,3318091),(990,1135039063265132714),(992,106114214731921),(993,1080959577744744497),(995,11585118287070851620890),(997,38688873210443563975000081),(998,3023183),(1000,3481935),(1001,3514703),(1004,36573880323514957748928556),(1005,11678195775),(1008,1053958323832209555),(1009,3383639),(1010,3449175),(1012,3514711),(1014,132505379938449),(1016,4575211411229903487004),(1018,316949525762836247186659082257),(1023,13023977838920633810992),(1024,15975456864323064168480),(1026,37783101309054662612598832),(1028,36574175493948582075686982),(1029,8892393606303452627088),(1030,3449191),(1031,3481959),(1035,198463056855046),(1036,3383659),(1037,1711436585461702748),(1038,3416427),(1042,33853944816845430664527916),(1043,37480832969660159670714408),(1044,1035945575999725773),(1046,3023169),(1047,76473708761179823500034248),(1048,37781330205425513064038426),(1050,136354878636147),(1051,3416435),(1052,3449203),(1054,1139543212782157992),(1056,4501514511326464565310),(1057,279798327893830694733579763729),(1059,195616893917576365164294520846),(1060,9298244509318241714380),(1061,299615645461891771489036132384),(1062,1053937981860438159),(1064,128655343083563),(1065,113259361722383),(1069,4722915973705190752282),(1070,3383667),(1071,316950433490448338457727828030),(1072,1891582220427837502),(1073,7505387856700126030729720984199195),(1074,1927611017446801470),(1075,4888645085047202400040100240490528),(1079,11142887295272188502030),(1081,6862837345655286128655),(1084,932336942758183047),(1090,86871888822305),(1094,136353804386393),(1095,8486186887577791701081),(1097,7140022271288023457899419649409056),(1098,1089999762885664792),(1102,36876702033700975416950816),(1105,963856092365529116),(1120,1504246261309063238),(1121,950371132476932238),(1122,133605092835482),(1123,1085481323139809415),(1136,129207784038539),(1140,138554706968699),(1151,963883580156223566),(1155,13577348635934461386769),(1158,13577366650333239312401),(1159,1089999767046414422),(1160,1117024663345430617),(1161,15704998011),(1163,1135024762164027481),(1166,1040449725315760270),(1170,133056611958907),(1175,4722848419710780194863),(1176,109412029912708484048576559),(1178,1504264403250921542),(1179,14832836817),(1180,113813011112078),(1181,91276186993368266130579473),(1182,3383655),(1183,2629919),(1184,126451958292585),(1185,38690127656596221983064096),(1186,10589007594799875096608),(1187,932357836364963985),(1188,316941062212147251161759662097),(1189,3449209),(1190,3088705),(1191,133604823875718),(1192,3383599),(1193,113256610586695),(1194,12953542780),(1195,833262699832221838),(1196,36574286111354382004453408),(1197,1585315452715278367),(1198,13872496542763753201752),(1199,2892063),(1200,1860057023036244030),(1201,316949526759190131641443401784),(1202,38690127656611067134984224),(1203,38690127656608867574857760),(1204,316949223900487379383126261798),(1205,3383611),(1206,1080990364070625361),(1207,1080950781651853342),(1208,316947410622438425180156444710),(1209,302093943871829718097587798078),(1210,38688024520596339288178702),(1211,129207381934287),(1212,186368428949510),(1213,977397681265098894),(1214,1139544862318485724),(1215,2596450520792991197314729166364689),(1216,3547423),(1217,1414189110826188826),(1218,1058448728514674830),(1219,120959836176518),(1220,11806425149669892284448),(1221,1906700021816972425492386522808334),(1222,121510599164104),(1223,12987016786332369494033),(1224,12482781247),(1225,11142315338119512449038),(1226,911162559004888571988586995760),(1227,8356652372349618029015633177739296),(1228,1094477525801844870),(1229,4206091864026900660242),(1230,316949525762822723192563646486),(1231,14020088512500382261301),(1232,109962371203209),(1233,1062978716488294539),(1234,34155401386895302713409567),(1235,1139543212648366288),(1236,1139543212648317130),(1237,3121505),(1238,968380033428299918),(1239,87421443301462),(1240,720663361889706070),(1241,932341340871843994),(1242,716152614698401838),(1243,1523775),(1244,106115288506521),(1245,11806492703664504176672),(1246,3514721),(1247,2892097),(1248,1085473625417785504),(1249,1906744597028558015456429025345550),(1250,85772108693537),(1251,10589007610744807227424),(1252,128655344099466),(1253,10537361542),(1254,3416379),(1255,87421711769734),(1256,3099395317540793450536),(1257,1040449725382910154),(1258,2040035),(1259,139102114128026),(1260,11843088944889862602766),(1261,113810124980367),(1262,113643749955255696299327544),(1263,13208386729563971436582),(1264,87971601784979),(1265,10671579270),(1266,36574286084320138648551456),(1267,2810143),(1268,36876702033698776393695264),(1269,70729023428980979902242951),(1270,16980353224),(1271,16643727447),(1272,16644751449),(1273,2892119),(1274,3416445),(1275,869293696008708268),(1276,132503232192687),(1277,932333094467485835),(1278,932347937941610635),(1279,106115422953625),(1280,117657944973335),(1281,12483543103),(1282,6899802946928724983886),(1283,1053969871657287846),(1284,213310893555784),(1285,788217906391629963),(1286,720663361889706131),(1287,842260551761551505),(1288,117658348617751),(1289,102815008776326),(1290,13023977812529535909920),(1291,102815008735374),(1292,1058448728581857446),(1293,70729687633364822512582806),(1294,842269348257251467),(1295,13356510174086020554794),(1296,1062978718233223343),(1297,932341340804694166),(1298,37783101309053563637596177),(1299,38688024520596339019743246),(1300,118208238706835),(1301,12987084339227201765408),(1302,3383631),(1303,2892111),(1304,26599282932372098632523790),(1305,198094285153421644000561152017),(1306,2031745),(1307,1572993),(1308,111830139837875020363948051),(1309,9150670557827942449320),(1310,8486340030308973068315),(1311,16644964481),(1312,132505715417264),(1313,1085495067438088337),(1314,3481969),(1315,8892371093803075444872),(1316,15772237997),(1317,131955691233424),(1318,109411541598346),(1319,7637672709877576900742),(1320,1040445877024571527),(1321,37783101309056862575353898),(1322,720663361889624199),(1323,132502963200105),(1324,9298244509318241452204),(1325,716158662750707862),(1326,968361341596418201),(1327,1053957775351300234),(1328,968376735967305887),(1329,96718788444595699803611168),(1330,7084382987553988771984),(1331,1139543212648317098),(1332,87421577412742),(1333,932332543839166602),(1334,109412398870107956040917039),(1335,7933032281490637086863),(1336,118211661627592),(1337,968387732895285383),(1338,968388282986913931),(1339,1085485721589465289),(1340,1761394),(1341,1135009373095297180),(1342,316949526759136088445914955832),(1343,9150670557827942711496),(1344,968361341193633926),(1345,87421443301514),(1346,1085497268072161425),(1347,113812742193233),(1348,139102315430088),(1349,117657945956491),(1350,61484137663799689551095824976488644672),(1351,2039894),(1352,98967926169768),(1353,128654538793098),(1354,8633918497494601515146),(1355,13356510129554792923210),(1356,871584749912737487254077046801),(1357,1918659564040838266886),(1358,32340684347767820887670790),(1359,113643749955256794804297784),(1360,8634044613675988443274),(1361,933974),(1362,106113543676046),(1363,7895922620561037049995),(1364,13356040359),(1365,936862532081139847),(1366,1085463728873529489),(1367,8633913992245169733770),(1368,134704738697353),(1369,1135028616293875868),(1370,12322888959833724805134),(1371,9335137998013805895825),(1372,983126),(1373,1139539913509413066),(1374,788217355763310730),(1375,87971601719435),(1376,8560329705973257412745),(1377,118211057238163),(1378,118211057508499),(1379,968384983109550214),(1380,995414828620832910),(1381,120960373448851),(1382,792729753027199111),(1383,1139528917117419659),(1384,1139528917117911182),(1385,3481963),(1386,16241811602),(1387,139104060407989),(1388,11745468558),(1389,96218677321870),(1390,1035924132972388494),(1391,788221204657979531),(1392,8633913992245169840270),(1393,102816283967647),(1394,1089973925570625682),(1395,9335151511563212128460),(1396,222659493994568),(1397,106115020226720),(1398,87421711687819),(1399,139104060383445),(1400,120960843423946),(1401,28413151358205853660741664),(1402,12987016786332369551377),(1403,932333094467453067),(1404,139103993176218),(1405,12322934004626561294350),(1406,129206576603334),(1407,79167991570447),(1408,95667175546895),(1409,14094540954),(1410,86441406115155582617075737),(1411,37783396492988639521259576),(1412,139104597278893),(1413,1053963273178300620),(1414,12655011405857953349664),(1415,8670992147220174094495),(1416,1085497268139204777),(1417,13356005721448725102666),(1418,1121528813870252208),(1419,38688873246482259215908886),(1420,132505110650929),(1421,62480206769714182103696266515259326489),(1422,316939249376847164780711198742),(1423,15975456864323064234016),(1424,86441664356061815668711446),(1425,114363102093451),(1426,139103993348301),(1427,716156463458951310),(1428,87971601817742),(1429,38688873214956512337248288),(1430,1657386792527921231),(1431,13577348635934797389872),(1432,1873567821918355518),(1433,8670987639222433071242),(1434,316950433490349248268661424157),(1435,15200693646216638922860),(1436,869291496649785497),(1437,87421510336545),(1438,114363102478471),(1439,869295894964723857),(1440,4219246330294658346999938901196938),(1441,1085481872358973600),(1442,4169450606598021529670),(1443,8486466158589753508040),(1444,13577312604387052888111),(1445,13208413754460270772294),(1446,500174324238138663901440770070),(1447,8671005660219488985293),(1448,61147003124512628533347499552801423432),(1449,36574286156393677350109216),(1450,115462278439051),(1451,11806479192865622065184),(1452,132503232192657),(1453,806232304901111955),(1454,12322934004626561294410),(1455,98417969029258),(1456,98416425255046),(1457,1121528814205984976),(1458,86441110967250403264249873),(1459,1441218405574623257),(1460,38690127656596221983129632),(1461,224308761436232),(1462,9298240006267967611082),(1463,1040428282691272873),(1464,9298240006267967496396),(1465,716152614832693382),(1466,87420973490319),(1467,1247046469598402444111371717165116898777122416786494671376996752810056),(1468,56831271429371022594837737446358745119),(1469,33853797224871843798024232),(1470,1058466872604188829),(1471,720663361621205127),(1472,936862535503724682),(1473,4381495706021261461097490666356870),(1474,7674777867757640859783),(1475,106114416181405),(1476,106114751635601),(1477,129207784300683),(1478,37782953735096574841094184),(1479,13577366650333239771215),(1480,76473745650166570851860680),(1481,13556752411),(1482,14764564507),(1483,1139547610761756872),(1484,2596428235151315392007591835336736),(1485,6775131975356348764950071230414920),(1486,207997805689110650529914150922),(1487,9335169527061367455961),(1488,13651540941144438235234),(1489,132506990485703),(1490,132506990485680),(1491,1085495067505336465),(1492,12953542824),(1493,12322848430735546228806),(1494,133605428256915),(1495,1012735900909727103666564030482),(1496,846853145309238579751365017670),(1497,1040445877024596103),(1498,130305953980587),(1499,7121285482350973894816),(1500,139101174374545),(1501,916177787804466874361016139860),(1502,132506923581645),(1503,827043686533885356516693344326),(1504,13355992207350704087117),(1505,2596457951153937287611640854544416),(1506,4464535454784581779481),(1507,129207381475467),(1508,129207381745803),(1509,76473192009122789901680778),(1510,788217906391629840),(1511,1139543212648243404),(1512,1121502421899878560),(1513,124524082079557739037982752),(1514,1089992070465749194),(1515,121510599188622),(1516,940873120095352201165480337465),(1517,9298244509318174605513),(1518,14765211723),(1519,73148646126795141430788234),(1520,73148646153821141134328012),(1521,1860057022566481979),(1522,16980074664),(1523,14832697501),(1524,1085473625417687185),(1525,6774587279320842596496235353931846),(1526,788217906391629969),(1527,37782916783059432370339869),(1528,133055068405939),(1529,12618090908207934595091),(1530,1085496717980852429),(1531,316947410622438425180424880170),(1532,1121502421899804825),(1533,1121498024121827481),(1534,28110587807869519404285958),(1535,3911052058430999183366),(1536,1089973925906169995),(1537,316949526574718189504146587710),(1538,1121524413810245804),(1539,132506721845329),(1540,16309371107),(1541,15680281961188467425322),(1542,12953387165),(1543,13023950814023932002346),(1544,114912522731674),(1545,13892722721),(1546,932333094467485841),(1547,8486479672687237652682),(1548,129207180632271),(1549,1089992070465708237),(1550,9335110971468507898056),(1551,134705946730703),(1552,569517707961641409315949715604),(1553,34156139324219942154534929),(1554,37783396483989686670753832),(1555,111064097464474),(1556,6937391252185562137352696987500616),(1557,9335169526511544508630),(1558,1711436585998639196),(1559,16980123816),(1560,1842034374364004401),(1561,936862535235289233),(1562,121510599155912),(1563,133604220297363),(1564,9298244509318241714379),(1565,76171514199766512648708300),(1566,1085495067505270953),(1567,136354006221005),(1568,1117020815256895700),(1569,1085497268072095913),(1570,1094477525197996179),(1571,1139544311555858619),(1572,16644890713),(1573,316946806048807617728801538080),(1574,4169450606598625550368),(1575,1022572930636008767783925579855),(1576,9298244509316631068777),(1577,7261726632733512488302100442046562),(1578,113808983597127),(1579,70729798237268071574225031),(1580,120960574505107),(1581,109412288162616966606446603),(1582,133605428011155),(1583,9335169527061703000269),(1584,15089981623587278520360),(1585,21270122686145944600103012691809337376),(1586,316946806048807617726586814481),(1587,1085481872358899869),(1588,111225898316026437949849648),(1589,113813077770374),(1590,4722915973705190686746),(1591,14352084835742194417670),(1592,1085484072322023559),(1593,132506990543021),(1594,752189109372567687),(1595,98967791927438),(1596,129206576603271),(1597,13893197930),(1598,113813077598331),(1599,96768164479022),(1600,16912195613),(1601,16912711773),(1602,14430134386),(1603,136350113390681),(1604,10469253137),(1605,1058448728716075162),(1606,10671579164),(1607,1892441),(1608,114363101986955),(1609,114363102011531),(1610,1058448728715903115),(1611,87421309050969),(1612,12550733981),(1613,1842004685268148230),(1614,96718677800160054565314592),(1615,1747432393037717551),(1616,129205167022126),(1617,96718788228419618550841369),(1618,1819489987075645487),(1619,115462278439071),(1620,1085466478122492076),(1621,73753441172555982942978195),(1622,14362230873),(1623,102816485294234),(1624,1751932692720738310),(1625,1892472),(1626,2039910),(1627,1049465718582927530),(1628,1085463728873414798),(1629,113809185431598),(1630,3894678253593903689401101198688392),(1631,932356186829086859),(1632,932341339932188810),(1633,87421443268750),(1634,1040440927074992270),(1635,1035924132972314758),(1636,896312544523829383),(1637,79172421034033),(1638,1085463728604979342),(1639,14564368538),(1640,936862535235526815),(1641,9335137998015349260457),(1642,38689574254274010495189024),(1643,869291496448450713),(1644,1121528814205788361),(1645,729113),(1646,109411608748178),(1647,87420771639342),(1648,87420771901521),(1649,1892466),(1650,139104395960496),(1651,1040448076048335047),(1652,9335092949373081411738),(1653,136905037275306),(1654,10403111055),(1655,86871888756769),(1656,968388282986668167),(1657,139102315413658),(1658,1085481323207401670),(1659,181972664418344),(1660,891425031574052344718489354278),(1661,9150670557827942441133),(1662,15975159617400802197518),(1663,941365585442832528),(1664,119311106113690),(1665,1085495067438227601),(1666,1135012671227527324),(1667,9335174032310597722319),(1668,114852675792889672658411565),(1669,12322888959833657434129),(1670,113813010727054),(1671,96768768655499),(1672,968361891486351495),(1673,96718788228419618215272465),(1674,8929093429219252453522),(1675,788217356300238983),(1676,7600842265527267221642),(1677,129207784562858),(1678,31131758528153741401669642),(1679,67133518580785546534603821227201364008),(1680,8855274904080005603375),(1681,3793251349085214679062460162637838),(1682,116009148244110),(1683,139101778206877),(1684,73147908202978552159813771),(1685,1089992620221554834),(1686,1139544310079357082),(1687,1040445877024710791),(1688,968370137823658119),(1689,1049465171377447046),(1690,1823983689688825871),(1691,927828394320977935),(1692,2596450523211174918477958479331376),(1693,12886327359),(1694,10603716655),(1695,34155548960842945191600160),(1696,10603733025),(1697,12886196257),(1698,7600896314770914394139),(1699,8855274911783164182555),(1700,106390195055571873393016861),(1701,1085496717980573866),(1702,11678236735),(1703,1139543212648169648),(1704,7600923336362504347663),(1705,788217906391621767),(1706,129756332163184),(1707,1058470171139195019),(1708,87421443252359),(1709,10603733055),(1710,12886196287),(1711,842272098110234792),(1712,8634004052691838460042),(1713,34156139297184600427855889),(1714,37783101250491923128770592),(1715,101716571013289),(1716,13355929156955920621615),(1717,1139539913509036205),(1718,1040427732599906353),(1719,1116978479696125980),(1720,1085495617529675945),(1721,36574175471425633317494801),(1722,12886425663),(1723,7932816108707785031814),(1724,1139543212648366256),(1725,133596501893191),(1726,126449676312647),(1727,1053955573241077907),(1728,27808540869951695685419030),(1729,299615645461891771488432029721),(1730,510087820035472765319348699283),(1731,13825089553),(1732,102816350888050),(1733,11585104749883086331933),(1734,129207381500043),(1735,8633913992795529773222),(1736,1053944579802652841),(1737,14020102025498287898683),(1738,1378133375638200343),(1739,1139543212648267957),(1740,1121528814205984944),(1741,15237587128865493073982),(1742,9335151512112900833489),(1743,136904834941030),(1744,1085494517682217105),(1745,120960373448861),(1746,9298280541963685331113),(1747,129206240559238),(1748,842271545871089778),(1749,129206576603278),(1750,76169411027718040785748122),(1751,19646963250823611354791942),(1752,16913465473),(1753,128104850071694),(1754,837756402579759239),(1755,136349643120727),(1756,14094123101),(1757,16107814993),(1758,918845935957803149),(1759,129758144315435),(1760,85765866643483),(1761,2089234281818527575651939109789706),(1762,113260301246479),(1763,16980353052),(1764,932341891634348167),(1765,933990),(1766,1121524412400894064),(1767,1121528812326486185),(1768,132502963167313),(1769,932356183070220359),(1770,792727003308638254),(1771,792320315233275877970132860945),(1772,62871559003796005113151628),(1773,11610996782),(1774,932341341542989959),(1775,5756032695184325312527),(1776,102816485367922),(1777,16912441451),(1778,1121528812259319953),(1779,708130115142863273691581767702),(1780,36876406885780951449067552),(1781,9298249013467222294733),(1782,7600923328665922953231),(1783,12322888959833657188366),(1784,200662080110598),(1785,25390246441301327309316143),(1786,224306613780509),(1787,299609599688991978583224606749),(1788,1085481323140030609),(1789,129206508961863),(1790,15717659162145441464860687),(1791,65591937173778705698422924),(1792,4501428928088392466461),(1793,1135039612953886896),(1794,5111711971772808855189187672096916),(1795,284752506234715910802440798214),(1796,105563720744993),(1797,1117021362931589240),(1798,1310783),(1799,138554170097787),(1800,316949526463943143971149561888),(1801,15704481851),(1802,594281947880267333963476230187),(1803,1135035759562022942),(1804,1085473625417654417),(1805,708130115437997659825648148505),(1806,16912957563),(1807,105563317084191),(1808,105563720712225),(1809,9335137998015349399721),(1810,1117005967486820430),(1811,7140022261010161706786314013868064),(1812,1135043455740772441),(1813,1135043456009175133),(1814,1135020366264770638),(1815,9298239962828331688015),(1816,1135024764043100249),(1817,1121502421430018193),(1818,1324114368828596230),(1819,174245177372208747082843948862624324108320),(1820,76171292834334577591214234),(1821,1117012018358452376),(1822,990907380299702411),(1823,1058470170803527819),(1824,2596450523211174918477959016202296),(1825,76171219020334484220641449),(1826,9298244509318174482601),(1827,1080949682140225564),(1828,1080972771884908625),(1829,932332544376094859),(1830,716158662213771398),(1831,990907377078362251),(1832,9297870667660967288857),(1833,100949475365900790123339790),(1834,1135039055748030576),(1835,71335294263840300300902575),(1836,1080966173405634672),(1837,869295894897696928),(1838,87971601694854),(1839,788217356233130129),(1840,129207381909651),(1841,9298240006267967496339),(1842,111064097464459),(1843,8670987641971212140682),(1844,1089999765570019392),(1845,139102315061402),(1846,1035933478015516705),(1847,9335137998015013798062),(1848,76473708761179823164465352),(1849,9150670557278186627245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39d62fa80450861 0x227a73bc1c50919 0x266a73cc8fd0aee 0x19c395499b852e) (w 0x24c447c406f80de 0x237647a88f311ba 0x381a47cc6e11215 0x12e464944d189a2)) (q (w 0x11146088afc9263 0x2ccc20185ac9927 0x381e00284450f32 0xb4c16a82591abd) (w 0x39f614183889cf7 0x34a600481971a51 0x316273fc2d1117d 0x11945ea4c59831a))) (q (q (w 0x65c2b44e8187b6 0x2c8c2b44e838886 0x138c5654b23888e 0x2e060838b809d0b) (w 0x2dfa251c08f0945 0x106c46d4b7f8276 0x2e1605a8b848837 0x2025e3c191178d)) (q (w 0xa9e07180e9054e 0x2322655ccab1889 0x182a3e3c8d30f8e 0x8745544e878c42) (w 0x2352554caaf0522 0xa0c6634e899036 0xf341b68a7a9d17 0x46e07f811a86db)))) (q (q (q (w 0x75a53dc8e103a5 0x3a3e09d8e8d816a 0x58c0b483430239 0xd0e235861482d3) (w 0x19b2748c3850c2d 0x2d944384e9382ea 0x2344384e95919a 0x7a447a4e97919a)) (q (w 0x3a6e13082229d33 0x2f4274ec031077d 0x27d45ec4e9f861e 0x167c59889650b1a) (w 0x12844e38b6497b3 0xc4c57549c78b3e 0xa2e150828a9d43 0x396a751c099117d))) (q (q (w 0x18dc5d24e5b86c2 0x22cc24f88b8974b 0x3a961a687309167 0x3a9e44d81df115d) (w 0x88a0bac1750cd5 0xc345e84ea98f82 0x298e1d98a629d57 0x22ba721c21d1c85)) (q (w 0x266454a4ead8132 0x3ac64de84c49d5f 0x2c9a759c5a11665 0x7a445d4b27826e) (w 0x3ade2f986689d6b 0x6f275cc93f14c5 0x167c0e041bd8b3e 0x143e2cf850e8383))))) (q (q (q (q (w 0x16622cec59f0b39 0x167c0df45998b3e 0x70e2cf81c2837f 0x166a4c7c59f131d) (w 0x167c2cb459b8b3e 0x144e2cf85128b2f 0x144228ac59f0a29 0x167c4cb45118b3e)) (q (w 0x11fe2cf847e932f 0x120a240c59f0901 0x167c3b244838b3e 0x25962cf89648ecb) (w 0x2bd2579c59f15e5 0x167c5834af58b3e 0x2c862cf8b20960f 0x258a4b0c59f12c1))) (q (q (w 0x167c3b749638b3e 0x21862cf88608edf 0x2192598c59f1661 0x167c38948658b3e) (w 0x2efe2cf8bbe8e27 0x2eba5cdc59f1735 0x167c1bf4baf8b3e 0x2ec62cf8bb086ff)) (q (w 0x2eaa4cec59f1339 0x167c5f74bab8b3e 0x2fae2cf8bea97df 0x2f125f1c59f17c5) (w 0x167c6114bc58b3e 0x30a62cf8c289847 0x259a1d8c59f0761 0x167c4b849678b3e)))) (q (q (q (w 0x300e2cf8c0292e3 0x25625a9c59f16a5 0x167c6b949598b3e 0x366e2cf8d9a9ae7) (w 0x1d0266ac59f19a9 0x167c4b947418b3e 0x270e2cf89c292e7 0x183a42fc59f10bd)) (q (w 0x167c42d460f8b3e 0x27a62cf89e890b7 0x294a44ec59f1139 0x167c4974a538b3e) (w 0x20162cf8804925f 0x250a6b2c59f1ac9 0x167c5fb49438b3e 0x1d5e2cf875697ef))) (q (q (w 0x31b215dc59f0575 0x167c4a44c6d8b3e 0x389e2cf8e269293 0x3802449c59f1125) (w 0x167c0a44e018b3e 0x37a62cf8de88293 0x262a71bc59f1c6d 0x167c632498b8b3e)) (q (w 0x39062cf8e4098cb 0x1ac24bfc59f12fd 0x167c70d46b18b3e 0x35262cf8d489c37) (w 0x2cd253ec59f14f9 0x167c6254b358b3e 0x2f0e2cf8bc29897 0x38423fac59f0fe9)))))) (q (q (q (q (q (w 0x167c6314e118b3e 0x34e62cf8d3898c7 0x2d326f3c59f1bcd 0x167c5b44b4d8b3e) (w 0x2da6012823a8b3f 0x22fa75dc7e90a25 0x1ad446b4ebd8606 0x3b064f385149d7f)) (q (w 0x6e013801b0861 0x8ec68780bd05a5 0xb343bd82d08863 0x343e50885148ef7) (w 0x702761c08d0381 0x10f44e94ec58116 0x14e429e87b893a7 0x14f649f81be8a73))) (q (q (w 0x20ac2cd845d0cb9 0x382252c4a50fee 0x2642404ec78426 0x3b2e2b6881a9d93) (w 0x1cda766c173037d 0x17c39b4ecf8242 0x3b462cd847f16d6 0x3b4e3ae87f70b39)) (q (w 0x1eba76acde7093e 0x31ca3d7c4ed01ee 0x28bc2cd4c738c86 0x6040ff81d09daf) (w 0x21944de85968303 0x5aa76cc71f0a62 0x325276dc1b7126e 0x2bb4541418f831e)))) (q (q (q (w 0x6dc0ad80ea992b 0x5fc0db415b80fa 0xecc6f44edd80f6 0xdfe138837e9bd3) (w 0x742203c6bf080d 0x107c57e4edf840a 0xb8c49d4ee1884a 0x15a249dc1b91a7a)) (q (w 0x6546b04d3d8326 0x166c51786b09ac3 0x297a771c70b0942 0x10cc7714ee59446) (w 0x3b040e14ee78ada 0x12f425d8b968387 0xa9415580ea8977 0x3b0617f88be8557))) (q (q (w 0x139a6f8cdf10c69 0x26040df4ee99a4a 0x1941574eeb8faa 0x88a776c49301ca) (w 0x2c40d342a18542 0x3bbe1468291000a 0xa3c4268005034d 0xf745b18b4e834f)) (q (w 0x22fa5a7ccd9038a 0x17cc61e4ef1859a 0x3bce0818ad4987b 0x30f62f98c3d0db5) (w 0x22fa1afc35f0db5 0x1c46944ef585aa 0x13cc4654ef7851e 0x23442d188d29df3))))) (q (q (q (q (w 0x190431b8b0a9df7 0x27e64fc88be9dfb 0x1d8623f876116c9 0x88a775ceeb08fd) (w 0x17c4337495792ae 0xa3677b828c9dff 0x33cc219816d108d 0xd0436d4ef78ac6)) (q (w 0x88c781c6ad1e03 0x367436d4f058cc2 0x2f4e4b08bd29b3b 0x2322783c08b037d) (w 0x1bfc36d486f90de 0x3c2605c80a914ca 0x88c3b886fd1879 0xf743558c3c8dfb))) (q (q (w 0x1bf400588c70446 0x1ae44148493088e 0x17cc784866e8dfb 0x1bf635b86fd0446) (w 0x3c261ee89ed18b1 0x2c78485f11e01 0x1ab435b86b91052 0x2bc6484f018dfa)) (q (w 0xac46185089923 0xf744f68495068a 0x3c0412f8b3d016a 0x1ae441486fd0d5a) (w 0x2e5a356c6b71922 0x308468746fd99b2 0x29443848c387be 0x250c16f88c3092a)))) (q (q (q (w 0x1f9441c881d151a 0x1dec45f88611662 0x36d428486630992 0xa4449286db1c12) (w 0xe541a083a7068a 0x357431b8a370446 0x190c3558c3d119e 0x2c26e85089187)) (q (w 0x30f44618223068a 0xf744f684470d56 0x1bf432186b5168e 0x88a461c6b91052) (w 0x3c0c32186ff187a 0x190c35688c30be2 0x1adc35c88290dfa 0x1bf63218f048d5b))) (q (q (w 0x1bf425884b5172d 0x28dc3a046fd8d5a 0x1ea44de859a8dff 0x35e437f8e69077e) (w 0x1aac36d834904b2 0x1bf42f981c50d6a 0x1ab46a18499146e 0x2fec44a46ab9aba)) (q (w 0x1ea44de895b0a66 0x28dc734890f077e 0xd9c44446fd8692 0x259c11188f10a66) (w 0x1bf41a48a370b1a 0x2c2445786b50d72 0x25f46ae8d430932 0x15b46838d9d0682))))))) (q (q (q (q (q (q (w 0x27b2355c6ad0d56 0x55454546fd896a 0x140378e4b03a6 0x76459489c49113) (w 0x230e5718924912b 0x88c1b388950dfe 0x12c47848ad514d6 0x36741a08d3b0932)) (q (w 0xac435c81a70d6a 0x12d468387050c86 0x222237fc6fd0972 0x367435c86ff015e) (w 0x222237fc6fd1a0e 0x2bc6838d9d0d72 0x190c33289569113 0x36741a086d30e0a))) (q (q (w 0x25f2369c0b91a0e 0x1b4c45f86ff1a0e 0x3c2400546fd8dfa 0x23740c98a8c8dff) (w 0x1e8441c881d077e 0x28dc4b088611662 0x1c56a88951186 0x187c1a483670dfe)) (q (w 0x3c2453546ff8e0a 0xa3c35a82230dfe 0x367438283410c86 0x34ec45f8d0712fa) (w 0x1bf42b688890da6 0x1aac25884b50972 0x1c12356c6b70d5a 0x1ab446646d39dfa)))) (q (q (q (w 0x1bf62b6859a8d5b 0x16ea37fca450e25 0x49c288488987ca 0x29144ca45358a6a) (w 0x145244ac71317a6 0x19f459848c38fd2 0x237625c866c8cfb 0x23c61428303176d)) (q (w 0x243e051803b01d1 0x37fa492c17d1419 0x17bc337495781a2 0x271608981b6932b) (w 0x21345534a8d8016 0x2b4c3894bb7851e 0x1c5c4b08b3697f7 0xb3238bc6df0c42))) (q (q (w 0x8f2166c2d116d2 0x10f46734b37804a 0x2da62598493092a 0x167261ec4ad0b35) (w 0x11045104c91893e 0x8d46ee4cd98c7a 0x2436177890c99cf 0x1c14573846b1051)) (q (w 0x19bc24485d09a0f 0xa14533448985a6 0x2dee1258b7a9a1f 0x2df26cec7d310c9) (w 0x8dc24a4b7d97ce 0x2a424a42378ba2 0x39a63f6866e9bff 0x2f0a77ec6df12c1))))) (q (q (q (q (w 0x236c46c89f10aee 0x36c66d8889b11ae 0x232c46a8c671135 0x21c40fd84ad03e6) (w 0x166424c81d91826 0x79c4574c138b2e 0xb0470a8d2098cf 0x114421c4d21857e)) (q (w 0x441378a9a9c2b 0x26740df898300b2 0x2cc44e688650ec6 0x14bc3dc49838062) (w 0x2343b049cd8a5a 0x1c744ee88d08ec3 0x20fc58d49dd91b2 0x19d46074a9b8f42))) (q (q (w 0x1b8c2998d810b32 0x2f140274b1b8e16 0x235c51b88cb17ee 0x2ea423d8db0809f) (w 0x2c6c0278391078e 0x1a4c53081af119e 0x1b8c21981d90ada 0x2f5c4e4826711ae)) (q (w 0x2e408f8a83110e 0x1134469855f1436 0x1c4549846300e2 0x304c6cd87f6809f) (w 0x38340e9806b089a 0xe446d8447b91a6 0x34ec4db838f1393 0x1b8c35f80b91b36)))) (q (q (q (w 0x16643fb86bb11ae 0x323c2b686b7146a 0xe4425982169437 0x12540d78db10af6) (w 0x234c37186bf0d6e 0x11340ec86bb11ae 0x36c2530ca8308c6 0x29841fb89ed17ce)) (q (w 0x1afc35b80311192 0x1aec46b88d30dc6 0x75c231844d03b2 0x22344b24a618abe) (w 0x74c5308a8303b2 0x1afc2af856d03ae 0x234c37186b7146a 0x11ea530c6bb11ae))) (q (q (w 0x15b40e48a83111a 0x1afc35b8a350abe 0x11ee23186bb11ae 0x11ec0e881d91435) (w 0x118c2af844d14c2 0x30043ed446391a6 0x323c46589651322 0x74c54581d9040a)) (q (w 0x1b8c231806b03ae 0x1afc2af856d11a6 0x1adc51a86bb11ae 0x322c0148b6088c7) (w 0x1844405447b930a 0x23343cc804e9323 0xf7c1f3856b035a 0x144428988d10992)))))) (q (q (q (q (q (w 0x1be446c8a8f0d6e 0x15dc0e4811f1786 0x1fe44fa87f70fc6 0x8144438cdb1a92) (w 0x80444d871903b2 0xe4446d88d70dba 0x13c7798388809f 0x185c5c688d2809f)) (q (w 0x1bec34e869f0c3e 0x23641c4868b0df2 0x13a42df469f8d6a 0x161c31486270d96) (w 0x18340d6860b0b66 0x10cc46d871911a6 0x118434f8267088a 0x233424a849718fa))) (q (q (w 0xf9401a84c907be 0x2364288851307ce 0x1aec35a8aa311a2 0x27d44a5804f0ce6) (w 0x1fec3aa87e31032 0x352440187f70ff2 0xe4446d85770e32 0x21c40e481d9023e)) (q (w 0x336c100889b040e 0x236a01ac205110e 0x1c6451a88d50092 0x336c2cc898f009f) (w 0x4e4600800a8393 0x2b722d9c6bd0276 0x16fe1418c010d76 0x1ad41e286b30359)))) (q (q (q (w 0x26f464b85988d3f 0x10cc306856d103e 0x234439585a3035a 0x74c01a8a3703b2) (w 0x235c371838904ce 0x2d8400581050d3e 0x16fc23d88d30b66 0x1a7e5098a230172)) (q (w 0x6b43aac4631a19 0x11ec00581050d3e 0x2e45098a230b7e 0x199c6d983168b7f) (w 0x26f4299859c8d3f 0x1b8c2d1860d103e 0x221c46781d911ae 0x20664688a370932))) (q (q (w 0x207e17f8c99042d 0x3be440f8d7311a9 0x234440c86b511b2 0xd4469869f140e) (w 0x10cc4438a2308f6 0x74c06f8871092e 0x1e64557469f8172 0x377414f82670d3e)) (q (w 0x4d401583cb053a 0x2e451188790276 0x64c127429d800a 0xa401584970172) (w 0x93e14e80050172 0xdf428786e51959 0x2a244b587e30992 0x20c468988db0f42))))) (q (q (q (q (w 0xf244678a371196 0xf7c20080df10e2 0x1e646d589391136 0xb5c46484450306) (w 0x3774169898504ce 0x7540ec829d02da 0x1e6206fc0b9049e 0x37e05c80df005a)) (q (w 0xa7e38c85770e81 0x88c4f582a915ad 0x14557822f15b2 0xaa414f88da8553) (w 0x157c24c81831136 0xc4016849719a2 0x144648aaf1226 0x93c0ea81d9053a))) (q (q (w 0xa740c980df0172 0x2e46628cc681bf 0x93c0388aa8849f 0xa7605c84950926) (w 0x1214554806d1821 0xa7405c841d049e 0x8ea14ec0df0b7e 0x8744f187710eaa)) (q (w 0x1c4148800b155e 0x16fc05c829d092e 0x118c3b842a981be 0xaa466384470016) (w 0x37c05c829d092e 0x2e41278798853b 0x29a2127c29d01be 0x37c14e824f050e)))) (q (q (q (w 0x37e14e80b9019a 0x2192127c2ff1599 0xa761f382879d76 0x297a154c6e311a5) (w 0x1076622828509ca 0x13e51b8723009d 0x15ac2b484fb1dd1 0x232421980830326)) (q (w 0x28b45f188c1156a 0x118e1f3850b0ce6 0x322c00a89df11a5 0x3b40848515025a) (w 0x2cc4da87e5101a 0x2a0c4608a170f9e 0x34f460084c90866 0x6e41588193035a))) (q (q (w 0x23341f388870ce6 0x168c5f5412d81be 0xbbc40687d3048e 0x1b94689886110ca) (w 0x204c09688c91aea 0x15d46fa83d50ea6 0x1e843fb8a2b0ada 0x232c43884a108c6)) (q (w 0x7f410282031136 0x14c4468888707ce 0x323c66d852d0a5e 0x76402780df119a) (w 0x232c6b683c0825b 0xe641c883950446 0x1b7446988db050a 0x2f8c46489611b36)))))))) (q (q (q (q (q (q (q (w 0x159c0418ee6848f 0x40c0848a170ad6 0x12160c98c8b15aa 0x174c3dc869716a5) (w 0x10d421b85d10e6e 0x1ac41ef83e10592 0x424041850f0712 0x297c0768d250992)) (q (w 0x12144698bdf0b5e 0x64c60082470112 0x142c3398be31192 0x1f8c51688030f56) (w 0x118c46886b711b2 0x764096859d0fee 0x37c466804f0942 0x3b631b86ae8113))) (q (q (w 0xc41df8be30f41 0x11ec6b08bde848f 0xb260c98a171802 0x91e4658ef9048d) (w 0x2ab46a781910521 0xb5c24c81d715b2 0x259c08f88db11aa 0xa7459a8e111c02)) (q (w 0x1b9412386b711a2 0x226c16488c91aea 0x81c05381ff1196 0x4b404488710406) (w 0x13c06f88cd03b2 0x2352044c50b0ce6 0xf2c66d83051c22 0x226c005888703de)))) (q (q (q (w 0x75459481011506 0x23340538bed157e 0x4b6706804f01be 0x27846a989b51cb9) (w 0xf860278966848f 0x4b443884a11c1a 0x37c46680890dca 0x354c4da8b28886b)) (q (w 0x7cc443889b13c2 0x221a231c2b103ee 0x118c21a8cdb048e 0x224158812d10e2) (w 0x273c0e842478dca 0x26d45b08d84886b 0x284c0e98a0b03a2 0x232404480df0562))) (q (q (w 0x2cc1644089848e 0x142c33980df0112 0x26d2044c2471192 0x4dc6a981d5031a) (w 0x91e46782b11362 0x1674250812d10e1 0x13c06f88cd03de 0x4b6123888719b6)) (q (w 0x74c0e881391369 0x2f8c3fb812c848f 0x284c44d88c90dca 0x13c1588247139e) (w 0x3442096c089119e 0x224467812d0166 0x221c5b388ca825b 0x91e0188203040e))))) (q (q (q (q (w 0xefc17282eb18c1 0x221c10288cb1a26 0x259c2cd8cdb1bea 0x162c12388710942) (w 0x1b945f187a10fee 0x91e0ec804f0062 0x233454788d9066e 0x4ec0eb812d01be)) (q (w 0x32340598089119e 0x233c059813b03ae 0xe6c46442c98112 0x1fdc1f48be311b6) (w 0x336c250859d12b2 0x7fc4438ef910e2 0x19cc02781fd0402 0x23340448a8f11b2))) (q (q (w 0xcde09681d901be 0xfa62b684e30359 0x28b435884331585 0x21c41f4859b0fee) (w 0x75c0418cdf014e 0x284c60085b30016 0xcdc44d82471192 0x236409681d90592)) (q (w 0x19cc04488cf151e 0x13c06f88cd0562 0x240c5841c8113 0x4b604480df11ae) (w 0x3940c083d70101 0x8bc00f80290bf6 0xa0c169866f0016 0x235417b8aad060a)))) (q (q (q (w 0x337c250849f10e2 0x37c46682b10932 0x22446b86b50d76 0x2af450b401f825a) (w 0x2f32096c12d143a 0x47c58b81d908c6 0x13c00f8193025a 0xf9c35e86b513e2)) (q (w 0x233446b86bb11a2 0x7e0448aa301be 0x4b644d81ef110d 0x7640418b290ef2) (w 0x1f440278b17156a 0x1ad44f885130fce 0x1aec46883e70d7a 0x2a8c06f88cd11ae))) (q (q (w 0xc146a7418b8112 0x128424f887111aa 0x1b8446d818b0932 0x37c466829d1226) (w 0x1aec4688aa3009e 0x235c35e86b513e2 0x7c46480310112 0x2a6c11281a08317)) (q (w 0x221c46582d30cde 0x7641018207060a 0x127c0ea887111aa 0xac424c8cdf0942) (w 0x1af435a89f111b2 0x235c35d88d107ce 0x22455180df119a 0x47c00f88c90062)))))) (q (q (q (q (q (w 0x2c7c40141a18316 0x81c2ce88cb1df2 0x29c72f81d503b2 0x1af435a89f1009e) (w 0x2324018808911ae 0x6840c5811f003e 0x2efc5d787c8814f 0x313c28783d3099a)) (q (w 0x1fdc3738a2d0fc6 0xc41f3859d12ce 0x226c05989ce848f 0x7640f981d103aa) (w 0x6840538871048e 0x7c464818b023e 0x1aec35a88d113e2 0x22446b8aa30d7a))) (q (q (w 0x7e06f88cd009e 0x22636e869510bd 0xefc17282eb1d49 0x12ac50440a78782) (w 0x7741df40df894e 0x2cc20c5c1b91ab6 0x18320d0ca371aba 0x2b540c742c997f6)) (q (w 0x1a0c359856685d7 0x8940ba42f78d6a 0xff42e841758ba6 0xfa617f8b6e866f) (w 0x139417b8c8b0789 0x2f3c35643fd832a 0x118e31c8b4e883b 0x39223dc82d1691)))) (q (q (q (w 0x1161ee8045084a 0x7144f68c1f12f9 0x1c1c4ba4425896a 0xddc29e89ba890b) (w 0xdde3838099090a 0x12164f68d970445 0x6fa266c4451aad 0x1c1c018853d9d72)) (q (w 0x6543f08a5e8b67 0x11ec53145bf8012 0x17ee01f816688f7 0x9766a7825d134d) (w 0x235c341c6e51191 0x1ac622289388d3f 0x1c1c1708a150989 0x9444c246b38e1e))) (q (q (w 0x2fb23a9c28505a2 0x26323aacd591426 0x1de60b08165085a 0x3063f681c50181) (w 0x1c1c691816d0a79 0x120a29ec2e10e1e 0x79476248138132 0x22c4ec836e9033)) (q (w 0xdbe387870705be 0x15aa40fc20f01d5 0x2012416c5691566 0x14cc4344831893e) (w 0x25942ef851090d3 0x36f24acc8610fca 0xecc465498d88ce 0x276651b8865136b))))) (q (q (q (q (w 0x277e49682e111f9 0x24824f5c2850c2d 0x342a490c8e30dc2 0x188447a4a07945e) (w 0x197c32c89df05c2 0x4040ea49df946e 0x34f2509c0b91366 0x235250ac56d088a)) (q (w 0xf2446d8a251b4a 0x1f841c88db91752 0x232470681d911a6 0x2fd44164a1b8062) (w 0x187c6b188d50092 0x26d470681d90c2a 0x286c22289d519b6 0x21c43ed888719b6))) (q (q (w 0x26d47068201040e 0x235431b841a9437 0x234430a89070c3e 0x1c3c38586bf029a) (w 0x1c3c33989c911b2 0x76401888c9136a 0x30dc46b441b9c1a 0x27d4222841b1393)) (q (w 0x7243fe87f9148a 0x81c43881d9142a 0x1f6c4438a1b0402 0x26d470680311192) (w 0x106e45788bf119a 0x36e446b8bc311b5 0x106c3f08eaf0722 0x23240ec870f0e16)))) (q (q (q (w 0x236429f80090062 0x1f6c44388cd1436 0x22bc45f89b51c1a 0x2c01a8e4a8837) (w 0xc446489b50836 0x22bc45f88cd1c1a 0x2d401a81d68837 0x233401888c90836)) (q (w 0x22bc45f89b51c1a 0x22bc01888c90326 0xd400f88ae806b 0x1be002806e806b) (w 0x357420dc391047d 0xc446481b90e17 0x118424a4035806a 0x2ac24a47f9892e))) (q (q (w 0x286e264850e942b 0x1a3250ec57f1835 0x59c10b4a23870a 0x28ae1cc864a944b) (w 0x28d605b84010ff1 0x2002530c5310b31 0x235a549c70f0e0e 0x135c6794aa98552)) (q (w 0xf9c50d4aad87b2 0x39401d82129437 0x29446340e781ce 0x6fc5ca84829567) (w 0x1fac3f389810fa2 0x2c2a3f3c70f0a1e 0x2afc0054abd8992 0x2b664f08d591587))))))) (q (q (q (q (q (q (w 0x213400589b31afd 0x7440e980690046 0xe6470481930712 0x244c1cd81d90722) (w 0x2c6e0c98bec95bb 0x76c0f58e1710f6 0x229c11183611122 0xe3c1c6838b03b2)) (q (w 0x394458d8880963f 0x22b44ff889703d6 0x27dc1e68b1f0dbe 0xe3c1c6838b03b2) (w 0x2c6e55f8a9493ef 0x39444408b1f8326 0x22b44ff889703d6 0x21ea4ffc38f03b2))) (q (q (w 0x76c0f58e17163e 0x229c11183611122 0x2b740ec89ff0dbe 0x244c1c7838d0716) (w 0xc340f9887a83d7 0x22024ffc8a70446 0x22b4111830d03e6 0x7ac1e689ff0dbe)) (q (w 0xe2c1c6838f13ee 0x7ae4898add03b2 0x22040c987551635 0x7b40f888bd112e) (w 0x2a3aac1d903ba 0x2e403480231afe 0x225e59481d1109a 0xe2444b81e91c2d)))) (q (q (q (w 0x1d544568189072e 0x2b7448981d911fa 0x3a6470b475583d6 0x6241cb8389112e) (w 0x1b7c56e891303b2 0x21ea44bc1eb0eaa 0x7c470b889115b2 0x225c45381dd03da)) (q (w 0x7643aa86df11ea 0x1ab20f5c1eb15ba 0xa046a541f18092 0x76e0ed8e1a8d5b) (w 0x379a3aac7191a91 0x15fc62f48918776 0x1c6e38d8e9c912f 0x3b72456c72514c5))) (q (q (w 0x7f449248f583fe 0x27de3918c3c924b 0x3b3240cc3b51031 0x1c8c64849ff8062) (w 0x28c6518803494c7 0x1292237c46f1d01 0x3b8c01a44a58e46 0x2c6e3908dd695bb)) (q (w 0xdba58fc2ad13d5 0xc470041e583ca 0x262e1dd898a86df 0x37aa5a4c72318c9) (w 0x1c8c6254b4f964a 0x271e0f389c696cf 0xff223dc72708f5 0xc41bb43fd8d7a))))) (q (q (q (q (w 0x1076024841c86ef 0x19221e3c3c70399 0x1c6459a46499456 0x2cd638a8bc29457) (w 0x34e2392c7251731 0xf6473a4b8d8e3a 0x2f0e3918ed49733 0x7220adc20902b5)) (q (w 0xecc3a841c983ee 0xbae00482ea8ea3 0x318a1d9c3b3077d 0x1c9c5ec4bcd8e4e) (w 0x1ace0f486b28e4f 0x167a5ebc3b51001 0x1c6476847218e42 0xef451b83c08e33))) (q (q (w 0x7043ae87a10783 0xac43ed4bd9876a 0x1c7638e8e4097db 0xff2044c7150111) (w 0xf1c69d43fd8656 0x1c5636e8b34878f 0x1d6a391c7231c21 0x12f45cc475b8012)) (q (w 0x2cd61dd8bc2897b 0x6fa1dac3b50e4d 0x1c9e04582df128a 0x1a424a2cde311a5) (w 0x2dc566469185ee 0x2e6609a8d16959b 0x23dc2ea86bb11e5 0x357c47d82ff0da2)))) (q (q (q (w 0x1f8c3d5883f077e 0xb4c44685110fd6 0x7ac554870f0e0e 0x3be41c483950a16) (w 0xf1426489450722 0x47c2858aa905ee 0x2aa435a81d70052 0x2f0e0eb850b027e)) (q (w 0x4141e287010acd 0x1ad428581d71786 0x297a5e1c9451552 0x2f0c05c80b3129e) (w 0x64c1c482831552 0xe241cc8bb68167 0x142c4a280b30326 0x23ec2988b4c8167))) (q (q (w 0x2ede4f88510929f 0x253c3a887a10fc6 0x47c10184c90d6a 0x1c40eb81d3194e) (w 0x1c1c45f8bcb109a 0x2cc28581eb1552 0xe244a283910732 0x1394772484d8326)) (q (w 0xa0c5cc800b0262 0x2aa40c98389109a 0x60c52d40b38166 0x2ce0598912909b) (w 0x253e48983911289 0x39f252dc6b51551 0x296c46c4b99832e 0x3bdc1658ea294b7)))))) (q (q (q (q (q (w 0x2c42183e710e2 0x20bc46a88d10446 0x10cc2308399070a 0x1b0c1ee857f1512) (w 0x6540cb816d0d76 0xf5c3808b0a9087 0x11d40f5870f1086 0xbdc4a286a70d52)) (q (w 0x296c361850b078a 0x2cc45789131552 0x210e16c8b7a8d53 0x1fdc3f18d7b0a1d) (w 0x1c1c2988a6116f7 0x132452d81eb1552 0x27ba5e1c6a90ada 0x35ec3f349ef8d86))) (q (q (w 0x23643889ef011a 0x2c33682af01cd 0x26445f8b99060a 0x23441f387e70106) (w 0x139426487ed0d76 0x2dec53140e789b6 0x2341cd80e711aa 0x13245e180b3115e)) (q (w 0x253c55481eb1226 0x27c452d89450d52 0x23652d86c30a16 0x296a073c94f1195) (w 0x23446642af93de 0x30c440088448d53 0x15c425487b90aae 0x155e530859d08b2)))) (q (q (q (w 0x252c4ae86931a0d 0x23442ea85570ff6 0x2aa4339870f0e0e 0xd3428586eb03d6) (w 0x2514489839b1136 0xabc35d8a5b11aa 0x155e0738aa90d52 0x2aa435384db0789)) (q (w 0x296c361850b128a 0x1c142358b3c8d4f 0x155c4f246bb928a 0x1a4c15781eb0e1e) (w 0x296c073800b0d76 0x2aa44898bad1d06 0x2c63886a9087a 0x2eb4353843d1d06))) (q (q (w 0x1aee55489130d52 0x29846fa816f0e4d 0x22fc16f8bd71006 0x2acc4638871016e) (w 0x714591800b001a 0x5be205870f0e0e 0x155c573869313c9 0x7ac387889b02de)) (q (w 0x2eb415780e714b6 0xf74489839b1552 0x1aa44a286a70d76 0x157c604869082df) (w 0xabe0b78aa90ab6 0x4a40b88729014d 0x7040df88710256 0x24e461b80830f12))))) (q (q (q (q (w 0x200c3d58981055e 0x233444d89ed14c2 0x7ac554870f0e0e 0x39c0468a5b1226) (w 0x25140b785830ada 0x233a046c0b3115e 0x236554808d0d7a 0x15dc29f81ef0e29)) (q (w 0x39e1518a3a8167 0x5be24f862117dd 0x259c718829f1145 0xa8e6ce8e5283d7) (w 0x51e4b3814712c9 0xabe6ae841b1405 0x106e6cb825d0445 0xb322abc9df11a9))) (q (q (w 0x2405e427d84fa 0x371445f46a7800e 0x1aee1e688ca8d53 0x24aa35eceb511f5) (w 0x1d8c0df47e78e46 0x20064c488d48ff7 0x211644989bd10c9 0x228e45c82ef10d9)) (q (w 0x23324a7ced3037d 0x38946c1495d8e46 0x2404482888b1212 0x42a482cead1117) (w 0xcac655410b8266 0xf9c287432b832a 0x15a4695856a93bf 0x280e1ce8cee93df)))) (q (q (q (w 0x204661487931021 0x234251dc4471cc9 0x127c4774a5b93be 0x23e446f4b7b91ee) (w 0x23e64af81be91bf 0x2faa5ccc2ff1b9d 0x1ad434f4bc388a6 0x143c4a988d08d3f)) (q (w 0x234459788d88d6b 0x2cbc484495391aa 0x1c1c32e849f1202 0x298c4f989de8e0f) (w 0x1f0e3e1894293e7 0x16642ce849d16d5 0xa662098298965f 0x197a209c8a31285))) (q (q (w 0x1f362ea8ab50f9a 0x23ea451c88d13b9 0x28dc47b88f318d2 0x21943b18e9493bb) (w 0x2fd61388c6c97df 0x26525fdcb6f117d 0x36cc45f4c09861e 0x304e17f8cd2981f)) (q (w 0x357451b84131161 0x28de45688d48827 0x30a645c81dd1151 0x242261bcaa912cd) (w 0x14bc6fa47e78fce 0x23261ec59b12b6 0x16f2194caa90652 0x2c52121c24d0486))))))))) (q (q (q (q (q (q (q (q (w 0x118a235cd9908d6 0x71477f446387b6 0x2b432f4c4587ba 0x322056c4170832) (w 0x1d344de89f7033a 0x168c4714417895a 0x14c44b3441991ca 0x313e44b8bce9897)) (q (w 0x318660c8ee107b9 0xc52631c7d30905 0x22fa632cd4f04ba 0x26646454c69816e) (w 0x17c2288bfe98e3 0x2ffe0fa8af288a3 0x259a025c2630095 0x2ca24b3c4a103ee))) (q (q (w 0x25da52ac18314aa 0x33426d8db517ce 0x1bfc32f4b2987b2 0x323616f8bd68dff) (w 0x21f643e808b1171 0x1dba155c2ab0755 0x32c458243ab991a 0x32663f485109923)) (q (w 0x2d9a555c0231555 0x1f8c2874cab85c2 0x414080877c998b 0x140588e8a8203) (w 0x34166828c8a9a0f 0xef44da889513d1 0x1edc68f4d1185c2 0xd341a9862a9a2f)))) (q (q (q (w 0x26244df8a628c57 0x26fe58f82c29313 0x1e7a58fc1371dbd 0x12c36d4d238402) (w 0x2bac1c68e9a9a57 0x39c3bd4d39879a 0x1ffe3ff859a81cf 0x194c32a8c2516a5)) (q (w 0x27a42548b6a96a7 0x1e7c0054c2592ca 0x2bb65bf8aed0f3f 0x2aa24dfc285137d) (w 0x14c43aa4d498efa 0x356e3088c429aaf 0x36fa3a3c72d0e8d 0x13347334d5f8c3e))) (q (q (w 0x18dc25d8d4e9ac3 0xb741a88bd29ac7 0x15b45ee814086a3 0xf9c298851297a7) (w 0x15b476b847e97bb 0x35b62b585670866 0x10cc3fb86fd0ac5 0x5b40df8eeb0eba)) (q (w 0x540bd46fd9ada 0x289c5ec872712ea 0x3234401859b0aee 0x31920bdc08b05be) (w 0x3a34005472798e6 0x167c3ac8298944f 0x15dc4328a2b053e 0x1d660bf8a0a8533))))) (q (q (q (q (w 0x17bc11882ff0911 0xa401189848913 0x319624f829e9417 0x363a639cce512f9) (w 0x273212bc21d04ae 0x4a42868baf1756 0x35d676785389ae7 0x30c438b83390b3d)) (q (w 0x30c61058e5a8673 0x2ba43db853712c9 0xb9425584a70436 0x25843d08c9d1636) (w 0xb4c03b849485cb 0x2e6c000843a894f 0x2fac3c9873f07e6 0x14dc2ba8b511412))) (q (q (w 0x26f42ce859b0b16 0x1e9c3d48a2d148a 0x1df2000c49f0f42 0x2a1f9caa917e2) (w 0x129c33747718ee2 0x1e4e1fb8cf4894f 0x1fdc2898c550b39 0x2c6e3af875d0fca)) (q (w 0x185a26fc23509bd 0x1dea2e2c66b0b8a 0x10cc43146638cc6 0x39ac2c184c90ad2) (w 0x3b2c2b44b9b82da 0x19fa5f5cb130866 0x1ca43d8831f099e 0x18d441388211046)))) (q (q (q (w 0x4c14d824b0ca6 0xb0415d841100b6 0x203c3b7878500aa 0x115459888370e26) (w 0x1dba18fc5a30592 0x2abc45f44cf9552 0x1c5e34a87168f63 0x21fa411ca2d1d91)) (q (w 0x21c251fca3f1532 0x235446c88d1120e 0x22fa483c7fd148a 0x23c45f4a999a16) (w 0x81c1f388711462 0x76401a803311a2 0x1c7e38f859c9463 0x26743b2817310e5))) (q (q (w 0x125a439c7651bbe 0x174c6814c558866 0xdee18e837a9af7 0x235a6c0c31311b9) (w 0x34e470146818d02 0x32bc3a98c769a73 0x1fec4324d85850a 0x2344cc8aa88ff7)) (q (w 0x250a4ccc009000e 0x2aa602788f71852 0x1fea6c7cc8b117d 0x22123fdc04f0132) (w 0x22160dc8e1f0742 0x1bfa6ccc30117f1 0x10c445f46ff809e 0x367614d86308863)))))) (q (q (q (q (q (w 0x217a6d8c05f0e69 0x1f245df8bab08aa 0x120402d80970e6e 0x13c43287d31182) (w 0xdce17c837290bf 0x2efe2238be71c79 0x36f642982071b89 0x16ba2d4c5a911ad)) (q (w 0x1a3c46b45af8ce6 0x1a2634488d68d1f 0x235a345c68b11ad 0x13c1e146858d0a) (w 0xcbe339832e8787 0x16622cec04f0b39 0x13c3674599809e 0x1b4602786d08d9f))) (q (q (w 0x1b32365c04f0d95 0x136c46b46cd809e 0x139e33984e689b7 0x235a272c4e511ad) (w 0x13c32e46878d0e 0x196602786588cbb 0x196a37dc04f0df5 0x13c37b465b809e)) (q (w 0x166e027859a8def 0x1be22cbc04f0b2d 0x13c1df46f9809e 0x197e027865e877f) (w 0x1d924ddc04f1375 0x231446b4765809e 0x1e6e339879a918b 0x2a7a2d6c6730b59)))) (q (q (q (w 0x13c58b4a9f809e 0x25960278964962f 0x1f2a595c04f1655 0x1a9446b47cb809e) (w 0x2c760278b1c8d4b 0x2582357c6730d5d 0x13c4b14961809e 0x179602785e492c7)) (q (w 0x21823b7c04f0edd 0x13c5984861809e 0x219602788649663 0x1a8a389c04f0e25) (w 0x91446b46a3809e 0x2676027899c848b 0x2f525f0c67317c1 0x19cc5cf4bd58ce6))) (q (q (w 0x2f8e0278be2973f 0x328a62fc67318bd 0x311c46b4ca3809e 0x317662e88d6988f) (w 0x235a4bac04f12e9 0x34b446b470d8e1a 0x34563398d149a5b 0x344a600c6731801)) (q (w 0x13c4b84d13809e 0x300e0278c0292e3 0x33526cdc04f1b35 0x13c3a04cd5809e) (w 0x216e027885a8e83 0x250a497c04f125d 0x2eb446b4943809e 0x2fde0278bf6975b))))) (q (q (q (q (w 0x164a15dc04f0575 0x13c6364593809e 0x2526027894898db 0x389a2c4c04f0b11) (w 0x13c4494dbf809e 0x25a602789689127 0x25fa6e7c04f1c6d 0x19cc474497f809e)) (q (w 0x375e71c88d691d3 0x364a53ec04f14f9 0x19cc5a74d93809e 0x1fd602787f4969f) (w 0x11ba5a6c04f1699 0x19cc44b446f8ce6 0x377e3398e06912f 0x34a23adc75b11ad))) (q (q (w 0x13c4e34d298ce6 0x138627088d6938f 0x235a56ac67315a9 0x13c5eb4de39d5e) (w 0xa36339828c97af 0x235a5efc67317bd 0x19cc77443c5878a 0x68e33981a29bcf)) (q (w 0x3b20c5c04f0315 0x13c4c140ed8ce6 0x37ae0278e9c9307 0x235a3a8c04f0ea1) (w 0x13c44a42f785ee 0x29e02780a6912b 0xb2214ec04f0539 0xff446b42c9809e)))) (q (q (q (w 0xbae33982ea87fb 0x91a700c04f1df9 0x19cc60d4247809e 0x29860278a609837) (w 0xa1a4acc04f12b1 0x13c0f54287809e 0x28763398a1c83d7 0x51a572c67315c9)) (q (w 0x13c33e4147809e 0x1a4634888d68cfb 0xeca151c04f0545 0x13c68443b3809e) (w 0x27be33989ee9a13 0x2fba4a7c04f129d 0x13c4224bef809e 0x1f0e02787c2908b))) (q (q (w 0x1f322cfc04f0b3d 0x13c1bf47cd809e 0x2cbe0278b2e86ff 0x30de339804f186d) (w 0x235a61ec04f1879 0x13c056432b8656 0xd460278350815b 0x5ea1d5c04f0755)) (q (w 0x13c5fa417b809e 0x1ffe02787fe97eb 0x235a688c04f1a21 0x13c6464c7198e2) (w 0x35b60278d6c991b 0x35225f8c67317e1 0x13c4b34d498ce6 0xa66027829892cf))))))) (q (q (q (q (q (q (w 0x309246bcb2911ad 0x19cc6274b29809e 0x1bf602786fc984b 0xb9219cc04f0671) (w 0x13c00042e5809e 0xfce33983f28003 0x312a58dc04f1635 0x13c18f4c4b809e)) (q (w 0x19cc02784ce863f 0x13e0278872899f 0x1d02339c3031a71 0x302a439c8ef0942) (w 0x240c605c7130b46 0x152627c0351202 0x20c5434d398baa 0x13de25484f6950f))) (q (q (w 0x2a703c49f1655 0x75401380671452 0x7bc4b240278a52 0x64c44d86831c23) (w 0x38342a488870306 0x115a70dc52b0ada 0x15b44f688db0c1e 0x15740138e1b1c1a)) (q (w 0xc4c1d18b38804f 0x7cc46a88cb10e2 0x161c4b2884103ea 0x14ac2b68e0d0aaa) (w 0x236c2bf889b0a02 0x60c0c986830c1e 0x15b44668e0d004e 0x77c4b2402791b2)))) (q (q (q (w 0x157644d8e0d115e 0x21c418981590799 0x7cc46a88871196 0x259442081ef03ea) (w 0x2334013852b1c1a 0x14ac341855d1136 0x72c56440278ada 0x2b2620f89ec9083)) (q (w 0x2bdc24a80b514d1 0x9c56489371082 0x183c46d852b0aba 0x3834341856d11b2) (w 0x22bc4d88886804f 0x9c4b281df03de 0x3834285852b0ada 0x221a013c6831136))) (q (q (w 0x1a0c013854b1c22 0x226c706852b0ada 0x232c77c83be804f 0x1eac4f685490722) (w 0x14ac2b685991006 0x21061c888ca8abb 0x28aa2aec55d03ea 0x183c46d4a6983de)) (q (w 0x15b435c88d90aba 0x1f6c2ac455d9136 0x8fc2c3801f07ae 0x14646b645598a02) (w 0x81c43884a1011e 0x7c0c988bf1a76 0x2b260e681d9006a 0x2b2457bc3911ab9))))) (q (q (q (q (w 0x232a2acc55d0ab2 0x7c57b415782ae 0x2b241c88d3a9593 0x3462564c0311192) (w 0x13e42738de71a52 0x15dc56e8d6d0866 0x81c43884a1011e 0xd423a88bf1a76)) (q (w 0x23240c98e0d03b2 0x8fc35c801f0062 0x2b2644d8ac911b6 0x1c2c00f87db0aa9) (w 0x34f2385c0311192 0x1fdc516847f0866 0x21c4250808f0b3a 0x22fc6a68d3b040e))) (q (q (w 0xd401888c90a56 0xaba56ece0d03b2 0x156456e82af803e 0xc44648ac90e16) (w 0xc0c1c68a588ab3 0x236c469871711aa 0x187c37b470b8ba6 0x2b76181866b1593)) (q (w 0x26fc2d686f51751 0x1b2c2e9870b15ba 0xf3c4b0883f109e 0x14ac1c888db0dba) (w 0x28aa37ac8d90ab2 0x156444d852b0dba 0x28d4742800a8e17 0xf84466849914ea)))) (q (q (q (w 0xaa253ac52b0e46 0x317c46a8a7519b2 0x236c2ac855d0a8a 0x7c45781dd0e16) (w 0x29d637a88cb1136 0x235463080011199 0x1b8c6128cd9077e 0x23642ac850b0552)) (q (w 0x22bc0ee870b11b6 0x29d4279889b003e 0x13cc39086f51196 0x1bd446581dd14ea) (w 0x22bc2ac889b11b2 0x30ca000c6b9003e 0x12b4466887107fe 0x183a0eec4990e46))) (q (q (w 0x156444d83ff8aee 0x1c82371c95511b2 0x360c46a8bcf0552 0x14ac2a288871df2) (w 0x37a237ac8cb11b2 0x127c4668c1d0552 0x235417085d516ce 0x1bd41eb83db18be)) (q (w 0x232c0fa870b11b6 0x1afc46885ad0dc6 0x445f86b911b2 0x156444d852b0aba) (w 0x13dc44b88d48003 0x25941f0834d0ae2 0x14ac46c859f06de 0x7d446486830ab2)))))) (q (q (q (q (q (w 0x1b5c46a455d9136 0xf841a584f70932 0x7d4295859f06de 0x23242ac85710ada) (w 0x152c443889b0d06 0x7d44b280010aba 0x226c34185590a56 0x167a2aec8db0002)) (q (w 0x150c2a28ef903ea 0x226c1de86830ab2 0x7d451546e38002 0x226c34185590a56) (w 0x1576371855d0002 0x11da371c3d71c75 0x9bc34c8e150fb2 0x302c5dd860704ea))) (q (q (w 0x20e440688d11df6 0x1f743898ad310c2 0x17fc504873f0e66 0x233439188d488ef) (w 0x142c35f84768deb 0x1c2e205852b07c2 0x234c5e78afd0de9 0xf8424c841f0e16)) (q (w 0x2f3c37a470b8a56 0x3bea4aac52b1832 0x234c57386071812 0xe7c219822312aa) (w 0x140c26b8b091512 0x187c371870b07ba 0x15d42b88499173e 0xf8456988db0ada)))) (q (q (q (w 0x23643898a6912ca 0x1a0c46485590a56 0x5142ae88cb0002 0x1c2e35c889b03de) (w 0x15b401381d90b31 0x23245f187f70a56 0x386446a40278002 0xe8c4d6835b19c2)) (q (w 0x77c0f988af10e2 0x2cfa2cbc5990b2e 0x22bc438865d05ae 0x16560ef81f30b2a) (w 0xf840ee84a908ed 0x234c083835b0b2a 0x187c31e84650c8e 0x15c444b88d5173e))) (q (q (w 0xffc46d80270b2e 0x23645f187f71056 0x221c2a2854b089e 0x1a0c2ae88cb0e16) (w 0x14ac28580011192 0x112000c5591136 0xc1c13283ad166e 0x2b5c35b86d90446)) (q (w 0x2ac4325898d0d5e 0x2b9c28183dd0856 0x2b9c2818bd50746 0x23344388c1b18c2) (w 0x1564328872315ea 0x14ac2ce84990ada 0x9e00083910d06 0x22fc1818cb70cdd))))) (q (q (q (q (w 0x182c30388511df6 0x234c3418433033e 0x2bc45ea40458c3e 0x1a0c3898ad3008a) (w 0x2e7c00085590722 0x23540248c2b0092 0x12642b68001004e 0x2f82013c52b0b3a)) (q (w 0x143a022cb0b09f2 0x37d4365840d0cea 0xa5c33787390ba6 0xf04305860705ae) (w 0xf6427c8a890866 0x1fa46cd883f0932 0xd4c3898ad310ca 0x67e2958721069a))) (q (q (w 0x290430382371df5 0xf746208433083e 0x2b4c022819f17aa 0x16bc26787130f56) (w 0x30ac30f88d30552 0x156446c8c3f173e 0x226c2b68001119e 0x232c295859d0932)) (q (w 0x3bec54b419f804e 0xf7421986b700ea 0xaa44698c1b17aa 0x181c35b8efa80eb) (w 0x2bbc544861f0866 0x2b4c03a83d909f2 0x318446982a90e26 0x1d600085591836)))) (q (q (q (w 0x2d8c4688efb0985 0x114430846f101a 0x446785590552 0x77646686c311aa) (w 0x7721d6c6d7179d 0x233424e87b7102a 0xeb42b8857500ea 0x167424c88d5033e)) (q (w 0x1d62b6889b0a56 0x10cc30386551285 0xf6435b8bd51df6 0x234c60d86511722) (w 0x67e154871315a6 0x2f341a684f71285 0x3184154819f11b2 0x1d453188cd1836))) (q (q (w 0x14ac2ce80271196 0x15c42b680010ab2 0x2ad446840279136 0xa141688b6f0106) (w 0x1d616b82e1117e 0x31820cfc49f0782 0x11045ea41dd9836 0x67c46a8bcf07b6)) (q (w 0xe6411181dd119a 0xaa41c888cb072a 0x28b45f189611192 0x9c40187f70f56) (w 0x15b400088cf0ab2 0x67e56c8870804f 0x7bc0f988af110e 0x9c0eec1d903be)))))))) (q (q (q (q (q (q (q (w 0x7744b240279136 0x226c29583910d06 0x2bca1d6c0270ab2 0x1d40af441f8a56) (w 0x235424f8399083e 0x16643fb8a2d179e 0x7d44b282a90d06 0x232c2958001119e)) (q (w 0x226c2ac8027075a 0x11042bf8bd480eb 0x1d4466441f87b6 0x2594154841f18c2) (w 0x226c1d688cb03ea 0x14ac0008559004e 0x7cc0cf88ae8003 0x28ac44381d903be))) (q (q (w 0x1b7444d852b14d2 0x62ac800111b6 0x1a0c36e839b11b5 0x2c1a03ac001004f) (w 0x67e29588d91df2 0xeb64678a0112b1 0x6dc0cf84670a85 0xe3c1c988db0236)) (q (w 0x11c46d184f90736 0x46e00081891c1a 0xeb408d856d12c9 0x3834295888703c6) (w 0x46e000818900ea 0x235416b85d30ce1 0x1c5c0f489430d96 0xe3c46d88cb079e)))) (q (q (q (w 0x2584469883f0736 0x2364230844108ca 0x15142a4854b184e 0x62403a8e0d0a56) (w 0x2c1a1d6c11b0002 0xe6c0b088db0692 0x139c2a88113085a 0x15b408f8da309f2)) (q (w 0x3834295896512b2 0x233c000818900ea 0xe3c465446191b2 0x46c000846103d2) (w 0x119c4e24461875a 0x2c0c2c08c2709ce 0x11842a3854f0a9a 0x40c4811b075a))) (q (q (w 0x14ac4b2411b915e 0xeb62b680751c1a 0x30341838041103d 0x232c43881b5073a) (w 0x78c0f481e7110e 0x24dc4578001075a 0xe9461688da875b 0x258442788d90002)) (q (w 0xf32230c8cb1c1a 0xc7468b44678612 0x25cc38b85e10c5a 0x1bdc23388d50bc6) (w 0xd241268e0d073a 0x2c1c2b9856f0d96 0x11841d288db079e 0x2364000852b1196))))) (q (q (q (q (w 0x20e44b0884f107e 0xf02126ce0d10c2 0x25843d088d50cae 0x119e27b83c088c3) (w 0x31b41bc86771735 0x1fcc2bc447784de 0x25f446984770eda 0x1a5446d846711aa)) (q (w 0xd341a986930d2e 0x40cd86d10d96 0x20fc3d088d91192 0x1dbc3a188611072) (w 0x259422c871315a6 0x25843fb852b12b6 0x26ea233c8af03d2 0x119c2e984610e12))) (q (q (w 0x9340f4895b0932 0x14ac4b087a10fee 0x232445780751c1a 0x3552126c3ad0236) (w 0x14ac1f084990e46 0x232c7198c0c88cf 0x7645fc447783f2 0x20c3588dc48987)) (q (w 0x77c0b989f1129e 0x160c4f6889b14f2 0x23244898e1d0d06 0x140e45784990e1e) (w 0x323446684b310e1 0x1c7c46588030d66 0x29e40ef839113e2 0x12642bd85831136)))) (q (q (q (w 0x27c22a4c8d90ada 0x1c3446886ed14f2 0x23542a488db128a 0x2364234856d0932) (w 0x1526646884088d3 0x21022a6c7ed10e2 0x12cc46685598d66 0x153446a854910e2)) (q (w 0x226c0ef859b1006 0x22bc24c857b0b06 0x28422aec5030ada 0x29e41c6838b1d52) (w 0x236c36e88af1122 0x166c40189810aba 0x165628184990ada 0x233463e84b908d1))) (q (q (w 0x1b7428188af0b2a 0x3022cac55d11b6 0x15ac686846909b6 0x140c45782b118fa) (w 0x3062ae88db0dba 0x3044668d0b1b95 0x3c1c0b68a79119e 0x22bc387859510e2)) (q (w 0x26042ae88db0dba 0x166c3fb8a2d1006 0x36c2060c4990ada 0x11fc65280ef002e) (w 0x327454988911d92 0x232c3d58981145a 0x166c06088030fee 0x23642b684990e1e)))))) (q (q (q (q (q (w 0x22bc04c855d11b6 0x77c22f88ca8b2b 0x165447c445f83d2 0x15b424c870f0b36) (w 0x22bc22f88af0132 0x5ec46545958a06 0x12e422f88710182 0x16544668c7d08d2)) (q (w 0xdc42ae88db0dba 0x22bc24c870f0a06 0x21c42a488028183 0x15ec22f84b30b36) (w 0x5ee34f856d0932 0x11a646d86dd1d7d 0x5ee45780c102f6 0x2352234c4690181))) (q (q (w 0x166c401854d0ab2 0x1a7c234857b08be 0x15b445784990182 0x2362060c17b119a) (w 0x1fdc2ce417b9d7e 0x2dfc6918e4c88bf 0x221c0f78dc688d3 0xd6c5dc8b3e83df)) (q (w 0x7cc43845038746 0x77c45781ef0a06 0x7be6e381f51196 0x73c071807b1505) (w 0x35041d288ca8a93 0x2844e78a8c8a9b 0x3460e980d1013a 0x3442accd59139d)))) (q (q (q (w 0x38c0d5854881a3 0x2a0c21a40d181a2 0x346068809d0142 0xea421ac3a70445) (w 0x7642a680d10082 0x140c45740d183de 0x226c0fa81df1196 0x4b609680d181a2)) (q (w 0x221c1d281f91195 0x232a068c12d01a2 0x21c41d2812d83f6 0x3444388c8901a2) (w 0x77e5758c7681a3 0x232a0eec1dd1135 0x5845418d411712 0x350a0f7c1dd03b2))) (q (q (w 0x45c0d483070a92 0x38c074807b03de 0x772071c1dd03b2 0x350435d41a98362) (w 0x7640d481611506 0x37606e81dd00f6 0x232c6a088f51505 0x5ac0b089371712)) (q (w 0x2cea0d8c1dd03b2 0xc1c4658d410ab2 0x37407081b1022e 0x38e0ee81d901c6) (w 0x350446587c11819 0x38c0898b750363 0x33b40b041ef83ba 0x76406e81ef1db6))))) (q (q (q (q (w 0x6c206ec0e303ba 0x7640b081dd1506 0x6dc1d688c48363 0x1ec03580670286) (w 0x8c0d88009013a 0x7740ec816b02c2 0xc1c6a1407b81c6 0x7640d480ea8363)) (q (w 0x6c206ec07b01ba 0x2dd406e81dd022e 0x774071807b0226 0x3764dc81dc80f7) (w 0x73c4ab83410555 0x5740ac818102fa 0x38c5ba81d481c7 0x77406881d91a82))) (q (q (w 0x374465807b02b2 0x32546a040e380f6 0x1ec06e88cb03ba 0x3740ea8d4081bb) (w 0x2dd46a0415983b2 0x3740b1811302b2 0x3760ee80e303b2 0x37446589b900f5)) (q (w 0x110c239407b83ba 0x44c15683dd0016 0x7642b681b70232 0x183c53c40dd83ba) (w 0x34446d81d91c1a 0x6dc071c779187e 0x2dd4098811302ca 0x303446583691a82)))) (q (q (q (w 0x7740ec822101ba 0x38c0b240dd91b2 0x232c6a08b750262 0x6dc1a0839d0ada) (w 0x76406e8223022e 0x232a06ec8d903ba 0x3744e78d41181a 0x10401d804303ba)) (q (w 0x10e03d80cf01ae 0x35045ba89cf1419 0x76402184c31196 0x1ec06a803b03ba) (w 0x35044e781d28087 0x7740ec8c0d1196 0x10c03d80410076 0x96c54181608087))) (q (q (w 0x30346338cd700c6 0x10c43881dd03b2 0x21c409681dd1372 0x4b443840638086) (w 0x27ec005407b8086 0x764067c79d139e 0x21c40f388af124a 0x32d206ac1dd0086)) (q (w 0x3b6446a88d90546 0xe3c66b8e1d061e 0x71c4d88083181a 0x3440ec8e0d02fe) (w 0x12840f388af0ada 0x18c03d80d5119a 0x18e021887103ba 0x18c03dca831099))))))) (q (q (q (q (q (w 0x21c40ee81e7115e 0x1ec0ee40638086 0x10c0fd887080f7 0x128c6c688d281ab) (w 0x3034464830f11aa 0x232c0d9838f079a 0x53c0a9815101aa 0x1d640bf88bf03a2)) (q (w 0x34446d81d900f6 0x18c021887103ba 0x10c4388c67119a 0x79c06788ae80f7) (w 0x21c4031811300f6 0x10e0ee81d90086 0x1c744688b0719c5 0x11a444688db1c1a))) (q (q (w 0x38741e6834911b2 0x21c41838477071e 0x7640f188af03ee 0x10c44381f91196) (w 0x163a031c0d103ba 0x338c33788d10932 0x258c3e987e90d3a 0x233c46d8e0d10ca)) (q (w 0xd2446c8469111a 0x2334068838f1c3a 0x98403188d51a06 0xc1c23b8c0d079a) (w 0x78c45781f710e2 0x7e446581dd03b2 0x22fa031c043110e 0x2c1c031407b803e)))) (q (q (q (w 0xf3444688d90692 0x22bc183846908ee 0x7dc0f188cb10e2 0x236c0ec8e0d03f2) (w 0x10c44381dd01a2 0x7e41ce88ca80c7 0x18c021888703ba 0x18e4a288648087)) (q (w 0x33e0218e1d0b3d 0x193206ac6bf1421 0x290c46e8077058e 0x1de05582d30972) (w 0x35e10e827b0599 0x1c7206eca031a85 0x1a7c38940e38a62 0x1fdc4f88cc48227))) (q (q (w 0x114c26a84c51d7e 0x1f243ef843b07a6 0x24d42408baf00b6 0x17fc53c88cf0086) (w 0x44c4f8405b893e 0x28b43e887f714c6 0xc453c804300b6 0x279c0df405b9192)) (q (w 0x1cdc39d80931762 0xc43dc8a091936 0x162c24d81290256 0x10c46c89f11896) (w 0x21944de8a79119e 0x13b44ef41138062 0x23644f8811314c2 0x1fa453c88cf0086))))) (w 0x44e0188865137a 0x338c4688e1d1d7e 0x1179192 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14563901555),(1,220453289410566),(7,1188999232510689289),(13,8560262142083443318919),(15,1433759),(19,10537099379),(24,516155),(25,16174530623),(26,639039),(27,131949516365927),(28,131955422773392),(33,33),(34,70730277992247019632689267),(36,139104932995265),(37,128102769434758),(38,70427603630808318149271692),(39,3772914467097298528429610253934614),(42,13208386729564038815782),(45,581888037721107408458289963026),(48,1486230763086635051),(49,235312401694782),(55,1035945575932190859),(57,1135020365459718225),(58,14563631219),(59,623994626214472008344639209617),(61,1302574),(63,544755278406032920444406988938),(67,9664602193),(68,4612231017211466842174),(70,15704932475),(83,117277610963797497260277777),(86,279801350429790208583092281358),(89,563016481592549401),(96,995410427218190383),(97,117658348617879),(99,1892438),(102,129206509060238),(103,1135009365041332280),(104,2072609),(106,127004197453847),(107,1035930730445004973),(110,99516406693921),(111,213310893596689),(113,36876702119275416120705080),(115,614091105863399060789456642216),(118,76473708761182572816007283),(125,534854176828936409132123234440),(128,129206509035667),(131,14765605011),(133,64987511238522682488291475),(134,1049437680969285774),(136,62678001901639),(137,5030339673533386142044966780919831),(139,76169189337970850887098391),(141,977383934215307379),(145,869283249439776849),(146,15089576277628300705802),(151,3172948079714691530758),(158,1657386792527913033),(160,1504264403250921486),(163,623984045235574548371492814880),(164,8782503735888970096005641551355918),(166,1859799),(171,14564196415),(173,4462667441652123926058495919726737),(175,139100771680424),(180,534854175943384603354314457224),(183,37783101309046414865858589),(186,72846414545774203305271335),(189,983154),(192,842260552030011537),(194,120960373203091),(197,1441187618644811805),(199,1058448728715944075),(207,74961407567809698505580606),(208,228711304773754),(209,1135041810433212531),(210,4612194984015327518752),(211,70730646913613844503167147),(214,120960373448863),(222,10551816850933027127318),(223,10551816850933027127310),(224,10551816850933027094542),(225,215426352397781678270938529806),(226,132505379938511),(228,1585373177880715281),(230,12550668351),(237,10551929455767118389273),(239,7121235942204847161486),(240,886441239347235504525260152930),(242,37176867282106849570316305),(245,623986463087249806426324320288),(248,1139547611097399374),(269,222104838832168),(283,70126220951338424833982641),(287,16912728127),(289,1612345298024603689),(290,139104060350578),(291,2312449737063961341988688030334999),(294,1117012015338209395),(295,1085463728806281351),(297,76473450479738993033724076),(299,8634125667475641458857),(302,1139543212648169641),(303,1085481323139948679),(315,17531121683048928624328710),(318,8671005639326553186472),(323,4501401918585793134614),(325,837765199679455391),(326,8634040092485383184499),(329,1053948427355119754),(332,309521884457199294613930876954),(334,36876037923889975262691350),(335,4612235501566553227293),(336,12080996520),(339,515044717463179285298995609736),(340,15704481907),(343,1433663),(349,4501284803553461092390),(353,9298240006267967209642),(356,4501487493026295562282),(357,788223404620783751),(358,1035924683063902376),(370,2535603294399039144431019207426065),(372,8671005660219421343883),(373,1058448727440711795),(376,33851841631294956146851856),(379,16442933362),(388,132504104632497),(396,91277847263391892178780174),(399,168800327052468205535967923757864364359718),(404,128655411290235),(405,1099007514245226610),(406,12483715218),(407,98968060182643),(411,8560329705973458714759),(412,8295815049779761492790897161936928),(413,15385107005820423782420),(414,1058470170803527855),(415,116560246309013),(417,1058470171273437386),(423,977399330599723210),(424,36874635854224790242197529),(427,14161436786),(429,106115288629401),(431,9187577554574280925337),(437,1080969473349263407),(438,623996740321928744308330168472),(439,549474892626919453),(441,1085496714558021798),(443,304557128347483404903075020831),(444,1414197357163462698),(445,11585104780670016069658),(446,1414197357163397146),(447,4501487471584208085018),(469,36874635854224789638209553),(472,562985691509030944),(473,1441187618644942880),(474,37783433413497283649208351),(475,109415903936137792586604586),(476,932356185352691847),(479,1441187619047669792),(480,1441187619047604256),(481,11806208975238511067168),(482,74962403881174953736159346),(483,102816753762367),(485,96768768532615),(487,136347831410803),(490,216059672625224),(496,549487538420039712),(500,1085494515534741673),(503,25995004526041467670028294),(505,7637762792865307517043),(506,9335020891779043483802),(510,1116995523670335602),(511,563016481592819741),(515,968387183005720710),(516,1035947225669755014),(521,72542633438249969099472926),(523,1062186707632291951346557526030),(524,8634112156672665083962),(525,9335137998014611325100),(526,9335174030111171772494),(527,1139539912703975539),(530,1139543212648177871),(532,1135036313143730330),(535,131955220938833),(536,569514684244995685410338291758),(538,139099765014685),(548,1040445326933483655),(552,3911074576429740081158),(555,1761400),(557,87421577306235),(559,226505301557280),(560,72540050655354231070375968),(561,9187564045424532250829),(563,71334630036891721181675552),(565,1121528813870227632),(566,435806883542358030672054009992),(567,130306490867827),(568,120959836577949),(573,4169450592853186437152),(574,129206710657163),(575,1504246261309063182),(577,1504245711217672206),(578,9335137998013268852904),(580,8892371099300633370793),(583,7933036814230610911367),(594,1855545174051389472),(595,8892267506061763010702),(601,116562259992721),(605,9335174030111238922385),(606,72845750544066088493457553),(610,1585329197416046624),(614,129207784562827),(615,237510216015934),(616,34759827421229969580310534),(621,14295916658),(623,8671010148973494280327),(624,120960709116018),(626,14161174642),(627,963886882650996851),(633,136349642924089),(635,4169342507561641214001),(643,217903743633626957657296543758),(647,1540279456911474758),(648,1540279456911474710),(649,1540279456911376406),(650,1540278906820018198),(651,8117544791762399715482),(666,12618117929806504124441),(668,224306345377817),(670,3793251339715486174726322009661454),(672,36271058496239748084465688),(673,136903762043084),(674,119311441690777),(675,136903761952921),(682,136354006220952),(683,911200040096166707217247633455),(708,871585959134056323021737222176),(709,1585333594590093344),(710,67074571829279),(712,1012721393541556220450100592650),(713,4501361364196363853846),(716,193520221224992),(717,193520221159456),(718,193519952724000),(719,549474892828311584),(724,129208120270962),(726,15436898419),(727,15705333875),(729,2495016175345255454312837679366158),(735,1053955575053140115),(738,72846488553457116522037415),(739,8892380109248801398926),(740,7674777890850203615367),(747,8855148803289835233310),(751,10335526995),(754,931039717331005828323848421448),(755,297137346941367964621597106216),(756,297139463225581012236298698758),(765,65289410679054060817121415),(775,563016481593065534),(789,63140865403077904293563536420477870137),(791,128655343706227),(792,33853944816841031007174696),(793,37480722275694266527842348),(799,1139539913509134509),(802,1121528812594897041),(804,1080994218401956027),(807,1040437628540108969),(812,1657386792527921232),(813,1657386792527921200),(814,1657386792527724592),(815,1657386792259289136),(817,8892398124748231794858),(825,76171219020313594237935776),(830,4501528034769327603762),(832,16443531378),(833,12483256435),(834,134705409843314),(835,134704335839346),(836,15235440754),(837,15235178610),(838,842269899086971035),(839,124808731189362),(840,1017928976453288050),(847,16711630971),(849,931043344219167655751412547668),(850,1139547610761887858),(851,927828394523099279),(852,113261375897615),(853,76473745654660274002067614),(854,1085496717980688557),(855,9335169523761758765171),(856,129206509445262),(858,12618608887587232473170),(862,1116998271308333089),(864,8671005660219488985288),(869,1693419988130267224),(870,1693419988130267192),(871,1693419988130136120),(873,9335151512112028336334),(875,76473745654662473696542925),(881,136354006147224),(884,14757953772949051621434),(887,2535605770279560540633779604488224),(890,8855364963979938480160),(891,1711436586065756268),(892,1711436586065756252),(893,1711436586065690716),(894,63471557364638282770800654),(895,4501514517922997321776),(899,911198830801286072391768571952),(904,101716571029674),(905,28455157822),(906,4612231017210393067552),(907,4612231017211802509374),(908,479173070429004671535811057711659683528710),(909,11806479192865622130720),(911,1585333595194130464),(912,4501550525278331535392),(913,4501514509126837190688),(914,279805883901577742343670726688),(915,76473450479729097831727248),(916,213856219643910),(917,8486466158039661658246),(918,216055242899462),(919,218254266155014),(920,213308745809960),(921,220457719136328),(922,222652312666118),(923,224851335921670),(924,224853617901608),(926,8486335536606225973407),(927,3187019),(928,549489737443295264),(929,3547451),(930,186372858675272),(931,145686498721798),(932,3350797),(934,3514641),(935,3547409),(936,1441231049958219808),(937,1058448728514699406),(938,1585335794216992797),(939,4612167954170957512736),(940,788217906391654539),(941,968370688653090930),(942,3383583),(944,198094285300995596590237564945),(945,3514655),(946,4501284794756294164494),(947,218256548134952),(948,216057524879400),(949,14610379820359375208506),(950,220455571390504),(951,28992028734),(952,990879338726506630),(953,1918668573440592896006),(955,3186987),(956,66800678634040638034854036),(957,1049465168827113642),(958,129206710821018),(960,3481903),(962,3547439),(964,113809252556943),(965,3186995),(968,3350835),(969,1085494517682487497),(970,3350841),(971,932333094467453063),(972,129206509420686),(973,1103499570611110003),(974,932333094467477639),(975,7932820615057198104710),(981,3547457),(982,3252579),(983,28110587807869520008265734),(984,8633913987295756763182),(985,3285329),(986,842269349062525062),(987,222656742391880),(988,224306009833544),(989,3318091),(990,1135039063265132714),(992,106114214731921),(993,72541969292400822319562784),(995,11585609222865373487130),(997,3246982775430384402449),(998,299615645461887276137289482254),(1000,3481935),(1001,3514703),(1004,36573880323514957748928556),(1005,11678195775),(1008,1053958323832209555),(1009,3383639),(1010,3449175),(1011,614090802635333557599926206496),(1012,3514711),(1014,132505379938449),(1016,4575211411229903487004),(1018,4501298318750389633041),(1020,113813212414094),(1021,36875152363058853505654810),(1023,4169432585602509176864),(1024,11806997106822568337440),(1026,4612194984014522073136),(1028,36574175493948582075686982),(1029,8892393606303452627088),(1030,3449191),(1031,3481959),(1032,893896075285153764909821575240),(1033,12322780866295170981919),(1035,198463056855046),(1036,10551830369978246414353),(1037,1711436585461702748),(1038,3416427),(1041,15237370936289686577183),(1042,33853944816845430664527916),(1043,37480832969660159670714408),(1044,1035945575999725773),(1046,1135019269840666778),(1047,76473708761179823500034248),(1048,4612194984014454964272),(1050,136354878636147),(1051,3416435),(1052,3449203),(1054,1139543212782157992),(1057,277330306866150151540777033775),(1058,614090802635468666688527384608),(1059,195616893917576365164294520846),(1060,9298244509318241714380),(1061,299615645461891771489036132384),(1062,87421711753366),(1064,128655343083563),(1065,113259361722383),(1069,67074169126938),(1070,3383667),(1071,20771662175345084618176592982422315026),(1072,28186722366),(1073,7505387856700126030729720984199195),(1074,28723593278),(1075,4888645085047202400040100240490528),(1076,684626314170916880),(1079,11142887365091176865806),(1081,510089329126338095798206857233),(1084,932336942758183047),(1086,8855148803294063091727),(1090,95117956620319),(1092,13208337187768711700553),(1093,5030631862445306618660444455690272),(1094,136353804386393),(1095,8486186887577791701081),(1096,10551893420373096783894),(1097,106394622792125097779626016),(1098,2474753587290449138630193209278496),(1099,1139547061341495411),(1102,4501550540122946519072),(1105,113648177664781274600841272),(1110,1441214007527989280),(1113,1080977170870444062),(1120,1504246261309063238),(1121,1932092074401251350),(1122,118211057238130),(1123,1085481323139809415),(1131,581896201401813011123535929458),(1134,1085497266461343889),(1135,1135020368278282318),(1136,129207784038539),(1140,138550948356211),(1144,8892389095555858817184),(1151,963883580156223566),(1154,41210936217151952041760556237954744335),(1155,13024518340703362875439),(1158,13577366650333239451665),(1159,62870636662092568835793031),(1160,1117024663345430617),(1161,15704998011),(1163,1135024762164027481),(1166,1040449725315760270),(1168,1135033562417815654),(1175,58827831918639),(1176,132505043869835),(1178,1504264403250921542),(1179,14832836817),(1180,113813011112078),(1181,11142342353119804121105),(1182,3383655),(1183,2629919),(1184,126451958292585),(1185,549474892828246048),(1186,16913350779),(1187,932357836364963985),(1188,2398328957001978265617),(1189,3449209),(1190,3088705),(1191,26599319789814406535397390),(1192,3383599),(1193,13577920662914649129008),(1196,46548145457081808482205718),(1197,1585315452715278367),(1198,7600608059651187523616),(1199,2892063),(1200,27716960318),(1201,4501550553317622923320),(1202,549489737980166176),(1203,4501401914187209449489),(1204,36573843430029008950460454),(1205,3383611),(1206,1080990364070625361),(1207,1080950781651853342),(1208,4243233078742872473638),(1209,36876702132791713634910270),(1210,2398292928205697581070),(1211,129207381934287),(1212,186368428949510),(1213,977397681265098894),(1214,1139544862318485724),(1215,36876406930824644304166929),(1216,3547423),(1217,2474718908647485343961418551214098),(1218,1058448728514674830),(1219,120959836176518),(1220,34155401386890355515187232),(1221,14508844018487257410519054),(1222,111611974221965),(1223,1585329197147168785),(1224,596758130928433056269953491088),(1225,11142315338119512449038),(1226,1085494517749383337),(1227,1020099166546521173416250572832),(1228,128655411011707),(1229,34456304550111119189278738),(1230,4501284794756294197270),(1231,14020088512500382261301),(1232,109962371203209),(1233,1062978716488294539),(1234,34155401386895302713409567),(1235,1139543212648366288),(1236,1139543212648317130),(1237,3121505),(1239,87421443301462),(1241,932341340871843994),(1242,12885418031),(1243,1523775),(1245,1441187618846277664),(1246,3514721),(1247,9298240006267967332527),(1248,1085473625417785504),(1249,198094285300995605387404460046),(1251,3394556728020060815377),(1252,111063224967282),(1253,10537361542),(1254,224306345467980),(1255,87421711769734),(1256,3099395317540793450536),(1257,1040449725382910157),(1258,2040035),(1259,139102114128026),(1260,235308374245423),(1261,113810124980367),(1262,911198831170329078187952701488),(1263,12618036865563303231567),(1264,87971601784979),(1265,10671579270),(1266,36574286084320138648551456),(1267,2810143),(1268,4501550537923923263520),(1269,1062978719843836079),(1270,16980353224),(1271,963881381267652723),(1272,16644751449),(1273,34155954829757059821068320),(1274,3416445),(1275,1585329197415661585),(1276,132503232192558),(1278,932347937941610635),(1279,10551803340134145040398),(1282,6899802946928724983886),(1283,13023865234634620395537),(1284,213310893555784),(1285,1058448728514551943),(1287,842260551761551505),(1288,117658348617751),(1289,932341340871843987),(1290,936862535235526801),(1291,102815008735374),(1292,1058448728581857446),(1293,12618523262569463603279),(1294,1139528367362121843),(1295,13356510174086020554794),(1296,1062978718233223343),(1297,102816149790875),(1298,4381475898980374654106859228758152),(1299,7637668203528969142410),(1300,118208238706835),(1301,4612235505964599738397),(1302,3383631),(1303,2892111),(1304,596756619291408060982565199935),(1305,198094285153421644000561152017),(1306,968387733096882311),(1307,1441283826516353056),(1308,111830139837875020363948051),(1309,113812876533899),(1310,8486340030308973068315),(1311,871584749912809560241613758496),(1313,1085495067438088337),(1314,3481969),(1315,8892371093803075444872),(1316,15772237997),(1317,131955691233424),(1318,109411541598346),(1319,7637672709877576900742),(1320,1040445877024571527),(1321,4612194984015730008106),(1322,87971601817735),(1323,132502963200105),(1324,9298244509318241452204),(1325,12618608822715979284559),(1326,968361341596418201),(1327,1053957775351300234),(1328,1585333595462623264),(1329,1585329197147611168),(1330,7084382987553988771984),(1331,1139543212648317098),(1333,932332543839166602),(1334,109412398870107956040917039),(1335,7933032281490637086863),(1336,118211661627592),(1337,968387732895285383),(1339,1085485721589465289),(1340,1761394),(1341,8670987616130876784779),(1342,4501550546720553156664),(1343,9150670557827942711496),(1344,968361341193633926),(1345,87421443301514),(1346,1085497268072161425),(1347,113812741693455),(1348,139102315430088),(1349,117657945956491),(1351,2039894),(1352,98967926169768),(1353,1950126262979002400),(1354,8633918497494601515146),(1356,12323208724203830894609),(1357,8356949506672030896337829201444889),(1358,32340684347767820887670790),(1359,13872496542212319518776),(1360,8634044613675988443274),(1361,933974),(1362,106113543676046),(1363,7895922620561037049995),(1364,594269253126197790063779627056),(1365,114363102060679),(1366,139102651064474),(1367,8633913992245169733770),(1369,1085481323139833991),(1370,12322888959833724805134),(1371,9335137998013805895825),(1372,983126),(1373,1139539913509413066),(1374,1053963272909848659),(1375,87971601719435),(1376,8560329705973257412745),(1377,720663361352769670),(1378,118211057508499),(1379,968384983109550214),(1380,1711498158918287476),(1381,120960373448851),(1382,932341891634372743),(1383,1139528917117419659),(1384,1139528917117911182),(1385,3481963),(1386,12013682803),(1387,139104060407989),(1389,96218677321870),(1391,788221204657979531),(1392,8633913992245169840270),(1393,102816283967647),(1394,842266599142604915),(1395,9335151511563212128460),(1396,222659493994568),(1397,106115020226720),(1398,968361891486474385),(1401,3394597262068055146528),(1402,1585329197147226129),(1404,139103993176218),(1405,12322934004626561294350),(1406,129206576603334),(1407,79167991570447),(1408,95667175546895),(1409,14094540954),(1410,86441406115155582617075737),(1411,4612231017210124419128),(1413,1053963273178300620),(1414,12655011405857953349664),(1415,8670992147220174094495),(1416,1085497268139204777),(1417,13356005721448725102666),(1418,1121528813870252208),(1419,3247018814125625311254),(1420,132505110650929),(1421,86748065148955690476503062),(1422,26599319789814406535397398),(1423,968380033428308121),(1424,10551803340134145040406),(1425,120960239394955),(1426,139103993348301),(1427,968361341327909006),(1428,1010196855490283813147750416416),(1429,3246987288378746650656),(1430,1657386792527921231),(1431,15054128499941211496480),(1432,27918286910),(1433,8670987639222433071242),(1434,34155401386880458299793430),(1438,114363102478471),(1440,4219246330294658346999938901196938),(1441,1085481872358973600),(1442,4169450606598021529670),(1443,8486466158589753508040),(1444,4169432583401271197713),(1445,13208413754460270772294),(1446,7453178208505624264726),(1447,1058470171608981619),(1448,61147003124512628533347499552801423432),(1449,2535600817008984088925786398326816),(1450,115462278439051),(1451,11806479192865622065184),(1452,132503232192657),(1453,806232304901111955),(1454,12322934004626561294410),(1455,98417969029258),(1456,98416425255046),(1458,86441110967250403264249873),(1459,4169432583403485921312),(1460,1040448076047851662),(1461,224308761436232),(1462,9298240006267967611082),(1464,9298240006267967496396),(1465,716152614832693382),(1466,87420973490319),(1467,1247046469598402444111371717165116898777122416786494671376996752810056),(1468,56831271429371022594837737446358745119),(1469,1080977173152145472),(1470,1058459725308846237),(1472,990906281123987594),(1473,4381495706021261461097490666356870),(1474,936862532685258887),(1475,106114416181405),(1477,129207784300683),(1478,36876702119275415650943024),(1479,13577366650333239771215),(1480,76473745650166570851860680),(1481,13556752411),(1482,14764564507),(1483,1139547610761756872),(1484,1121528812326477993),(1486,207997805689110650529914150922),(1488,13651540941144438235234),(1489,132506990485703),(1490,1139543212648112304),(1491,1085495067505336465),(1492,12953542824),(1493,1504253408134668358),(1494,120958829617266),(1495,123624987840968476690931730),(1496,103375628089503363965288518),(1497,1040445877024596103),(1498,130305953980587),(1499,12618689956778504503318),(1501,916177787804466874361016139860),(1502,132506923581645),(1503,945869734624338059),(1504,13355992207350704087117),(1505,6774587279018611141592577993146438),(1506,544986136809291801),(1507,129207381516427),(1508,129207381745803),(1509,76473192009122789901680778),(1510,302093943761036642771777552416),(1511,1139543212648243404),(1512,1121502421899878560),(1513,12323118657709244276750),(1514,990909579994415219),(1515,1950094376000815135),(1516,2398292919958622093326),(1517,9298244509318174605513),(1518,12618117938602933084182),(1519,70730056581745549841088627),(1520,70730277978735121238950003),(1521,27716902971),(1522,16980074664),(1523,14832697501),(1524,1085473625417687185),(1525,114861308999722206988427362),(1526,10268172335),(1527,62264992921919872395632666),(1528,116010557792371),(1529,12618090908207934595091),(1530,549497982371094554),(1531,4243233078743140909098),(1532,1121502421899804825),(1533,1040428282355720238),(1534,28110587807869519404285958),(1535,3394597262068055146525),(1536,842269347921617011),(1537,4501528034770401509438),(1538,1121524413810245804),(1539,132506721845329),(1540,1085494517749522601),(1541,36876480735830733566230570),(1542,12953387165),(1543,128104447197230),(1544,114912522731674),(1545,9335137998015349252265),(1546,932333094467485841),(1547,8486479672687237652682),(1549,990909579658895475),(1551,134705946730703),(1552,569517707961641409315949715604),(1553,4169450597799847788561),(1555,111064097464474),(1556,8855148809891133005857),(1557,9335169526511544508630),(1558,1711436585998639196),(1559,16980123816),(1560,869290946692620441),(1562,121510599155912),(1563,8633594188837098602528),(1564,9298244509318241714379),(1565,76171514199766512648708300),(1566,1010265460739090184216986771485),(1567,136354006221005),(1569,1085497268072095913),(1570,9187564032779678744752),(1571,1139534964834394226),(1572,16644890713),(1573,4501550537374167449632),(1574,4169450606598625550368),(1575,579425459220793870582377201706),(1576,9298244509316631068777),(1577,7261726632733512488302100442046562),(1578,113812742193227),(1579,70729798237268071574225031),(1580,120960574546067),(1581,109412288162616966606446603),(1582,120956816351346),(1583,9335169526510537777267),(1584,129207180583116),(1585,1932087675817869326),(1586,37783433377461339603337245),(1588,113809051148334),(1589,113813077770374),(1590,67074169061402),(1591,14352084835742194417670),(1592,71031291772857637833588850),(1593,1139544862318485680),(1594,752189109372567687),(1596,129206576603271),(1597,13893197930),(1599,96768164479022),(1600,16912195613),(1601,16912711773),(1602,14430134386),(1603,136350113390681),(1605,1058448728716075162),(1606,15975173127648921772049),(1607,1892441),(1608,7890565463819395271046019865059334),(1609,1058459725308936346),(1610,716158662683582609),(1611,87421309050969),(1612,1932092624492707862),(1613,1842004685268148230),(1614,96718677800160054565314592),(1615,1747432393037717551),(1616,129205167022126),(1617,11806208973589042167833),(1618,1819489987075645487),(1619,115462278439071),(1620,1085466478122492076),(1621,34155991723241357808361504),(1622,14362230873),(1623,102816485294234),(1624,1751932692720738310),(1625,1892472),(1626,2039910),(1627,1049465718582927530),(1628,1085463728873414798),(1629,113809185431598),(1630,3894678253593903689401101198688392),(1631,932356186829086859),(1632,932341339932188810),(1633,87421443268750),(1635,1035924132972314758),(1636,896312544523829383),(1637,79172421034033),(1638,1085463728604979342),(1639,14564368538),(1640,936862535235526815),(1641,9335137998015349260457),(1642,481920898216362016),(1645,729113),(1646,109411608748178),(1647,87420771639342),(1648,87420771901521),(1649,1892466),(1650,139104395960496),(1651,1040445325121503367),(1652,9335092949373081411738),(1653,136905037275306),(1655,86871888756769),(1656,968388282986668167),(1657,139102315413658),(1658,1085481323207401670),(1659,181972664418344),(1660,891425031574052344718489354278),(1661,9150670557827942441133),(1662,15975159617400802197518),(1663,941365585442832528),(1664,119311106113690),(1665,1085495067438227601),(1666,623992811276126011666770133146),(1667,1035941726299480203),(1668,14020088513050675339309),(1669,12322888959833657434129),(1670,113813010727054),(1671,9335137998015013806255),(1672,36876702119262770260467744),(1673,11806208973588706598929),(1674,7121285479051029528691),(1677,129207784562858),(1678,31131758528153741401669642),(1679,67133518580785546534603821227201364008),(1680,6125881982250684735367682497757198),(1681,968380033428332691),(1682,116009148244110),(1683,139101778206877),(1685,75264635254997320633229446),(1686,1139522869333803122),(1687,1040445877024710791),(1688,968370137823658119),(1689,1049465171377447046),(1690,1823983689688825871),(1691,927828394320977935),(1692,108203325485551235583762470),(1693,12886327359),(1694,120959836577951),(1695,34155548960842945191600160),(1697,12886196257),(1698,7600896314770914394139),(1699,8855274911783164182555),(1700,945869731537051763),(1701,1085496717980573866),(1702,11678236735),(1703,1139543212648169648),(1704,7600923336362504347663),(1705,788217906391621767),(1707,12987070844371237863453),(1708,87421443252359),(1709,72846451641939178571522217),(1710,12886196287),(1711,129206173147179),(1712,1058470171139063982),(1713,9335174030111171543185),(1714,4612194960923368480800),(1715,101716571013289),(1716,13355929156955920621615),(1717,1139539913509036205),(1718,7748326109286393708558),(1719,1116978479696125980),(1720,1085495617529675945),(1721,826972057051852366034575286295),(1722,26901403531150036876476422),(1723,7932816108707785031814),(1724,1139543212648366256),(1725,1085481322602963049),(1726,126449676312647),(1727,1053955573241077907),(1728,1085497266461483153),(1730,1058448728514576526),(1731,13825089553),(1732,102816350888050),(1733,11585104749883086331933),(1735,1058448728715903022),(1736,1053944579802652841),(1737,1711436585126035515),(1738,1378133375638200343),(1739,1139543212648267957),(1740,9187347839653445312657),(1741,227056869531710),(1742,33853944816841031007215656),(1743,136904834941030),(1744,1085494517682217105),(1745,120960373448861),(1746,9298280541963685331113),(1747,129206240559238),(1748,842271545871089778),(1749,129206576603278),(1750,76169411027718040785748122),(1751,19646963250823611354791942),(1753,128104850071694),(1754,837756402579759239),(1755,136349643120727),(1756,14094123101),(1757,16107814993),(1758,927847636915314703),(1759,106394622638973023098208288),(1760,85765866643483),(1761,2089234281818527575651939109789706),(1762,113260301246479),(1764,932341891634348167),(1765,933990),(1766,1121524412400894064),(1767,2515320884796605175311261506191392),(1768,132502963167313),(1769,932356183070220359),(1770,792727003308638254),(1771,76171182131333993711485042),(1772,62871559003796005113151628),(1773,11610996782),(1774,932341341542989959),(1775,71032029692171177501450355),(1776,102816485367922),(1777,70729060313450380912541810),(1778,1121528812259319953),(1780,549501281308631072),(1781,1441187618846343200),(1782,7600923328665922953231),(1783,12322888959833657188366),(1784,307042983687456023622700843014),(1785,25390246441301327309316143),(1787,299609599688991978583224606749),(1788,1085481323140030609),(1789,129206508961863),(1790,15717659162145441464860687),(1791,936862535235395729),(1792,227057540620350),(1793,1135039612953886896),(1794,5111711971772808855189187672096916),(1795,4169360520861243195424),(1796,105563720744993),(1797,1117021362931589240),(1798,1310783),(1799,138554170097787),(1801,15704481851),(1803,1135035759562022942),(1806,16912957563),(1808,105563720712225),(1809,9335137998015349399721),(1812,1135043455740772441),(1813,1135043456009175133),(1814,1135020366264770638),(1815,9298239962828331688015),(1816,1135024764043100249),(1818,1324114368828596230),(1823,1058470170803527819),(1825,9298244509318174343337),(1826,9298244509318174482601),(1827,1080949682140225564),(1828,1080972771884908625),(1829,932332544376094859),(1831,990907377078362251),(1834,1135039055748030576),(1835,71335294263840300300902575),(1836,1080966173405634672),(1840,129207381909651),(1841,9298240006267967496339),(1844,1085495067773632657),(1845,139102315061402),(1846,1035933478015516705),(1847,9335137998015013798062),(1848,76473708761179823164465352),(1849,9150670557278186627245),(1851,1085484072322023622),(1852,1135012669683376192),(1853,6899915548466227757198),(1855,96768432914478),(1858,120960708993171),(1859,109412398910643651826237482),(1860,1711499808185606236),(1862,932332544376094855),(1863,968387730009702535),(1864,1062978719843836059),(1865,72846414644858892733243558),(1867,113259361591311),(1871,1121528811319795872),(1872,1085473625216385169),(1874,14315218372491477352488),(1875,10604478497),(1877,1121502421430042769),(1880,1932106368723574816),(1881,8670879544034477555811),(1883,1121528814205796521),(1886,132504104607790),(1887,2039922),(1888,132503030800430),(1889,86441110967250403264217105),(1891,3894658446553275118810354003574920),(1892,12322785372643577421855),(1903,869282149592932502),(1910,586846450401634976841080094856),(1911,70730646913613845308473515),(1912,96768433111086),(1914,93469629595694),(1916,136352327991353),(1917,128658296430691),(1923,86440483710397902728937489),(1924,1139522869333844115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc144658377117d 0x353c43882d70626 0x44c12384990942 0x234408b8ebf13e2) (w 0x10c02d88d519c6 0x29e446781291192 0x16e53c88cf0222 0x2cf4088ca3b130d)) (q (w 0x42c083d70227 0x12c40894117887a 0x41eb8581087a 0xf3c62886ca8227) (w 0x1bac295854311b2 0x4b636e88611296 0x21443798ba11b45 0x305c2198bf70c0e))) (q (q (w 0x15b441c881d025a 0x3bec4b288611662 0x4295804311a2 0x44c63088d30dba) (w 0x54e40a85e4829f 0x252c36584150f6e 0x21841f084590ade 0x1adc46c83cf12ca)) (q (w 0x1b7429580430b62 0x53c24c8c3682b3 0x23540898c6102b2 0xf82089c52b0086) (w 0x53e29580430932 0x53c5d981850015 0x2efc1f084ad10e2 0x15b400083dd09f2)))) (q (q (q (w 0xd4021852b12ca 0x10e20aec6dd08ea 0x3bec605860704ea 0x368c464815d11a2) (w 0x188400083dd09f2 0x20742b68c6111a6 0x12a4504873f1662 0xf844b284590ade)) (q (w 0xd429586dd0086 0x184303415d88ea 0xd44688efb1816 0x235439f862111a6) (w 0x102c35b8c3b1412 0x234c46686eb07b2 0x22bc6488a0880c3 0x16ec05c83e507da))) (q (q (w 0x17ac6cf8efb03c2 0x22fc46488490ba6 0x13e446a81131b46 0x318403083dd02ba) (w 0x15b40a78001119a 0x218440683e108b2 0x21943b18b31103a 0x151c4438543119e)) (q (w 0x14ac4b2856f0dd6 0x60c68040618086 0x4468829d1422 0x13e435b852b119e) (w 0x1842a3854307ba 0xb5c1e088ca82bb 0x1e840218b15174e 0x60c2b3416392c2))))) (q (q (q (q (w 0x296c14e84c91422 0x574215816311a2 0x127c25088d510e2 0x15b40a7800100c2) (w 0x14ac02183e112ca 0x150c46788610fca 0x132c3f840618a8e 0x14ac24e86b714b6)) (q (w 0x233c22c80010336 0x3184466415d8a86 0x21843f2806102ba 0x10c295896507c2) (w 0x132c27a8c0282bb 0x57477d87f102c7 0x1164000819b0952 0x14ac02183e112ca))) (q (q (w 0x1adc0308543119e 0x5f620a888882bb 0x2f3c77d81630fe2 0x1adc468815d11aa) (w 0x150c467806111b6 0x259422c80010336 0x2034295804307c2 0x34243ec406190c2)) (q (w 0x2c1c33d86cb0666 0x58c0be87f1079e 0x40cd88d11df6 0x10c1f0896508b2) (w 0x20e4406894b0a56 0x236459889f510c2 0x1c5c2f2415d91a6 0x1b2c20a87b7102a)))) (q (q (q (w 0x1164295856f079e 0x1b5c44b417d91b2 0x5fc0ac88da82ff 0xf8424c89650ada) (w 0x14ac021872311aa 0x2ba41e7815282ff 0x1afc022415391b2 0x25942b6847502fe)) (q (w 0x1792022c52b0086 0x1fc427a84ed1022 0x1f9422c86bf119e 0x259443083e11296) (w 0x14ac3758bcf0552 0x40cd80430b62 0x54a0c2c651006a 0x1b744b288611296))) (q (q (w 0x14ac328818511b6 0xd446c80430b62 0x31840be88d2830b 0xf844b288cd0b62) (w 0x21844a5852b0086 0x1b2a0d4c03500c2 0x66c3f884f508c2 0x12a422c88611296)) (q (w 0x41f083a51196 0x235446c896511b6 0x6a42958043006a 0xaa20d8c03500c2) (w 0x368421a41b398c2 0x61425583a910e2 0x1840d481b111b6 0xd446681b307c2)))))) (q (q (q (q (q (w 0x61600080430a56 0x8040ab4045808a 0x236a0abce0d0066 0x252c24e8bcf02a6) (w 0x21841f08061008a 0x16c4295815712ca 0x19440c280010086 0x55e00f8d3a808b)) (q (w 0x2a7c53e84150fe1 0x40cd819f1df2 0xf8422c88611296 0x2364021852b12ca) (w 0x13d42768c02833f 0x318477d812d0fe2 0x12ac46a88cd030a 0x83443884ad0942))) (q (q (w 0x66c2a2824d033e 0x1164030814f0002 0x10c295896507c2 0x53e030824c825b) (w 0x5760c28c6102b9 0x82443884a1119a 0x4b44678555029e 0x14ac02183e10002)) (q (w 0x11d40ae412d80c2 0x286c2b3414f80c2 0x1c8c46a804511a2 0x1514467814f119a) (w 0x10c29589650ada 0x40c188610fca 0x393c0054045825a 0x8040e88a550a36)))) (q (q (q (w 0x15540cf8d23154a 0x15b40968183008a 0x10c295896500c2 0x8040ab40458002) (w 0x1841cd823e80c3 0xc446480011c1a 0x401380450063 0x1161cd8000804f)) (q (w 0x10cc5fb817f11a1 0x2f5446688d310a2 0x2fb40228a1d083e 0x1d41ed83d70aa6) (w 0x446d8585117e 0x18635c8045804e 0x21c421e848f0221 0x1c8c2568499119a))) (q (q (w 0x18444b88d507c2 0x1d41eb80430a56 0x9c00088db0b0a 0x119a022c9b7008a) (w 0x19041d382230622 0x10c24f88d50752 0x186013800100ea 0x446d839b0089)) (q (w 0x2eec2d1817c808b 0x1b2c20a87330fba 0x113c1f088d91296 0x25942b788611072) (w 0x142c021852b079e 0x44603a8027187e 0x234c2d28bbd006d 0x1f745dd85a10222))))) (q (q (q (q (w 0x10545748733100e 0x15bc4a588390d96 0x2fb44b2886107c2 0x30fc37183cf0a16) (w 0x113c021852b11b2 0x11445f8075004e 0x9c08b895c806f 0x14ac02183e10932)) (q (w 0x56477d411180ea 0x11401385a1177a 0x234208bc11111aa 0x1b0c469815916ee) (w 0x218441c880d006e 0x205408b8b31103a 0x127439987dd15d2 0x22fc0888113119a))) (q (q (w 0x14ac4b2856f07c2 0x113c02280750086 0x18e42394037804e 0x21c403e80370882) (w 0x235408988cd0942 0xf842b684990222 0x4021852b12ca 0x11445f8075004e)) (q (w 0x26dc1c78d3a806f 0x11aa01bc001006e 0x1ae42a94045860a 0x9c1ed83d70dc6) (w 0x126441480268223 0x14ac018804307c2 0xb941e0411380ea 0x152c46c8e7111b6)))) (q (q (q (w 0x12b446688d50226 0x25841f087a10942 0x9c1eb80430a56 0x824438803100ea) (w 0x4088820b1196 0x9c35f8c3e8227 0xf8460d8d86822f 0x44c08b854b0b02)) (q (w 0x14ac088820910e2 0x1d401380010086 0x11443841118062 0x233424f84a111aa) (w 0x446088811a808b 0x8240ad890f1395 0x128446a8871060a 0x12644b2856d0e46))) (q (q (w 0x44e295804307c2 0x6fc3dc812b1935 0x20c2b784ab0a26 0x124c46d887107be) (w 0x10f450e8947091a 0x113c0008113119a 0x44446488af006e 0x9c1ed83d70aa6)) (q (w 0x1d8c43087e512ca 0x233c1f0849910ca 0x1d429580310086 0x12644e98044822f) (w 0x1cdc59788da808b 0x233474b809300c2 0x6f40068a350242 0x40b689cb037e))))))) (q (q (q (q (q (q (w 0x221c4578037004e 0x10c1f081170a96 0x1d8c4b087f70a56 0x36018807510ca) (w 0xa4416789a101c9 0x28c5de83050c8a 0x1c8c43888d500fa 0x1451a88cd12ce)) (q (w 0x126444383db07ae 0x3a4a030c04307c2 0x2e645de83050476 0x233421e894680fb) (w 0x10c03e88d50e46 0x10f428b848c80fb 0x1f443884a1119a 0x1142d6800d00c2))) (q (q (w 0x152c2c083e10932 0x4021852b022e 0xc401b8075004e 0x10f41a7400d8222) (w 0xdc0008113119a 0x126401386e3187e 0xc4021800d07c2 0x273a006c0750a56)) (q (w 0x1b8c52e81fd1aa6 0x60c6984045987e 0x1860008037001a 0x23340eb851f19a1) (w 0xf844b3849919be 0x10c29581ff10e2 0x221c01882b100ea 0x9c01b80450a96)))) (q (q (q (w 0x40068061139e 0x1143ac879e808b 0xdc006800100c2 0x2a0c4e781d6808b) (w 0xf843ac8d5319be 0x14ac022855303fa 0xf6c1eb80010086 0xc41588075004e)) (q (w 0x1bd2013c037001a 0x188460540318086 0x11629989f2806f 0x1972030c56d0989) (w 0x219203ac4ad05de 0x2064457407d9186 0x1d8c08f88cb10e2 0x2aba088c2a910ca))) (q (q (w 0x44e36d835f1cf6 0x22fc08986671b91 0xa400280c30222 0x11d401a81430046) (w 0xe2402788ae8223 0x372445f829315aa 0x1b6c0ec820b0cce 0xd4088836502d6)) (q (w 0xa4002811f08ea 0x151c24b8561003a 0x1e64154879b0186 0x139c1ec84c709fe) (w 0xac01187f91556 0x17e2027c1050286 0x44600281131b66 0x2a541478221065d))))) (q (q (q (q (w 0xecc73c411395ca 0xd947028e090b36 0x1b6c1af834902aa 0x5ac1078556822f) (w 0x45c2e985f906ce 0x20ac08888bf0226 0x1dbc4b089bd0f56 0x13c25c8b9110ca)) (q (w 0x1e6c15483d909fe 0x1423a803509ce 0x12643cc801d0052 0x125c2ad85611556) (w 0x8c3fc80c30a8e 0x13e08281430056 0x22c43e88051101 0x385c4a141118382))) (q (q (w 0x1d8c03141139162 0xdac08988d30222 0x3afa031cd43117e 0x245c499404f809e) (w 0x20ac4a189dc8223 0xb5c1ab808d12c2 0x47c01a80630796 0x18e6a181050286)) (q (w 0x250a089cc4b11f5 0x44c298887f05de 0x21943f485111222 0x377208bcd43119e) (w 0xa40028c570702 0x2343438ae68237 0x136c0e28063022e 0x132408f8475006a)))) (q (q (q (w 0x156c55584990ff2 0x8c0158799092e 0x20d402781050286 0x46c0464063809e) (w 0x7040458865117e 0x144429888bb10fe 0x1fdc4de89810fc6 0x13c23a80351006)) (q (w 0x50c011802b0f32 0x47c26488cf020a 0x22c62b88be822f 0x11d401a8e0b0eca) (w 0xe3c715408b800a 0x21fc2cd808b0722 0x14c438f408b9176 0x47c08b808b0237))) (q (q (w 0x12643cc8029119e 0x50c011802b1556 0x22e031804f020a 0x244408882d71009) (w 0x21943f48511079a 0x21ea08bc8cf1c1e 0xe3c08b88b703ce 0x4640a881c5074a)) (q (w 0x22c0ec8cef00fe 0x47c23a803500c6 0x1fe400280c30992 0x156c2b08aab0932) (w 0x8c0158799092e 0x18e02781050286 0x1fe43287e9176d 0x18c25984db0552)))))) (q (q (q (q (q (w 0x47c23a8035009e 0x2aac3cc88cf0992 0x4140a180230056 0x11d401a807e809f) (w 0x338c15486b7119e 0x1e64264811f009e 0x4140a180230056 0x27dc46a404f8a4a)) (q (w 0x714555406390e2 0x22e2238d0c80ff 0x144424c87e308bd 0x4ec63541179556) (w 0x45a08cc04f020a 0x464467813f0a66 0x414264811f110e 0x45c09a8c6a822f))) (q (q (w 0x343408bc04f020a 0x466027810513b6 0x125a096c32d0119 0x46402781cb022e) (w 0x41408c8191149a 0x3032027c043009e 0xacc49d41179862 0x270208cc87111aa)) (q (w 0x2ef4154414f86c2 0x1dbc4298cfc82a3 0x5660b68bf482ab 0x13520adc3910ce5) (w 0x1f427580f712f2 0x15c04b83e7053a 0x1e203ec765133a 0x1d8c06481bf033a)))) (q (q (q (w 0x180c43240798e9a 0x1d2403c87831276 0x197431286230f72 0x1e617180ad09e2) (w 0x540778747001d 0xafc0e081bf0196 0x1e144c0874f0292 0x2bd42cd80791066)) (q (w 0x180c4b0400f85c6 0x1e14522893b0cba 0x3c40187f70ffa 0x1d34064400f85c6) (w 0x262c49d80530f06 0x3a029c2e304e6 0x3e04180530776 0x3582029c6df10c9))) (q (q (w 0x15ec5c840798b52 0x3260908124815b 0x14a2065c7ed0cd9 0x16ec33f83df0992) (w 0x6fc49f83c28243 0x52636e88da824b 0x2dc4222834318f1 0xaa41428ae482bb)) (q (w 0x5fe05081d682fb 0x61623f8a2d08bd 0x6760418a170d05 0x6620cfc44515a1) (w 0x2b920ccc569020e 0x1abc2948bb50ac2 0x11140a483d907f6 0x2d120d4ce850552))))) (q (q (q (q (w 0x22d445c88bb0baa 0x187c31b88cd0132 0xb44c288bf1d22 0x29c4679852907be) (w 0x110421980830352 0x52435f85ad0d72 0x11143418e850016 0x3b1a0d4c19d0552)) (q (w 0xbc11c82510722 0x6c401e815e8363 0x6ce04188bf1a6e 0x2040d9875302bd) (w 0x151428e85191b46 0x20c742800b0352 0x18fc2228441033a 0xaa434186bf0b5a))) (q (q (w 0x6c469b415f8292 0x20c003817d117e 0xa9c6de821282fb 0x8ea0d4c0831a6e) (w 0x22fc0d8c9850ea6 0x24dc216817d0352 0x67404185290a8a 0x156c4f6855f088a)) (q (w 0x18fc0af85830102 0x52434186bf0b5a 0x1aa20bec2a90882 0x27b40be83fb0362) (w 0x20c0a486bf02be 0xaa42228683033a 0xcf411a85ac82bf 0x37120bec9850016)))) (q (q (q (w 0x5f445f819d14e6 0x20c341815f158a 0x135c544417d8552 0x5f4005419d87ba) (w 0x57e341815f158a 0x148429384bd1209 0x354411186bf0d72 0x34dc4f68391072a)) (q (w 0x53474281330c7e 0x65464580d1117e 0x2b1c22084450016 0x57c0a482a916c2) (w 0x4ce341815f1502 0x1e6409d8a0b0d51 0x57c09980830056 0x1862099c6830552))) (q (q (w 0x1a0c1448bc90e06 0x52415481330896 0x57e29f89648267 0x22fa0bec21d04f9) (w 0x14cc44341a985fa 0xb8416e88268363 0x7b46f541b38536 0x25843d08a36836f)) (q (w 0x2f5c3b741c7936a 0x234424f8b8c8397 0x235446682e111b2 0x16ec20786ca83ab) (w 0x7c01941dd8bb6 0x338c4468a3083c3 0x78470687db1d7e 0x2ea44db41e3919e)))))))) (q (q (q (q (q (q (q (w 0x7b63ed888683cf 0x226a0f7c391136d 0x7d646c88db0166 0x6120f1ca7903c5) (w 0x18e4047882d0866 0x28c47228c4300f6 0x8040ec88cf0a66 0x383410388710942)) (q (w 0xe440c981ed006a 0xcc0f089b703ce 0x79c35c81f483cf 0x8040f6839103c6) (w 0xcc0f08e0d136e 0x1b6c05988d88067 0x15dc0d187ff0ba6 0x9c46d889b1ada))) (q (q (w 0x64c01a808f05c6 0x7b44db88d5117e 0x11d4217820103b2 0x81c4388033006a) (w 0xf1c1c58d4d1c1a 0x2ce4db81ef055e 0x132402241a399c6 0x23c53c8d6d119e)) (q (w 0x2cc4688193117e 0x21c40f688d503b2 0xcc01a8475085e 0xabc0e68d4d040e) (w 0x3572019c9b70346 0x21a2019c03302ae 0xcc0f581470942 0x116019876e806b)))) (q (q (q (w 0x3662059c5330b39 0xbfc3374157841e 0x3b243e989d88347 0xcc2cf88f6839b) (w 0x9246fe89fe83c3 0x2aa43b1831d052e 0x267442d8c6d03c2 0x22a447388b910ca)) (q (w 0xcc72c88f71852 0x78e16b897483c3 0x73a0f0cd4703c1 0xafa0f3c2030152) (w 0xcc15e41ed8066 0x7d601982c083df 0x6f20fbc0330781 0xcc0e041bd8066))) (q (q (w 0x6fe01981be8383 0x265a0fcc033077d 0xcc3b241fb8066 0x84e0198b048417) (w 0x2bca11fc03312c9 0xcc4f2424d8066 0x9f60198b0684c3 0x2c72142c0330f95)) (q (w 0xcc4b042938066 0xaae01989628547 0x2cc2156c03310c1 0xcc43242af8066) (w 0xafe0198712857b 0x1642160c03310cd 0xcc4ce42c78066 0xbf60198a32859f))))) (q (q (q (q (w 0x2c3217fc03316c9 0xcc5e243078066 0xd0e0198c9c8667 0x141a1a7c03307c1) (w 0xcc4b8435f8066 0xd9e0198c0286c3 0x1d021bbc0331b35 0xcc4b9439d8066)) (q (w 0xece01989c2875b 0x211a1ddc0330c1d 0xcc4f443bf8066 0xf0e019889c8783) (w 0x2fda1e3c0331285 0xcc3ab43cb8066 0xaee01982ba87a7 0x25fa1f0c0331b9d))) (q (q (w 0xcc53e43ed8066 0x107e0198a2a87f7 0x1c8a215c0330e49 0xcc5e6442d8066) (w 0x110e0198720886b 0x3b0a227c033138d 0xcc0e1445f8066 0x11860198d208387)) (q (w 0x222233c0331535 0xcc44a40898066 0x29e01980a688d3 0xb2214ec0330539) (w 0xcc70042c98066 0xa7e019829e88d7 0x2562239c0330ec1 0xcc14344778066)))) (q (q (q (w 0x7ae01981ea850f 0x19f20a3c033028d 0xcc4a744818066 0x128e01987e6891f) (w 0x211225ec03317dd 0xcc3e144c38066 0x13ae019859e89ab 0xd42276c033186d)) (q (w 0xcc1d543518066 0x13d60198f068757 0x259a281c0330dfd 0xcc14c45078066) (w 0x145e01986ee8533 0x2ca228cc03317fd 0xcc37e451b8066 0x147e0198c648a3b))) (q (q (w 0xc7a290c0331061 0xcc172431f8066 0x149601987fa85cb 0x217a19cc0330671) (w 0xcc62545278066 0x151601987168a87 0x44a267c033099d 0xcc0aa41138066)) (q (w 0xffe01983fe82ab 0x21ca071c03301c5 0xcc01b45498066 0x152e0198c0a806f) (w 0xc218cc0330631 0xcc06740318066 0x58e0198162819f 0x14a03ec03300f9)))))) (q (q (q (q (q (w 0xcc09240538066 0x57e019815e824b 0x7520e5c0330395 0x9424840338066) (w 0x3afc1fe4025805a 0x7ce0f9841683ab 0x7da1fec9810089 0x5cc63644178f56)) (q (w 0x20c04f84608a9b 0x154e10e823a88c3 0x331a2aac3c71195 0x111c48e800500da) (w 0xeec46d406d8162 0x156666583c68aaf 0x2c4223806d1a19 0x173c56f8d0c80db))) (q (q (w 0x2c4036872b197e 0x143a036c447000a 0x15b403140b193e2 0x19fa2aec5690ab7) (w 0x1a24266455f9df6 0x123424c839c8b03 0x1afc2d684cd0552 0x111c46285690ada)) (q (w 0x175a291c5230086 0x2bc04f84610232 0x111c291856a8233 0x234c256800e88c3) (w 0x2c2007c87111aa 0x39dc41483df188a 0x21bc16b8119038a 0xaf402287e90f0a)))) (q (q (q (w 0x22c041806d117e 0x13ec2648461119e 0x338c223856b0ad2 0x111c230800913de) (w 0x36dc5a640b19226 0x108c75f81691422 0x233c0218ce90812 0x22c05780050286)) (q (w 0x13ec230800913de 0x15a42c189ed0ad6 0x3c4574119888e 0xe4410a81191cee) (w 0x27c03688bf0b06 0x13ec021808b015e 0x2c4223856b0ad2 0x27c44a2823e8163))) (q (q (w 0x3c0e288291876 0x1184021808b013e 0x2c42b484fb0ada 0x1b445f84470ad6) (w 0x118400489ef19c6 0x22c05788af088e 0x244f7856b0b02 0x29e2007c44708c2)) (q (w 0x19c26682e90b5a 0xa7c45e408b801e 0x13d4438409f9132 0x2a2415e8763013e) (w 0x71453c84d70c5e 0x24e4249872b0932 0x111c002893119de 0x65c033818702da))))) (q (q (q (q (w 0x22fc045800f0322 0x2c040df40b180da 0x46631782bd0ec6 0x1be0078a7900dd) (w 0xb243e486230871 0x214446487371ad2 0x4a477d88d311aa 0x5a631782af103a)) (q (w 0x5b43e38acf11b5 0x18bc022874300ce 0x22fc045800f032e 0x440b488cf00da) (w 0xaf41678763037e 0x14423a806f0c5e 0x2c403688bf02da 0x10c00781970116))) (q (q (w 0x1460078191115e 0x31b4464406f99c6 0x1b4045c8bf10a2 0x65c037862f02da) (w 0x172c266406d801e 0x19c028849700da 0x2a007c447001e 0x1fc2028c00f1cc2)) (q (w 0x256c5d5852f0a5a 0x1fdc15f87d1073a 0x11e428940678546 0x1be642856680db) (w 0xafa058c08f0309 0x1eba0b4c055101e 0x2d1a0c3c40d08b2 0x16d432d444799ea)))) (q (q (q (w 0xaee15182bb1056 0x316a051c0a31999 0xc6c19d4461886e 0x1da41a686a1021e) (w 0x8ac3ba872d07aa 0x35a437c8634821f 0x1b3415585b509e2 0x2084504834d0d42)) (q (w 0x2fd407a87291a3a 0x2b4c151884f125e 0x7a445c40f5857e 0x177c2cc422b91ee) (w 0x1ea43f189bd0a22 0x31e402842ab8f42 0xcee63a800a8637 0xf5645e81e911f9))) (q (q (w 0x152a266c11f0a51 0x154c557431f863e 0xa641e344fb8522 0x148e11283608533) (w 0xaf22a9c16d037d 0x6fa2c0c3e718c6 0x114c1ce45859d2e 0xaf43e9849b08fe)) (q (w 0xc8c1a581f88b1f 0x165634986f68b23 0x165e1298e230b59 0x14a22cfc54511b5) (w 0x101e09c84d9080e 0x2bb226cc305117d 0x168c16445a983fe 0x173e0e388ca8b6b))))))) (q (q (q (q (q (q (w 0x2d6a2edc2e10395 0x2982196c32d031a 0x25c64d45df8ada 0xd3c6e883fa8bc3) (w 0x95c0738eee87f7 0xaa415e40e78ef6 0x17402f82c884af 0x4a42868bae8bc7)) (q (w 0x17e617c88be8bcb 0xb0213dc27b117d 0x91c58b46038932 0xd5428b83328c1f) (w 0x19ba30cc35509d6 0x1fa403646238612 0x1b61a782bd0416 0x7e2316cd85117d))) (q (q (w 0x210c365462f8f56 0x18fe2f181be8c7b 0x4c11f8187069d 0x1444167820b00ae) (w 0x4e14382bd0fd2 0x127402bc7451761 0x1f943e88bab0ade 0xab415f823f069e)) (q (w 0x14463f282ac830f 0x16020bec2f502f9 0x134404981bf00be 0x1f445d5849d13be) (w 0xd3c09589810fca 0x11415682bf047e 0x22fa320c3e7053a 0x5b4247433d867a)))) (q (q (q (w 0x191639480a6891f 0x1eac4c081c10256 0x1c7c0bb81791006 0x3a5c43884a1050a) (w 0x3a5c6f74285919a 0xaf43e988d110e2 0x14b42978bc28c8f 0x2d741f384c5093e)) (q (w 0x127c2298b788c97 0x2332229cb5d098a 0xbe406b46558c82 0x2404216891a81af) (w 0x10dc5ce8ab485f3 0x127c2298bab17e6 0x233426283e716ba 0x196e254834e8caf))) (q (q (w 0x5a217cc65505f1 0x99c112854b14ae 0x19ce4f880308ce3 0x236233ac53107c1) (w 0x235433bc8d107c2 0xe72343c9f10cfb 0xc14065469792de 0x1a864f8823e8d3b)) (q (w 0x226c469816f11a9 0x27a0b7c8cd1192 0xa1446c46a99166 0x233c46588c913e2) (w 0x29844d586fa850b 0x1aee02d88cc8d67 0x1b462628a611211 0x27c44688e1d0539))))) (q (q (q (q (w 0x117a14ec8cf119a 0x1f448443fd87fa 0x1f60098531123e 0x273222fc1871199) (w 0xd0c64f45e58bca 0x6de1aa81b68daf 0x5439687750459 0x5c409401585ba)) (q (w 0x347c3dd87350876 0x2b5a116c1f506ea 0x4140a143558ada 0x50e0b581650076) (w 0x174c5ab894d0d95 0x1a54336866905ae 0x2d5c58c86ca82d7 0x216442a87ab1296))) (q (q (w 0x1a540b5861f0dee 0xbbc25681fa82d7 0xbbe29880c683f7 0x2a8a21ac9f10869) (w 0x8b221dc8d90a86 0x1f4c0bc8177002a 0x1143c2820b057a 0x163c29282d905ba)) (q (w 0x126c2b9859a802b 0x1ce429c8b2e845b 0x33ca1a5c22d0696 0x2e941ee8c7309fa) (w 0x544854669912e 0x1bdc2b98630802b 0x5434a83430776 0x1eac0fb82dd05b2)))) (q (q (q (w 0x56151884f008a 0x242c65886d70761 0x1eac00a8099012a 0x16945dd4015808a) (w 0x18c61d888da8b4b 0x52142c6bf0509 0x6e429281a1106e 0x170c6b540158dca)) (q (w 0xc146098d790446 0x5b44668525117e 0x25f46cb84fd0ace 0x18dc54289ed07ba) (w 0x16922e1c6e5112e 0x1ccc29888070fba 0x162c2b7815315d2 0x252c4de8c2d045a))) (q (q (w 0x1e943d4885d13ea 0x169634a87a10f46 0x233c4f8815314c1 0x26f44a5858b0d7e) (w 0xa6c37b885710aa 0x2d5c38d824905e2 0x236c34a85a50686 0x5437285ff0b62)) (q (w 0x23242e188d90bfe 0x16c43288285018a 0x1b242754015919a 0x20ac1738633165a) (w 0x2f8c29d853708d2 0x235424f842d073a 0x1b9400a85ff11b2 0xa1646686eb1192)))))) (q (q (q (q (q (w 0x33c363862b11b5 0x2f8c29d8537109e 0x5446c88d5085a 0x233414288c90dca) (w 0x16346588ea4802b 0xf1c09582dd05b2 0xa16298806d0a4a 0x1fdc64d822d1399)) (q (w 0x1b415182cf012e 0x338a234c6e10416 0x12642474015802a 0xc6a247cddf0106) (w 0x236a2d2c42513da 0x27b42e1c5310e2a 0x233c22480510ada 0x18ce22287930d7e))) (q (q (w 0xc6c028848f0ad1 0x233c2e185310ada 0x1e4c31986bf0b4a 0x123e46c8015088a) (w 0x23222e1c0830d61 0x233c53087f717c6 0x2352319c56d0d7e 0x112434188bf1a22)) (q (w 0x18cc18d80510932 0x5424788d9088a 0x5602188cb19c6 0x2362224c2a90d41) (w 0x1afc224448f8aae 0x7a60f4856d002a 0x27fa224cc83091d 0x2334464889b08f2)))) (q (q (q (w 0x233c2a185310a1e 0x225c58584c90d7e 0x1d8c0f488d90892 0x5415482bd0fd2) (w 0xbc61a982f08893 0x1a5438d83431a12 0x8240a1447991b6 0x88c16b89950982)) (q (w 0x13ac1e3834909e6 0xf6427f84f9074e 0x225c1d48b0b17c2 0x128423c448f8552) (w 0x213c3d082850a86 0x236446486310546 0x233c24788cd11a6 0x6e432884490d7e))) (q (q (w 0x7a60f480150552 0xaa446a82ef0859 0x7a446c88cd002a 0x14dc59741e98086) (w 0xa16116858b0f72 0x32da0f4c1e91195 0x19b433786430522 0xaa400783c705ae)) (q (w 0x10cc0d9860a8523 0x2ecc0058107078e 0x22fc4288c8d10e2 0x1bac221834d0522) (w 0x15b422c84cf001e 0x126415187f714c2 0x1afc46788d30a86 0x105436542918552))))) (q (q (q (q (w 0x236c34a844982a6 0x150c53085310522 0x20fc3fb86510b62 0x1afc46782a90546) (w 0x6e446c81a1103a 0xa460f480150552 0x1fc41ef84cb0a1d 0x129424c84a9092a)) (q (w 0x1fdc2a18a610a62 0xdbc15e87e90546 0x2da427484f716ae 0x11e62a182a30f42) (w 0x11e405585db117d 0x10d40fd834d10e2 0x232446c82a311aa 0xaa414886bf119e))) (q (q (w 0x19ba00ac1e9002a 0x520f4c5ed046e 0x5667188cb0086 0x8de10585e1059d) (w 0x39ac148c16d18d9 0x160c076897d09fa 0x2324372854d1136 0x542d68a6704ce)) (q (w 0x162c11480f481db 0x229c45582d90632 0x5cc0bc858f078e 0x6e42928099147a) (w 0xa8c41f87f7002a 0x2fd207ac0450f0a 0x3d40dc89031a8a 0xa5c17f82f081eb)))) (q (q (q (w 0x5cc0c5837b0a9a 0x1e8444d80f506de 0x1d0c15e87630546 0x236446682a9008a) (w 0xd4c1ba898281eb 0x1c1430f858d0a96 0x19e4190831d0d26 0x160c58584c90cfe)) (q (w 0x23644698efb01ea 0xab441c88c911a2 0x5444b80ed0552 0x11144d440ed8ca2) (w 0x3d607680150b5a 0x218a0c5ca770339 0x9c77d85290992 0x125404181c1023e))) (q (q (w 0x5b455681c507ea 0xab441c82bd0ec6 0xc84097419d8552 0x272a178cd8b036e) (w 0x2b5c5568223049e 0xbc444d85830d5e 0x9d430f88bf19f6 0x3bec164860704e2)) (q (w 0xb3c0df80110106 0xa8c3d0850b033a 0x1143a182bd0ec6 0xf2c1f8419d8552) (w 0x15e4137850f07a2 0x1fbc39887bf0992 0x5cc6588c9b0ace 0x4a44c1856d02da))))))))) (q (q (q (q (q (q (q (q (w 0x4c1a683530256 0x14c453084590886 0x1bac0ce88cf0a86 0x1fa415187f708ea) (w 0x67615488d3057a 0x298424c856d1701 0x10cc0c588cf0a86 0x1fdc0078897033a)) (q (w 0x68440e82a90546 0x23640dc82a9002a 0x3b607680f51192 0x2d4207ac093037d) (w 0x67641585370a76 0x13142c5853716a1 0x2334127c49f085a 0x1bac46a88d105e3))) (q (q (w 0x1fdc07688d90bfe 0x23243728be31056 0x160c72343d1802a 0x12646d5831b0156) (w 0x235446885d50cb2 0x187430f82670a9a 0xf446b084450c2a 0x23243728be31056)) (q (w 0x5407688d90b5a 0xbb400c810e87a3 0x2d2c2308bc105ce 0x162c24f84c50a06) (w 0x234c4668efb1a72 0x175440e82a30fee 0x234415482ad101a 0xcc46488d911aa)))) (q (q (q (w 0xf440dc82a90342 0xfba087c01501da 0xf0c274853b1782 0x126425984ed0a86) (w 0x22fa173c4750552 0x641738a15038e 0x3bec69c8b4b07be 0x68440e88d310e2)) (q (w 0x234415181fb0372 0x5415482ad101a 0xf4408788d911aa 0xd4c6ce40ed81da) (w 0x1c6c1a1810f8dee 0x18c446d8695045a 0x194446488cd11b2 0xa8c42787f70f42))) (q (q (w 0xb9e2ff80ed11d2 0x27d41be8b930df5 0xf463d087a312d6 0x233a1f8c0ed11b5) (w 0x15b461386b314ee 0xdf40b68569105a 0xf3c37b88590e86 0x187430f826711b6)) (q (w 0x23245de84450c2a 0x23a400a85ad11b2 0x1b32173c2e701da 0x213c29b853b0c56) (w 0x1a5415183ad107e 0x239c47688e30baa 0x18aa21ac8e911d6 0x15bc46a83ad0a76))))) (q (q (q (q (w 0xed427588d1109e 0x2a1d6c6950546 0x398c0ae8479801e 0x236c1d688d882bb) (w 0xb9c07688e9002a 0x189c17284ae85cf 0xa141e38089073a 0x1e3c3c887b315d2)) (q (w 0x19ec07c83230f1a 0x203441c834303ba 0x19443d589bd107e 0x14c1b382a3055a) (w 0x106421a84cf0d2a 0x23ac47288ed11c6 0xb6431a408991d2 0x149465883c71042))) (q (q (w 0x9bc314860885cb 0x15cc1a6810e875b 0xec41da84eb109e 0x7744e8410f8546) (w 0xd4c6848efb11a2 0x20342b9856f069a 0x13ac087883f109e 0x1a5415182ad076a)) (q (w 0x23a432883f111b2 0x5407682e70112 0x188409e8b6a821f 0x249c495881b0672) (w 0xa8c427882b123e 0xce65a98922827b 0x246c4e885a303b9 0x15bc14d83390a8a)))) (q (q (q (w 0xd0c1da86f70ae6 0x1c6c124813d0d2a 0x213c40688db0762 0xa8c15687a1107e) (w 0x23a400a8089021e 0x1822044c2e701da 0x232a076c26f0536 0xc744c140898112)) (q (w 0x43e167885b01e2 0x12ba09ec6950ded 0x277c28783e5014e 0x159c65884c90fae) (w 0x11dc2b684590256 0x233c298854314c2 0x1e840b688d114f2 0xaf43f482a30fee))) (q (q (w 0x29e04480150ca2 0x9be2648535119d 0x29e46480a711b1 0x233c14dc5310cf9) (w 0x5404488d914f2 0x2e9469640a7814e 0x1a1473742e795f2 0xb9c654833992fa)) (q (w 0xe9c1d48c5d025a 0x46a1d3c5831cd6 0x1f8c3fb83b59b76 0x236463d85310d6a) (w 0x15a403784c9119e 0x38742c18e6b074e 0x232437381731136 0x22400a816d014e)))))) (q (q (q (q (q (w 0xe9e2108a7e814f 0x269a1f8c0850c89 0x2ff21d3c637074e 0x233435a80930b16) (w 0x260c469441994c2 0xd341a984191b56 0x2984221849908b2 0x233c09489f10a86)) (q (w 0x20c3f487f714f2 0xaf43b181bf0022 0xb3c15188c911b2 0x106600a8089014e) (w 0x108662686011c0d 0x27b467f83390ac5 0x9145d28d4f0196 0x1a7445f44358c6e))) (q (q (w 0x1aec5ee88d0891f 0x233c3af87e508ea 0x244c00a808914f2 0x244c044805a894b) (w 0x29c46c84a5037a 0xe9c57e44a58832 0x5448988cd084a 0x246a1d3c419094a)) (q (w 0x23642988bdd14c6 0x1d7c3ae87e50fee 0x29e446786bb037a 0x224053801508ea) (w 0x37ec0e144a5874e 0x1442d988bf016e 0x37ea05bc9770992 0x132405b85150106)))) (q (q (q (w 0x1f9446a85df12ee 0x6f43ae87f70ebe 0x126418d40b79192 0x298408d81c38ada) (w 0x21c446b84b28953 0x20c1f88dab0e56 0x200c3d58981037e 0x2dc09581290952)) (q (w 0x29e446788cd088a 0x29c00a84a511b2 0xe9c0dc80890832 0x5620c891311b6) (w 0xd0c69a8ca5078d 0x120a053c2a30f42 0x2de0958ab508a2 0x13245b5840d0a1d))) (q (q (w 0x15b40dd8567058e 0x27c4530854308ee 0x1fdc0b6817911b2 0xa8c15e87e90ec6) (w 0x23243708a79119e 0x266a1d3c089002a 0x31b4167834d01e2 0x9241d388d910b6)) (q (w 0x232437083b109d6 0x111a00ac089002a 0x18dc2d284251746 0x3302044c44514f2) (w 0x3c3be80cd09ca 0x6f40b68b4c874f 0x5600a88ca87e3 0xa8c216819d0785))))) (q (q (q (q (w 0x14c41238292833b 0x233c29889de848f 0x160c735806f0992 0x56021801480df) (w 0xf7c5a580ab1d65 0x1fb2149c48d0926 0x103631b825d048a 0x106647586e11265)) (q (w 0x702223c6b70029 0x5e464d80c9012e 0x11460bc8dc28383 0x15a2252c56d0ac9) (w 0x273432044af96da 0x6fc0958c9b0997 0xaf43b1858f0416 0x66c24d8066899f))) (q (q (w 0x2fcc0dc81e10996 0x1a7c15e87e907ce 0x30f4033419b802a 0xa8c3fb819b093e) (w 0x19e1f380150d3e 0x1cdc033822d0995 0x2fcc26780970126 0x1fa415187f707ce)) (q (w 0x19e00a869f057a 0x202a049c4331025 0x16ea0cdc637164a 0x3bec1f3836102ea) (w 0xc146b188d111a6 0x1a7c156880d0c8e 0x7c4295865482eb 0x4ac17241e19202)))) (q (q (q (w 0x3bec2c9858f1ad2 0x22fc7378dc511a6 0x233c46481e102ea 0x207432886eb0d72) (w 0x6e422385ad0342 0x1cda0bac0150d3e 0x2fcc0958c9b01ea 0xf9c1168469139a)) (q (w 0x1fdc46888db0caa 0xaf43f487630546 0x1ae446788c9119a 0x5434f844702ea) (w 0x5d635c801481eb 0x232446880671199 0x3d42238175119e 0x11a411685e480cf))) (q (q (w 0x232446d80311b76 0x1f4c15187f7119a 0x19c75f40f5857a 0x55c4434067802a) (w 0x17ac5d3887083c3 0x233424c8dbb0942 0xc16298801285cb 0x2c2c1ad84ff0285)) (q (w 0xe8c55b820f17c2 0x15b446d887118be 0x19440a984990942 0x27c4508854314c2) (w 0x6e435f88cf0ce6 0x162c41f80270b62 0x233434182a30fee 0xe9446d414391b2))))))) (q (q (q (q (q (q (w 0x8dc59082851136 0xaf43fb87630286 0x232446688d90546 0x1f4c6b941438d06) (w 0x233c15e839d069e 0xb9434188cd0d7e 0x78445f42378286 0x164c299887103c3)) (q (w 0x1afc467806d07fa 0x23343418143046e 0x2a1c1a7406d99c6 0x257c1f841438416) (w 0x83c0428870846f 0xd2420a816509a2 0x142434986cf0d96 0xf7428784dd022a))) (q (q (w 0x2c21e83df07ee 0x20c5288493092a 0x45624c800f004e 0xb964c98e350631) (w 0x1dd41728117117d 0x27fc0bc889b0e5a 0x15b422c8115037e 0x150c2548a6111a6)) (q (w 0x4ac09480d513e2 0x1fdc2d881b9023e 0x1d8c4648be3107e 0x1143c282bd0fd2) (w 0x1a0c03686bf119e 0xf7c0a140d591b2 0x233c06a89f1050e 0x1adc341806d0d7e)))) (q (q (q (w 0xc14467406d99c6 0x45c44d40d591b2 0x14c411b41159422 0x88a0a1c4450952) (w 0xbec18082f501ba 0x38206ec1d9079a 0x1b2070c03b0356 0x294c46d406d8086)) (q (w 0x3bec46988d510a2 0xa9c21184908357 0x27b42bf80830966 0x226c0cc89ff0af6) (w 0x24ec2198871074a 0x9c477d88d50c1a 0x1143c282bd0ec6 0x1b40d582af103a))) (q (q (w 0x2ae211bc00f0372 0x221c2b6815f03b6 0xe94107889b0332 0x183449d843310e2) (w 0x1d8c1388efb11aa 0x20740228785057a 0x6e403681ab055e 0x384c4698237001e)) (q (w 0x76e1d2889a82bf 0x57c0dc8dc513fe 0x384c0d582bd0ec6 0x17220afc04300da) (w 0x139425b800b0f12 0x6ae007856b184e 0xb3c05280e11421 0x8340d5816d1396))))) (q (q (q (q (w 0x370404540a58372 0xaec21982d7014a 0x236c3108a6d0c16 0x57c53c88cf01ea) (w 0x21c446882af103a 0x234c13888d51276 0x384c0228785117e 0x19d40bd408b80da)) (q (w 0x235404586eb014b 0x29e44678e1311a2 0x10c03688bf02be 0x206c26484a48117) (w 0x2c4c1ba84330cfe 0x5b44688efb006e 0x6ec163851a81c3 0x3afc46c80d513e2))) (q (q (w 0x5e40708a79119e 0xa8c42788d511a6 0xab441c82bd0ec6 0x1b470982af103a) (w 0x332466340f591b6 0x2fe446c415f892e 0xc0410685d5110e 0x5bc5c7822d1aea)) (q (w 0x57c46680311d2e 0x2c4c13382750866 0x22c4698efb006e 0x20ac3fb88d511a2) (w 0x384c157881d0546 0x836008808300da 0x146c124879506b1 0x27c44a980e3133e)))) (q (q (q (w 0x233c1098ebf11b2 0xb3c0df820d14f2 0xef446d862101ea 0x20ac46a88d111a6) (w 0xaf43b182a3109e 0x76a071ce1300da 0x89416a40f582e6 0xc744c185d902d2)) (q (w 0x31b4133885b01e2 0x6fc041806d11a2 0x83616782bd0ec6 0x83453c80a5119d) (w 0x384c07186eb01ea 0x1b4468808b11a6 0x13bc269408b91aa 0x26a052c67f0cf6))) (q (q (w 0x1d2c5b584c513ee 0x10e204dc72f0e6e 0x221411140e388aa 0x3741b2836306ba) (w 0x10c04540dd8372 0x24d4207809a8117 0x23340188141012e 0x236c2578433088a)) (q (w 0xaf43fb87d311aa 0xac403685ad17c6 0x5dc0bc816d0116 0x233c2548672812f) (w 0xa8c3fb88d914f2 0x3d404580971d7e 0x26e4f88676812f 0x5f4161826718d9)))))) (q (q (q (q (q (w 0x22c04b806d0b5a 0x67c17888d881eb 0x1bac2ff88cf151e 0x1ac42638daa82fb) (w 0x20d450888cd02ae 0x2c940be850b08a6 0x20c46888d501ea 0x1d8c3e987e9037e)) (q (w 0xaf416787f71056 0x1b40dc85ad17c6 0x3d604b808b0bfe 0x233c35d84a911b1) (w 0xa8c16787f714f2 0x22c04b80f51d7e 0x5cc0ed8e1c812f 0x237a0abc09701eb))) (q (q (w 0x248420c8bdd0286 0x170c0df417d8d3e 0x200c0cc898113da 0x3c22284a9074a) (w 0x36ec12341998372 0x38744678199119a 0x55c4688a7911b2 0x1b404b86e50d3e)) (q (w 0x2f4c26240978116 0x5b46b088cd1b8a 0x196a0abc8bf0372 0x3584466419f8a76) (w 0x1f4c0ab81db8a4a 0x16b45f182bd0fee 0x55e46a806d117e 0x6ae22281ab0ab9)))) (q (q (q (w 0x6ac46686bb0b25 0x5cc44d82a30fee 0x275446c41ab82da 0xa8c6b087f70952) (w 0x29e402d88cf119a 0x22c04b815700b7 0x22c0ab81ab059e 0x2a220abc097117e)) (q (w 0xa4c25984b709b6 0x111425487f7127a 0x1aec59a41ab801e 0x2d2443881ab119a) (w 0x29e42ea88cf13e2 0x234446a8e1d11b2 0x22fc0ab86e50d3e 0x10c045806d012e))) (q (q (w 0x141c0e085388117 0x21c44668e970b1e 0xb2204bc2bd0ec6 0x2941ba854b01c6) (w 0x49c06487c90fbe 0x5dc0bc82ad1072 0xb462a82c8814b 0xb4416984fb04ce)) (q (w 0x3c052820b0106 0x45c443809708ea 0x234418181731136 0xfba016c06d1df6) (w 0x13a422a84110a1a 0xb241b08055069e 0x89424c81c50a96 0xb4416984a704ce))))) (q (q (q (q (w 0xbfc04180111d2e 0x203401682cf037e 0x21c415e82ad0ec6 0x234c03688d11df6) (w 0x352016c08b0606 0x29e408b8ebf1422 0x2960dc81731136 0xf9c21984e1119d)) (q (w 0x128417e84730ada 0x301c2a140c9889e 0x233c75f88d901ce 0x2334036830314f2) (w 0x234443880a50192 0xb6045806d005a 0x3265f48d911819 0x20c66686711971))) (q (q (w 0x1d8c064889b13fe 0xc0c03688d104ae 0x12e405584a68193 0x83c3e081de8157) (w 0x29e40df8a110106 0xc0c0dc82bd0ec6 0xb406480a5059e 0x24ba016c8d30116)) (q (w 0x35ec58040a5863a 0x6e418c80551b8a 0x35d40974055917e 0x236c2c98b2f0996) (w 0x226c3e483a50872 0x5cc0bc81771936 0x152c22a8be30fee 0x326036827111a2)))) (q (q (q (w 0x149408c8d811199 0x1e1402a82290192 0x114164861f101a 0x9c477d854b055a) (w 0x15603688d1117e 0x15cc06f89cd069d 0x24bc19a86f90ade 0xb6c09584511962)) (q (w 0x21bc1058319058e 0x234445f88711602 0x1d8c151884f02f2 0x3260228785057a) (w 0xbcc10c8325125d 0x1cd411387870f1e 0x4ac43783191962 0x5e446883bd0376))) (q (q (w 0x1e1453c88cf02ee 0x35206fc06d008a 0x32406280df1d7e 0x29e446783a511b6) (w 0x1b432881731136 0x22fc5fa8055117e 0xb604588d3005a 0x2ef4222818b0851)) (q (w 0xfec1a48be880ab 0x15435c88d9012e 0x221c66d816d0606 0x1560b9889b022e) (w 0x19045a684451199 0x16b402a88cf1422 0x5b403688d10372 0x226c08b888719b6)))))))) (q (q (q (q (q (w 0xe9c14e405582e6 0x15453c8ebf1422 0x5cc44d8117074a 0xb403681b902da) (w 0x99c1be40558116 0x1d0c0df808305a2 0xc0c15e80450ec6 0x1f202ac0550116)) (q (w 0x233c03680cd1d7e 0x2a3a03ec20b0106 0x24c30a40978a16 0x4f464d861f002e) (w 0xb1c2654093850a 0x24c46c8097119e 0x23346e285930b1e 0x1fdc0dc81791ac2))) (q (q (w 0x39bc46d8be3109e 0xaf43e987630b5a 0x16b40ed88bf11a2 0x12a40bd4093917e) (w 0x1f415186bb0fee 0x24c0b68a79119e 0xb4036808b00aa 0x1f402d82ce80fb)) (q (w 0x1b401680550126 0x452016c0430116 0xb9c14e40558372 0x5b40b98055074e) (w 0xc0c709869f00da 0xb4372808b14f2 0x23640cc86ba80ab 0x29e4467869f1c3a)))) (q (q (q (w 0xb9c6da80bc80b7 0x9144d1810d0d3a 0x18dc1d28d79073e 0x39cc18181b902fa) (w 0x29e4467869f00da 0x1f4044817c80fb 0x16c0de875f0fca 0x1b453c88cf00aa)) (q (w 0x22c0168e130dca 0x16e0448e1c80ab 0x1a7c0a180890831 0x1b9435d407d919e) (w 0x25e372806d00b6 0x31601686e514f1 0x32621a830f185d 0x1b406288cf02fa))) (q (q (w 0x6f43af87e50dca 0x384c02a80f5012e 0x1f202ac08b005a 0x1b404b805514f2) (w 0x22c0168e130dca 0x31cc340819a805b 0x18dc12283030d3a 0x2324021802c80ab)) (q (w 0x1b649d8870805b 0x31a03ec56d0739 0x22e15e89bd14c2 0x25e0c6810103a1) (w 0x1e5c05a8cdd0f31 0x3c04b800b0f3a 0x284c19d8ae0812f 0xf1205cc9b30172))))) (q (q (q (q (w 0x2d8475f8a790e02 0x74c02780b50ace 0x316007809703a2 0xc64041815903a5) (w 0x24b2063c0450f0a 0x356440811115ea 0x37e04b832d0119 0x169431b8ba315f9)) (q (w 0x30542ad40e3884a 0x2ca073c18d020e 0x221c24888cf0932 0x1e5c05a802b0276) (w 0x22bc073800b0f3a 0x1a1a015c00f005a 0xb2477d8a791d7e 0xaf44de802b0866))) (q (q (w 0x22fc42888d301be 0x22bc04b800f0172 0x1dc2073c6eb005a 0x15b424c8ce11a5e) (w 0x39c647823f069e 0x3c01688af01be 0x10cc01540e791aa 0xabc4de881d0c16)) (q (w 0x22fc42880df057a 0x236c310800f0172 0x25c46988d501ce 0x62a015c02d115e) (w 0x225c41a860d0866 0x12645c240e79df6 0x2a8c0c6811b0016 0x12446c80e7018a)))) (q (q (w 0x3c05c88bf10a2 0xabc40e82bd137a 0xb445780df012e 0x10e402f8bf4818b) (w 0x18343b386270f8a 0x3bec052854b075a 0x3d646882af103a 0x226c52a8c5d0015)) (q (w 0x23645308d570ada 0x236c07a8ebf1546 0x11d44688227018a 0x2e445f80c710a2) (w 0xaf44de88c9001e 0xb445780df012e 0x173 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14563901555),(1,220453289410566),(6,14563917939),(7,1695883),(9,4501401918583242743830),(10,136352328269855),(13,8560262142083443318919),(15,1433759),(18,936862535503896711),(19,1777779),(21,8855369506618806108192),(22,12953534495),(24,131955220758616),(25,74962256289203561597247535),(26,41875022812958481354941074736952238112),(27,37783433386487233576230954),(28,131955422773392),(33,33),(34,3539066),(36,139104932995265),(37,128102769434758),(38,70427603630808318149271692),(39,14161666199),(40,129207381909638),(41,28723617899),(42,76473450479727998387216498),(43,846785444504077941287531642950),(45,72846451637437777497251954),(48,1585388572453232672),(49,1585399019894177824),(51,7600923351755734122527),(54,11142482000992471957535),(55,846827457222261993341820133455),(57,1135020365459718225),(58,1657386792527601681),(59,623994626214472008344639209617),(60,8671010159969348993138),(61,1302574),(62,121504222806048),(63,1085484072321605767),(67,9664602193),(68,9335137998015282405490),(69,1040398592252805152),(70,15704932475),(73,40047760308786088355680262036560019487),(75,129206509109407),(77,614087780615941434506853883936),(79,76168156509477547672862750),(81,1085463728604979335),(82,517972784979550255),(83,2535603294398448767539373326614543),(85,1085481321462358161),(86,76473745650166570382098632),(88,26599319866398691018670097),(89,1585314902959194137),(91,454634856566621551944209781992469311930382),(92,596756619808002477188080033824),(96,995410427218190383),(97,117658348617879),(99,48362899398698588996755494),(100,626470506329931762788816240754),(101,1085497266796888209),(102,129206509060238),(103,138550947881016),(104,2072609),(106,871585959134209477294905327648),(107,1085493966584275117),(110,1121502421831655455),(111,932347388185796731),(112,4237645265776174848422611510660074524748767259),(113,139104396075215),(115,492770909167519932594643714932815340331050),(118,109412288162616965599731757),(125,534854176828936409132123234440),(128,129206509035667),(131,14765605011),(133,64987511238522682488291475),(135,302092130150815673808398311450),(136,1135043459901522009),(137,74960484915318301963845664),(141,1585333595127021600),(144,503677390377333134855980148529495246913586),(145,869283249439776849),(146,19647110820264355939172366),(150,128655343894651),(151,3172948079714691530758),(153,118205755318287),(160,1504264403250921486),(161,71032029399389365583732758),(163,76169927396920721236754464),(164,16912441459),(166,1859799),(167,1085473624411078809),(168,1085491768768553075),(169,7626800067015688746573870955954248),(170,7600707143788107522090),(173,8892384591956231446688),(174,1135039063265132751),(175,8486434630091679285390),(177,4501523521824589799509),(180,4501523526773130453030),(181,40047212423740036742148711811555745824),(183,72544183180948034842239008),(186,118210386411551),(191,716157013214765191),(192,842260552030011537),(194,3246987288378746339342),(195,309521886265097328321653948448),(199,1058448728715944075),(206,2515320884796568250297916158763040),(207,549505682576580640),(208,228711304773754),(209,1085495067505189033),(210,4612194984015327518752),(211,70730646913613844503167147),(212,97318121644078),(213,344404805595285252407237177841320790253600),(214,120960373448863),(216,10201276503),(217,37480722140570882396266543),(219,11806461178467112427545),(222,1288047087694594070),(223,1288047087694594062),(225,129206508560465),(226,132505379938511),(227,8855301913583611666464),(228,1585373177880715281),(229,549474891888590879),(230,58032940707387591113433119),(234,102816082452594),(238,113652235457531251960594505),(240,1121502419818496024),(241,6530440161910302441486),(242,37176867282106849570316305),(243,7637668203529170501777),(244,72846304045471340477096134),(245,76170222544830298636025888),(246,1360113478899384334),(247,1360113478899417102),(248,1139547611097399374),(249,129661463334018364190367758),(250,1360112928808026126),(251,175926222913568),(252,175926222979104),(253,15200662114418351669265),(261,549456748805799950),(269,222104838832168),(277,1080969474289303585),(278,1585335793613381664),(287,67076384030752),(289,1612345298024603689),(290,139104060350578),(294,414379548592177184),(295,61151627521332621986457939446793363488),(297,76473450479738993033724076),(299,28724510835),(302,1139543212648169641),(303,1085481323139948679),(304,4464634531777360625696),(311,12618536832744187748377),(315,17531121683048928624328710),(317,102815948431406),(318,563016481593032760),(325,837765199679455391),(326,8634040092485383184499),(328,85220338917418),(332,4612235493318202728474),(333,5030631862442281217548010056769568),(335,563017028999577629),(336,12080996520),(337,3383418),(340,15704481907),(341,11843503298048497549334),(342,3440762),(343,3407994),(350,3506298),(351,3473530),(352,596758433233301074223644999712),(356,549497984988561450),(357,788223404620783751),(358,1035924683063902376),(359,549456748805832726),(371,9335137998011658092658),(372,8671005660219421343883),(373,1058448727440711795),(375,15503138905),(379,16442933362),(380,4868347819558653410343523031711775),(387,1544801197004095520),(388,132504104632497),(397,129207381917903),(399,2515320882982958146418694599032870),(404,128655411290235),(405,1099007514245226610),(407,98968060182643),(409,66526628028441),(411,8560329705973458714759),(412,626470506329994823079204077682),(414,1058470170803527726),(415,116560246309013),(417,11806479223652350337056),(421,7139717689373892605146036376436761),(423,67076115529760),(424,4501298313802184654873),(426,139104060088413),(427,14161436786),(431,26599578080260235488075790),(432,517972787932479526),(435,549502933931933778),(437,1080969473349263407),(438,623996740321928744308330168472),(439,549474892626919453),(441,1085496714558021798),(443,27716903019),(444,1414197357163462698),(445,11585104780670016069658),(447,4501487471584208085018),(462,67076383965216),(469,4501298313801580666897),(470,109412398910640352687251501),(472,562985691509030944),(473,24181431311148993462222862),(474,12987588805059911802912),(475,109415903936137792586604586),(476,932356185352691847),(477,68727597850716),(479,23879015370781403396653070),(480,549505680898916384),(481,549505681167351840),(483,67074571763744),(485,517972787932512298),(487,136347831410803),(488,97023750071696800807870506),(489,563008783468134432),(490,1135012669817847841),(496,307046006444898092689362976800),(500,1085494515534741673),(502,4501514517922930090001),(505,7637762792865307517043),(506,9335020891779043483802),(511,68727597850653),(515,534855084593329391959903723654),(516,1035947225669755014),(518,9335137998011188256882),(521,72542633438249969099472926),(523,238048629882912),(525,9335137998014611325100),(526,9335174030111171772494),(527,563017029536448541),(528,304567405766679315418274381856),(532,1135036313143730330),(533,34155991687204313848217632),(534,549501282852397088),(535,131955220938833),(536,569514684244995685410338291758),(538,626470506329931758939854454898),(541,1116959785448243232),(545,549505679355215904),(548,511825888452561598450033317036618943234129),(555,1761400),(557,87421577306235),(559,510069079618958643147150245920),(560,109412288162616966941990923),(561,9187564045424532250829),(563,1020135437826175646525613670425),(565,27716984939),(566,435806883542358030672054009992),(567,130306490867827),(568,120959836577949),(571,5682146662241431453718),(572,13892731014),(573,4169450592853186437152),(574,129206710657163),(575,1504246261309063182),(576,549502933931802674),(577,1504245711217672206),(578,9335137998013268852904),(580,8892371099300633370793),(583,1085497266796634158),(593,74962256181070990917959712),(596,12987566287611530764320),(599,9298240006267967455386),(605,9335174030111238922385),(606,7600707143787033649178),(609,74962256181087483726626848),(610,1585329197416046624),(614,972895731106496535),(618,8855220860888772255776),(620,132503030603822),(621,14295916658),(623,8671010148973494280327),(626,14161174642),(627,963886882650996851),(629,67074571829280),(630,1053905540629528608),(634,10551749296938616569873),(641,549501283926147120),(643,549487538352627729),(647,1540279456911474758),(648,2809978),(649,1540279456911376406),(651,309522188754829167557834375200),(652,414379548592177181),(654,7747992842361058353166),(655,4612235519709635936285),(656,563012083009577008),(657,752164366870962246),(658,4501361364196363853850),(659,2535603292888804274679759885295634),(668,224306345377817),(670,3793251339715486174726322009661454),(672,36271058496239748084465688),(673,549505680831807520),(674,563016481593237611),(675,136903761952921),(676,62266763809367443334496273),(677,4501523527323087593514),(681,1288114707726852110),(682,105561303941152),(684,648585424134479904),(687,111834272426474686953177138),(704,4501469472580807770126),(706,10552465430852086784026),(708,871585959134056323021737222176),(709,1585333594590093344),(711,549482590416142350),(712,792374110366181861467627921426),(713,4501361364196363853846),(714,1711502556964798572),(715,5132046387854321353888271600787571),(716,193520221224992),(717,193520221159456),(718,193519952724000),(719,1134973634269290603),(724,118208171581585),(726,15436898419),(727,15705333875),(730,4501523526773063106602),(735,1053955575053140115),(738,72846488553457116522037415),(739,8892380109248801398926),(743,1080969471872852000),(747,8855148803289835233310),(749,4501514496480305741855),(753,549497984988176395),(755,297137346941367964621597106216),(756,297139463225581012236298698758),(764,132503030833198),(765,65289410679054060817121415),(769,596758430023418982762189094944),(775,2312449737063961341988688768753696),(780,4612231002365173694489),(785,1085495067505336500),(790,1058448727105191982),(791,238048629948448),(798,511804786775564539324742125443552307978287),(799,708138578656780365563720482827),(804,1080994218401956027),(805,7140235158587696201029661403766816),(807,1040437628540108969),(811,3925396716718784801887259240753071221488484383),(814,1657386792527724592),(815,1657386792259289136),(817,8892398124748231794858),(820,76473708761182569862742131),(825,1117024663346200698),(833,12483256435),(836,15235440754),(837,15235178610),(838,842269899086971035),(839,124808731189362),(840,1017928976453288050),(843,72541378996590465425604638),(847,16711630971),(849,931043344219167655751412547668),(850,1139547610761887858),(851,927828394523099279),(852,623994322949778749179195293726),(853,76473745654660274002067614),(854,1085496717980688557),(855,9335169523761758765171),(858,12618608887587232473170),(862,1116998271308333089),(864,8671005660219488985288),(869,1693419988130267224),(870,1693419988130267192),(872,106394622638951579131764768),(873,9335151512112028336334),(884,14757953772949051621434),(891,1711436586065756268),(899,911198830801286072391768571952),(904,101716571029674),(906,4612231017210393067552),(908,479173070429004671535811057711659683528710),(909,11806479192865622130720),(915,76473450479729097831727248),(917,8486466158039661658246),(922,222652312666118),(923,224851335921670),(924,224853617901608),(926,8486335536606225973407),(929,3547451),(936,1441231049958219808),(938,1585335794216992797),(941,968370688653090930),(942,3383583),(945,3514655),(949,14610379820359375208506),(950,220455571390504),(953,1918668573440592896006),(955,3186987),(956,66800678634040638034854036),(957,1049465168827113642),(958,129206710821018),(960,3481903),(962,3547439),(964,113809252556943),(965,3186995),(969,1085494517682487497),(974,932333094467477639),(981,3547457),(982,3252579),(983,28110587807869520008265734),(984,8633913987295756763182),(986,842269349062525062),(987,222656742391880),(990,1135039063265132714),(992,106114214731921),(998,299615645461887276137289482254),(1000,3481935),(1001,3514703),(1008,1053958323832209555),(1009,3383639),(1010,3449175),(1012,3514711),(1014,132505379938449),(1016,4575211411229903487004),(1018,4501298318750389633041),(1024,11806997106822568337440),(1028,36574175493948582075686982),(1029,8892393606303452627088),(1030,3449191),(1031,3481959),(1033,12322780866295170981919),(1035,198463056855046),(1037,1711436585461702748),(1038,3416427),(1041,15237370936289686577183),(1042,33853944816845430664527916),(1044,1035945575999725773),(1046,1135019269840666778),(1047,76473708761179823500034248),(1050,136354878636147),(1052,3449203),(1054,1139543212782157992),(1061,299615645461891771489036132384),(1062,87421711753366),(1064,128655343083563),(1084,932336942758183047),(1093,5030631862445306618660444455690272),(1094,136353804386393),(1095,8486186887577791701081),(1096,10551893420373096783894),(1097,106394622792125097779626016),(1099,1139547061341495411),(1105,113648177664781274600841272),(1110,1441214007527989280),(1120,1504246261309063238),(1123,1085481323139809415),(1134,1085497266461343889),(1136,129207784038539),(1144,8892389095555858817184),(1151,963883580156223566),(1155,13024518340703362875439),(1158,13577366650333239451665),(1161,15704998011),(1178,1504264403250921542),(1180,113813011112078),(1184,126451958292585),(1186,16913350779),(1188,2398328957001978265617),(1189,3449209),(1192,3383599),(1204,36573843430029008950460454),(1206,1080990364070625361),(1210,2398292928205697581070),(1211,129207381934287),(1213,977397681265098894),(1216,3547423),(1220,34155401386890355515187232),(1221,14508844018487257410519054),(1222,111611974221965),(1223,1585329197147168785),(1224,596758130928433056269953491088),(1228,128655411011707),(1234,34155401386895302713409567),(1236,1139543212648317130),(1239,87421443301462),(1245,1441187618846277664),(1246,3514721),(1247,9298240006267967332527),(1252,111063224967282),(1255,87421711769734),(1258,2040035),(1259,139102114128026),(1260,235308374245423),(1264,87971601784979),(1265,10671579270),(1267,2810143),(1269,1062978719843836079),(1270,16980353224),(1271,963881381267652723),(1272,16644751449),(1275,1585329197415661585),(1276,132503232192558),(1278,932347937941610635),(1282,6899802946928724983886),(1283,13023865234634620395537),(1284,213310893555784),(1287,842260551761551505),(1288,117658348617751),(1290,936862535235526801),(1292,1058448728581857446),(1294,1139528367362121843),(1295,13356510174086020554794),(1296,1062978718233223343),(1297,102816149790875),(1298,4381475898980374654106859228758152),(1299,7637668203528969142410),(1300,118208238706835),(1302,3383631),(1303,2892111),(1306,968387733096882311),(1308,111830139837875020363948051),(1311,871584749912809560241613758496),(1313,1085495067438088337),(1314,3481969),(1315,8892371093803075444872),(1316,15772237997),(1317,131955691233424),(1319,7637672709877576900742),(1322,87971601817735),(1323,132502963200105),(1324,9298244509318241452204),(1325,12618608822715979284559),(1327,1053957775351300234),(1328,1585333595462623264),(1330,7084382987553988771984),(1331,1139543212648317098),(1333,932332543839166602),(1335,7933032281490637086863),(1340,1761394),(1341,8670987616130876784779),(1343,9150670557827942711496),(1345,87421443301514),(1346,1085497268072161425),(1348,139102315430088),(1349,117657945956491),(1351,2039894),(1352,98967926169768),(1353,1950126262979002400),(1354,8633918497494601515146),(1356,12323208724203830894609),(1358,32340684347767820887670790),(1360,8634044613675988443274),(1361,933974),(1362,106113543676046),(1363,7895922620561037049995),(1365,114363102060679),(1366,139102651064474),(1369,1085481323139833991),(1373,1139539913509413066),(1374,1053963272909848659),(1375,87971601719435),(1376,8560329705973257412745),(1377,720663361352769670),(1378,118211057508499),(1380,1711498158918287476),(1381,120960373448851),(1382,932341891634372743),(1385,3481963),(1386,12013682803),(1389,96218677321870),(1393,102816283967647),(1394,842266599142604915),(1396,222659493994568),(1397,106115020226720),(1404,139103993176218),(1405,12322934004626561294350),(1407,79167991570447),(1409,14094540954),(1415,8670992147220174094495),(1416,1085497268139204777),(1417,13356005721448725102666),(1421,86748065148955690476503062),(1423,968380033428308121),(1425,120960239394955),(1427,968361341327909006),(1429,3246987288378746650656),(1430,1657386792527921231),(1431,15054128499941211496480),(1433,8670987639222433071242),(1438,114363102478471),(1440,4219246330294658346999938901196938),(1441,1085481872358973600),(1442,4169450606598021529670),(1444,4169432583401271197713),(1445,13208413754460270772294),(1447,1058470171608981619),(1450,115462278439051),(1451,11806479192865622065184),(1452,132503232192657),(1455,98417969029258),(1456,98416425255046),(1459,4169432583403485921312),(1461,224308761436232),(1465,716152614832693382),(1466,87420973490319),(1469,1080977173152145472),(1470,1058459725308846237),(1473,4381495706021261461097490666356870),(1475,106114416181405),(1477,129207784300683),(1480,76473745650166570851860680),(1482,14764564507),(1483,1139547610761756872),(1490,1139543212648112304),(1491,1085495067505336465),(1492,12953542824),(1494,120958829617266),(1497,1040445877024596103),(1498,130305953980587),(1502,132506923581645),(1504,13355992207350704087117),(1507,129207381516427),(1509,76473192009122789901680778),(1512,1121502421899878560),(1514,990909579994415219),(1515,1950094376000815135),(1516,2398292919958622093326),(1517,9298244509318174605513),(1518,12618117938602933084182),(1519,70730056581745549841088627),(1520,70730277978735121238950003),(1521,27716902971),(1522,16980074664),(1523,14832697501),(1524,1085473625417687185),(1525,114861308999722206988427362),(1528,116010557792371),(1530,549497982371094554),(1533,1040428282355720238),(1536,842269347921617011),(1538,1121524413810245804),(1540,1085494517749522601),(1542,12953387165),(1543,128104447197230),(1544,114912522731674),(1549,990909579658895475),(1551,134705946730703),(1552,569517707961641409315949715604),(1553,4169450597799847788561),(1557,9335169526511544508630),(1558,1711436585998639196),(1559,16980123816),(1562,121510599155912),(1564,9298244509318241714379),(1565,76171514199766512648708300),(1567,136354006221005),(1570,9187564032779678744752),(1571,1139534964834394226),(1572,16644890713),(1575,579425459220793870582377201706),(1577,7261726632733512488302100442046562),(1580,120960574546067),(1582,120956816351346),(1588,113809051148334),(1591,14352084835742194417670),(1592,71031291772857637833588850),(1596,129206576603271),(1599,96768164479022),(1600,16912195613),(1601,16912711773),(1603,136350113390681),(1606,15975173127648921772049),(1607,1892441),(1609,1058459725308936346),(1610,716158662683582609),(1611,87421309050969),(1612,1932092624492707862),(1615,1747432393037717551),(1616,129205167022126),(1617,11806208973589042167833),(1618,1819489987075645487),(1619,115462278439071),(1621,34155991723241357808361504),(1622,14362230873),(1623,102816485294234),(1624,1751932692720738310),(1625,1892472),(1626,2039910),(1627,1049465718582927530),(1629,113809185431598),(1630,3894678253593903689401101198688392),(1633,87421443268750),(1639,14564368538),(1641,9335137998015349260457),(1642,481920898216362016),(1645,729113),(1649,1892466),(1650,139104395960496),(1651,1040445325121503367),(1653,136905037275306),(1655,86871888756769),(1656,968388282986668167),(1657,139102315413658),(1659,181972664418344),(1660,891425031574052344718489354278),(1665,1085495067438227601),(1666,623992811276126011666770133146),(1667,1035941726299480203),(1669,12322888959833657434129),(1670,113813010727054),(1671,9335137998015013806255),(1673,11806208973588706598929),(1674,7121285479051029528691),(1677,129207784562858),(1678,31131758528153741401669642),(1682,116009148244110),(1683,139101778206877),(1685,75264635254997320633229446),(1686,1139522869333803122),(1687,1040445877024710791),(1689,1049465171377447046),(1691,927828394320977935),(1692,108203325485551235583762470),(1694,120959836577951),(1695,34155548960842945191600160),(1697,12886196257),(1700,945869731537051763),(1701,1085496717980573866),(1703,1139543212648169648),(1707,12987070844371237863453),(1708,87421443252359),(1709,72846451641939178571522217),(1711,129206173147179),(1712,1058470171139063982),(1713,9335174030111171543185),(1714,4612194960923368480800),(1715,101716571013289),(1716,13355929156955920621615),(1717,1139539913509036205),(1719,1116978479696125980),(1720,1085495617529675945),(1723,7932816108707785031814),(1726,126449676312647),(1727,1053955573241077907),(1732,102816350888050),(1735,1058448728715903022),(1737,1711436585126035515),(1738,1378133375638200343),(1744,1085494517682217105),(1745,120960373448861),(1746,9298280541963685331113),(1747,129206240559238),(1748,842271545871089778),(1749,129206576603278),(1750,76169411027718040785748122),(1751,19646963250823611354791942),(1755,136349643120727),(1756,14094123101),(1757,16107814993),(1759,106394622638973023098208288),(1762,113260301246479),(1765,933990),(1766,1121524412400894064),(1769,932356183070220359),(1770,792727003308638254),(1771,76171182131333993711485042),(1772,62871559003796005113151628),(1773,11610996782),(1775,71032029692171177501450355),(1776,102816485367922),(1777,70729060313450380912541810),(1778,1121528812259319953),(1780,549501281308631072),(1781,1441187618846343200),(1782,7600923328665922953231),(1784,307042983687456023622700843014),(1785,25390246441301327309316143),(1787,299609599688991978583224606749),(1788,1085481323140030609),(1791,936862535235395729),(1793,1135039612953886896),(1796,105563720744993),(1806,16912957563),(1808,105563720712225),(1812,1135043455740772441),(1814,1135020366264770638),(1815,9298239962828331688015),(1816,1135024764043100249),(1823,1058470170803527819),(1825,9298244509318174343337),(1828,1080972771884908625),(1829,932332544376094859),(1834,1135039055748030576),(1835,71335294263840300300902575),(1840,129207381909651),(1841,9298240006267967496339),(1844,1085495067773632657),(1846,1035933478015516705),(1847,9335137998015013798062),(1852,1135012669683376192),(1855,96768432914478),(1858,120960708993171),(1859,109412398910643651826237482),(1860,1711499808185606236),(1862,932332544376094855),(1863,968387730009702535),(1871,1121528811319795872),(1872,1085473625216385169),(1875,10604478497),(1877,1121502421430042769),(1880,1932106368723574816),(1883,1121528814205796521),(1886,132504104607790),(1887,2039922),(1888,132503030800430),(1903,869282149592932502),(1910,586846450401634976841080094856),(1912,96768433111086),(1914,93469629595694),(1916,136352327991353),(1917,128658296430691),(1924,1139522869333844115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6340e8811f08ed 0x46c24c8d2f0016 0x236435f88cf13e2 0xac4de80b90d6e) (w 0x37c04b88d3057a 0xae01688af001e 0x2afc5e3842f00f9 0x2e60c88a7a812f)) (q (w 0x16241898d5906d9 0x20c55240c594aa 0x15b455e836681bf 0xaa4276839d0d8a) (w 0xc0c39e83cc81eb 0x43457582a0821b 0x154064410d8606 0x32616b815480ab))) (q (q (w 0x74409f814f170d 0x162208ac3a10306 0xac06281151586 0x67422b40c5919e) (w 0x23542ff86bf11a2 0x192c65a41158dd6 0x26f408a88cf13e2 0x233401882bd0fa6)) (q (w 0xac6dd88d50bfe 0x325c0e841158d06 0x226c52a81830016 0x2334018851f012e) (w 0x1a0c08a88db11aa 0x25e015802d115e 0x233c1f38cad0c1d 0x45646888c914f2)))) (q (q (q (w 0x1bac75f819d11b1 0x25c6718114822f 0x25e01588cd1b76 0x15400f8597185d) (w 0x45601688af0746 0xa7c23f80df1135 0x88a06fc2bd0fa6 0x12845a188711d42)) (q (w 0x352c21980df0932 0x7c14580b91666 0x8fa00fc02d115e 0x16c4647858b02a6) (w 0x7c4ea85ad11b2 0x23245f187f7107e 0x61a00fc8cd0ca2 0x2a8c46889f107ce))) (q (q (w 0x7c6718ebf14f2 0x25c08a8e1d11b6 0x86a00fc02b119a 0x1edc18e824101da) (w 0x67c69c81210a06 0x23643398c870baa 0x20e440688d5004e 0x2f0401884f1055a)) (q (w 0x36ec1ce82af103a 0x21c454c8a8e812f 0x88c5e88eab05f6 0x234477d8097073e) (w 0xaf43e988d3119a 0x1afc33940978746 0x25c06fc6b70173 0x244c01688af1192))))) (q (q (q (q (w 0x48400c8c6e812f 0x321c2de85bb1412 0x3d42788bc113e2 0x2034013839d069e) (w 0x26f42c582ad1072 0x118446888d9057a 0x2334157881d1df6 0x2dd41d28b4081db)) (q (w 0x12844388313157e 0x3b207ac3a30932 0x225c07a834f1892 0x12446988cd1afe) (w 0xb445788c9012e 0x25e015801f1226 0x30340e88363190d 0xc416b83cd0306))) (q (q (w 0x5bc46a88cd0a42 0x244c469802d115e 0x25c46d802b003e 0x12845f488708063) (w 0x321c13e834f0692 0xffc44d818303a2 0x28e41bf40ed91b2 0x31c0528d1d0642)) (q (w 0x3bec45f83ad08c2 0x3a7c35b810d11a2 0xabc40e82ad1072 0x25c46d803101da) (w 0xb445788cd1192 0xac00f891311a6 0x244c75f843a8063 0x15d402b40979b76)))) (q (q (q (w 0x226c1f38a610ae2 0x29e41d288cf13e2 0x26f42c587e911a2 0x23644898ce3057a) (w 0x15e46680970092 0x29e46bf8ebf0189 0x15c04b802d115e 0x244c15e89bd0062)) (q (w 0x364a00fc02b003e 0xf9c307402b8aee 0xd3c14f8e288063 0x16640e1834e80af) (w 0x71204bc2bd137a 0x29618d897709b6 0xd60a3803511fd 0x21ac6b785071141))) (q (q (w 0x15dc6df40c59106 0x3160a380c51c52 0x8e2063c4c914b5 0xac411e40ed8562) (w 0x43611a88be81eb 0x2fa08ac22f117d 0xac405d40bf8562 0x466158828e8177)) (q (w 0x22fa090c2b10629 0xbec45f41278506 0x4fe16288be827b 0x29920a3c231117d) (w 0x2b6c45f41538562 0x5661588b5e82af 0x22fa0b7c2b10fc1 0x32dc45f41739442)))))) (q (q (q (q (q (w 0x5e62e388be82ef 0x22fa0bdca19117d 0xac45e5417d9802 0x62e16588be830f) (w 0x22fa0c8cd67117d 0x1c4445f41998772 0x67634688be8337 0x22fa0cfc2b104a5)) (q (w 0xac473741b99cae 0x7061588d608377 0x22fa0e1c2b11bbd 0x2e2c45f41db8eb6) (w 0x8361588a9483bf 0x22fa109c2b11bc5 0xac40d342198ef6 0x86e158828c834f))) (q (q (w 0x22fa117c8f1117d 0x35ac45f423193d6 0x8de68788be846b 0x22fa11cc2cd117d) (w 0xac42df41d583aa 0x9061f488be847b 0x22fa123cce7117d 0x28d445f42539446)) (q (w 0x9d656688be84e3 0x22fa13ec2b109a9 0xac439342838912 0xa1e63888be850b) (w 0x22fa145cd07117d 0x341445f428d937e 0xa4e33188be851f 0x22fa14ec4df117d)))) (q (q (q (w 0x1ed445f429f86e6 0x35e06b88be8543 0x22fa03bc077117d 0x68c45f415b82b6) (w 0xa9e32788be8347 0x10d2051c0a3117d 0xac403c42bb8562 0x24e158809280f3)) (q (w 0x22fa158c2b10671 0x285445f40ab8156 0x57e0af88be8587 0x34ca06ec0dd117d) (w 0xba2010c0e90042 0x1a0c6e540af815e 0x233c46c85430baa 0x5344ea81231692))) (q (q (w 0x38c0e088d519b6 0x814443820710e2 0x22bc03d8043003e 0x357c0f74123805a) (w 0x61421982e31846 0x16744018785011e 0x53602184a10a7e 0x53446a8be300a9)) (q (w 0x232429f859d0fee 0x128403d8205110e 0x81c4388123119a 0xb44578043003e) (w 0x1d0c1bd873880ab 0x45c29c81f304d2 0x163c15e8155008a 0xfb42ec82e3069e))))) (q (q (q (q (w 0x1adc02488d111aa 0x23c02a88d90d3e 0x1ec09188cd0942 0x21c4100889b1192) (w 0x7c1028887040e 0x234c01688af0086 0x10c66d809680ab 0x12841ce41179c3a)) (q (w 0x15dc08b88cd0086 0x226c02a88db1c3a 0x221c10388710402 0x22bc021801f040a) (w 0x188a02ac8d3005a 0x39c351839f0ba6 0x1edc024883b11b2 0x15c424c84ab11aa))) (q (q (w 0x21442ce898f0aea 0x226c03d8cdb0392 0x221c10388710402 0x22bc021801f040a) (w 0x20fc3fb86eb005a 0x17fc157881d0546 0x39e46480550dce 0x45e0218cdb047d)) (q (w 0x2c0238a471e11 0x126446a8d2f1812 0x2cc0078a1d131e 0x1afc3fb88cf0a66) (w 0x39c671800117c6 0x221c10388710402 0x22bc021801f040a 0x45a000c8c9005a)))) (q (q (q (w 0x226c00088db0aee 0x232402a86e70402 0x10c00f8205110e 0x141a000c02d115e) (w 0x81444386e719b6 0x446680551192 0x10c00f820710e2 0x1712000c02d115e)) (q (w 0x12a4467401f8c76 0x29e40d588ce805b 0x14c4301811a808f 0x2ce1128ef480ab) (w 0x79a073cc690015 0x6e4336411782da 0x48e31c84b1087e 0x53630a86650331))) (q (q (w 0x21d2055c4d90155 0x3320c2ce790a92 0x2d40e1418d831a 0x6ae1018a8a8333) (w 0x2b20dcc4171005 0x93c48c40ad87b2 0x1fdc49189271206 0x2e420e1c2a31056)) (q (w 0x18435241c9943a 0x11ec3d4861f137a 0x326415e4061915a 0x12e40108dfe83cf) (w 0x18fa010c0a91486 0x2160228981010a 0x7ce0e288291875 0x8060008015115d))))))) (q (q (q (q (q (q (w 0x1ec457426980f6 0x32ec14880cc858b 0x187c133807510e2 0x235422286150c3a) (w 0x232c4648be31056 0x16b4134869f0002 0x181c32983c680eb 0x24e4112843302d2)) (q (w 0x896157881d0f62 0x32c45e081631411 0x82c0df80630256 0x102c11280831976) (w 0x2a3c50e80ad07ba 0x232400088cb0d72 0x26f43b188d311aa 0x1a7c157881d04ae))) (q (q (w 0x234477d800f04d2 0x43a0b1c8af00ea 0x236c06780e10486 0x446588af02c6) (w 0x213c77d88d311aa 0x203446488d117c6 0xabc40e82ad1072 0x1ec134869f00ea)) (q (w 0x72203ac2691d7e 0x1adc13440e193da 0x2b203ac075021f 0x10c03a40ad87b6) (w 0x40ba88ae80eb 0x36ac0a6872a82c7 0x1d40b185ad088a 0x1b0433086da829b)))) (q (q (q (w 0x1c6c1ec8c1f0692 0x4fc30f83d1188a 0x111468d861504ce 0x236c34f814d0d72) (w 0x5423a8123083a 0x232c4648075115e 0x3afc01385ad0002 0x1ec00088af002a)) (q (w 0x5416241238d6e 0x33da091c0010246 0xde43138439063a 0x5361d6854b0c1a) (w 0x36940a682670471 0x20745ab824905ae 0x1e8446d80cf0e86 0x7c402282af010a))) (q (q (w 0x232c0138efb17c6 0x234446989131192 0x21c475f8001002a 0x1d423a80150156) (w 0x43c16281230002 0x1a0c0e340158086 0x1d600088cb0086 0x11c4f88b4910e1)) (q (w 0x23642ea8043002a 0x359446d807514f2 0x232402188d511a2 0x11e00a80011196) (w 0x1d6007818d0015 0x232c0218913038d 0x11e02380150002 0x7f44388ef90fe9))))) (q (q (q (q (w 0x232c4e781cf03fe 0x1d410040858002 0x1d4408b888680eb 0x21444d81b717ea) (w 0x236446480011196 0x21600a82a30f42 0xf7c4438513135d 0xf0424c849508ce)) (q (w 0x1fa415188d9190e 0x214067c11f057a 0x804023807511a6 0x1d4203ac0011196) (w 0xa8c3d080750152 0x5400088cb0402 0x244c341805a80eb 0x33c44f8809680b7))) (q (q (w 0xa8c3d087510972 0x2cf450f8a7e810b 0x14a42b08496812f 0x233c2958e8f0802) (w 0x23640678543069e 0x234c04b8499016a 0x207412f808510a2 0x232c02d82af00ea)) (q (w 0x80402380150002 0x1a0c6f440478086 0x1e400088cb00b7 0x1d602388d5002a) (w 0x14446d856d0e29 0x80400a819901c6 0x1e446c804705de 0x14603a8047002a)))) (q (q (q (w 0x31640838a1f0d5d 0x5ac46d800f0016 0x15b440e84991a5e 0x22c157834f11aa) (w 0x232400088cb1bd2 0x236402382ef0402 0x244c4698ce3002a 0x144023801510a2)) (q (w 0x16b40e040478086 0x10c6f44051802a 0x446580470d3e 0x24a03ac01511aa) (w 0x1a7c00a8ebf0d6e 0x1e602380431192 0x21c41d882d711b9 0x7c430f83ab11b6))) (q (q (w 0x10c23a80270a96 0x232c34f8ebf11a2 0x214402388c90002 0x1adc03c88d3002a) (w 0x1d64578075008e 0x335203ccebf008d 0x232c46a88d305c2 0x232402880150002)) (q (w 0x23546b288da80a3 0x14403c40859192 0x14435b804680a3 0x7fc015889a80a3) (w 0x21c446e80210c3e 0xec442782d705be 0x9c75f40218546 0x1e6023847503e2)))))) (q (q (q (q (q (w 0x236c35c86b70041 0x446588c900f2 0x14403a869f002a 0x22ba00ac043008e) (w 0x5400088cb00ce 0x11e27887f08043 0x2352028c07b0041 0x14400088cb00b6)) (q (w 0x27c2033ca7900b7 0x2344018808500c2 0x232c46488cd1b76 0x14402d80150002) (w 0x338a018c067119e 0x10c46a803100b6 0x30b45748ca48063 0xd2a028c3b10686))) (q (q (w 0x16e1d8871b05b2 0x1ec010c0430041 0x19e1a681b280c3 0x349c44d8deb06de) (w 0x35a430684550866 0x6ec77d88d310a2 0x2b4c2c5805111b6 0xafc3d087f7109e)) (q (w 0x233446c868317c6 0xc400088cb1192 0x8403080150b5a 0x27c418e863c80eb) (w 0x1a4c35f867b1376 0x168454289ed0e0a 0x16c432881bb0c6e 0xab441c883f00ea)))) (q (q (q (w 0x26f42c5805111b6 0x213c3d0868313b2 0x18400a88cd17c6 0x236446480011196) (w 0x37cc4dd40798062 0x15b41a68be109d2 0x150c530844308b2 0x14446d8897119e)) (q (w 0x1a0c4ec89bd0b16 0x23345f1884f0f42 0x44658061002a 0x1e401888d91192) (w 0x11a028c0750d7e 0x344c1e083c30b16 0x1e843fb858f0762 0x2f8c04782df0942))) (q (q (w 0x233446c868310e2 0x5400088cb1192 0x11e021806100a2 0x742028ca8303a1) (w 0x342c43881fd192a 0x234401089cf151e 0x11c34f82bf0fa2 0x1d60308015119a)) (q (w 0x183422a81b3078d 0x3bec46988511ad2 0x328c02d88db0376 0x2b4c03a888706a2) (w 0xa8c15f87a10fee 0x232c021869f0b5a 0xc402388c90002 0x1adc0308015119a))))) (q (q (q (q (w 0x35640104075808e 0x21c416f83c680f3 0x10c34f8079010b 0x18402380011196) (w 0x60c5ef407980ea 0x1adc1d485ad033e 0x1e843fb805b11b6 0x2a3c28582a306a2)) (q (w 0x140038079110e 0x232c46488cd00ea 0x10c34f80150002 0x18402380210062) (w 0x14bc296882480b7 0x236c20f822d0056 0xc432885ff0376 0x213c3fb8015119a))) (q (q (w 0x23241e382d90546 0xae00088cb0086 0x21443048a570b75 0xf9c0158efb11a6) (w 0x23342d68031151e 0xafc569880f11a2 0x1a7c00a83c705ae 0x226c00088cb0086)) (q (w 0xae030804700b6 0xae01586b7008d 0x1fa4158812d13b1 0x160c037856718ba) (w 0x233401880010306 0x860158021002a 0x387446d83e708bd 0x84023c8cf13e2)))) (q (q (q (w 0x54466802b14f2 0x8fa010c8d900c2 0x16e1b784eb1bee 0xc2c11183550a31) (w 0xaec31b840d05ae 0x1284438805b1226 0x27c41f3860f093a 0x23340188a79119e)) (q (w 0x226c46c8061002a 0x232400088cb0042 0xac53c80470056 0x64688015119a) (w 0x5647d8d5711f9 0x10c000802b19c5 0x40158ebe8003 0x2010c3710003))) (q (q (w 0xc6465802b8722 0x11e00085ad051a 0xa1c6c7844b1bad 0x4f4778819d022a) (w 0x32841c6838b0446 0x11c01888cb0002 0x1b242f38540808f 0x15c432e84110496)) (q (w 0x10b426281450aea 0x226c24f8b2d126a 0x7e446a88cd1df2 0x1e843fb882b0fa2) (w 0x16e1de82a3057e 0x28b446781330281 0x2cb45a2882b07ce 0x235446688d90baa)))))))) (q (q (q (q (q (q (q (w 0x1874219844500b6 0xe6c70482310c3e 0xef465085ad051a 0x16e4688001008e) (w 0xb653c802d11b1 0x29e4127864b1229 0x235401688cd085a 0x17fc375839b1c12)) (q (w 0xa8c41587f7077a 0xb600082bf0fa2 0x62416b8e09078d 0xef4650838904a6) (w 0xb446840618002 0xa32016c05b008e 0x11c030802d0d16 0x39a016c00100b6))) (q (q (w 0xa2c222815f1392 0x2334030c0011942 0x20241f38aa280df 0x14c41f38b2a80eb) (w 0x5cc2198a79119e 0x403a849f0c3e 0x1bc46888d511b2 0x1dac70487ad0b4e)) (q (w 0xef42ff86eb0736 0x4016805b008e 0x1bc446d406f8042 0x29144de87070da2) (w 0x7dc46a87a70f52 0x94c0c482d71c12 0x29e434588cf0712 0xb4030806f051a)))) (q (q (q (w 0x11c1de8ca100b6 0x16b4030402d8002 0x11e0008445067a 0x2b5408487031595) (w 0x62c111405b8002 0x3284460842f0016 0x28b44668d7d0002 0x65416b81f70f42)) (q (w 0x16c1c4839504a6 0x382435c88cf1196 0x8d41cd84330056 0x8c414681df0c3a) (w 0x11c0168ca10b5a 0xb60168ebf0002 0x21ea02dc39b0001 0xb0c219896d0b6a))) (q (q (w 0xe744fb8499091a 0x19241fa86af0ada 0xa8c3fb89d7155a 0x18600088350552) (w 0x2352037c3850001 0xb4133806f00c2 0x15b426288cc80c3 0x152c30f86af00eb)) (q (w 0x2ab446882a30fee 0x99c46a83850552 0xaa40e186730002 0x18601680610dd6) (w 0xac030805b1c11 0x34e465d80b280c3 0x7ec46888d310e2 0x203c15188cb11aa))))) (q (q (q (q (w 0xaa40158e09057e 0xd343b9407991b2 0x18941e384eb05da 0x22c59688cc8117) (w 0x175469c8b4b0032 0xafc40782a31056 0x235446c88d10b46 0x1bac15481c31196)) (q (w 0x1e4000839b1c12 0xb401580610736 0xdc46840198002 0xe3c000406191b6) (w 0x23642cf88d280f3 0xb400c808b91aa 0x23e15480608033 0x15dc29981e100c5))) (q (q (w 0x1e446d889b0eaa 0x1fdc35c88cf0722 0xb406e82a90546 0x24e0008019115e) (w 0xdc480851f1149 0x2fc452f403791b6 0x4657838902fa 0x15b465d8062812f)) (q (w 0x2342031c5691272 0x20c2a940b38796 0x2cc219893900c6 0x1144c082a30fee) (w 0x15b434b40639c12 0x10cc49c8bd51976 0x234c03188b50796 0x38405682670552)))) (q (q (q (w 0x1ae4049839b1c12 0x18e0008019005a 0x23a030c06111a9 0xb446988d504ce) (w 0xc9c000406380c6 0x2ce6f08000811f 0x2067c38b0001 0xe4c00040e1872a)) (q (w 0x43e140800081cf 0x208bc2890001 0x36a400041239942 0x4f60cb8000825b) (w 0x20a0c1950001 0x64c00041458312 0x58e1c38000829b 0x20b5c3830001))) (q (q (w 0x8413c41738712 0x60e010832282eb 0x20c4c27b0001 0xe340004127824e) (w 0x64e6c48000831b 0x20cac3810001 0xe64000419784fe 0x67e1cb80008333)) (q (w 0x20dbca050001 0x8437441bb961e 0x5be0b780008383 0x20e1c9c90001) (w 0x2b2c00041c9988e 0x5ee0bd8000839f 0x20efcb550001 0x345400041e19752)))))) (q (q (q (q (q (w 0x5f60be80008403 0x9da0c3c1870001 0x846ca42258042 0x8d66d18000845b) (w 0x211cc47d0001 0x2eb4000419d833a 0x9265f280008487 0x2127ca0f0001)) (q (w 0x83400042579b5a 0x84e1098000841b 0x212fc4710001 0x60400042699c7e) (w 0x63e0c780008303 0x213bcd8f0001 0x34f400041ad835a 0x9ee5be800084f3))) (q (q (w 0x2117c22f0001 0x8dc00042318462 0x7560ea8000846f 0x211ec23d0001) (w 0x3a14000427f85d6 0xa2665380008503 0x2129c2530001 0x1ab4000429195ca)) (q (w 0xaee29e80008563 0x2161c3290001 0xa1c00042c58656 0xa2e1458000850f) (w 0x2146c28d0001 0x2664000428f851e 0xa7614e8000858f 0x2165ccaf0001)))) (q (q (q (w 0xa8400042cd95c6 0x35e06b80008543 0x2168c9fd0001 0x2b14000415b82b6) (w 0x6316800085a7 0x234a010c0210b21 0x1d45ea42d5805a 0x168c16484330d72)) (q (w 0x234413382a30fee 0xb405682d50552 0x1d646a80630032 0x1314219856d04bd) (w 0x236c3108c4f0c16 0x2b4c15187f7006e 0x235401bc2a9057e 0x99c01682d500ea))) (q (q (w 0x88a031c04300c6 0x156446a407582ae 0x1d4056ccbb1196 0x55e0cc82a901c2) (w 0x2344297852d0cad 0x1f4415187f705f2 0x97e15e87e9057e 0xa5c32e83c716f5)) (q (w 0xa5e151882b0c4a 0xaa407880f30abd 0x16414b822481e3 0x55c12f8a8e80b3) (w 0x2354154805b1c12 0x88c0c5841281e7 0x504079800b01c2 0x38240ab8097027a))))) (q (q (q (q (w 0x3ce154805b0332 0x6bc3bc8a110415 0x2c0c0c880830d72 0x3f41118075046a) (w 0xa440cf8bf10206 0x55e0a282cb02e6 0x62e1658ddb00e9 0x234c44d85771d11)) (q (w 0xa8c427815711b6 0x24c03180f30552 0x57a0abc02d0032 0x21b45898cbb0866) (w 0x22f445b890d0b46 0x55c45c88b1116a 0xafc56982a31056 0x24c03180f30552))) (q (q (w 0x240a0abc02d0032 0x57e49488a70a3e 0xaa40af8059006d 0x6fc008814501e6) (w 0xb3c07880451302 0xab441c809702da 0xa6445440118552 0x1aa201bc8f7125a)) (q (w 0x5b40a280370022 0x3cc1548157012e 0xb400c809300c6 0x5142d18bea8023) (w 0x234c7048e6d07aa 0x18c07980110456 0x213c56980190126 0xb415482a3057e)))) (q (q (q (w 0x1bac53c809a8023 0x30a00cc01111aa 0xfe4017897b01f6 0x96c696821507b2) (w 0x275c53c81a904b2 0x58c6348275022a 0xb0c046800b0446 0xac02d8019058e)) (q (w 0x49c0c48011005a 0x236c6ab889a8033 0x166467803791b2 0x2b4c46d8e8711a5) (w 0x150c46c4063857e 0x18c21984930932 0x7540058c6911aa 0x440168a79119e))) (q (q (w 0x251400c812704ce 0xe7200cc02d0032 0xbc724804f1b72 0x343421e83dd07f2) (w 0x4475f801880c7 0x19cc0ca808c8033 0xb4008801914f2 0x236200cc0111d7e)) (q (w 0x66403a40938536 0xb0c046812d18d2 0x29e44678ebf0126 0x64008802d0dd6) (w 0x31a40c54093801e 0x3c01b800b028a 0x2364530856d0486 0xa8c3fb8a79119e))))))) (q (q (q (q (q (q (w 0x3afc04980190022 0xb404989450022 0x29e475f86728033 0x29e2049c0190022) (w 0xf9c210409b8022 0x233446989f10baa 0x233c46a88d911a2 0xb4049809b1d7e)) (q (w 0x226a008c0190022 0x6646d88cb0532 0x22ba008c0430021 0x29bc607402d81ba) (w 0x1dc52c88350422 0x56c015807903c2 0x339203bc0d71d7a 0x20d411182811d82))) (q (q (w 0x68a049c0d701c2 0xa045f384b50bea 0x68c26e8d708137 0x15b424c81cf1836) (w 0x233c46c8a610a86 0x35c07382230136 0x26e15187f70542 0x221c275853f11f5)) (q (w 0x36e4085823f1df2 0x95c1a2805909c6 0x23415187f70136 0x1dc15080930246) (w 0x1de09180110542 0x1f2049caad1069 0x135c24a85670932 0x3b0413a407d8802)))) (q (q (q (w 0xa8c3fb80368137 0x88c07380c3919e 0xf74049807d0136 0x31a44638d0d087a) (w 0x23400880d700ee 0x27c435a40778246 0x33942b4407d919e 0x225c111844d1d82)) (q (w 0x24e093812301c2 0xb5c26c83c70309 0x236c1e786788137 0x20e404980dd9df6) (w 0x1dc52f84c9055a 0x234093801101ae 0x133416740778246 0x12641a7809f0a56))) (q (q (w 0x10041ee849509ae 0x1fdc02c8c6904e2 0x4463488c70546 0x1de037807680b3) (w 0x714463882907b9 0x144403e409f98d2 0x139426d800b013e 0x49c00886910992)) (q (w 0x16ac03b8a79011a 0xaf203bc06f0246 0x3ce03e87e9128a 0x26a03bc19500ed) (w 0x5141298ebd0292 0x16b411b804702e6 0x6d40d780ea81f7 0xa3a085cba7075e))))) (q (q (q (q (w 0x1fb406d857d045e 0x73c77882550216 0x1a9c08489f90446 0x42e00082910596) (w 0x8dc14980fb02d6 0x4406b85ad0462 0x232a07dc04700ee 0x16220abc7ab03ee)) (q (w 0x29e446781571006 0x3af426c8ec10492 0x5cc0a2825305ae 0x8e4344826882bf) (w 0x375408a82871b4e 0x64c4fc82231de2 0x11c07d815f0166 0x3ee03b801101ae))) (q (q (w 0x15ac10c84870345 0x4244fc822300ea 0xa4404b82cb02e6 0x164005407581ae) (w 0x5140b689f901c2 0x1d40ce8141027a 0x3ec154801100ee 0x57e070822280b3)) (q (w 0xaa406b80590136 0x6747608ebd028a 0x4403b80fb00ea 0xb5c75e855480b3) (w 0x5ae0b9808d04a6 0x15a42648ce501e5 0xa2c0ed806b03be 0x375473f81150016)))) (q (q (q (w 0x64c4fc82231de2 0x3ec02c816b0166 0x10c00880d700ee 0x48c085827680b3) (w 0xd0400686da80ef 0x67475e83af068e 0x8dc1498077028a 0x35c091804719d6)) (q (w 0x1640088ebf13aa 0x4fc2048494808f 0x333c622809f038a 0x1ae402489d70d56) (w 0x59415481ea8093 0xa40738345042a 0x121c63f81e10476 0x88c24c8c110daa))) (q (q (w 0x35c6d2866d0cd6 0xa675f80ab0d72 0xb5c75e82a90aa9 0xf6c667864d0052) (w 0x1d402481f307b2 0x3afc02386b901ae 0x1bc014c01100b2 0x6400686aa8093)) (q (w 0x514024819d1d7a 0x11c154802902da 0x6602c80111d7e 0x64014c02d1a85) (w 0x11945f0401980b2 0x17cc672866b020e 0x1ae407082231d82 0x11bc1ee402d9d7e)))))) (q (q (q (q (q (w 0x380c21885f1091e 0x137401680071b4a 0x1ae40be8bdf14be 0x26a024c0d71d7e) (w 0x3af47608a9101ce 0x2f7c26e802d0092 0x35c0be807514be 0x4475f82a90d72)) (q (w 0xb6023801900b2 0x2c1f385230145 0x12f446888d3119a 0x4f40a088af0552) (w 0x1ae4467802d02da 0x6402c80111d7e 0x4602c8029008e 0x314a00cc06111a5))) (q (q (w 0x66411140298b46 0x4603d8010805b 0xa82023cd2b02cd 0x88a024c1231542) (w 0xaa400c40598596 0x1860a082a08033 0x1d612d82551de1 0x235203bc4bd115d)) (q (w 0x4f4005409b9146 0xac045409f8282 0x21d425681128157 0x31fc16b81a903ee) (w 0x38404540b3828e 0x2ac05680b30446 0x62404680450f56 0x9dc00886bf119e)))) (q (q (q (w 0x2ce03c8ea68157 0x1af402d854507a9 0x2ac46980b31c12 0x17f2055c27711aa) (w 0x12542e88427181e 0x2ce086840318d2 0x2ae00880ab19c5 0x49c00886bf17bd)) (q (w 0x3ce13b80ab01af 0x1c09380490ce5 0x9dc04680ab01e6 0x1260b9801119c6) (w 0x63411140ab832a 0x2ac00882a70596 0x232c5088bd881e7 0x22bc10a816101f7))) (q (q (w 0x1d416b81a90d7e 0x16c0168bfb0322 0x404180f30022 0xa4408180fd0596) (w 0x59a016c0490156 0x66c03a80fb001a 0x5ec16b82a5062e 0x1afc14688af0b9a)) (q (w 0x3f400080831976 0x3bc2006c2910206 0xb2c11182a50b9a 0x44055802d051a) (w 0x1d40d48bfa80eb 0x1c016800d017a 0x44000817d0522 0x607980ab0092))))) (q (q (q (q (w 0x3cc05580ad0315 0x162006c0010552 0x2ac04b402d8332 0x338c0218001001a) (w 0x5e424a40018022 0x4342018c690ba2 0x27c42bb8714801b 0x12646c88db1136)) (q (w 0xa0c03ac22301ce 0x1afc0c481230b5e 0x88c07080110002 0x48c2d780110506) (w 0x390a04bc1890002 0x48c06b40ab9d82 0x48c0558074815b 0x24c05684e30312))) (q (q (w 0x624000801114be 0x10c0918097024e 0x27e400f829e80eb 0x412082cb0446) (w 0x380a00fc0750022 0xb416589f902ee 0x1d400880010482 0x60088ce3003e)) (q (w 0x400880b300c1 0x4200fc1230b5e 0x58c046801f0172 0x1da00fc1230002) (w 0xa84086800d0146 0x2340b680110282 0x48c2d7800102c6 0x56c6a1400d803e)))) (q (q (q (w 0x48c00f800d03b2 0x27a006c01119c6 0x340008011048e 0x1860a0800a803f) (w 0x46a03ac09f0001 0x233c0ab8803085e 0x67416b802b0d7e 0x3446c829d0002)) (q (w 0x1de00f80750022 0x16143ae87f70b11 0x24e35f88cf115e 0x51403a829d00ee) (w 0x7c000816d0022 0x2e4123800a80eb 0x40088141027a 0x1d603a82a9001a))) (q (q (w 0x13642fc815f0125 0x40b68145033a 0x4400680750482 0x446718043003e) (w 0x2332000c0110d6e 0x235446988db034a 0x603d8000801b 0x5542eb806d11a9)) (q (w 0x572008c2bf0f02 0x6400fc02b0b5a 0x2332036c02b04ce 0x11b424c808308fe) (w 0x1d64c6843301d6 0x130c02b8e2f1c59 0x1f4c03a820f00af 0x12bc44d8149057a))))))))) (q (q (q (q (q (q (q (q (w 0xf403ac5ad0086 0x45c036802b061a 0x4201ec10f0446 0x1e401e40118292) (w 0x1b400881170016 0x6400082670056 0x15a01ec02b04ce 0x10c020889b0292)) (q (w 0x44186800900ea 0x99c08782230002 0xac036803d00f2 0xf601582670032) (w 0x1062c988ff0025 0x39544858e311349 0x12bc21980410dba 0x16b435c88cf1422))) (q (q (w 0x3aac45781d90f82 0x43c111801f0022 0xf401582670002 0x46133802b0032) (w 0x7e01585ad0f79 0x36e446a881b11b5 0xaa4151884f11a6 0x151c023403d82de)) (q (w 0xac01e82908083 0x460008011003e 0x25d200fc5cf0001 0x20d4465813305c2) (w 0x11e3f2807c807b 0x99c068803d003d 0x232a00fc8d50002 0x7a019c0010066)))) (q (q (q (w 0xaa42e7401f8022 0x5740a48032807b 0x99c00c80110b5a 0x44465401f803e) (w 0x20cc6dd865e8067 0x234446c8bd70baa 0xb842d6801f1a36 0x235445780010066)) (q (w 0x10c0088001007a 0x42ed80328023 0x20c15d401f915e 0xaa400083f3019a) (w 0xf46e28974807b 0x7c01982e104ce 0x2bec547403d8002 0x23346e28a930faa))) (q (q (w 0x16b4468803d1a36 0xcc17082a90022 0x464578001003e 0x235200fc6b913dd) (w 0x176c46540118022 0x4602180108067 0x232c1e382d70cd1 0x7e201ec0110056)) (q (w 0xb2422a83c700ce 0xa8c3d086eb0a96 0x19e1598bd680af 0x1a643c680210cf5) (w 0xf9c54e8003025e 0x82c46680f1002e 0x1e8416b82b51486 0x21c415688390546))))) (q (q (q (q (w 0x17044698273191a 0x19c2de85dd0ba6 0xafc4078efb008a 0x234c02b8bd711a2) (w 0x1144688efb11b2 0x232c45780218002 0xf6008802b007a 0x232c0e582d71749)) (q (w 0x2ef431b88af172e 0x8a422a8df080af 0x1e040fa854b0592 0xfac40b406d857e) (w 0x1b4159836119f2 0x3bc2f182dd05b2 0x14942c980990396 0x9c77d88d303e2))) (q (q (w 0x1b0c375865111a2 0x232c45782bf101e 0x4015803d00ae 0x3bb201ec0110b5a) (w 0x2374111805784c6 0x1b603c8a430972 0x149a03acac90c2d 0x174c2db866f0932)) (q (w 0x5c444d40778bfe 0x1b2c0a5812f00f2 0x8a403b80ef0d9a 0x233407782a3107e) (w 0x82c0df842903ea 0x236c1e788d90a16 0xafc3c082bd0ec6 0x37140368afe80ef)))) (q (q (q (w 0x1d413380770106 0x236c1e782a3109e 0xf400088d10612 0x4441a85ad0562) (w 0x1df4466406d915e 0x34742dc805f1026 0x7d402e817480eb 0x19ec264807500bb)) (q (w 0x1ddc3c581830902 0x2f5c07782d9193e 0x232c2ff820b037e 0xaf43e98763008a) (w 0xab441c82bf0f02 0x20c0668dc480eb 0xd0c03ac07500ef 0x23641e782a30f42))) (q (q (w 0x234445788db1196 0x1b601e800100da 0xeec37b845d0f5d 0x8a400b836080f7) (w 0x82c0df85e300f6 0x77442782bd0ec6 0xa8c41f82bf101e 0x1cdc5b583ba80f7)) (q (w 0x3e403d80950122 0xf3c469867b03ba 0x37446d8efb11b2 0x203c41c88d1115e) (w 0xa8c15f82ad107e 0x1b601e800100da 0x2c4436d861f0b29 0x5c38c409186c6)))))) (q (q (q (q (q (w 0x19bc24c81cd07c6 0x6fc0778bd705ae 0x1f4c3b180450416 0x371446582bd137a) (w 0xeac4388de5119a 0x88c6e680911196 0x213c45786510562 0x63446540938546)) (q (w 0x1a6c33d822d03f2 0xa8c3d082951a3a 0xc3c682ad1072 0x2f5c46540038452) (w 0x369404882d7012b 0x236c32882231b9a 0x104412585e88123 0xd840b481ed002e))) (q (q (w 0x25c0018090812f 0x82c0df80f10bc6 0x9c46d86c30ca2 0x213c15e8763008a) (w 0x20e415f87810546 0x234c77d88d1055a 0x2bfc25c80288007 0xc014c0831b8a)) (q (w 0xafc407809311a6 0x234445788db004e 0x16b4000803d00da 0x232a001c0430022) (w 0x299c334826703c6 0xeca01ec5ad0002 0x10cc5d2849905ae 0x2e5c13382231d6e)))) (q (q (q (w 0x299c31b841d1352 0xf4036c2b10002 0x236c01580e31b8a 0x1b742d681510002) (w 0x10c00880030552 0x235406780328007 0x460008003115e 0x7ba048cde91195)) (q (w 0x252049c2bf0f02 0x25602288af019e 0x26662283d904f5 0x233435c8581119d) (w 0x17c44d8bbd0132 0x16b40008d1d02e2 0x6fc077805d11a2 0xaf43b185ff0416))) (q (q (w 0x1dc00082bf0f02 0x232c64f82d90eee 0xcc404a82d7019e 0x445780110006) (w 0xcc4067807480bb 0x236c1e78001115e 0x384468800300ba 0x3c468e405d8006)) (q (w 0x7b4105827304da 0x20e415f87810126 0x203c0144075855a 0xa646988af057e) (w 0x25c46582d91a39 0x194419886c3019e 0x3741e7807a80ef 0x3c42f1807711b2))))) (q (q (q (q (w 0xa410581bf00ea 0xaf43b1833111b6 0xab441c82bf0f02 0x234c77d88af11a2) (w 0x183403383608053 0x124c24a843307be 0x371457f88cb0972 0xcc403a80cf0106)) (q (w 0x234415f8ad3008a 0x19e4698efb115e 0x1cd468e80170b81 0x82c0df80f10bc6) (w 0xafc40782bd0ec6 0x170200bc2ad1072 0x5c15b82b5063e 0x33c46582d9194a))) (q (q (w 0x234c01486eb00ce 0x203c46888af1df6 0x4008805d057e 0x25d2008c0030662) (w 0x38446d401784ce 0x10c00180110dba 0x12e402b88dc8007 0x23344388d0300f2)) (q (w 0x6fc04182230612 0xc0b6852509ea 0x1d8c06785ad0562 0x5244578001057a) (w 0x14940ae88cc8023 0x44001816d0b5a 0x4645781490002 0x12e40df80831b55)))) (q (q (q (w 0x276446688710ec6 0x22bc46585250756 0x44001816d0002 0x22bc01988d48053) (w 0x52400880010052 0x16b40378a668023 0x401580908053 0xc008802911aa)) (q (w 0x38419782ba8067 0x346a02bc00111aa 0x232c02b8dc500de 0xa401981410056) (w 0x16b40008011115e 0x1aac01040118006 0x9c4658de911aa 0xc0b68525119a))) (q (q (w 0x22bc00882a90002 0x374c2e040218056 0xae415a865d0866 0x235400c86211626) (w 0xab440682a31056 0x3bec15482af103a 0x236c04188d311a2 0x6425c8c528033)) (q (w 0x21c446680830042 0x234427a8525037e 0x26044068efb115e 0x5b41548045055a) (w 0xe00080030022 0x15b454e81b3076d 0x163c2218a61069a 0x1bac35f88cf0256))))))) (q (q (q (q (q (q (w 0x1145eb82dd0416 0x190c0af40118002 0x444668da111ba 0xb5c0df816d01de) (w 0x20743b189bd10e2 0x11410583ab17ae 0x236446581a113b2 0xaa400186b70056)) (q (w 0x4600088d3115e 0x235400085db0061 0x4645780110552 0x2c8c26481cf0015) (w 0xf7c530850f0ada 0x23645d9849513e2 0x2bfc04186b70972 0x1fa41bb87f7115e))) (q (q (w 0x371435f88cf057a 0x446980030022 0x37a400040118552 0xac465801111aa) (w 0x334c0af40118552 0x8635b80028033 0x200c35f83b5119d 0x232c46a82e117ae)) (q (w 0x9e00088d90056 0x298424c856d0835 0x66446780298236 0xb5c5eb880311b2) (w 0x9c0cc86bf0032 0x4401588cb115e 0x12a200cc0210006 0x41708bd71006)))) (q (q (q (w 0x4401588cb115e 0x1afc467802111b2 0x2352010c0030032 0x64008802101c6) (w 0x5600a889e8023 0x6646d86dd01bd 0x27c41a1858b0c79 0x1afc35b88d9079e)) (q (w 0x72c4de87ab107e 0x16c415e80450546 0x446688db0dba 0x1e401b40218ca2) (w 0x26f401088cb0d6e 0x1b7435f88cf057a 0x22bc001801911b6 0x12a465940198022))) (q (q (w 0x1afc46782bd137a 0x236c36e80030032 0x1adc04540218022 0x8600180110042) (w 0x1adc3c9827b0091 0x2982013c6bf088a 0x1b744f885430892 0x20fc1e788d9119e)) (q (w 0x1adc1bb87f70063 0x84328802711a6 0x4446d80190d7e 0x7e2001c0030b62) (w 0x279c5ee4011869a 0xf9c05b40199122 0x184066402181de 0x10c0014027801e))))) (q (q (q (q (w 0xce0cb821a8007 0x74c0e88023017d 0x1265b981d28047 0x61a02bc13b02fd) (w 0x1760028007065e 0x2c101809d154d 0x411e80498092 0x534000805d0006)) (q (w 0x37b202ec50b0006 0xa44133809304fa 0x2d840eb406786d6 0x1c037c001017e) (w 0x40338009030e 0x2332033c2a90006 0x15b403ac7a91d62 0xb8408281ad03ee))) (q (q (w 0x5c16640778002 0x1ee69f88cc802f 0xb42fb82650692 0x2fc40d6856d02b2) (w 0x23c170801704fe 0x20c06980d9002e 0xb8403b81d703a2 0x2c46a8f091196)) (q (w 0x9fc35b800101ea 0x22b2016caf90006 0x6b42b688d500ea 0x2ed45cb83d909ce) (w 0x1c14889ef1196 0xc0008af9005a 0x172016ca8f0a16 0xb202eca8f01c2)))) (q (q (q (w 0xb6001805d029a 0x2c02d8cc3042d 0x40018023017e 0x75c602801a80bb) (w 0x4d42a380e1172e 0x2be44f78217176a 0x1c148810f00b6 0x413f802300ba)) (q (w 0x2a3c28580670006 0xc0a6802d0072 0x75c0d581d28037 0x88408c402d813a) (w 0xe61068291065e 0x2fc6bb4067800e 0x1d6001827f0002 0x235446581491bd1))) (q (q (w 0x5a00dc01b0002 0x69a03bc1090106 0x2c148827f032e 0x6c00180010d72) (w 0x398c154408b8d6e 0x111455d8e60812b 0x235404880950552 0x16b400d80010116)) (q (w 0x12dc679408b8d6e 0x24402d82168123 0x18a048c00303a6 0x2440f581ff1496) (w 0x74c6a48aab0932 0x2d409a804f003a 0x22c43c8e8d1d1e 0xc0a6801b0006)))))) (q (q (q (q (q (w 0x7613f800a8037 0x224a00dc0430035 0xaf42b68137137a 0xaa44f7827903ae) (w 0xa4413f807100d2 0x18e00d80030016 0x80c4658ef900f5 0xa0451480750ada)) (q (w 0x1ee0018001047a 0x36dc77c89891199 0x93c05f8cc28117 0x22c46540918012) (w 0xc04888d50036 0x1ec46740958002 0x6c03188d5012a 0x4cc56a801680c7))) (q (q (w 0x5e00380030002 0x254448481fb10ed 0x75c04181ef0766 0x22c6ac8135085e) (w 0x27bc21988cb05c2 0x37a41708017119e 0x99c00d88cb0002 0xc03180070522)) (q (w 0x1dc066401791aa 0xc00082a91a92 0x2c46a82e1038e 0x5c4658001001e) (w 0x35246db847680c7 0x47c0278135119e 0x5c0318e8d1d1e 0xc0a6801b0006)))) (q (q (q (w 0x1c400f40178086 0x2a4200dc2910016 0x236c6b180e10622 0x240018b61059a) (w 0x2ed402c401f8dba 0x19b42f9882d009f 0x36c06c866f1ac6 0x7c0eb81d10302)) (q (w 0x8f44ea8b4f0562 0x236a00fc0030002 0x2436e801f00ba 0x974548401f802e) (w 0x18dc53384bb01c2 0x325c23b40599ac6 0x13a031c8cf023e 0x20b4337866d0be6))) (q (q (w 0x1640c080db01b2 0x411e89d50562 0x75c05f81d103ae 0x18c027c0090002) (w 0x8f44ea8b4f003e 0xc00b801b0d72 0x321c11f401b8002 0x9e40eb82a90ada)) (q (w 0x2c038806904fe 0xa00fc0030522 0x6c00f401d803a 0xf642808406803f) (w 0x353c1408bbd0b0e 0x36435f85ad047a 0x2fc2d48a2901b6 0x18e09c81d70012))))) (q (q (q (q (w 0x18dc57c8a851e11 0x2400b800300ba 0x1eac0fc88ca80bb 0x3be402e8149008a) (w 0xc00f80910036 0x400f823d0002 0x6c00b8063106a 0x6e0008003003e)) (q (w 0x16c02c82170045 0x11da00fc9d50002 0x202a02cc8cf0362 0x16408f817f0192) (w 0x14000801f0292 0x18444ea8bbd04ce 0xa4400b86b913de 0x7e001801b000e))) (q (q (w 0x87c036832f04ad 0x202c0eb81210106 0x7c6ac8135109a 0x44f78bbd0c22) (w 0x6c0038291021e 0xc00b89d50d72 0x20c35f803c803f 0x232a01ec00303ae)) (q (w 0x524049887105be 0x15c0eb8083007a 0xa4413380010276 0x121201ec003000e) (w 0xcda02cc311150a 0x48433384c10466 0x19a441a8059050a 0x110408780170002)))) (q (q (q (w 0xa444f786110c26 0x52423b4059800e 0x5fc6ac811f111a 0x1cc058405d919e) (w 0x18e088890b1102 0xaf415189bd0061 0x10cc02e80630dba 0x20d2018c00713de)) (q (w 0xf402c80310b62 0x6c32880030002 0x401c801f002e 0x1e00d8007000a) (w 0x30fc10f83411705 0x161c1d783d708c6 0x29240d7821701c6 0x138c26e80ff03a2))) (q (q (w 0x4042228e610152 0xc00e80cd0efa 0x33200dc007002e 0x1c001801b016a) (w 0x75c09c84788037 0x232a00fc0030152 0x7c00082a9010a 0x61a00fc0070036)) (q (w 0xb40eb803196c2 0x2016c0010152 0x6c003800f0062 0xf62a781f08063) (w 0x122c01e81e91069 0x33cc1448217096a 0xc00b847500b6 0x75c0e8800b02de)))))))) (q (q (q (q (q (w 0x401680311c96 0x7c2d780070006 0x2d84106402d8036 0x1c018c001001e) (w 0x10410b403d8036 0x30e4282857d0daa 0x2892020c6b703e6 0x12c61a8be706d2)) (q (w 0x20d461c8bdb0bde 0x6b458184870082 0x5bc04780fd0512 0x5c0008039041a) (w 0x392c016801f0036 0xf40eb80a903a2 0x19a003c003000e 0x400d8007000a))) (q (q (w 0x1e0218003029a 0xc03a82071451 0x2b040754017803a 0xf6420284bf009a) (w 0x88c0408587061a 0x33c58181ad0376 0x81c0e881050206 0x40488079031a)) (q (w 0xeec251401b8056 0xa2421980630dba 0x6c05f8d251b72 0x5c446802b04fe) (w 0x4001801d0122 0x5ca00dc0070d6e 0x40c11182891ab6 0x6340e880cf020a)))) (q (q (q (w 0x2c0c4c88288803f 0x2fc0b98d250792 0x6c00f820700de 0x4001801d04fe) (w 0x3aac261401b800e 0x4140678db90446 0x52401a820703a2 0x233c015800300f2)) (q (w 0xd8c36d401f800e 0x161c28085050be6 0x41406781ad0446 0x1e40c68bbd009e) (w 0xac2d6801f106a 0x63404880170036 0x1c0018001003a 0x81c5ba81d2802f))) (q (q (w 0x31200dc0070006 0x2c7c03c801f8d72 0xaa415e89bd0006 0x5c00d80070056) (w 0x75c10380be8037 0x6c00481391452 0x2600380030002 0x410080330015)) (q (w 0x8f400380170012 0x7a004c001002e 0xac0a482bd137a 0x2458f807900ae) (w 0x74a00bc0070006 0xd200dc2070142 0xac03c88db0dba 0x8c1028017119e))))) (q (q (q (q (w 0x400480050036 0x782002c003000e 0x5340024009829e 0x111416940058006) (w 0xc0028e8f003a 0x6e0158006802f 0x161c2458ccf0a51 0x5bc14082d31606)) (q (w 0xc403c800b03ae 0x6c7478001001e 0x140038003002e 0x16b200bc003029a) (w 0xf5c5a78c930b96 0x6e0158445105a 0x6a00ec1311dbd 0x1c03c8005002e))) (q (q (w 0xb441028a8a8037 0x5c005801f9c96 0xb60018007000a 0x233c15481b1047d) (w 0x6c000816f1b72 0x1c016801d002e 0x6c00f80670006 0x1400380030002)) (q (w 0x8143ce4005802e 0xc0a68004800f 0x1675f80038086 0x338a00bc00314f1) (w 0x223c46c401b8006 0xb8424f89890856 0x2354021801b1116 0x1477c88cb0002)))) (q (w 0x1f8c06386d2803b 0xccc3d086930ada 0x186446d81f904c2 0x233444388d919c6) (w 0x3be400e88cb0006 0x10c002888d119e 0x1d802e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,115),(2,249),(3,932351236409335943),(4,132504104468633),(6,9298240005716868562976),(7,1695883),(8,1441218405574549536),(9,4501401918583242743830),(10,871585959133993272623128641568),(11,215),(12,299612622557006382263531986966),(13,231),(14,13825999000),(16,6774587282041036366563602059157518),(17,62265583384414002365939759),(18,936862535503896711),(19,129206508961926),(20,871586261107387422830840438816),(21,2072769),(27,12987642871347533242400),(33,33),(34,3539066),(35,15533275529229230522450),(36,7895922620560634421382),(40,720663361889706122),(41,28723617899),(42,871582634144947681115698036768),(45,2072733),(48,10403004550),(60,1581213),(62,12618689965583121367122),(63,1085484072321605767),(66,648585420913106976),(67,9664602193),(68,9335137998015282405490),(70,15704932475),(77,113648177709826071128637496),(82,1085496717578199154),(83,2535603294398448767539373326614543),(87,8671005660219421483147),(93,5829819724262903169071),(96,995410427218190383),(97,9298276023515416051744),(101,1085497266796888209),(102,129206509060238),(106,871585959134209477294905327648),(112,2072757),(118,126455112851503),(139,15771984011),(141,1585333595127021600),(146,19647110820264355939172366),(150,98415552807026),(161,71032029399389365583732758),(166,1302683),(169,7084382987553854324783),(199,129204562944139),(204,2072749),(214,14765670559),(219,720663361352679502),(220,194068164771872),(222,1288047087694594070),(223,1288047087694594062),(224,1801508028924444778),(225,13557194866),(226,132505379938511),(228,139103389261938),(229,549474891888590879),(240,1581224),(242,37176867282106849570316305),(243,549487538889965590),(250,1360112928808026126),(261,549456748805799950),(262,1053940179675463727),(265,8633769856713981050927),(282,14765670557),(284,15772303499),(287,67076384030752),(289,14765154418),(290,139104060350578),(294,414379548592177184),(295,87421443268753),(308,129207784521867),(311,12618536832744187748377),(324,14094516383),(337,3383418),(341,11843503298048497549334),(342,3440762),(350,3506298),(352,596758433233301074223644999712),(353,15704957051),(354,134156190376050),(355,15704678523),(358,11946770591),(359,549456748805832726),(371,9335137998011658092658),(379,16442933362),(387,1544801197004095520),(415,116560246309013),(417,11806479223652350337056),(427,14161436786),(431,26599578080260235488075790),(437,1080969473349263407),(469,4501298313801580666897),(479,23879015370781403396653070),(489,563008783468134432),(496,307046006444898092689362976800),(527,563017029536448541),(535,131955220938833),(545,549505679355215904),(557,87421577306235),(559,510069079618958643147150245920),(565,27716984939),(577,1504245711217672206),(596,12987566287611530764320),(621,14295916658),(629,67074571829280),(647,1540279456911474758),(651,309522188754829167557834375200),(654,7747992842361058353166),(658,4501361364196363853850),(673,549505680831807520),(704,4501469472580807770126),(708,871585959134056323021737222176),(709,1585333594590093344),(716,193520221224992),(717,193520221159456),(765,65289410679054060817121415),(791,238048629948448),(839,124808731189362),(923,224851335921670),(924,224853617901608),(936,1441231049958219808),(942,3383583),(950,220455571390504),(964,113809252556943),(981,3547457),(992,106114214731921),(998,299615645461887276137289482254),(1001,3514703),(1009,3383639),(1010,3449175),(1012,3514711),(1024,11806997106822568337440),(1030,3449191),(1041,15237370936289686577183),(1047,76473708761179823500034248),(1054,1139543212782157992),(1061,299615645461891771489036132384),(1094,136353804386393),(1110,1441214007527989280),(1136,129207784038539),(1155,13024518340703362875439),(1184,126451958292585),(1186,16913350779),(1188,2398328957001978265617),(1189,3449209),(1204,36573843430029008950460454),(1210,2398292928205697581070),(1216,3547423),(1221,14508844018487257410519054),(1222,111611974221965),(1246,3514721),(1264,87971601784979),(1265,10671579270),(1272,16644751449),(1283,13023865234634620395537),(1288,117658348617751),(1299,7637668203528969142410),(1302,3383631),(1303,2892111),(1311,871584749912809560241613758496),(1319,7637672709877576900742),(1327,1053957775351300234),(1328,1585333595462623264),(1333,932332543839166602),(1340,1761394),(1348,139102315430088),(1353,1950126262979002400),(1358,32340684347767820887670790),(1369,1085481323139833991),(1396,222659493994568),(1404,139103993176218),(1421,86748065148955690476503062),(1427,968361341327909006),(1431,15054128499941211496480),(1438,114363102478471),(1444,4169432583401271197713),(1452,132503232192657),(1459,4169432583403485921312),(1466,87420973490319),(1482,14764564507),(1507,129207381516427),(1515,1950094376000815135),(1518,12618117938602933084182),(1552,569517707961641409315949715604),(1557,9335169526511544508630),(1596,129206576603271),(1600,16912195613),(1601,16912711773),(1606,15975173127648921772049),(1618,1819489987075645487),(1621,34155991723241357808361504),(1630,3894678253593903689401101198688392),(1650,139104395960496),(1655,86871888756769),(1657,139102315413658),(1669,12322888959833657434129),(1678,31131758528153741401669642),(1686,1139522869333803122),(1691,927828394320977935),(1707,12987070844371237863453),(1708,87421443252359),(1751,19646963250823611354791942),(1757,16107814993),(1762,113260301246479),(1772,62871559003796005113151628),(1788,1085481323140030609),(1808,105563720712225),(1844,1085495067773632657),(1862,932332544376094855),(1863,968387730009702535),(1887,2039922),(1916,136352327991353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20043d2894b0135 0x446580051df2 0x22400fc0170036 0xb6001801d0036) (w 0xb046fc82c31079 0x252446c88710026 0x20bc46588af0002 0x284446781c9038a)) (q (w 0x6c01685ab003e 0x2234001801d1df2 0x4e7108005002e 0x74467814311b1) (w 0x7e00280171422 0xb3c0f380f7014d 0x223446d89450416 0x233c508801f11b2))) (q (q (w 0x232c0098001002e 0x4e02188af000a 0x111406681c314d5 0xc0a6800f003f) (w 0x5340078a268063 0x3c74782128067 0xd60018001029a 0xcc0e4807f0425)) (q (w 0x212a019c14d001e 0x446a8035111a 0xb44658ef90026 0x1446c801b11a2) (w 0xb1c0194035803a 0xd422180030002 0x4c01685ab11b2 0x7400d80051df2)))) (q (q (q (w 0xc4009402d9196 0x53400f4013803a 0x13aa00ec0af0006 0x232c0168013128a) (w 0x4e02180051df2 0xf9c1af401f8056 0x233444388d1111a 0x233c00288af1b8a)) (q (w 0xb6000801b002e 0x29e44678a110285 0x22bc0168003128a 0xb600f800511b2) (w 0x226c11a8a7904dd 0x14fc11f841f0ada 0x236c01682ad0fca 0x14457888711b2))) (q (q (w 0x74200fc003003e 0x2f74438811f040e 0x74466402d9a16 0x116c00288d9005a) (w 0x6c46882a3128a 0x16643fb8a2d0fc6 0x233c46d85330aee 0x221c00080170056)) (q (w 0x4c00f80791136 0x1f3446740138086 0x23446e282e11b76 0x29e446c88d5119a) (w 0x6c00180011196 0x126459e401d800a 0x234400585d51956 0x232c46c89f111aa))))) (q (q (q (q (w 0x111400781c3002e 0x6c0018001003a 0x1264411401d800a 0x7e02a82c10fee) (w 0xb5c16f80cb10e1 0xa54014402d8002 0x2a4c0e088030eda 0xd4c1a6802d0396)) (q (w 0x1bac31b8245003e 0x7e2ff80030002 0x145c2cc862f1005 0x28b401081be8053) (w 0x8640187f71302 0x1ce4652826b12e9 0x29845978ae90e6e 0xd4c1a680210b16))) (q (q (w 0x7c46d845f0052 0x641f381290256 0x27c446688d11b8a 0x233c45788cb11b2) (w 0x17fc0018001002e 0x7e00e80050036 0x200c25c8c8d10e1 0x236400584a9167a)) (q (w 0x5c46788af1196 0x7c222800f0386 0x140018001003a 0xb846dd87cc803b) (w 0x235446688d11b8a 0x9a200fc8cb11b2 0x10c00e40298896 0xb6183807c803b)))) (q (q (q (w 0x10dc3d080111a39 0x4941df875d05b2 0x3762008c16d037e 0x33cc2b5806b00ca) (w 0x445ac803394be 0x147424c84a110e2 0x232c009802d0992 0x7c1f38dc511a6)) (q (w 0x236446680190252 0x400d88d1000a 0xb0c0018a79119e 0x17c68e4011803a) (w 0x2f5c0df848305b2 0x11c3f5875f0f9e 0xb646783e700fa 0xefc4c584371b5d))) (q (q (w 0xd40b68032806b 0x1264250887116b2 0x2a7401684c90a3a 0x4c1138011069a) (w 0x7c6e288d31196 0x64094812b07ce 0x234400288d9119a 0x29e446780010036)) (q (w 0x4600e82c30006 0x21c42e98b591cd1 0x236446581e512d2 0x234446683e713e2) (w 0x233c002801f0392 0x6c2d5800114f2 0x4400e82c30006 0x17043028482803f)))))) (q (q (q (q (q (w 0x1dfc3c1880d0fa6 0xd4c1a68a9d03ea 0x234c4658011003e 0x4ac1f38dc5003a) (w 0x236446680190252 0x400d88d1000a 0x460018a79119e 0x1604292856d1729)) (q (w 0x37144668011047e 0x233c00d88d10002 0x140018a7913e2 0x415588ac8023) (w 0x5b458d81bc803f 0x8244c6401f803e 0x94410e80e501d2 0xec00080ed004a))) (q (q (w 0x16c08e40258026 0xc26d85511842 0x7241ee402d8026 0xfe40168a89087a) (w 0x9400f811f005e 0x126443887890076 0x212c6558b490692 0x16ac00980010baa)) (q (w 0x27c446788d111b2 0x4b416382c314f2 0x7e0078003011a 0xd5c11a833f1979) (w 0x88c2fa866f04b2 0x200c530856d0332 0x2acc01f8871191a 0x7240e2807f105e)))) (q (q (q (w 0xb0c096801f11aa 0x6c2d58013011a 0x2364465801d0002 0xc53c88cf000a) (w 0x2a00fc011001e 0x90c0e4882f1566 0x21c424c88d50ada 0xeac2a183e1047e)) (q (w 0x27c4008800f003e 0x236453c88d1119e 0x16ac00186eb1196 0x1400d801d0002) (w 0x143c1f28ae88023 0x8d45eb84c9194a 0x1e842b6889b0686 0x1141e9841f0fd2))) (q (q (w 0x23444f8805308d6 0x234c46c88db128a 0x4453c88cf1196 0x6c00e80010006) (w 0x4602188af000a 0x3c10981351d19 0x7e4f18048803b 0xc000814d0039)) (q (w 0x2dd4593401d8026 0x7c0098011049e 0x440098d59049e 0x1a3c381861a803f) (w 0x8e42258bc7022e 0x25045b34025831e 0xdac016c8d90a62 0x1400b88cf085e))))) (q (q (q (q (w 0x235400d801f0002 0x80c6ac8a4e805f 0xb2019c0110026 0x5c467836b010e) (w 0x6c00080050066 0xb602188d5005e 0x54c00581350bf5 0x34b4162811d054a)) (q (w 0xbdc12282e701c2 0x40a68af9004a 0x4402d80130006 0x3afc00b8c2b0c6e) (w 0x281c00a40258006 0x56479887511de 0x63c11c868f0051 0xb7c0dc85888053))) (q (q (w 0x3afc000801510e2 0x6c0128017119e 0x7f4001802d003e 0x40a680290046) (w 0x7c00880130006 0x342c517811a802b 0x21d447788fb0942 0x27c4126402391e6)) (q (w 0x6b42b68ce505ae 0xb4008800306ae 0x1400b88cf0046 0x234000801b003e) (w 0x233c0118085002a 0x14000801f002e 0x1d4401140258036 0x1143d58017119e)))) (q (q (q (w 0x540028025128a 0x5600f801b0002 0x5400e80110062 0xac008c0430022) (w 0x443e081e0802b 0x544a2401d8026 0x8e03c8010803f 0x234401b80210031)) (q (w 0x5445788cd11b2 0x17fc000801d1a6e 0x1400d8017119e 0x740118cef0046) (w 0x1fdc01180368033 0x233c46988db08d6 0x64001800514f2 0x1e46774019802a))) (q (q (w 0x66008801d0032 0x44102814d00a1 0x238400640218026 0xa242b4868f0ada) (w 0x84034806b059a 0xc00a814d03a6 0x640098011040a 0x6410280090086)) (q (w 0x832004c0110026 0x2ec096802700c2 0x3c00e80030002 0x54641400d8012) (w 0x64483859a8033 0x140068c790932 0x7400480010036 0x32046ab8a3e801b))))))) (q (q (w 0xaf44de889b01aa 0x233c002800d003e 0x1e400e8015002e 0x292002c0430022) (w 0x30463c400d8006 0x111400681c30016 0x2400780030002 0x600a8945000a)) (q (w 0x29e475f80150185 0x7467780230006 0x6da000c0010046 0x4102800713c2) (w 0x44009800908ea 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h91 h94 h95 h109 h111 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u59 := (R u123 Z3018 123)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,Z806,Z1790,Z2708⟩,⟨⟨(R Z298 u66 66),Z3917,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1058,(R Z1983 u55 55),(R u123 Z2940 123)⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u98 Z2154 98),(R u94 Z3222 94)⟩,⟨Z647,(R u94 Z1478 94),(R u109 Z2364 109),Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),(R u98 Z1828 98),Z2755⟩,⟨⟨Z331,Z3949,Z331,Z331⟩,(R u94 (R u82 Z1107 82) 94),(R u48 Z2020 48),Z2981⟩,⟨⟨Z513,Z4157,Z513,Z513⟩,Z1254,(R u123 Z2206 123),(R u63 Z3271 63)⟩,⟨Z693,(R u94 Z1540 94),Z2488,Z3614⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,(R u18 Z971 18),(R u109 Z1886 109),Z2793⟩,⟨⟨Z350,Z4019,Z350,Z350⟩,(R Z1155 u55 55),(R Z2059 u112 112),(R u123 (R Z3068 u91 91) 123)⟩,⟨(R Z563 u91 91),(R u94 (R u82 Z1325 82) 94),Z2247,Z3337⟩,⟨Z749,(R Z1630 u30 30),(R (R Z2620 u55 55) u59 59),Z3654⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),(R u98 Z1932 98),Z2897⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,Z1191,(R u109 Z2102 109),(R u63 Z3128 63)⟩,⟨Z612,Z1437,(R u109 Z2320 109),Z3464⟩,⟨Z782,Z1751,Z2664,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,Z814,(R Z1796 u97 97),(R Z2722 u55 55)⟩,⟨⟨Z307,Z3925,Z307,Z307⟩,Z1069,Z1991,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,Z2166,(R u63 Z3235 63)⟩,⟨(R u109 Z654 109),(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,(R u98 Z1838 98),Z2762⟩,⟨⟨Z335,Z3957,Z335,Z335⟩,(R u82 Z1115 82),(R u48 Z2028 48),Z2998⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,Z1268,(R Z2218 u111 111),Z3317⟩,⟨Z702,(R u94 Z1546 94),Z2525,Z3618⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3868,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z981 18),Z1894,(R Z2800 u114 114)⟩,⟨⟨Z377,(R (R Z4034 u27 27) u91 91),Z377,Z377⟩,Z1167,Z2064,Z3091⟩,⟨Z574,Z1394,Z2258,Z3380⟩,⟨Z755,(R u94 Z1646 94),Z2630,Z3670⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3895,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1025,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,Z1198,Z2117,(R Z3149 u45 45)⟩,⟨Z616,(R Z1442 u91 91),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3489⟩,⟨(R u48 Z787 48),Z1764,(R Z2673 u50 50),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z825 u112 112),(R u34 Z1802 34),Z2736⟩,⟨⟨Z314,Z3935,Z314,Z314⟩,(R Z1074 u81 81),(R Z2007 u119 119),(R Z2963 u125 125)⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,Z1227,(R Z2193 u59 59),(R u63 Z3246 63)⟩,⟨(R u109 Z659 109),(R u94 Z1530 94),(R u63 Z2401 63),Z3561⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,Z950,Z1850,(R Z2776 u50 50)⟩,⟨⟨Z342,Z3966,Z342,Z342⟩,Z1129,Z2040,(R Z3016 u114 114)⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,Z1288,(R u48 Z2229 48),Z3323⟩,⟨(R u94 Z714 94),(R u63 Z1557 63),Z2594,Z3633⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,(R u82 Z997 82),(R u34 Z1906 34),Z2859⟩,⟨⟨Z383,(R (R Z4044 u27 27) u91 91),Z383,Z383⟩,(R (R Z1179 u95 95) u119 119),Z2080,(R Z3096 u59 59)⟩,⟨Z594,Z1411,(R Z2270 u112 112),Z3424⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1720 34),(R Z2643 u119 119),Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3901 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1038,(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,(R u34 Z2128 34),Z3185⟩,⟨Z620,Z1447,(R u48 Z2342 48),Z3496⟩,⟨Z791,(R Z1769 u33 33),Z2690,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3801,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z894 18),(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z320,Z3940,Z320,Z320⟩,(R u18 Z1088 18),Z2011,Z2969⟩,⟨⟨Z498,Z4153,Z498,Z498⟩,Z1235,(R u123 Z2199 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z665,(R u94 Z1535 94),(R u48 Z2458 48),Z3591⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3837,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z965 u81 81) u91 91),(R (R Z1874 u33 33) u45 45),Z2782⟩,⟨⟨Z346,Z3977,Z346,Z346⟩,Z1141,Z2047,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z551,(R u18 Z1303 18),(R u48 Z2236 48),Z3328⟩,⟨Z724,(R u63 Z1569 63),Z2610,Z3641⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R u34 Z1916 34),(R Z2880 u55 55)⟩,⟨⟨Z387,(R (R Z4048 u27 27) u91 91),Z387,Z387⟩,Z1184,Z2094,Z3113⟩,⟨Z601,(R Z1415 u27 27),(R Z2275 u112 112),Z3456⟩,⟨Z777,(R u98 Z1736 98),Z2654,Z3692⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3912,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1048 u17 17),Z1965,(R Z2933 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,(R u98 Z2145 98),(R Z3200 u30 30)⟩,⟨Z632,(R Z1469 u30 30),(R Z2354 u45 45),Z3524⟩,⟨(R u48 Z796 48),Z1779,(R Z2696 u114 114),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3764,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z808,Z1791,Z2709⟩,⟨⟨Z300,Z3918,Z300,Z300⟩,Z1063,(R Z1984 u55 55),(R u123 Z2941 123)⟩,⟨⟨(R u65 Z446 65),Z4109,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,(R u98 Z2157 98),(R u94 Z3223 94)⟩,⟨(R u109 Z648 109),(R u94 Z1479 94),(R u109 Z2365 109),Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),Z2756⟩,⟨⟨Z332,Z3950,Z332,Z332⟩,(R u82 Z1109 82),Z2021,(R Z2990 u50 50)⟩,⟨⟨Z516,Z4158,Z516,Z516⟩,(R (R Z1256 u17 17) u27 27),(R u123 Z2210 123),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R Z694 u30 30),(R u94 Z1541 94),Z2499,Z3615⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,(R u18 Z972 18),(R u109 Z1887 109),Z2794⟩,⟨⟨Z351,Z4022,Z351,Z351⟩,Z1156,(R Z2061 u112 112),Z3071⟩,⟨(R Z564 u91 91),(R u82 Z1328 82),Z2252,Z3339⟩,⟨Z750,Z1631,(R u123 Z2622 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z2898⟩,⟨⟨Z401,Z4059,Z401,Z401⟩,Z1192,(R u109 Z2103 109),(R u63 Z3135 63)⟩,⟨Z613,Z1438,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3465⟩,⟨(R u48 Z784 48),Z1752,Z2665,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3786,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z815,Z1799,(R Z2724 u55 55)⟩,⟨⟨Z308,Z3928,Z308,Z308⟩,(R Z1070 u81 81),Z1997,(R u123 Z2953 123)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1224,Z2170,(R u63 Z3236 63)⟩,⟨Z656,(R u94 Z1527 94),(R u63 (R u48 Z2390 48) 63),Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z938 u17 17) u27 27),(R u98 Z1839 98),Z2767⟩,⟨⟨Z336,Z3959,Z336,Z336⟩,(R u94 (R u82 Z1119 82) 94),(R u48 Z2029 48),Z3003⟩,⟨⟨Z530,Z4163,Z530,Z530⟩,Z1280,Z2223,Z3318⟩,⟨(R u94 Z705 94),(R u94 Z1548 94),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3619⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3869,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R u109 Z1898 109),(R Z2802 u114 114)⟩,⟨⟨Z378,(R (R Z4035 u27 27) u91 91),Z378,Z378⟩,(R Z1176 u95 95),Z2067,(R Z3092 u59 59)⟩,⟨Z575,Z1406,Z2259,Z3385⟩,⟨Z761,Z1649,(R u123 Z2634 123),Z3675⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3896,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1026,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1199,(R u34 Z2119 34),Z3177⟩,⟨Z617,(R Z1443 u91 91),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3491⟩,⟨Z788,Z1765,Z2678,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z826 u112 112),(R u34 Z1810 34),Z2745⟩,⟨⟨Z315,Z3936,Z315,Z315⟩,(R Z1075 u81 81),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,Z1228,(R Z2195 u59 59),(R u63 (R (R Z3247 u55 55) u59 59) 63)⟩,⟨(R u109 Z660 109),(R u94 Z1532 94),(R u63 Z2402 63),Z3564⟩⟩,⟨⟨⟨Z146,Z3832,Z146,Z146⟩,Z953,Z1852,(R Z2778 u50 50)⟩,⟨⟨Z343,Z3969,Z343,Z343⟩,Z1130,Z2041,(R Z3017 u114 114)⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,(R u18 Z1290 18),(R u48 Z2230 48),Z3324⟩,⟨(R u94 Z716 94),(R u63 Z1562 63),Z2597,Z3635⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z998 82),(R u34 Z1910 34),Z2872⟩,⟨⟨Z384,(R (R Z4045 u27 27) u91 91),Z384,Z384⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2086 u33 33) u45 45),(R u123 Z3101 123)⟩,⟨Z595,Z1412,(R Z2271 u112 112),Z3430⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1723 34),Z2647,Z3686⟩⟩,⟨⟨⟨Z249,Z3902,Z249,Z249⟩,Z1039,Z1955,Z2912⟩,⟨⟨(R u1 Z421 1),Z4073,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1208,(R u34 Z2132 34),Z3194⟩,⟨Z621,Z1459,(R u48 Z2343 48),Z3498⟩,⟨(R u48 Z792 48),(R Z1770 u33 33),Z2691,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3803,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1824,(R Z2751 u125 125)⟩,⟨⟨Z323,(R (R Z3944 u27 27) u91 91),Z323,Z323⟩,(R u18 Z1089 18),(R u48 Z2013 48),Z2972⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1241,Z2200,(R u63 Z3268 63)⟩,⟨Z671,(R u94 Z1536 94),(R u48 Z2459 48),Z3594⟩⟩,⟨⟨⟨Z172,Z3848,Z172,Z172⟩,(R (R Z967 u81 81) u91 91),(R (R Z1877 u33 33) u45 45),Z2783⟩,⟨⟨Z347,Z3979,Z347,Z347⟩,(R Z1151 u55 55),Z2053,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z556,(R Z1311 u30 30),(R u48 Z2240 48),Z3331⟩,⟨Z735,(R u63 Z1573 63),(R (R Z2615 u55 55) u59 59),Z3642⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),(R u34 Z1918 34),(R Z2881 u55 55)⟩,⟨⟨Z388,(R (R Z4049 u27 27) u91 91),Z388,Z388⟩,Z1185,(R u109 Z2096 109),(R Z3123 u128 128)⟩,⟨Z606,Z1432,(R u109 Z2307 109),Z3458⟩,⟨Z778,(R u98 Z1739 98),Z2655,Z3697⟩⟩,⟨⟨⟨Z275,Z3913,Z275,Z275⟩,Z1051,Z1971,(R Z2934 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u98 Z2148 98),(R Z3201 u30 30)⟩,⟨(R Z643 u45 45),(R Z1470 u30 30),(R u109 Z2361 109),Z3536⟩,⟨(R u48 Z797 48),Z1781,(R Z2697 u114 114),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,Z809,(R Z1794 u97 97),Z2717⟩,⟨⟨Z302,Z3919,Z302,Z302⟩,Z1064,Z1985,Z2946⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u109 Z651 109),(R u94 Z1481 94),Z2375,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u98 Z1836 98),Z2757⟩,⟨⟨Z333,Z3955,Z333,Z333⟩,(R u94 (R u82 Z1113 82) 94),(R u48 Z2025 48),Z2992⟩,⟨⟨Z517,Z4159,Z517,Z517⟩,(R (R Z1259 u17 17) u27 27),(R u123 Z2212 123),(R u63 Z3273 63)⟩,⟨(R Z695 u30 30),(R u94 Z1542 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3616⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,(R u18 Z973 18),(R u109 Z1892 109),Z2795⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,Z1158,(R Z2062 u112 112),Z3085⟩,⟨Z565,(R u94 (R u82 Z1331 82) 94),Z2253,Z3341⟩,⟨Z751,(R u94 Z1643 94),Z2624,Z3665⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R u98 Z1937 98),Z2901⟩,⟨⟨Z402,Z4060,Z402,Z402⟩,Z1196,(R u109 Z2109 109),(R u63 Z3137 63)⟩,⟨Z614,Z1439,(R (R u109 Z2324 109) u111 111),Z3467⟩,⟨Z785,Z1754,(R Z2670 u50 50),Z3719⟩⟩⟩,⟨⟨⟨⟨Z88,Z3787,Z88,Z88⟩,Z817,(R u34 Z1800 34),(R Z2726 u55 55)⟩,⟨⟨Z309,Z3929,Z309,Z309⟩,(R Z1071 u81 81),(R (R Z2005 u111 111) u119 119),(R u123 Z2954 123)⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,Z1225,Z2179,(R u63 Z3239 63)⟩,⟨(R u109 Z657 109),(R u94 Z1528 94),(R u63 (R u48 Z2392 48) 63),Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1840 98),Z2768⟩,⟨⟨Z340,Z3960,Z340,Z340⟩,(R u94 (R u82 Z1120 82) 94),(R u48 Z2031 48),Z3004⟩,⟨⟨(R Z533 u27 27),Z4164,(R Z533 u27 27),(R Z533 u27 27)⟩,(R (R Z1282 u81 81) u91 91),(R u48 Z2224 48),Z3319⟩,⟨Z710,(R u94 Z1551 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3620⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3870,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R Z1901 u97 97),(R Z2804 u114 114)⟩,⟨⟨Z379,(R (R Z4038 u27 27) u91 91),Z379,Z379⟩,(R (R Z1177 u95 95) u119 119),Z2068,(R Z3093 u59 59)⟩,⟨Z590,Z1407,Z2265,Z3397⟩,⟨(R Z771 u95 95),(R (R Z1657 u95 95) u128 128),(R u123 Z2635 123),Z3680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3897,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1027,(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,Z1200,(R u34 Z2122 34),Z3182⟩,⟨Z618,(R Z1444 u91 91),Z2329,Z3493⟩,⟨Z789,Z1766,Z2679,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u112 112),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z317,Z3937,Z317,Z317⟩,Z1076,(R (R Z2009 u111 111) u119 119),Z2966⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,Z1229,(R Z2196 u59 59),(R u63 Z3265 63)⟩,⟨(R u109 Z663 109),(R u94 Z1533 94),(R u48 Z2450 48),Z3587⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,Z962,Z1855,(R Z2779 u50 50)⟩,⟨⟨Z344,Z3975,Z344,Z344⟩,Z1132,Z2043,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z543,(R u18 Z1297 18),Z2233,Z3325⟩,⟨(R u94 Z717 94),(R u63 Z1563 63),Z2598,Z3637⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z999 82),(R u34 Z1911 34),Z2875⟩,⟨⟨Z385,(R (R Z4046 u27 27) u91 91),Z385,Z385⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2089 u33 33) u45 45),(R u123 Z3106 123)⟩,⟨Z597,Z1413,(R Z2272 u112 112),Z3439⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3688⟩⟩,⟨⟨⟨Z261,Z3903,Z261,Z261⟩,Z1043,Z1958,Z2920⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R u34 Z2134 34),Z3198⟩,⟨Z624,Z1464,(R u48 Z2344 48),Z3500⟩,⟨(R u48 Z793 48),Z1777,Z2692,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3806,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z328,Z3945,Z328,Z328⟩,(R u18 Z1095 18),(R u48 Z2016 48),Z2977⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1242,(R u123 Z2204 123),(R u63 Z3269 63)⟩,⟨Z680,(R u94 Z1538 94),(R u48 Z2460 48),Z3596⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,(R (R Z969 u81 81) u91 91),(R u109 Z1880 109),Z2787⟩,⟨⟨Z348,Z3980,Z348,Z348⟩,(R Z1153 u55 55),Z2056,(R u127 (R u123 Z3056 123) 127)⟩,⟨(R Z561 u91 91),(R u94 (R u82 Z1319 82) 94),(R u48 Z2241 48),Z3333⟩,⟨Z747,Z1606,(R (R Z2616 u55 55) u59 59),Z3644⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u34 Z1922 34),(R Z2883 u55 55)⟩,⟨⟨Z395,Z4050,Z395,Z395⟩,Z1187,(R u109 Z2097 109),(R u63 Z3125 63)⟩,⟨Z607,Z1433,(R u109 Z2309 109),Z3460⟩,⟨Z780,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3703⟩⟩,⟨⟨⟨Z288,Z3914,Z288,Z288⟩,Z1053,(R Z1979 u55 55),(R Z2935 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R u98 Z2151 98),Z3220⟩,⟨Z645,(R Z1471 u30 30),(R u109 Z2362 109),Z3538⟩,⟨Z804,Z1782,(R Z2699 u114 114),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,(R Z1795 u97 97),(R Z2721 u55 55)⟩,⟨⟨Z304,(R (R Z3923 u27 27) u91 91),Z304,Z304⟩,Z1065,Z1988,Z2948⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u98 Z2161 98),(R u63 Z3232 63)⟩,⟨(R u109 Z653 109),Z1490,(R Z2381 u112 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,(R u98 Z1837 98),Z2761⟩,⟨⟨Z334,Z3956,Z334,Z334⟩,(R u82 Z1114 82),(R u48 Z2026 48),Z2997⟩,⟨⟨Z519,Z4160,Z519,Z519⟩,Z1267,(R u123 Z2216 123),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R Z697 u30 30),(R u94 Z1545 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3617⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3866,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z974 18),(R u109 Z1893 109),Z2799⟩,⟨⟨Z375,Z4031,Z375,Z375⟩,Z1161,(R Z2063 u112 112),Z3087⟩,⟨Z567,(R u94 (R u82 Z1332 82) 94),Z2257,Z3352⟩,⟨Z752,(R u94 Z1644 94),(R u123 Z2629 123),Z3668⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R u98 Z1938 98),Z2904⟩,⟨⟨Z403,Z4061,Z403,Z403⟩,Z1197,(R Z2114 u97 97),(R u63 Z3139 63)⟩,⟨Z615,Z1440,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3488⟩,⟨(R u48 Z786 48),Z1763,(R Z2671 u50 50),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,Z820,(R u34 Z1801 34),Z2733⟩,⟨⟨Z310,Z3934,Z310,Z310⟩,(R Z1072 u81 81),(R Z2006 u111 111),Z2958⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,Z1226,(R Z2191 u59 59),(R u63 Z3240 63)⟩,⟨Z658,(R u94 Z1529 94),(R u63 Z2399 63),Z3560⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,Z949,(R u98 Z1841 98),Z2769⟩,⟨⟨Z341,(R (R Z3964 u27 27) u91 91),Z341,Z341⟩,(R u82 Z1121 82),Z2034,(R Z3015 u114 114)⟩,⟨⟨(R Z536 u27 27),Z4165,(R Z536 u27 27),(R Z536 u27 27)⟩,(R (R Z1285 u81 81) u91 91),(R u48 Z2228 48),Z3321⟩,⟨(R u94 Z713 94),(R u94 Z1552 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3632⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z986 18),Z1905,(R Z2805 u114 114)⟩,⟨⟨Z380,(R (R Z4039 u27 27) u91 91),Z380,Z380⟩,(R Z1178 u119 119),Z2074,(R Z3094 u59 59)⟩,⟨Z593,Z1410,Z2269,Z3399⟩,⟨(R Z772 u111 111),(R u34 Z1719 34),(R u123 Z2640 123),Z3683⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3900,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1032,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,(R u34 Z2125 34),Z3183⟩,⟨Z619,(R Z1445 u91 91),(R u48 Z2341 48),Z3495⟩,⟨(R u48 Z790 48),(R Z1768 u33 33),Z2680,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z829 u112 112),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z318,Z3939,Z318,Z318⟩,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z2968⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,Z1234,Z2198,(R u63 Z3266 63)⟩,⟨(R u109 Z664 109),(R u94 Z1534 94),(R u48 Z2456 48),Z3589⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,(R (R Z964 u81 81) u91 91),Z1868,Z2781⟩,⟨⟨Z345,Z3976,Z345,Z345⟩,Z1135,Z2044,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z545,(R u18 Z1302 18),(R u48 Z2235 48),Z3327⟩,⟨Z719,(R u63 Z1568 63),Z2604,Z3639⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3878,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u34 Z1912 34),Z2878⟩,⟨⟨Z386,(R (R Z4047 u27 27) u91 91),Z386,Z386⟩,Z1182,(R u109 Z2091 109),Z3111⟩,⟨Z598,Z1414,(R Z2274 u112 112),Z3445⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),Z2653,Z3689⟩⟩,⟨⟨⟨Z262,Z3906,Z262,Z262⟩,(R Z1044 u17 17),Z1959,Z2921⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,Z2140,(R Z3199 u30 30)⟩,⟨Z630,Z1467,(R u48 Z2345 48),Z3517⟩,⟨(R u48 Z795 48),Z1778,Z2693,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3808,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),(R u98 Z1827 98),Z2753⟩,⟨⟨Z330,Z3946,Z330,Z330⟩,(R u82 Z1103 82),(R u48 Z2019 48),Z2978⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,Z1245,Z2205,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z692 u30 30),(R u94 Z1539 94),(R u48 Z2461 48),Z3613⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,Z970,Z1881,Z2788⟩,⟨⟨Z349,(R (R Z4017 u27 27) u91 91),Z349,Z349⟩,(R Z1154 u55 55),(R Z2058 u112 112),(R u127 (R u123 Z3061 123) 127)⟩,⟨(R Z562 u91 91),(R u82 Z1322 82),(R u48 Z2242 48),Z3335⟩,⟨Z748,(R Z1629 u30 30),(R (R Z2619 u55 55) u59 59),Z3651⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),Z1929,(R Z2884 u55 55)⟩,⟨⟨Z399,Z4053,Z399,Z399⟩,Z1190,Z2100,(R u63 Z3126 63)⟩,⟨Z610,Z1436,(R u109 Z2311 109),Z3463⟩,⟨(R u48 Z781 48),Z1746,Z2657,Z3706⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3916,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1057,(R Z1982 u55 55),(R Z2938 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R u98 Z2152 98),(R u94 Z3221 94)⟩,⟨Z646,Z1473,(R u109 Z2363 109),Z3539⟩,⟨Z805,Z1789,Z2700,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
