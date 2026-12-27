import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2522864 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816619602099) (lf 123709622493337) (lf 3293509)) (node (lf 10182981059645553156114) (lf 136902151184553) (lf 1827035) (lf 85772107743256)) (node (lf 87421711769739) (lf 1745101) (lf 15638077617) (lf 87421711769739)) (node (lf 123708011454621) (lf 1712333) (lf 1711436585126035516) (lf 123708011454621))) (node (node (lf 10134610055) (lf 12416622771) (lf 122610379350227) (lf 3539291)) (node (lf 47832446984211) (lf 103366643826842) (lf 1859683) (lf 119857237147676)) (node (lf 8043492070650799079562) (lf 5436416009) (lf 1108019665061036210) (lf 8043492070650799079562)) (node (lf 100066833784966) (lf 1089988771796639890) (lf 3326211) (lf 100066833784966))) (node (node (lf 13624254603) (lf 100617327796375) (lf 68725987057755) (lf 3391859)) (node (lf 118208171532423) (lf 106115557187741) (lf 197919140020264) (lf 119858981978166)) (node (lf 8117414157133615890572) (lf 13758980235) (lf 136905641074869) (lf 8117414157133615890572)) (node (lf 12550758539) (lf 9003002018649834406036) (lf 3359007) (lf 12550758539))) (node (node (lf 1543675923) (lf 66524816023593) (lf 123709890928797) (lf 3441021)) (node (lf 7969714099905612644488) (lf 9298010295745849426076) (lf 129757540335786) (lf 119861129461846)) (node (lf 53328528793629) (lf 15906513101) (lf 2039929) (lf 53328528793629)) (node (lf 401447) (lf 9076798001593970114710) (lf 3522871) (lf 401447)))) (node (node (node (lf 9799024774) (lf 102816619585683) (lf 136903761928345) (lf 3162443)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 1826975) (lf 105563317338136)) (node (lf 120407060603027) (lf 14430052551) (lf 15570960560) (lf 120407060603027)) (node (lf 1008911880453079192) (lf 15101206729) (lf 139104597410012) (lf 1008911880453079192))) (node (node (lf 13355901063) (lf 12416622741) (lf 122610245066955) (lf 3440993)) (node (lf 87421443301523) (lf 35738222026805) (lf 15638225095) (lf 100066161770526)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 68727597867123) (lf 85837127663781805736280084)) (node (lf 3288670217) (lf 6241820755) (lf 3547567) (lf 3288670217))) (node (node (lf 11476885643) (lf 1107986675685179542) (lf 68725987057741) (lf 3309941)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 16712016073) (lf 105565599039546)) (node (lf 1288047087694561294) (lf 14698504331) (lf 1117027414004367540) (lf 1288047087694561294)) (node (lf 7315365933) (lf 1540279456911474710) (lf 3522847) (lf 7315365933))) (node (node (lf 3422773267) (lf 101717107974297) (lf 139103053717661) (lf 1245208)) (node (lf 7969822190145161560200) (lf 1441187618913452080) (lf 200118431744044) (lf 123159932829786)) (node (lf 35736342732825) (lf 15906480269) (lf 1693419987324829752) (lf 35736342732825)) (node (lf 319503) (lf 66526963769431) (lf 3506491) (lf 319503)))) (node (node (node (lf 4764803079) (lf 837769598330101906) (lf 9150562459341049888920) (lf 3408215)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 1585320401323098144) (lf 133051108442136)) (node (lf 102815008776339) (lf 14430036103) (lf 1666395641519816786) (lf 102815008776339)) (node (lf 1482921) (lf 50033618214931) (lf 1139544861982818492) (lf 1482921))) (node (node (lf 1006739467) (lf 16443154581) (lf 8191345281055680184474) (lf 3162467)) (node (lf 100615985504407) (lf 68723570860085) (lf 16577749159) (lf 119857371365406)) (node (lf 121506840682651) (lf 15638143177) (lf 13724936101522781667380) (lf 121506840682651)) (node (lf 15637749927) (lf 14832804051) (lf 3277077) (lf 15637749927))) (node (node (lf 112710479093899) (lf 35737953558569) (lf 139103322218715) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 139101174472885) (lf 136904835670185) (lf 133053390143546)) (node (lf 87421577519247) (lf 7315529805) (lf 2040055) (lf 87421577519247)) (node (lf 11611234445) (lf 119311441748119) (lf 3326245) (lf 11611234445))) (node (node (lf 12013707411) (lf 136902151184567) (lf 9298167940976811278492) (lf 1523770)) (node (lf 50031738724379) (lf 106115490054320) (lf 16980484301) (lf 133055940280416)) (node (lf 88521357631641) (lf 122059750981830) (lf 1121531563521933496) (lf 88521357631641)) (node (lf 12953460909) (lf 123709622509781) (lf 3408193) (lf 12953460909)))) (node (node (node (lf 4764917767) (lf 3825639475) (lf 1558296054712647754) (lf 3359067)) (node (lf 30238650343447) (lf 103916399648923) (lf 1013431976714764448) (lf 100066027552796)) (node (lf 120409073901723) (lf 5436416071) (lf 135806129692899) (lf 120409073901723)) (node (lf 3691323431) (lf 120410819158163) (lf 3187075) (lf 3691323431))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 999919527894007962) (lf 3244397)) (node (lf 118209782161559) (lf 68723839311917) (lf 127558517047462) (lf 138549069316126)) (node (lf 8117288054694580748428) (lf 14698520779) (lf 139104664576213) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 16443449557) (lf 3522841) (lf 12416524425))) (node (node (lf 2080497671) (lf 66524279136281) (lf 139103053766861) (lf 3219847)) (node (lf 101715631349909) (lf 139100905971869) (lf 15839543498) (lf 119859653066816)) (node (lf 999886538786652302) (lf 14832738507) (lf 16577880247) (lf 999886538786652302)) (node (lf 12684992653) (lf 9076798002144061571270) (lf 3359031) (lf 12684992653))) (node (node (lf 14161207443) (lf 106115288703129) (lf 15101321431) (lf 1835104)) (node (lf 50029859659787) (lf 630857) (lf 15906480301) (lf 138555109113976)) (node (lf 123705863954585) (lf 122059348295822) (lf 68727329235005) (lf 123705863954585)) (node (lf 63225878470707) (lf 123709622509721) (lf 3547567) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 136903762026649) (lf 3342661)) (node (lf 86321931657363) (lf 136902151184537) (lf 14967070879) (lf 86871619387416)) (node (lf 102815008792731) (lf 14228750536) (lf 15839592656) (lf 102815008792731)) (node (lf 123708011454617) (lf 15101206729) (lf 139104664527069) (lf 123708011454617))) (node (node (lf 11208351879) (lf 12685058227) (lf 122610379350171) (lf 3318163)) (node (lf 47830836371463) (lf 103366643761306) (lf 2900067) (lf 123155772080156)) (node (lf 8043618171440365453450) (lf 7047028745) (lf 1108019665060905138) (lf 8043618171440365453450)) (node (lf 1384489) (lf 1089990970819895442) (lf 3350935) (lf 1384489))) (node (node (lf 10403045515) (lf 1107986675685277862) (lf 53332555816989) (lf 3424627)) (node (lf 118209782210711) (lf 139101174472891) (lf 2040041) (lf 123157516910646)) (node (lf 1302559) (lf 1794251) (lf 139104664330421) (lf 1302559)) (node (lf 102266125508746) (lf 1761367) (lf 3408159) (lf 102266125508746))) (node (node (lf 1812111379) (lf 66524816023577) (lf 139103322218701) (lf 3506557)) (node (lf 7969822190145161576596) (lf 9298023808193998979228) (lf 15168258218) (lf 123159664394326)) (node (lf 35736342749209) (lf 14027432077) (lf 1693419988130267224) (lf 35736342749209)) (node (lf 401423) (lf 1777753) (lf 3359035) (lf 401423)))) (node (node (node (lf 1105927) (lf 133603213631667) (lf 9150593986187843240136) (lf 3342667)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 1843297) (lf 117657945423896)) (node (lf 102814874558603) (lf 1646791) (lf 129757943038128) (lf 102814874558603)) (node (lf 1008911880453062808) (lf 1728595) (lf 139104597409980) (lf 1008911880453062808))) (node (node (lf 13356032135) (lf 16443187381) (lf 122610245066907) (lf 3490145)) (node (lf 100615582834835) (lf 35738222026797) (lf 15638225063) (lf 102265185058846)) (node (lf 85837127663781805736280076) (lf 14564335817) (lf 66528306159701) (lf 85837127663781805736280076)) (node (lf 7046897705) (lf 6241820693) (lf 3383707) (lf 7046897705))) (node (node (lf 13624369291) (lf 1107986125593821334) (lf 68725987057693) (lf 3252619)) (node (lf 7896026202252887867526) (lf 139100906021037) (lf 16712016041) (lf 117660227125306)) (node (lf 88521357615247) (lf 1679437) (lf 1135041812513849524) (lf 88521357615247)) (node (lf 7315234829) (lf 1540279456911376406) (lf 3178789) (lf 7315234829))) (node (node (lf 5570256915) (lf 136901614297269) (lf 139103053652125) (lf 1277980)) (node (lf 1269787) (lf 1441187618913452064) (lf 2072813) (lf 133055537627226)) (node (lf 53328528777241) (lf 14966989003) (lf 136905641238745) (lf 53328528777241)) (node (lf 1450033) (lf 53332287348761) (lf 3522875) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 1089973376620331187) (lf 9150593986187843141784) (lf 3424599)) (node (lf 1237015) (lf 1414163272302936090) (lf 1585320401323032608) (lf 136349643374616)) (node (lf 120407194820755) (lf 1630343) (lf 1666395641519816754) (lf 120407194820755)) (node (lf 1482925) (lf 63227757748243) (lf 2023647) (lf 1482925))) (node (node (lf 2885787659) (lf 9002857885867424759956) (lf 999920078253867162) (lf 3309923)) (node (lf 118208171548823) (lf 68723570860077) (lf 15235342503) (lf 123155906297886)) (node (lf 121506572230805) (lf 14564270217) (lf 139104933028083) (lf 121506572230805)) (node (lf 12416589993) (lf 16443416787) (lf 3375385) (lf 12416589993))) (node (node (lf 112161729912970) (lf 35737953558553) (lf 123709890977949) (lf 3506553)) (node (lf 84628054252200188107210760) (lf 106115557073053) (lf 15906660555) (lf 136351925076026)) (node (lf 999887088878043286) (lf 5436448781) (lf 16712130743) (lf 999887088878043286)) (node (lf 15906218155) (lf 119311441649815) (lf 3162419) (lf 15906218155))) (node (node (lf 14161191059) (lf 101717107875993) (lf 9298154428528259072156) (lf 1572928)) (node (lf 32437673615379) (lf 106115490054304) (lf 16980484269) (lf 136354475212896)) (node (lf 106113677910173) (lf 114362766901390) (lf 1121531563521802424) (lf 106113677910173)) (node (lf 12953460905) (lf 136903762043093) (lf 3440961) (lf 12953460905)))) (node (node (node (lf 4765048839) (lf 7852171315) (lf 1558296054712647706) (lf 3391835)) (node (lf 47830836387863) (lf 103916399583387) (lf 1013431976714698912) (lf 102265050841116)) (node (lf 120409073868947) (lf 5973286983) (lf 134706483716275) (lf 120409073868947)) (node (lf 100616656707719) (lf 133605361377491) (lf 3227907) (lf 100616656707719))) (node (node (lf 9597722763) (lf 1396146674501730326) (lf 1810525) (lf 3309933)) (node (lf 100615985488019) (lf 68723839311901) (lf 135255501095078) (lf 102266795671606)) (node (lf 8117414157133615939732) (lf 1679563) (lf 139104664576181) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 14564368533) (lf 3244315) (lf 15637881001))) (node (node (lf 10671480971) (lf 35737953542169) (lf 121510733389981) (lf 3375485)) (node (lf 119307817394325) (lf 139100905906333) (lf 15839543466) (lf 123158187999296)) (node (lf 1318945) (lf 15906480331) (lf 2023639) (lf 1318945)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 3408183) (lf 15906349229))) (node (node (lf 12013756563) (lf 136902151184565) (lf 1843423) (lf 1982578)) (node (lf 50031738740763) (lf 178126521466952) (lf 139104127393965) (lf 50031738740763)) (node (lf 123708011454623) (lf 1712209) (lf 1711436585663037532) (lf 123708011454623)) (node (lf 63225610002451) (lf 136903762043081) (lf 3178821) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 136904298930377) (lf 3162439)) (node (lf 117108257235091) (lf 136901614182553) (lf 1827031) (lf 100065759117336)) (node (lf 120407194837147) (lf 1630279) (lf 15839592624) (lf 120407194837147)) (node (lf 1008894837821505688) (lf 1712329) (lf 139104664527037) (lf 1008894837821505688))) (node (node (lf 13355835527) (lf 16443154611) (lf 121510733439131) (lf 3375457)) (node (lf 47832447049751) (lf 102816283967642) (lf 1990883) (lf 136349911810076)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 1108019114164240562) (lf 8043618172539877081226)) (node (lf 3825541159) (lf 1089990970954113170) (lf 3449251) (lf 3825541159))) (node (node (lf 11476787339) (lf 1107986675685277846) (lf 68725718605853) (lf 3506547)) (node (lf 118209782145159) (lf 103916399665309) (lf 1908937) (lf 136351656640566)) (node (lf 1288047087694594070) (lf 14698504331) (lf 1135043461982863572) (lf 1288047087694594070)) (node (lf 4094042157) (lf 48934106587159) (lf 3440927) (lf 4094042157))) (node (node (lf 3422724115) (lf 66524279021593) (lf 123709890863261) (lf 3539325)) (node (lf 7969822186296669536392) (lf 1581121) (lf 1941613) (lf 136353804124246)) (node (lf 53328528793625) (lf 15906611405) (lf 1693419988130267192) (lf 53328528793625)) (node (lf 352295) (lf 53332287348821) (lf 3391803) (lf 352295)))) (node (node (node (lf 1006706695) (lf 133602945163411) (lf 8265118743802991411352) (lf 3211601)) (node (lf 117110136348821) (lf 1531963) (lf 1585320401323098192) (lf 119856968712216)) (node (lf 120407060603019) (lf 13490512007) (lf 1990771) (lf 120407060603019)) (node (lf 160532187676712) (lf 50033618231379) (lf 139104597278908) (lf 160532187676712))) (node (node (lf 7305658333200028598407) (lf 12685058197) (lf 120410684874907) (lf 3514795)) (node (lf 118207768879251) (lf 35738222026781) (lf 16577798343) (lf 105563719991326)) (node (lf 88521223397525) (lf 15638077641) (lf 68727597867061) (lf 88521223397525)) (node (lf 11879653543) (lf 7852433429) (lf 3244301) (lf 11879653543))) (node (node (lf 13624500363) (lf 1515577) (lf 123709890978005) (lf 3375481)) (node (lf 7896026205551422750854) (lf 139100906021021) (lf 16712016073) (lf 119859250413626)) (node (lf 122606352326811) (lf 5436448843) (lf 1135043461982617780) (lf 122606352326811)) (node (lf 11879686315) (lf 1540278906820018198) (lf 3227941) (lf 11879686315))) (node (node (lf 10134659219) (lf 106115288719529) (lf 8265136760400524181660) (lf 1294366)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 1941709) (lf 136354072559706)) (node (lf 53330676293661) (lf 14966988999) (lf 136905641238713) (lf 53330676293661)) (node (lf 4362477613) (lf 66526426882073) (lf 3350935) (lf 4362477613)))) (node (node (node (lf 2617368583) (lf 1089971177462849682) (lf 1794139) (lf 3490135)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 1585320401054597152) (lf 138548666662936)) (node (lf 102815008776331) (lf 14430036103) (lf 1666395641519685682) (lf 102815008776331)) (node (lf 12081004712) (lf 120410953392339) (lf 2015454) (lf 12081004712))) (node (node (lf 1812062219) (lf 1499191) (lf 999920078253801626) (lf 3342691)) (node (lf 100615582834823) (lf 68723570860061) (lf 135255501324486) (lf 133051511095326)) (node (lf 121508719763613) (lf 1663051) (lf 136905641320661) (lf 121508719763613)) (node (lf 11879653513) (lf 14295916693) (lf 3424537) (lf 11879653513))) (node (node (lf 1171471) (lf 66524816023607) (lf 139103053766869) (lf 3539321)) (node (lf 88520954929289) (lf 139101174472877) (lf 15906463915) (lf 138550948364346)) (node (lf 999887088878043278) (lf 7315496973) (lf 2023667) (lf 999887088878043278)) (node (lf 12685025453) (lf 118211661586583) (lf 3277107) (lf 12685025453))) (node (node (lf 10403111059) (lf 136901614297257) (lf 9298167940976408625308) (lf 1753174)) (node (lf 50029859659795) (lf 106115489988768) (lf 16980484301) (lf 138553498501216)) (node (lf 123705863954589) (lf 122059750981774) (lf 1121531562716496056) (lf 123705863954589)) (node (lf 105564995944616) (lf 119311441764505) (lf 3506497) (lf 105564995944616)))) (node (node (node (lf 9597689991) (lf 7852204085) (lf 1558296054712582170) (lf 3440987)) (node (lf 47832447000599) (lf 846779546229620890) (lf 1013431976446263456) (lf 105563585773596)) (node (lf 120409073868939) (lf 5973352521) (lf 134706483585203) (lf 120409073868939)) (node (lf 12282306727) (lf 120410953375891) (lf 3260675) (lf 12282306727))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 53332555817045) (lf 3285391)) (node (lf 118208171532435) (lf 106115557187765) (lf 135255098441894) (lf 105565330604086)) (node (lf 8117414157133615939724) (lf 13758980235) (lf 139104933028053) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 3490077) (lf 8560118009301034123400))) (node (node (lf 10671480967) (lf 66524816023605) (lf 139103053766813) (lf 3391869)) (node (lf 119307817394313) (lf 7084401006900703232156) (lf 129757540335786) (lf 136352327729216)) (node (lf 18144022470681) (lf 13758980237) (lf 2023607) (lf 18144022470681)) (node (lf 3288686631) (lf 9076770979996205891734) (lf 3424567) (lf 3288686631))) (node (node (lf 14161240211) (lf 136901614280857) (lf 15101321375) (lf 2031736)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 15906709713) (lf 85232590957988797898440714)) (node (lf 106113677893785) (lf 184723389907016) (lf 1711436585663037500) (lf 106113677893785)) (node (lf 11289920813158069854226) (lf 119311441666201) (lf 3195205) (lf 11289920813158069854226))))) (node (node (node (node (lf 1204363) (lf 133603213615283) (lf 123709622395033) (lf 3342663)) (node (lf 99516339626131) (lf 7084382990303170461848) (lf 14967038111) (lf 102264782405656)) (node (lf 102814874558611) (lf 179225227747334) (lf 15839396016) (lf 102814874558611)) (node (lf 1008911880453079196) (lf 1843409) (lf 139104127525053) (lf 1008911880453079196))) (node (node (lf 11208417415) (lf 12685090997) (lf 121510733373595) (lf 3408225)) (node (lf 47832446984199) (lf 1548349) (lf 16577798371) (lf 138548935098396)) (node (lf 1286173) (lf 14564270279) (lf 2007157) (lf 1286173)) (node (lf 3825606697) (lf 5973385299) (lf 3514795) (lf 3825606697))) (node (node (lf 13624270987) (lf 9076626847213796245654) (lf 68725987057749) (lf 3539315)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 1908905) (lf 138550679928886)) (node (lf 1288047087694594062) (lf 1663115) (lf 1135043461982863540) (lf 1288047087694594062)) (node (lf 7315267629) (lf 1540279456911474758) (lf 3490079) (lf 7315267629))) (node (node (lf 1812127763) (lf 106115288719541) (lf 139103322218653) (lf 3383707)) (node (lf 7969822190145161576584) (lf 35738222010417) (lf 68726792233005) (lf 138552827412566)) (node (lf 53330676293663) (lf 14832738445) (lf 1693419988130136120) (lf 53330676293663)) (node (lf 352271) (lf 53332287348809) (lf 3440955) (lf 352271)))) (node (node (node (lf 2617319431) (lf 133603213598867) (lf 9150593986187843240088) (lf 3359063)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 12986944727638820388896) (lf 123155503644696)) (node (lf 120409073885339) (lf 1761479) (lf 64329148424243) (lf 120409073885339)) (node (lf 1417385) (lf 63228026216531) (lf 139104060407996) (lf 1417385))) (node (node (lf 109962438189190) (lf 16443220149) (lf 999920078253867210) (lf 3539297)) (node (lf 87421443301511) (lf 68723839311931) (lf 16577749191) (lf 117658348077086)) (node (lf 103914654638235) (lf 14027399305) (lf 13724918087124272185396) (lf 103914654638235)) (node (lf 12416524455) (lf 14564368595) (lf 3178773) (lf 12416524455))) (node (node (lf 1207006484530044938) (lf 35737953558581) (lf 123709890977997) (lf 3424633)) (node (lf 1253401) (lf 106115557138589) (lf 16712016041) (lf 123157785346106)) (node (lf 88521357582479) (lf 6241787981) (lf 16712130803) (lf 88521357582479)) (node (lf 12684992683) (lf 122610110882003) (lf 3309861) (lf 12684992683))) (node (node (lf 10403094675) (lf 106115288719513) (lf 9298167940976811344028) (lf 1490998)) (node (lf 50029859676187) (lf 1441187618644951072) (lf 1941677) (lf 138553095848026)) (node (lf 53330676293657) (lf 14027382927) (lf 1121531563521933528) (lf 53330676293657)) (node (lf 4362477609) (lf 66526963769369) (lf 3375425) (lf 4362477609)))) (node (node (node (lf 4764852231) (lf 1089973376486105234) (lf 51133398212635) (lf 3539287)) (node (lf 17044108140551) (lf 103916399648939) (lf 1013431976714764496) (lf 86871887822876)) (node (lf 120407194820747) (lf 1646665) (lf 1666395090623021106) (lf 120407194820747)) (node (lf 1368103) (lf 118211795902611) (lf 3162371) (lf 1368103))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 990912328639266970) (lf 3309929)) (node (lf 118207768879239) (lf 68723839311925) (lf 135255501324454) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 181424519471114) (lf 136905641320629) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 14832836821) (lf 3490073) (lf 15637815465))) (node (node (lf 2080497675) (lf 66524279136297) (lf 121510733455517) (lf 3187075)) (node (lf 119307817394327) (lf 139101174472861) (lf 15235375275) (lf 117660629778496)) (node (lf 999887088878010510) (lf 14027432139) (lf 16577880279) (lf 999887088878010510)) (node (lf 15906250925) (lf 135804116164759) (lf 3309875) (lf 15906250925))) (node (node (lf 12013723795) (lf 136901614297241) (lf 15101321435) (lf 1785946)) (node (lf 32437673615371) (lf 106115221553312) (lf 16980484269) (lf 136355683172466)) (node (lf 106113677910169) (lf 122059750949006) (lf 2072701) (lf 106113677910169)) (node (lf 1466419) (lf 123709622509769) (lf 3522881) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 4094074901) (lf 1558295504352788506) (lf 3490139)) (node (lf 47830836371475) (lf 103366643826858) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 6862900449933387776138) (lf 7047094345) (lf 1108019665061036242) (lf 6862900449933387776138)) (node (lf 12282290311) (lf 981902380739747986) (lf 3293443) (lf 12282290311))) (node (node (lf 11476770955) (lf 101717107957911) (lf 53332555817037) (lf 3359091)) (node (lf 100615985488007) (lf 106115557187757) (lf 1908841) (lf 117659958689846)) (node (lf 8117414155484147122316) (lf 14698520779) (lf 139104933028021) (lf 8117414155484147122316)) (node (lf 12550774955) (lf 14832803989) (lf 3522845) (lf 12550774955))) (node (node (lf 86871016292486) (lf 35737953443865) (lf 139103322218709) (lf 3416479)) (node (lf 6789122479188201341064) (lf 9298023808194401697964) (lf 15839346858) (lf 138551351017536)) (node (lf 35736342749213) (lf 14832771277) (lf 16577650871) (lf 35736342749213)) (node (lf 401451) (lf 9076798002144061472918) (lf 3506487) (lf 401451))) (node (node (lf 14161436819) (lf 106115288604825) (lf 14967070935) (lf 2064508)) (node (lf 87421711769747) (lf 1745097) (lf 15906513073) (lf 87421711769747)) (node (lf 123705863938201) (lf 15101206733) (lf 1711436585662906428) (lf 123705863938201)) (node (lf 11289920815357093109778) (lf 136904298930389) (lf 3260741) (lf 11289920815357093109778))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdd237dc32b0605 0x170237ec379064a 0x1bfe2f785c18cce 0x59c380c0fb0289) (w 0x1c0e37686b70da6 0x17da382c04500bd 0x169c2fa45f78b52 0xa82383c5c705de)) (q (w 0x1944327470981d6 0x1594386c5f30e17 0x3ec367470f85de 0x1c4e25284b48e23) (w 0x18a21fec3fd0605 0x193e32787158ca2 0x125238bc567092a 0x84004471982ce))) (q (q (w 0x189238ec0770e37 0x199c326471f8b82 0x178e33385e28e43 0x10ba390c7210bb1) (w 0x841bb47238686 0x1c9e1ab86fa8e4b 0xcf4181472986ee 0x1cae3278566867b)) (q (w 0x9122e4c5a90b91 0x294380472d8416 0x1cc604982448e5f 0x59c399c0fb028d) (w 0x1ca639483788e6b 0x19d239bc1670cf1 0x83c0044739861e 0x174e32b85d28e77)))) (q (q (q (w 0xba239ec255046d 0x8ac2a6473f855e 0xc9419583de8e83 0x1c2615387088e87) (w 0x1d160b280990291 0x162a3a3c2210421 0x17ba3a4c1cf03a6 0x5fc36d474b8bc6)) (q (w 0x114436f474d82fa 0x140a3a7c6d90db6 0xebc393475189d6 0x1d4e27584d88e4f) (w 0x1d5617686ff0291 0x12723abc2790329 0x197c3134759880e 0xe1c24e475b8cba))) (q (q (w 0x1d7e16682a08ebb 0x55a3b0c55b0b29 0x16ac32d47638166 0x18ae316862a8b57) (w 0x7cc17b47658bea 0x1da61c4849c8ecf 0x7cc3b5c2d10329 0x16942ee476d83aa)) (q (w 0x124a2eec23b0b4b 0x197c2f8476f8e3e 0x43400445f18cba 0x42c00441098212) (w 0x199c30c4771820e 0x17a23b9c6250c33 0x197c2f247758b4e 0x187a3bbc5c30bcb))))) (q (q (q (q (w 0x42436647758eea 0x186432d47798ee2 0xbec2d186028ef7 0xe0c181477d8ba2) (w 0x1274231845f0eff 0xc3c1b847818932 0x1dfe227877e8f07 0xc0c231837f0935)) (q (w 0x11ec3c084070802 0x118c22f83028f0b 0x163c0eb82f48f0f 0x9fc3ab478985aa) (w 0x116419c84348eaf 0xff61fa83fc8673 0xe6e1cd855707b1 0xc0a2abc05b0011))) (q (q (w 0x45c004478b86fe 0x199c2ec478d8226 0x1e3e38685668bb3 0x8ec3c8c5d90bdd) (w 0x1e562d385de8f27 0x17143cbc6510c25 0x183a3cdc3cb0f33 0x1e76326860f8cce)) (q (w 0x3323cfc5a50b89 0x116418147a180ea 0x1afc1f486c488b3 0x183c31247a38d86) (w 0x197632f865c8f4b 0x6522d3c5a70b8d 0x95437945c78362 0x5523d3c6c30db6)))) (q (q (q (w 0x1eae08a87a980b6 0x6523d6c5fb05f5 0x168c2e847af84fe 0x15642ca45a3831a) (w 0x1ec605481528ba3 0x73414f47b38222 0xa7a3dac2bf05e2 0xbb23dbc2a10092)) (q (w 0x44400447b98eca 0x129426d47bb822a 0x1efe23d85948f7b 0x186a3e0c1130011) (w 0x1f1630887c38cbe 0x129429247c78836 0x1f2e0f882f48f93 0x11c02f47cd85aa))) (q (q (w 0xc0a3e7c37706e2 0x1f4624d837106b2 0xab435347d386fe 0x1c1c0a447d5855e) (w 0xefc09980908e0f 0x824122406f80de 0xcc428441338156 0x12c26f47d78656)) (q (w 0x1bd422286e88fb3 0x76c26f47db8d46 0xa400447dd839e 0x1f8618983768fbf) (w 0x1f8e0c781930511 0xa7c151807b0429 0x190e32886428fcb 0x199c31f47e78bce)))))) (q (q (q (q (q (w 0x2cc0b881528ccf 0x1fae0d981f48fd3 0x1fb62bf85f105d5 0x19042edc65f0bb5) (w 0x16ae2d5863e8fdf 0xb822abc05d0aad 0x2f4004463f844e 0x89c15047f18182)) (q (w 0x7340ca47f38442 0x1fde32b85968feb 0x1fe60c680010b96 0x159a295c52b0acd) (w 0x14a435b47fb87de 0x190632f86408ffb 0xba3ffc6670c99 0x1ff435c43338666))) (q (q (w 0x16642cb80008ffb 0x2fc05d80088b2f 0x166601483768177 0x15a2400c5290a29) (w 0x11d2401c23b0e42 0x95434948058762 0x1d2c149480784a6 0x202e11182149013)) (q (w 0xa52406c3850605 0x16a42f5480f83f2 0x17ae294857e8b53 0x196a3fdc2590ff5) (w 0x1740ab48118bc6 0x9640bb868e9027 0x205637982350f4e 0x138a40bc34306f1)))) (q (q (q (w 0x15a240cc045008e 0x13ac26d481b8c9e 0x207e1638194903b 0x208629382a70b19) (w 0x1ab2411c4eb0b11 0x1140aa482584aa 0x115422c48278092 0x1632414c42f08b3)) (q (w 0x1622415c43b0a4e 0x1522416c58f045e 0x20be2c78589045e 0xdda418c1f90521) (w 0x2a40044833870a 0x140a41bc0af106b 0xef42c74839898a 0x182632b86089077))) (q (q (w 0x1bb241ec17b02a5 0x11343bf47c18f82 0x20fe24c849d0eff 0x12e2420c387092d) (w 0xb0c2c64843897e 0x15362a68520908b 0x16242c7822f0329 0x212612c86dc908f)) (q (w 0x212e02e802702b1 0xc0a426c30f06f1 0xad434e484f889e 0x214e1db830290a3) (w 0xf7a42ac30906e1 0xfdc18147278e4e 0xc441f043f787e2 0x2166202830290af))))) (q (q (q (q (w 0x186a42dc3270605 0x63c14545db8bb6 0x15d4115854a90bb 0x1134427485f8ade) (w 0x21861f68566909f 0xdc21c1c3830f15 0x1fdc2fd478b870e 0xa222fdc2fb0002)) (q (w 0x1fde17a82f30366 0x1262431c20b0495 0xc04208849d06be 0x82c152486585fa) (w 0x21a615f82a290cf 0x12623bec77d0319 0x163a435c49b0656 0xee42c4486d854e))) (q (q (w 0x1ee63dc849090df 0x11be237830108e1 0x1eca238c1af0329 0xdc2438c47d02f2) (w 0x6ec2b948738686 0x1c7c24848758ade 0x51243cc14510ef 0x82c292487b8136)) (q (w 0x197e32f85c290fb 0x7e420d85db0471 0x76c2c445db871e 0x8e43cf814890ff) (w 0x220e15d82ea9103 0x1476112851d0a91 0xa823c7c78f05d5 0x7cc28248858232)))) (q (q (q (w 0x1e2e23d878a910f 0x1252444c4c30a11 0x22361e5888b8f4a 0x186a447c17d05e5) (w 0x15442b8461b8cbe 0x101c20083028cbf 0x7ac25f8508880f 0x98c17785691123)) (q (w 0xffe1ff88589127 0x2166112822f053d 0x51244ac71f0929 0xfac3cd489781da) (w 0xf8244cc87b0136 0x107244dc485061e 0x10c1ba489d8882 0x1dcc248489f8096))) (q (q (w 0x6e401747738836 0x16842f6860a8373 0x552305c001066e 0x1e5430a48a1820a) (w 0x8e2451c2390f2b 0xa040ca48a58f3e 0x184c38a8490914f 0x1c563cc81488c27)) (q (w 0x22540a248a98792 0x1e6e3cd81449157 0x70443348ad814a 0x67426384b6915f) (w 0x22ce16b82f29163 0x92245ac1d30385 0x223a0cdc19b04e6 0x180c17d48b78582))))))) (q (q (q (q (q (q (w 0x22e616b888e8c07 0x3a22f8c5f10b01 0x18b430a40e9805e 0x18bc2fb88828c2b) (w 0x17862fc85e09107 0x961ba802506e1 0xbda45dc2b50521 0xe1c01248bd8376)) (q (w 0x23060c182f2917f 0x2bc0ab801d01c1 0x230e0528144803b 0x14c430086230c91) (w 0x1e5c1e448c585f6 0x1e412248c78c52 0x12dc0d785749193 0x67425b48cb8996))) (q (q (w 0x80c29048cd8996 0xc4c25e48cf8a6e 0x84614b821091a3 0x1622469c4c30add) (w 0x113c21748d58a66 0x80c29148d7867e 0x1e9424648d98a6e 0x180417d448d8796)) (q (w 0x14be324852e8c03 0x187a46dc1cd0385 0x47421c461f8c5a 0x237e052823891bb) (w 0x124222ac4550b11 0x117c2c448839106 0x7c40ca48e18a72 0x1272472c50511c7)))) (q (q (q (w 0x1c8a473c49b076e 0xb04150444d889a 0x11ec42048e98206 0x23ae03b80089083) (w 0xf62476c37b0929 0x130c28148ef861e 0x914013824291e3 0x23d6138857291e7)) (q (w 0x1e0a19cc4810671 0x156443e4783890a 0x234e2a888d290fb 0x218a44dc55b1135) (w 0x121442b48638ab2 0x212e244884a90af 0x66a45fc47b117d 0x154c466419b816a))) (q (q (w 0x1c8e2408722919b 0x56247bc47b0f01 0x154446548f9890e 0x1f4623d87d09197) (w 0x23e9c2fd0fa5 0x1684000459f8b3e 0x166e2cd80008b43 0x632000c59d0001)) (q (w 0x17340c6459d8b96 0x6362e7818c8b97 0xbea2e6c5fd05f5 0x19442da42fb8bfe) (w 0x16de31685b68b6b 0x16e22dec62d0b79 0x17e42df45b98bf2 0x173e32b86308b7f))))) (q (q (q (q (w 0x17322fcc6570c09 0x192c2cd45cd8cb2 0x172e32585ca8b37 0xbea000c63d0001) (w 0x188c2cf42fb8c7a 0x17f631186008b3f 0x14722d0c5ed0b41 0x1243ec451d8766)) (q (w 0x17fe0b288988bdb 0x22ea300c30506e1 0xab4175460581e2 0x18b61b285068c47) (w 0x652318c0210195 0xb84179463d83e6 0x175e2cf85d68c97 0x19462b3879d0791))) (q (q (w 0x230a32bc1f10c79 0xecc292465981de 0xae42d147d98a42 0x22ee2f882ec9133) (w 0xe7a47dc079073d 0x8b404748fd80fe 0x54c09c813d00da 0x23fe2d08634811f)) (q (w 0x12fc177870d0ad1 0x2406283850303d6 0x48a481c2610ff1 0x7ac45d4905800a) (w 0x130c281850909ca 0x241e161858e9177 0x229a328c09d0ca1 0x186c20d427b84f6)))) (q (q (q (w 0x1bfe37f82ea914f 0x1632484c4ef0a0d 0x2741e4490b859a 0x1cc60fb8730921b) (w 0x1442328c2590ca1 0x159a487c4a10a4e 0x17dc32682eb1042 0x1652410c6170c1e)) (q (w 0x17f431d49118aba 0x23fc251463b89d2 0x244e1a1843491ff 0x10b444f80250011) (w 0x10b601780e4804b 0x170438585ef1125 0x5e43b149158b8a 0x22f60db88bc8ec7))) (q (q (w 0xbd248bc2cf0329 0x51248cc1f1057e 0x3ac461491b81d6 0x247e2938572923b) (w 0x248607784450835 0xc0a491c16d0f71 0x163c234c46908d6 0x1ebe3d782f6924b)) (q (w 0x20bc437c3b710dd 0x24a60b782ea924f 0xf7c1ec80790745 0x13a631c84e887b3) (w 0x18e619483250a05 0xcb6283832d0a09 0x1362495c2b90319 0x874298492d894a)))))) (q (q (q (q (q (w 0x148210ec5630ad2 0x67412445318a76 0x24c603c8008925f 0x24ce276833f09b1) (w 0xae42be81c705d9 0x24de3ad8490926b 0x1d9424849398afe 0x8940ca493b85d6)) (q (w 0x24fe21382a0927b 0x12424a0c2c30545 0xab449148c7918e 0x202e40582a29247) (w 0x1dbc0a24943854a 0xcac1988750928b 0x70408582a2928f 0x2dc05680089293))) (q (q (w 0x10d403e83a0815b 0x113c19f88d71297 0x126a23bc4770602 0x15542ca48d78706) (w 0x1c4e2aa8712929b 0xafc4a7c1bf0545 0x11c6113847092a3 0x254e2ac820b0485)) (q (w 0xc0a396c24d0e59 0x197a22bc45b08ae 0xbac2bf824d0a4e 0x18bc31385f70cba) (w 0x130c45d837b0926 0x22ee13882f088b7 0xad4249875b0b01 0xac0d049558896)))) (q (q (q (w 0x15ca015c4b7096a 0x15442ca495787c6 0x256e27684d892b3 0xfee1fd83f30605) (w 0xc0a4aec4c90969 0x217a4afc4090806 0x130c2a888d3077a 0xedc1af86fa90bf)) (q (w 0x252e4a5842e8df7 0xbaa4b0c2830ae9 0xabc1764963855e 0x13cc165858e92cb) (w 0x14fc163858c92cf 0x59404d888c92d3 0x25ae1358572911b 0x25b616282010541))) (q (q (w 0x25be27982db0b1d 0x133c28281b30ae9 0x14fc0ca497189d6 0x25d60e681f492e7) (w 0x224bbc4d10329 0xabc3dc42098412 0x25ee100819492f3 0x14dc4b5497d833a)) (q (w 0x232c015496b8a9e 0x2606157845a92ff 0x223c48bc2d3122d 0x260e3158494911f) (w 0xa824c2c35f0605 0x81c29149878416 0x13dc2c549898a6e 0x147c47e85209317))))) (q (q (q (q (w 0x263615f82f091fb 0xf1c20c83350c01 0x1c8a300c60f0c32 0xbe4183498f875e) (w 0x19c2d0860b0c0e 0x106420d80190072 0xf7a01cc3c9078e 0xcda033c3110e4a)) (q (w 0xc0a17cc7ad0c12 0x18341be43378a7a 0xecc391437d8b9a 0xfac48645cd877a) (w 0x15d413b897e8c13 0x89411782a08c17 0x1c9622b84348c1b 0xf241e38019060d))) (q (q (w 0xe61c780388033 0x13ac4a3886f0815 0x263e1db898e921b 0x256a4c8c30b06e1) (w 0x1f4012495b8676 0x961a18723086a 0x12424c9c18505ed 0xb543b5464f8c9e)) (q (w 0x265617f846c8ed7 0x5224cbc50f0471 0xe3c3004999814a 0x14be2fe852e8c03) (w 0xdd24cdc35910a5 0xd6c281499d868e 0xd6e1c084c30f06 0x20324cfc33b06e1)))) (q (q (q (w 0xe1442a480d8702 0x251c437830290ab 0x6cc28449a189d6 0xbf4180840a9347) (w 0xde40258154934b 0x26a62638886934f 0xe24d5c3050795 0x1244312860f0c32)) (q (w 0xbe607c82f88073 0x164c25284c30c15 0xbe61a682f88c17 0xaa324c5fd0c91) (w 0x232c2a884c31222 0x23460cf88d09197 0x26b60cf83130975 0x23ba4d7c3af0745))) (q (q (w 0x156c24283df00f2 0x1d444d49b1861e 0x8ac0ca49b380fa 0x26de30a8644936b) (w 0x20ba4dcc5270a29 0x15d227ac30109ea 0x20be2a884cb050a 0x6824aec30b12b9)) (q (w 0xd8418149bb835a 0x4ec0ec8052937b 0xe3c1e441d98272 0x27061c783c6937f) (w 0x22a24e1c5290f1d 0xf324e2c09b071e 0xa4a4e3c4190f8a 0x26c0a449c98eea)))))))) (q (q (q (q (q (q (q (w 0x126c20287869397 0x2644404405893a 0xc0c1b28502939b 0x274627b827a939f) (w 0x140a1bfc37f07fd 0xaf40ca49d38ad6 0x275e1dc854a93ab 0xd7402949d98ae2)) (q (w 0x276e078841a86bb 0x24c24eec5530ae9 0xc441ef4931804e 0x25e6220897893bf) (w 0x1b124f0c44b1105 0x129427149e384c6 0x17c62f8896493cb 0x24ea4f3c1c10549))) (q (q (w 0x168249dc3ef04c6 0xbaa079c0f301ee 0x16722d0c25d056e 0x25924f4c1ed03de) (w 0x167a4f5c2af1012 0xc0a4f6c0f501f2 0x248a4f7c46508c2 0x96c17549238886)) (q (w 0x7bc0c6425b8552 0x88c15241ed83da 0x43c15149f18546 0x8e01189ba93e7) (w 0x147a4ddc4430ee5 0x12944fac3b9075e 0x27e61d7839e93ef 0x27da4fdc2230b19)))) (q (q (q (w 0x1f421749f78aaa 0x1f141e349fd886a 0xbfc20947c5883e 0x192410e440f881e) (w 0x104e13c82f2843b 0x83c1504649859e 0x27fe1988302841f 0x280610385370a41)) (q (w 0xa7a4eac2bf13a9 0x141a501c2a300f6 0x18942484a0583aa 0x28260778146940f) (w 0x10c2219c4590865 0xdc41bc86fb0086 0xe141b84a0b868a 0x14443f7823a941b))) (q (q (w 0x15bc2ba8527049a 0x12fc0cb88028adf 0xbb2401c4b5097a 0x88c17148099012) (w 0xbba508c1d5141f 0xec44c24a138f26 0xdda4c2c439086a 0x94c50947278e4e)) (q (w 0x269e02d89a69427 0x12d425e81b10341 0x215c1d783de942b 0x22d426c43118622) (w 0x2f40a948b589c6 0xdd41928984942f 0xc3c50a4a1986f2 0x286e0fc8514942b))))) (q (q (q (q (w 0x226a50ec1f9046d 0x1c9e187884d0e4e 0x13a4c6c1f11319 0xc0a027c59b0b5a) (w 0x1f5433843398672 0xe841d884348b5b 0x1c06548dd91ba 0xec41d04a1f8006)) (q (w 0xc3618688329443 0x15c2419c4c3096d 0xac4bf81af0772 0x11841c1402b896e) (w 0x1f820d7c499093a 0x13ec2c743b980ba 0x12de266850288c3 0x13ee3a389ff0ae1))) (q (q (w 0xd64111821109c1 0x84627885890b16 0x1632270c4290b29 0x138c14b85950842) (w 0x23f42b8874709c2 0x84418183fb0662 0x14cc290851f00fe 0x162a108c54f13ea)) (q (w 0x8840ca84f30596 0x8442b988750e8e 0x14cc290851f00fe 0x2941e442118a9e) (w 0x27fe081815289c3 0x15c2511c44b0921 0xc0c26887d70366 0x138c50081bf032a)))) (q (q (q (w 0x23f4499842909f6 0x1fc4fa8595079e 0xf3e2a785210a3e 0x6fc214c4ef09b5) (w 0x21d4110819509f7 0x148403f85730e8e 0xf3e2a7851f079e 0x165228fc0a51101)) (q (w 0xe3c3b94747890a 0x27d615f819491fb 0x1522409c4891025 0x163c500c58b077a) (w 0x14843ec8740944b 0x193e32785668e83 0x12f2513c07f0871 0x89c14f44bd894a))) (q (q (w 0x13cc50089669453 0xb2c3f249678596 0x28ae1d8839e9403 0x14a2a4c83b0a91) (w 0x884514483b86d2 0x15262a485469453 0x28b622084430d4d 0x652517c3830a11)) (q (w 0x110c34d4a3185a6 0x13ac2824a338d9e 0x28de07f8a16946b 0x285e2438111142d) (w 0xa8a51cc2c90329 0x112c3774a3b8232 0x19ea516ca2d0d42 0xa8a51ec67f0a52)))))) (q (q (q (q (q (w 0x28fe08a8155008a 0x1c760aa871d0541 0x162a520c1b30fe9 0x184c4df4a438a66) (w 0x1c7651f871c8c27 0x4dc09d836700a5 0xbf417f8472826f 0x11ce51687da86cf)) (q (w 0xbda1b3c36710d5 0x116423647db8502 0xef4234835f0f0e 0xd240868434948b) (w 0x216402482a08693 0x27ca523c225045e 0xb0c17849f3859a 0x292e275882c9493))) (q (q (w 0x29162c58a450b1d 0x162a526c4c30a09 0x4c40c24a4f89d6 0x294e22086b094a3) (w 0x295619883270e25 0x163a328c3ed0ca1 0xd0c1ba4a578876 0x296e3c3884094b3)) (q (w 0x297636983ed0d0d 0x1a3a52fc27113b9 0x1bca530c3e907da 0x2986530869307d6) (w 0x1b9437183ef0d15 0x1dc10b4a6394c2 0x20ea03bc2490486 0x4ec0a0858f007a)))) (q (q (q (w 0xbf42038768842f 0x26fc4db85168ed3 0x1cdc336483b871e 0x26de1fb849c8e6f) (w 0x4ec0a0803d00a5 0xbf4180840c807b 0x106020835c8277 0x25720a0c47f0735)) (q (w 0x1214426435d8aa2 0x1cde39b86728737 0xee2324c17d0c91 0x154c46c43b98912) (w 0x236624288ee909b 0x11523b1c4870ec5 0x120c45044558a72 0x215624288549143))) (q (q (w 0x12da477c4810b29 0x121418844b7870a 0x23d62a988f48623 0x269a033c48500cd) (w 0x64c4b3495d8912 0x1f4e18087d292cf 0x2232012c4810049 0x182c4ac488d87d6)) (q (w 0x1c9e24287268c17 0x28624bfc55112fd 0x156c46c49a78902 0x21ce240887291b3) (w 0x1f4a226c47b0899 0x156c50a47d388f6 0x24ee0b7893a942b 0x1532505c4811415))))) (q (q (q (q (w 0x3fc09b454d8fb2 0x21e00382cf010e 0x286622180f111f9 0x269a482c0031209) (w 0x1f8c1784a658686 0xc1419a87c494cf 0x11f441e47c586ea 0x126c429849c907b)) (q (w 0x110c33b485390ca 0x29a6241859490cb 0x70a535c37b0049 0x29b626d84d9009a) (w 0x1ef4496804d11b5 0x22ce0b988b2809b 0x912186c05d0619 0x236e2a98571044a))) (q (q (w 0x1b8a537c2b50bd5 0x1bc4538c6e9137e 0x24843bd857e94e7 0x29d608380088ef7) (w 0x241a53bc0750541 0x15244c54a7989d6 0x11941fb4a7b89ee 0x29fe1d9854a94fb)) (q (w 0x280c151804b0241 0x2a0604d89be8097 0x289e08d8a270541 0x148a541c4810871) (w 0xb244bd4a858ab2 0xa7a543c2a50546 0x41c14e4a898416 0x9c122429d8582)))) (q (q (q (w 0x259a545c20b12a6 0xafe15f81bf1512 0x210a546c3ed137d 0x109c0254843860a) (w 0x2a3e0c282f2884f 0x2a4610582010a95 0x1574122897d0491 0x16ae2d585ea92fb)) (q (w 0x2a4e248875b0bd5 0x132c32f89d70ae9 0x8e2140c2810aa2 0xac42d4a9583f2) (w 0x22015c4c312fe 0x21fc2c6485b9362 0x25fe0f982f090ff 0x7c44bf8973149d))) (q (q (w 0x26c63b5897385e2 0x221a54bc6430b89 0x133c2a885710b0a 0x15c22c2c9b112e6) (w 0x1612443c54f0a66 0xb0c14f497393a2 0x9ee13d85849363 0x123a4e8c2c30b15)) (q (w 0x2741f589bf0f4a 0x14142b6898a891f 0x9ec16a81f10b0a 0x264345427b92e6) (w 0x5ac334456d814a 0x262e077869a92e7 0x1a1c355809b0d95 0x1a1404d86be9533))))))) (q (q (q (q (q (q (w 0x59433c456d8ada 0xca419881408d7f 0xc9419581408653 0xc96052823a8283) (w 0x2254dc02102a5 0x9c1178a4714ee 0x164c1158243048a 0xe3c50d4a77844a)) (q (w 0x124429389569437 0x11143bd49578afe 0x82c542477b8576 0x1efe2aa87be950b) (w 0x21723acc1790eb1 0x272420e485d8326 0x27262408a58883b 0x296623e817b02a9))) (q (q (w 0x24a254ec4470bf9 0xadc44c492984c6 0x1c7638e81529133 0x2a7e22484470c05) (w 0x1c7254ec4491539 0x244a550c10302ea 0x3fc3d84913821e 0x2a8e05a80e28f63)) (q (w 0x18ea552c34506e9 0xe9c1a6831d038e 0x106c24984910b02 0x178c30f862b0cb6) (w 0x27ac149841d0bd2 0x59c157844101f6 0x10761a188be874f 0x13a232fc4c30cbd)))) (q (q (q (w 0xcec26f44e98b96 0xcfc26f45cb89da 0x5e424e433f89da 0xe7a45fc489070e) (w 0x6324f5c5250fb2 0xc742fd4aa7953a 0xc41d680610026 0x1244249857f06a6)) (q (w 0x4ac0948147028a 0x16f42d3862b0cb6 0x112c14885e90bc6 0x28d2009c2b501da) (w 0xcb42344031898e 0x141a030c4f70b1e 0xcb422c41298706 0xd4e22189da863b))) (q (q (w 0x16322dec95f0ae9 0x9e44604aa98a66 0x18bc2d488309183 0x1c4c4ad802a9557) (w 0xd94181402b894a 0xaa3ebc5070fae 0x66411b402b8aa2 0x7c4484419984ae)) (q (w 0x95e23d875c846f 0xffa3aec4410afd 0xffe24d849d08ca 0x16762ce85cf0945) (w 0x842484c53d1019 0x12a41b94211894a 0x141a022c1c3008a 0x15b43574aad89d6))))) (q (q (q (q (w 0x1f5e1db87d6955f 0x1422558c3e3092d 0x1d041224ab3870e 0x1244d347418ab2) (w 0x233a271c4e31032 0x75c26f48198aa6 0x1cc414848cf839a 0x17bc2e085e30e02)) (q (w 0x162a398c0fb05da 0x23ea55ac22b044e 0x148c12284210762 0x2912210c2030a76) (w 0x14c247dc507065a 0x80e2ae84a50406 0x2772298c55d1161 0x22c613b84c90812))) (q (q (w 0x2ade11182270485 0x13a16fc08905bd 0x25c1aa80330396 0x4ac1498581012a) (w 0x16fc2d4865d112e 0xad431786270b92 0x95434c403381da 0x25e1c78800809f)) (q (w 0x1bb2095c5d703fd 0x3920e5c6f90882 0xe3c28a401f803e 0x16fe130892a86ab) (w 0x159c17585790921 0x1c2c2f786250baf 0x175a313c5c50b82 0x176431585ef0c9a)))) (q (q (q (w 0x11cc44145d78bbe 0x56c0b884830cd6 0x14b40ff48838cfe 0xa9c2ea89c30f1e) (w 0x7dc03482a10002 0x8e40758035002a 0x2944cc88c3064a 0x189c2eb88830cda)) (q (w 0x56c146866f04aa 0x61f486730cfe 0x19ec10584a513d5 0xf0c33b84410072) (w 0x56c240852d8b26 0x42eac5930266 0x175e33f867d07d2 0x4fa000c0010cf9))) (q (q (w 0x189e1648a8703a2 0x189c083810f0a59 0x6541f48883030e 0x9a433f867d0ce6) (w 0x93406c800104e6 0xb8a3c7c15b0bae 0x220e15082a5039e 0x3f62cd85bb01f9)) (q (w 0x7b42fe83510b01 0x1fcc44141ed849e 0x16ee3c786788b37 0x19bc3dc81e31331) (w 0x1e3e2c9857307c6 0xf8c2ba84cf0329 0x15fc331862b0922 0x1e3e2c9878f0a4e)))))) (q (q (q (q (q (w 0x1104495c4810ced 0x164c4ab4a878f1e 0x170431285c30cba 0x15f40e38aa692af) (w 0xf2c18c852f038f 0x2942238449092a 0x15cc29381c68a5f 0x14bc553c3e307ce)) (q (w 0x69c4ab866f049e 0x1e5c2f7862505da 0x170c2e285c10cba 0x14be2b08593150e) (w 0x8f42fc801b060d 0xc640e3850f0f5a 0x112424a84e10796 0x93c55380a5088e))) (q (q (w 0x1894176866f034e 0x19742d287970bde 0x170c2e285c112ae 0x6e2c9852f150e) (w 0xd400a806901f9 0x266446183250472 0x1e3c220866f014a 0xbac2f785c10bb2)) (q (w 0x1a4095401b8036 0xb14164801a80d3 0x49c14682a1054e 0x100c1d084368257) (w 0x4fc37585730082 0x2241038225040a 0x69e2c98193058a 0xa3400d82c9129d)))) (q (q (q (w 0xdca00dc15b024e 0x15430781c79356 0xc1e17687550bde 0x19ba223c1eb0a0d) (w 0x111c1838449814a 0x14c1f1836906c6 0x4fc2b98041007e 0xb1404482250546)) (q (w 0x4ac2c9801b0326 0x281a00dc15b0b76 0x266441785c107c6 0x183c1b181c6860f) (w 0x1894020803f00a6 0xf8c06d8491027e 0x11041838055105e 0x16ec0ad81951256))) (q (q (w 0x19da0e3c0a50546 0x189424884478882 0x1452297c9990b82 0x15e40d380fd0726) (w 0x230c24880350882 0x183c2e486410c4a 0xc141e586170c22 0x2c297805506e6)) (q (w 0xd8c1d08009086e 0xfc02983e30806 0x81409f85730082 0x71c0448207044a) (w 0x164c0ad828d0786 0xa8c0fb81270b76 0x4ac0df80a5054e 0xa9c151815b0b76))))) (q (q (q (q (w 0x19da005c66f0036 0x20bc0ca401b821e 0x110424883e30083 0x189414f81bf0036) (w 0x6e07588c30b82 0x180c24983510af5 0x4ae1f383e5153e 0xd341f383e50ef9)) (q (w 0x110444e84910926 0x78417682b90cee 0x8f411c81a5049e 0x1f0c087801b03ee) (w 0x18942f785a50b86 0x3ac46185c50b82 0xb43bc401b814a 0x14bc220830500aa))) (q (q (w 0x35c06e84910796 0x8f42b9819707c6 0x164c14681f7044a 0x1e5c2d280a5021e) (w 0x230c2e086250b8a 0x18ea06ec15b01d6 0x15ec1a683e707ca 0x110444e84910926)) (q (w 0x69629389350cee 0x4b408780dd0466 0x170c32e87c3025e 0x230c2e086250bde) (w 0x56c00d815b01d6 0x16ec005866f025e 0x230a005c1710cda 0x19bc00dc0a5114a)))) (q (q (q (w 0x69e07581f701bb 0xbba0e3c1bf0329 0xa7a119c32503c2 0x56c09781a7038e) (w 0x4fc0e88194825f 0x19b40978a390546 0x93413e828501b2 0x19fc0b885bb0016)) (q (w 0xf8c00f82488017 0x4cc00485d5016a 0x42c096859304ee 0x6c4313897a803f) (w 0x15c406b80db0492 0x3662c982770ae6 0x164c0cd86270329 0xa8c01f813e81b7))) (q (q (w 0x42e267897a807f 0x36c004803f0592 0x2a444eb808b13ba 0x4cc105820101b2) (w 0x277201fc59304ee 0xb1416480d70b8e 0xfc15082450486 0x164c2dd8277003e)) (q (w 0x1e3a005c67f0016 0x168c095401f92ae 0x170c32e89570572 0x12441f185730a4e) (w 0xfe2c985c10c4a 0x15fc09582511131 0x1784315865b0472 0x145432386450cce))))))))) (q (q (q (q (q (q (q (q (w 0x36e244818681b3 0x4ae18184d10ae9 0x2932005c00b01b5 0x266206dc1db03aa) (w 0x190c4dc412d90ee 0x106c1f1861d0ae6 0x164c077838f0ee6 0x19e40058672825f)) (q (w 0x69e10386568017 0x8540e3c2250cbd 0x1ec14c82f1034e 0x3bc335407b8506) (w 0xa9c4ab81451256 0x18f20d3c2830546 0xa0c14b82f1039a 0x74422481a683a3))) (q (q (w 0xa040ca41a7840e 0xa5e43482a3057a 0xa0c14b81c703a1 0x19ba03dc07b034e) (w 0x1ec33f41a79186 0x56c0be848108e6 0x19aa03dc1770cda 0xfa433e41c78cb2)) (q (w 0x189414bc49103a3 0x24ac0e382998b82 0x12421a6c66f08e6 0x56c1a6435187d2) (w 0x19b4240807b02fa 0x130c4b0407b82ee 0x1704312849107c6 0x19bc2c9892b038e)))) (q (q (q (w 0x56c0be848108e6 0x1bda1a6c1770cda 0x24841c5838f0f92 0x12441f486f90d4a) (w 0x170c2e087c30c4a 0x11cc337892b038e 0x56c1c9c4810b26 0x5f403d834d0cda)) (q (w 0x4bc33d407b82ee 0x7dc10586770cd6 0x4be137817d02b6 0x6c40048a470329) (w 0x35c05a896111ea 0x4cc12282430f6a 0x11cc097859304de 0x2c240807b02fa))) (q (q (w 0xfa407788fc825f 0x19f433586770cf6 0x11261c78920869b 0x120410584730699) (w 0x3bc14c814489a3 0xa661f486a50dda 0x3ac1a688af0011 0x124431785c9028a)) (q (w 0x164c12280930532 0x21e214cc4d108e6 0x120414c451581de 0x4bc2688245016a) (w 0x9bc099817d02b6 0x19b4005807b0b26 0x2e33c800b02ee 0x230c495805913d9))))) (q (q (q (q (w 0xae415b818d007e 0x65400f81a3060e 0x7e33781bf040e 0xe3c1f1891f01b1) (w 0x19ec49585930c26 0x19bc05281f7003e 0x56c339867f0876 0x61c09a81310546)) (q (w 0x633680010016 0x7e0b8848308dd 0x1ee09a81310541 0x7c00080b5830e) (w 0x74c28340018016 0xbbc1bd81eb032a 0x176431585ef0926 0x7dc05282390bbe))) (q (q (w 0x4d409882a30cde 0x10ec0ad81870ce6 0x9f4126800b003e 0x11ba06cc001050a) (w 0x36403d88830846 0x366000800b04fa 0x8e42ef862b052d 0x10ec0ad866f014a)) (q (w 0x3640fb824d0016 0x108c2cd40d98002 0x19b2097c07b08de 0x7c000812f01b2) (w 0xef454840018016 0x6c40df897a81b3 0x15cc2b880d70492 0x406c859304ee)))) (q (q (q (w 0x2c09881350546 0x124451e872a81b3 0x10ec0ad867d07d2 0x82c2eb824d0016) (w 0x7c0c3800101b2 0x2c00f80b50016 0x5f4240846e8003 0x633c800b0002)) (q (w 0x15c41db83310819 0x1104309400b8ae6 0x201c4f18684803f 0x201c4248688816b) (w 0x15b404e868281b3 0xfac334412f8786 0xbbc0f181488347 0x124431785f70b92))) (q (q (w 0xae261802a8363 0x85214bc59311e5 0x41c09889691552 0x6fc0204299859a) (w 0x14fc13e85728083 0xa640c3427d8b26 0x10214cc0010912 0x13c4029404184fa)) (q (w 0x74c0038083027e 0xc1e554858f042a 0x10616680410545 0x25a2183c469060d) (w 0x104204830708d2 0x221a020c2cd0546 0x1040c343078996 0x10624482990002)))))) (q (q (q (q (q (w 0x21da14cc4890cd9 0x4aa204c6590886 0x13c44af82850b26 0x16340e9853d032a) (w 0x1ec14f89690b1e 0x12240208187059a 0x12dc49240418002 0x42c095c2cd09ee)) (q (w 0x25f2085c27713ba 0x9dc08580d70256 0x22085c0410002 0xa1614b812b8f6e) (w 0x4cc00082cd0216 0x106020859304ee 0x6fc279804b09bd 0x61a025c4890902))) (q (q (w 0x121433a84890082 0x42e24286748083 0x13ac496836b1201 0x108e33e83e904aa) (w 0xfa430984eb14ad 0x108c278c67d0cf6 0x56c33782cd014a 0x20ac24844f38ce6)) (q (w 0x13cc336452f8ace 0x1224020892b0002 0x15861f4840889e7 0x13ce24484f3030d) (w 0x15fe16684eb1449 0x61a2cdc3051381 0x13cc10582010afe 0x10600080410912)))) (q (q (q (w 0x13ce16684eb0b1d 0x110c28a407b80f6 0x149c21d864e8a2b 0x61a2bfc58b0b1e) (w 0x4244804100f6 0x10624286750cf2 0xbac33e82550cdd 0x10da2ddc2a700f7)) (q (w 0xa842c7851d09aa 0x1174166810f0b1a 0x10ec436410f93e6 0x111e223867e886f) (w 0x294c35c451d8926 0x82c25287408b8f 0x19c41d3867e8bab 0x19ba2ebc92b03ce))) (q (q (w 0x1cca096c3e3025a 0x111c33880fb114e 0x175c015867b071e 0x19e42fcc4810cee) (w 0x203a313c04102b6 0x8442e1867b0bca 0x294338870101f6 0x234a108c66f03ce)) (q (w 0x4b62998211025a 0x14cc096843b1045 0x8f40f28294825b 0x1a1605281f90c77) (w 0x1694096867b0cde 0x1ccc2e185c50bca 0x24ac108867101f6 0x56c33c812d8cea))))) (q (q (q (q (w 0x19b402086750c4e 0x260437742118912 0xaec22d46278d9a 0xbb2375c6d50d36) (w 0x17942f7829303be 0x19fa149c5c30b82 0x3ec149872b855e 0x19bc05286770e02)) (q (w 0x120433a86710532 0x108e21186f68e83 0x1a1421182550465 0x16942e185e501f6) (w 0x1cbc2e085ef0b8a 0x122433684810cee 0x19c433c82338cde 0x19d4108815b0e82))) (q (q (w 0x158434d42118082 0x78c0a344238da6 0x84433946858526 0x1d5602086708423) (w 0x12423bcc95b12bd 0x1704312877d888e 0x152c28d87788f1f 0x35c201824511b6)) (q (w 0x9dc26189dd0ae2 0x2424281454b8b26 0x1de6275865f0986 0x152e10882770a96) (w 0x1a123dac293028d 0x1f54313873101f6 0x141a313c59308e6 0x24b4026868586d6)))) (q (q (q (w 0x9cc03b404d89d6 0x292c4b78195033a 0x1b4401c843b1466 0x6dc0fa4731809a) (w 0x19fc1d386768f93 0x1cd433b43a783be 0x1cac17685ef0b82 0x56c1d3c5d7074e)) (q (w 0x90c2558a348baf 0x64c1128a6d03ea 0x164c2c585490322 0x1cae0ce80768957) (w 0x12ac16d82d9032a 0xb6c53d44ab8b26 0x12ac1398269032a 0x12aa134c4eb009a))) (q (q (w 0x1c62255c4eb009a 0x13ac1f4890106f6 0xbbc2fa862b0cfa 0x61a255c4ab049a) (w 0x175c0a1821104d2 0x1042a584810eaa 0x8461f489228083 0x19e2134c43b0071)) (q (w 0x19da020c2990082 0x84633e866b0422 0x10624280410ce5 0x1de432f81a50cfd) (w 0x17bc3128325049a 0x17043e1865d0b4a 0x59c46185c30b8a 0xac10a41a58902))))))) (q (q (q (q (q (q (w 0x6fc09b80890106 0x20e4a482a10546 0xb3433f844708b5 0x4de0758083054e) (w 0x19bc0f48675034a 0xfa0d2c48102ce 0x130c2ba403f8882 0x26fc1f1856e842b)) (q (w 0x19ec2508197071e 0xc4c01584b50976 0x252404181070012 0x19d433780a50986) (w 0x1e5c4958593054e 0x59c0d281470b8a 0x93c01f867e8107 0x93433a866f0ef2))) (q (q (w 0x20c17682eb03de 0x59c0a385c10bde 0x59c09b81a51256 0xf8c296403f8902) (w 0x1de4261867f0aea 0x20e24085930cea 0x164c1058a8b0255 0x9dc09980828257)) (q (w 0x1042c9803f0107 0x13cc223403f82ce 0xfa412a81b10876 0x19d4337867d014a) (w 0x19ea09bc48102ce 0x14b401c80ab0baa 0xfa433b867f088e 0x4ac33d41a58cfa)))) (q (q (q (w 0x10ec12680390266 0xb34275858f0afe 0x19dc33e83e9034a 0x59c2c981370cea) (w 0x19ea01fc03f0902 0x1f0c20d838f0c16 0x110c20485c307c6 0x19bc33581c701de)) (q (w 0x120401f81670cee 0x1584335412b8cea 0x19dc33786750cfa 0xfc0b384810256) (w 0x20e2c980828257 0x78c1a6872d05dd 0x19ac22181670b26 0x17dc2e48a090cee))) (q (q (w 0x124428a862f0126 0x110c041867d07d2 0x120433a86770cd6 0xfe01f812b02ce) (w 0x20e17787910649 0x27b40a2412b82ce 0x18bc15c85c9031a 0x12443dc826104ba)) (q (w 0x4de0b384410362 0x27a43dc85bf05dd 0x3d405185970b3e 0x16840a3814901f2) (w 0x124431785f70b92 0x177207ac1670882 0x4820c6c5c503c2 0x17e20d2c003000a))))) (q (q (q (q (w 0x1409241b182ce 0x6c433a41258006 0x3ec33841b1807e 0x7be07d86ba838f) (w 0x6c401f81670259 0xc0c2668574825b 0x4e20d8c59312be 0x3a209ec13d05be)) (q (w 0x257c0d882ff0116 0xe0427c88f081d3 0x9dc0c780e904bb 0x277216fc481024a) (w 0x9dc4af80e9099e 0x90c28d807688b7 0x7d40d68191119a 0xe042c9865f1112))) (q (q (w 0x9dc09282df08b6 0xfc02081430902 0x22c5514125825a 0x9dc4af81b101d2) (w 0x9760c7825d01d3 0x164c22d819b01d1 0x141c3e4850281d3 0xd941b4813c8337)) (q (w 0x97407483810336 0x4b401f8041024a 0x14f4458830281d3 0x164c13b895f0ae6) (w 0xb6c2358460824b 0x25dc19b4125824a 0x257c13e89dd0ae6 0x1caa09ec59304ee)))) (q (q (q (w 0x164c0ca819b860e 0xb6410b425d84ee 0x4f4235825d0112 0xfc02080e9024a) (w 0x59c3754041825a 0x12040b38627145a 0x9dc3bc408984ee 0xfc020812d0112)) (q (w 0x2260b387408083 0x22433a82330ce1 0xae4481408982ce 0x1ee42d082ef013e) (w 0x15c0f185f7026e 0x124407a862f00b2 0x1b34369844107d2 0x1ed202bc1670daa))) (q (q (w 0xe9c02b405982ce 0x1cc202bc48102ce 0x164c36686d307d2 0x59c255409f8902) (w 0xdf2074c4810422 0x12441d48319087e 0x1e5c31283c90796 0x1c0445585c50b82)) (q (w 0x27a07ac0fb07d2 0x104044805701d2 0x3a60b3803f0cea 0x189433e83e90a5d) (w 0x170415382e70e16 0x3ec39a80590b8a 0x27c07481e31256 0x22433a816700ae)))))) (q (q (q (q (q (w 0xfe242803f0082 0x19e2020c4c70a11 0x9cc497403f807e 0x91405589ea80af) (w 0x122435840598b26 0xfc33640898902 0x27e0b6866a807f 0x2ae12a83e90ad1)) (q (w 0x3a61db83bf01c1 0xfa092c34b09d1 0x13c352403f8912 0x4b627688f0809f) (w 0x4de0fc838f0a2d 0x1a7201fc03f0ce5 0x2034096413d8886 0x2774201895f0423))) (q (q (w 0x141210bc2770986 0x164c02b423383b6 0x97634287dc80af 0xbd2139c8e305e9) (w 0x58433542778cae 0x88c117852084fb 0x9f433642b98b26 0xb04324827684fb)) (q (w 0xb7e31e87ae84ef 0x22da183c2bd0825 0x3540de43378eae 0x15e0ce8057098e) (w 0x35629d84210b19 0x19d20dec161112d 0x24f42c5434b8002 0xe4c14c436989d6)))) (q (q (q (w 0x19240be827286fb 0xcec02285ca84e7 0x29b40ca864908da 0x2034556875103e2) (w 0x1dac2c7858b077a 0x28c2022c48109d6 0x13bc12e43a78c92 0x197c1be425d83e2)) (q (w 0x18fc170822f0446 0x19d424483a704fa 0xfc12e8045090a 0x9cc01f437d8cf2) (w 0x4b40d8427386fa 0x197c0ca8541101a 0x17942d2863a825b 0x3ec39785c30b8a))) (q (q (w 0x7dc052892b0846 0xa6409683930cde 0x1224178827d03e2 0xdf413984850cea) (w 0x1022096c03f008a 0x84c1c941b182c2 0x141c0ad836b125a 0x1d5c0f884ef05ea)) (q (w 0x4b414182790cda 0x11424286750912 0x19e4139837d007e 0x84e0be8276825b) (w 0x11b407282fd005d 0x150c11881a50f42 0x162c3ab81950542 0x13ac486804b06d2))))) (q (q (q (q (w 0x1224240848514f2 0xfc109827b0586 0x24640ca402f825a 0x1214025c34b060e) (w 0xbe01f812d005e 0xbc096c1f30061 0xd2c1704213807e 0xbdc178817d0463)) (q (w 0x9fc0c7819103e6 0x84c01f802f090a 0x5f400082e0805f 0x352000c2f705e2) (w 0x1edc09040d58b26 0x1141b481330542 0xbc40f884890b26 0x9bc24088b90ed6))) (q (q (w 0xbda022c03f005e 0xbc13781f300ae 0x223a022c03f008a 0x7dc02c405784de) (w 0xd343388013094a 0x9f433a866b0cfe 0x9bc10b804b0027 0x122402b84730532)) (q (w 0x11401f8485005e 0x5f43b3404b8902 0x254c325405784de 0x15c412489d701ae) (w 0x164c0db81ad14be 0x1660c7819104de 0x16445d823105ed 0x1660c7819104de)))) (q (q (q (w 0x6b412184d10025 0x64413785930002 0xa6413e8473031e 0x1214240848900b2) (w 0x121402580570cea 0x6022803f005e 0x19e2009c1f105e1 0x59434440018002)) (q (w 0x6cc03b402f82ce 0x654026819d0062 0x163c4b78a4b059a 0xe1441c403f8b26) (w 0x1a74275803f08d2 0xbc04d83eb0a2a 0x1b6435686890dae 0x1214240848b0002))) (q (q (w 0xfe0b28668805f 0x1a92022c5930335 0x1a02025c6ed0a2a 0x1a5a02bc16502c2) (w 0x15e02b868302d6 0x29ea02cc12d0ed5 0x9b40ca82bf009a 0x402c8a8f04ce)) (q (w 0x9c42c2404d8916 0x13c2026c04d01af 0x48633b80d50136 0x1a3434882691495) (w 0x122c0008a630242 0x7c40ca867501aa 0x35616b82f103e6 0xb5c0ca81f100c1)))))))) (q (q (q (q (q (q (q (w 0x120406a826704da 0x35c336804d090a 0xbd4133865680c3 0xb5c030815b05e6) (w 0x264a017c02f009a 0xfbc369404d83e6 0x356432866a80c3 0xba06bc9730cd5)) (q (w 0x74c496402f8912 0x10543be412193ca 0x59e24286ca8267 0x5ae07d887b0cd1) (w 0x12541bd82370329 0x19c20cdc5c10c4a 0xa640cd816b82d6 0x84e24580010216))) (q (q (w 0x4109848514c5 0x84e13882670916 0x1a2c37380330d3d 0x4242829902ce) (w 0xce20a848b08e6 0x24aa030c0610d0d 0x121437041678426 0x26c0de42138902)) (q (w 0x120434686cd0d42 0x84c31785c90112 0x1a92109c48b0002 0xfc33642178896) (w 0x122c0008167007f 0x19d40b5866c82cf 0x18bc2e484850463 0x4ca11bc48b0002)))) (q (q (q (w 0x8dc24286750346 0x56c495848b0002 0x111a099c16705e6 0x25fa0b3c4910902) (w 0x4ce099823784da 0x25ec4b681070509 0x9a617881f1032a 0x9be34a83eb0dcd)) (q (w 0x4cc17982690309 0x1be2134c48b0002 0x66c48d4217842e 0x65404d81bf0546) (w 0x19dc22086950dce 0x121414c8a630922 0x9a413382710902 0x66e099848b0002))) (q (q (w 0x41c12282970191 0x238c2c9896d0402 0x12142458001030a 0x28f2083c2f305e2) (w 0x218429680eb041e 0x19a433a867d10f6 0xa642458a630cfe 0x9341388481090a)) (q (w 0x18a42e4870b020e 0x122c000819b0c5e 0x401f82370266 0x44c941078916) (w 0x41c0ea82d30916 0x3d434d4133832a 0x124410980330a2a 0x197c14c8a630096))))) (q (q (q (q (w 0x8bc23982450126 0x42c982cf0446 0x120424281070916 0xce08389d50266) (w 0x27d448b825d0c7d 0xce083803304ce 0x4019891700ad 0x19d2019c1070916)) (q (w 0x11044ab404b82d6 0x1704312816704de 0x122c000892b0462 0x1e3c0254057890a) (w 0x15c14c8a631256 0x41608481090a 0x9b408382a70916 0x9b4026404b8066))) (q (q (w 0xcc24580010096 0x12242458001007e 0x12e55b80768067 0xbe01780330ce5) (w 0x23ba019c3431169 0x13ac536404d8aba 0x1de3cc870080af 0x110401c40f5937e)) (q (w 0xb940178910820f 0x1b5407d86ee805f 0x5140e386768267 0x23641d983d882cf) (w 0xc3c1ef416b861e 0x4e16a80128337 0x2a4a0e3ca330d99 0x74433a420f856a)))) (q (q (q (w 0x84e08087a883a3 0x19d2118c8270385 0x103211bc66907d6 0x8cc17a425d8992) (w 0xb4c3e5423383e2 0x9a602d815884cf 0x4ba136c4890619 0x156c393412f846a)) (q (w 0x9ce240881684e3 0x21a13bc47d0eb1 0x64414040878326 0xa160c98a7a8503) (w 0x5aa022c2750089 0x109c151416b890a 0xb3e0b988a0857f 0x21a169c54f1311))) (q (q (w 0x644022408782e6 0x5ae2ad816a808b 0x27820b0c1610a29 0xd7c285416d82da) (w 0x3c44dd42e186ca 0xbe0178678860f 0x1a9a05fc0bf1025 0x101c24e430d81e2)) (q (w 0x19a40ae866a8697 0x126420088d682bb 0x1b2c1f486ce869b 0xda613e867886cb) (w 0xdf637a83e90dcd 0xa421c9c4410921 0xad615a83a781da 0x19b21ecc44514dd)))))) (q (q (q (q (q (w 0x10ec391415d82ba 0xd9436944018716 0x102622186ec8807 0x27f2206c4411275) (w 0x24dc3ae44138686 0x110c30944218882 0xce618483388847 0x10d41c5843b118d)) (q (w 0x4f436c44278872 0x38c19980de827b 0x17bc1bd889281bf 0x17142e088ab0e16) (w 0x20740e782848667 0x73c02b445b80ae 0x161c18e44ab903a 0x12d603f88c8863b))) (q (q (w 0xdc2264c22513f5 0x5bc33444d1901a 0x27e04f867289d3 0x13c61a1898510e5) (w 0x215a279c31304e5 0xc4600283110746 0xdda1d1c11704d1 0x47446e44f9808e)) (q (w 0x16c4ce4509800e 0x14561ca83828a17 0x142228dc7e71061 0x9543394509868a) (w 0xfde19d83f68a43 0x2aba296c3130011 0x1c8454a412f825e 0x5a60b4866a8a5f)))) (q (q (q (w 0x1fb22a0c0af1025 0x12622a5c2bb0a52 0x17447c456193de 0x5a4334457f8182) (w 0x36606c86bc82d3 0x19aa186c30d0ddd 0x3ec20d415f82be 0x24ea2c2c7010c36)) (q (w 0x1afc3594587855e 0x19e22cfc03f0d1e 0xd7c31644e989d2 0x8c21afc359119e) (w 0x13ac19645a1839e 0x172e17e89948b7f 0xbba2eac4e90ce5 0x5a433945d7816a))) (q (q (w 0x29d22eec3f902d3 0x17e654489870092 0x19a2305c4870fd1 0x57c33646278132) (w 0xf64408860482bf 0xa4440885ea87b3 0x15b409786a88bd7 0x18b63cc83cc825f)) (q (w 0x276a31ec84f1081 0x1c044c5463f8eea 0x8ac53f464b828a 0x168a115c8d3042a) (w 0x3144ef425f84be 0x3b40a340c5890a 0xc00380c881db 0xea403585fa8caf))))) (q (q (q (q (w 0xeac03185fa80d7 0xeae27b8a048753 0x222232ec53d11a5 0x2932341c8f103ae) (w 0x12140cd468589de 0x34403181448337 0x1bc0704063812a 0x4544f340958932)) (q (w 0xd861b084de822b 0x21ea035c01700d5 0x54a345c3ed122a 0xc9c43946bf82ee) (w 0x5d44ff46cb8656 0x1c664df86d88dd7 0x2182393c38b1509 0x1cae54685290f3a))) (q (q (w 0x11c2393c5270e4d 0x219c4c38245039e 0x9162ac820b10c6 0x107a238c52910c1) (w 0x146c50d472d871e 0x107e30d841e8a37 0x230a398ca290fc9 0x107c32c47358eee)) (q (w 0x27435e465981de 0x2d406c47418d12 0x13d623184f481b3 0x1e1a3aac09101c1) (w 0x160e24b85831072 0x1cca3acc55112e1 0x6523aec0fb083e 0x1d6429f880d0d06)))) (q (q (q (w 0x106a32ec8d30cba 0x16c5524759871e 0x1b3c31186a28eeb 0x13ac52247798db6) (w 0x2640b18a128efb 0xfb404d83c88f1f 0x1c240b1887a8f53 0x58c2fb85c905d6)) (q (w 0x1ebe21d841a8e13 0xd323dac3431505 0x22da3dbc76913de 0xefc04847b984fe) (w 0xbfc19587548123 0x1d5623e8aa08657 0xe7a3e4c1830001 0x14943ec807d0856))) (q (q (w 0xae610382b90542 0x1cc2215c1790f09 0x14960e681d71486 0x1cc616388590b15) (w 0x1e1c22f84c5145d 0x5fe0bf87b688bf 0x140c0f584bf0e1d 0x275c10a470f8a0e)) (q (w 0x120448947858cbe 0x8c1bb47b788ae 0x150c4e840238972 0x1f2e2758ab48a87) (w 0xec4212807d073d 0x1f9e240894c873f 0x1fa62f7864d1125 0x203e17a8a4105e5))))))) (q (q (q (q (q (q (w 0x26fa408c3eb0929 0x1e961f584950f4a 0x1fe23ebc7d70935 0x6a400681c5043e) (w 0x34c177806301a2 0x27720d4c2eb0292 0x95436441c593b2 0x154410a421f8da6)) (q (w 0x4540e0880a842b 0x1fe63bb82b4822b 0xf2c3cac7951529 0x205e4d0865c9017) (w 0x209e54a879112c5 0x1a1c368809d0f49 0x208a368c6cd0d9e 0xe1440684590b9a))) (q (q (w 0x138e1a184e28b9b 0x20ae55681b70ea1 0x66a424c3430df9 0x5d4435419b8ab6) (w 0x22cc3f9880e90af 0x40c16682a302e6 0xbcc110880e90b3 0x218e003805e8443)) (q (w 0x652432c1eb0061 0x18b44cc48679056 0x201421c486b814a 0x154c0e24805886a) (w 0x51438f8392838b 0x12ea436c6af0dce 0xa412085530986 0xdfc20242098412)))) (q (q (q (w 0x1c6436b424191ee 0x118c1658460880b 0xd861ab836088c3 0x137c1a089a10429) (w 0x8fc10481c109d6 0x154c100820b0f0a 0x171c35941c1847e 0x1b844e5868c8403)) (q (w 0x82624084850112 0x8fe1c784410b09 0xf2a1a0c3e91445 0x134238cc3eb013a) (w 0xc044ad833b095e 0x132409882be8f0b 0x4c616189b11282 0xafe1bc835706ed))) (q (q (w 0xba1abc7f9112d 0x922017c91108f6 0x64c50041c18382 0x1fe638580aa8993) (w 0x90a43bc3e90929 0x5620e0c5530382 0xe54219424380ba 0x10ec248443385fe)) (q (w 0x57e0af867290f3 0xe8a062c55f0189 0x122413443a38902 0x1dd6240877484d3) (w 0x215a0b8c1710f61 0x122412147b188fa 0x142624085088487 0xae2115c5510455))))) (q (q (q (q (w 0x11e44db42b98b26 0xcae197832a90af 0x1f3a292c1d50a49 0x1c08a47cf8006) (w 0x7b617381ec822b 0x10ca173c4890a15 0x1204278443388fe 0x13c62c9878488ff)) (q (w 0x142e07e80351331 0xf223c2c62510f1 0x155429148219042 0xb0c1508845073e) (w 0x21e61f4864e873f 0xd42412c8250d51 0x1bec3c148878eca 0x2112447c99b1113))) (q (q (w 0x96432748978a4e 0x1bf44de83749133 0x22960c08498913b 0x2612457c0f10d45) (w 0x1a32458c043008e 0x124c1f5826f0882 0xe4a137c3c3092a 0x186c0a3481b9036)) (q (w 0x292c433441b8836 0x1a1c13186d28c37 0x86610c806890cf 0x1a0a10fc21f0d75) (w 0x76c46a48b586f6 0x9544b141db9552 0x225644a8146916f 0x10e245cc7e90d29)))) (q (q (q (w 0x17c245dc4351442 0x1bec4e745f1855e 0x27c33c43b7876e 0x14dc40c83ce813f) (w 0x203427c8854879f 0xedc42f43098612 0x7e41ec44f98986 0x21561c786509033)) (q (w 0x38242fca430cf5 0x1ea2073c0e70452 0x229c0a247998f32 0x231e27b8838914f) (w 0x1023f4c3ed0fd1 0xbc337404183e6 0xbc16b87f69193 0x1a3412986d8919b))) (q (q (w 0x7be0f786c091ab 0x216a0cec19d0381 0x19c3c18377008e 0xbc34e40478ab6) (w 0x19e12c82630d32 0x1a020e0c1630cd1 0x2a1433d406780ce 0xa8c103880e91af)) (q (w 0x265c1e448db8542 0x84246ec60f0bb2 0x1b2c18142118602 0xc841d446cb931e) (w 0xfd419d84d091c7 0x20ac0fa48f387fa 0x155425e48f5955a 0x58c0bf8668897b)))))) (q (q (q (q (q (w 0x14a450d41638ce6 0x27dc52a830291f3 0x24263be87509207 0x244e31785a9051d) (w 0x4142418a9b1141 0x245e01786729143 0x19fa468c55d11a1 0x25e33b867d012e)) (q (w 0xbc0ad80bf0e6d 0x92c0dd897a817f 0x229c359424b8492 0x1bc248dc613071e) (w 0x1b8a378c6b51156 0x19dc378891b10da 0x203407583c10876 0x1fcc3e58a770452))) (q (q (w 0x122401781bb0516 0xe942c989ad017e 0x140cf8313097a 0x4531840f009a) (w 0x6ee1bd891108f6 0x6ec14b84c712f5 0x135c1b9824b0126 0x23442c989ad037e)) (q (w 0x6ee0cf83131222 0x8a61b584fd09bd 0x1bdc35a868b0d21 0x1a32145c86d1076) (w 0x22437086ed0d16 0xa8c0fb80eb0516 0x259c42e81d5052e 0xbc263850703ea)))) (q (q (q (w 0x92a044c00114c6 0x926017824910ba 0x8a41b984d30111 0x92404980210376) (w 0x122402689170cf2 0x26b423d8001017e 0xc4c25e89110b26 0x130c46884a1033e)) (q (w 0x1364888593135a 0x1bb43498a810d6d 0x26b2044c6e50dee 0x21ea05fc5530986) (w 0x67e34a86b90266 0xb720ddc0210b31 0x912114c58d10fe 0x21f44f5807d00f2))) (q (q (w 0x1ed2124c20b0ab2 0x1a7203ac07900ea 0xbc0af424b8892 0xc1402a886a8517) (w 0x19c2388680852f 0xb7605986be80cf 0x15d215fc2bf0605 0xafa1b9c4cf1346)) (q (w 0x121c51b42bf861e 0x5640b989048893 0x56624380c102ae 0x206a267c1730891) (w 0x292c0e544fd87de 0x134c25c45538876 0xf061e0880c8aeb 0x5622ccc4d50f15))))) (q (q (q (q (w 0x192416f415980ba 0x138c01942df84ce 0x138e082860a8067 0x9ca305c7d704ad) (w 0xeac142468b8052 0x96411d469191ea 0x11ec0c1834c8d6b 0x16fe2df877c8de3)) (q (w 0x2ab2095c2550255 0x1f5e15386f78b7e 0x12ea40dc30b1419 0x6520dbc1b7035a) (w 0x60c1a544bb8062 0x20ee078869c8697 0x21042c183bd0a89 0x142c0a24545870e))) (q (q (w 0xbfe17f83088a17 0x11e41c3830f008d 0x251c4378410808f 0x12f433d430989d6) (w 0x10f421f87ac8823 0x40c166871c88f3 0x28740ee828e897b 0x6fc26441dd83f2)) (q (w 0x14cc53344c9805e 0xb0c0178749039a 0xbd429287f68a67 0x64c161802f05e6) (w 0x101c19780948a4b 0x694066834b0f0e 0x203c23384511406 0xbc0c188db0f12)))) (q (q (q (w 0x11ec26481930586 0x1f8c4c6409588c2 0x256017809504f6 0x1cec3c380af0655) (w 0x149414f834b0222 0x1e2451f88db101e 0x118404a817b10b2 0x13240c982c308f6)) (q (w 0x102c00e873a812b 0xa7c2c585cb0a72 0xa0c0eb806f0232 0xbd451f88db101e) (w 0x5dc42c878905e6 0x426481930586 0x1c8446f401d812a 0x19e41f4866f0ace))) (q (q (w 0x7dc293867d0cda 0xa0c0eb829f0b16 0xbcc17a880f049a 0x2540c982c30cea) (w 0x19b2037c01d005e 0x21e433c40dd81ba 0x6960e989070876 0x19d406e81f7053e)) (q (w 0x56c00e80950586 0x74e017824d00de 0x74c07581a51281 0x1bc0ad80950cea) (w 0x3ac06e41a5849a 0xe7c3a481f710d2 0x132433a81a50a4e 0x1bc0ad801d005e)))))))))) (q (q (q (q (q (q (w 0x376141867d049a 0x189433e83510cf1 0x19b401781a70b82 0x241c52180eb0876) (w 0x29240e681d710d2 0x74037815b01ba 0x25426482c30cea 0x21a40a68594803b)) (q (w 0xa24554854f14a2 0x254434818f0326 0x7429985250026 0x7601782c30992) (w 0x1be29d8207073d 0x22ea04ac43b112d 0x4c206ec119144e 0x24fc236413189aa))) (q (q (w 0x162c2a18359044a 0x4c61618131120e 0x25642a80950c25 0x215429384eb13a1) (w 0x43c334867d0cee 0x9ec4648675030a 0x254350410f8cf6 0x1e1442240958d4a)) (q (w 0x29e20a6c52711ba 0x9640a6864f0876 0x216404a84230dda 0x1a04211868c812b) (w 0x29e204ac859012a 0x7dc15080eb0f5e 0xe3c2f087c30472 0x29cc37486170c22)))) (q (q (q (w 0xb0c33a8095102a 0x9ec531815b1192 0x256037810f0cf6 0x37411284d513a1) (w 0x2544428a3b0906 0x256161806f021e 0x7404a812d0329 0x3ac47e868c812b)) (q (w 0x10ec11282a1110a 0x1bc33d8a79149e 0x274347812d032a 0x19d45318095025e) (w 0xbc13d801d0586 0x293a037c15b1192 0x9ec16183090a8a 0x1be037847b129a))) (q (q (w 0x256347809d14e5 0x9ec01787cb0fed 0x1be161806f05e6 0x654275813109b1) (w 0x60c524833703e6 0x743ab82f302ee 0x134206ec06f0586 0x162c51283bd0262)) (q (w 0x5dc0c18337120e 0x743ab82f30f92 0x12bc275806f0586 0x165406e85550aa2) (w 0x743ab82f30f92 0x95a00ec06f0586 0x253433d406f87c6 0x11ec1c3860a81bb))))) (q (q (q (q (w 0x4c61c38374821f 0x1bba0a6c9210d49 0xf6a0c2c6f5091e 0x19620d2c3dd0b26) (w 0x146433d41a7871e 0x81e274868883a7 0xf20e0c1c10cd9 0x1c9c430403d8116)) (q (w 0x1c2430b86550f52 0x19ea105c67b0416 0x12941e742258f7a 0xb0e2ac867a853f) (w 0x19ea184c5370cf5 0x129433d432b8a46 0xd6629c867a866f 0xe921cfc50d0741))) (q (q (w 0x14342a343a18a1a 0xf3e29a867a874b 0x19ea106c20d0cf5 0x213433d43db8ba2) (w 0x102e470867a87bb 0x19ea230c7130cf5 0x115433d44678fb2 0x120e286894a88ab)) (q (w 0x11da247c96b0cf5 0x143449344778a1a 0x13262868548894b 0x28f226cc50d12cd) (w 0x153433d44e98a1a 0xa1628682848a33 0xa02291c50d1449 0x1efc33d42818a1a)))) (q (q (q (w 0xb4e169867a8a4b 0x19ea0a0c1410cf5 0x80c33d43298652 0xae015867a8407) (w 0x1f92299c9e50cf5 0x48433d45358a1a 0x12e286804a8243 0x116a0b5c50d02d5)) (q (w 0x1434188445b8a1a 0x142628685088623 0x8aa29bc5f90cf5 0x143427a422b8a1a) (w 0xae615c867a89eb 0x19ea29cc50d0da1 0x143408a453b8fce 0x71628681c4822b))) (q (q (w 0x250a122c2450cf5 0x14344d745438a1a 0x151e28688ba8a8b 0x13e20edc1db0cf5) (w 0x240c33d44f98a1a 0x153628686908a93 0x19ea044c50d0111 0x143404a42498492)) (q (w 0xa7e14f867a812b 0x27a1efc48707bd 0x12240ad815301fe 0x102620486f2890f) (w 0x1812286c2550a95 0xfa4376454b8c7e 0x23409f454f8dd2 0x4fe39e86ec811b)))))) (q (q (q (w 0xd4e37983530d49 0x155643d838f0f31 0xd8e1818363011d 0xfc41dd8a1f03b1) (w 0x126c0a983630602 0x11f408284530f62 0x74363436382ea 0x15664e985908777)) (q (w 0x76c42f81d50639 0xca40a0850283b7 0x27c29088788283 0x50433a867d0cf2) (w 0x7c40ea858b0a4e 0x117421d84f7065a 0xeaa0a0c45908a2 0x11540a0858f101a))) (q (w 0x50627b81db09ee 0x133428186fb0cb9 0x19720edc4f708b2 0x21fc0ea85050ad6) (w 0x76e0ed84f70b1e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15034212505),(5,616568497505045712391198146712),(9,139101174431917),(12,12619041168280206852168),(13,26296202859679909463449626),(14,139102583791803),(15,309519770017737215563647942678),(17,70126036465883288624873649),(18,14765744336),(21,16711598194),(23,1581239),(24,16979984553),(25,15168397498),(28,34760196396652087829258272),(30,544758000112580153331349168281),(31,86871619936289),(32,13960224937),(34,9335174020212278616233),(35,15101264087),(37,74355911613330254497890419),(38,117660295028871),(39,9150404801458388541468),(43,139103389040812),(44,16980123837),(48,9150422813660022513722),(49,708186330525489717430808944659),(51,930978063257944152151251673116),(52,34456525915544701768908806),(53,230281935322067132098109628426),(55,15100805209),(58,14698078355),(59,12654876294568583880726),(61,11807033199941621612576),(65,215421213946507966182341214239),(67,869294244556415123),(68,6937198168602709920719459677266008),(70,66498779238556251163148428),(71,4503239689706928515274841466798220),(72,995394484165582994),(74,56829040619362911808916063675453464631),(75,111834936590378910347878450),(79,123158188490785),(85,113643491624268673533354039),(86,118207768879242),(90,1116992773347090489),(93,100615985488010),(95,16711606407),(98,118761685704839),(106,119857237205085),(107,85772108308513),(108,1116998272919207993),(109,16711655597),(110,1818738),(111,55616786528941771532173446),(115,7969808679346279465096),(116,8154420235271450837128),(118,10551803340134145040398),(121,1842004685268148230),(122,284753715345052498618726211606),(126,27202970889757340920266758),(131,37783175050993312446734368),(132,120407060603014),(133,1826902),(135,15100936352),(138,6899902026121064046707),(144,13557407858),(146,923297850484686888),(148,129757473308848),(149,299610809168213914324107051039),(150,16980123817),(151,963870386419859479),(152,123709957947534),(153,9298140900131283918875),(155,111829881506892948957519927),(157,1008925627905581208),(158,8043645193034236928064),(159,767597785800937653287935950886),(160,1139531113858744375),(166,856729466342246424166632407071),(172,8043748796172604792967),(174,86871888822305),(175,105563720744993),(176,3579078226246335963158),(177,8302034737850227105823),(179,10552519497137359413270),(180,105563586494497),(181,1103501769970475123),(182,4612122915974116999197),(184,999886538988003475),(191,123709957578905),(194,343041848662060286301341744304889037848601),(198,1292563883072299030),(204,1396182408629731369),(205,14497276054),(206,1121499123901980841),(207,5801393134317497642352485331558432),(209,83569393999959),(210,972895731106496662),(211,284753715308100461477128036381),(212,435608955238943130092068502454892681674762),(215,1013431976445870237),(216,29319808829440772280672285),(219,135253219221673),(220,109963579039878),(221,122059750563975),(222,10551974491763392094230),(224,86871619674145),(226,76171514159206626265301107),(227,8265123232005697019962),(229,9298276025712023183453),(232,136353803935833),(233,135806129561714),(236,66498447071048940483936394),(237,139104932815021),(238,777520040665260331767880409137),(246,63140865328790318081152541415906402353),(247,8043618185727237677083),(256,9298167939323516395550),(257,139100503318642),(259,1008911879848075288),(260,10552541996447690915854),(261,3793263718511453111298992850067481),(262,100617327632498),(263,2535600816706162261670368614023197),(264,2040013),(265,999887088878067851),(266,16711876792),(267,9298275991627162722397),(268,34456525938062699905761286),(270,7626493056676983223126425174900808),(271,9150449853955188408377),(272,869298094189404320),(274,15839084658),(276,76473561092630749182853276),(277,1135044009792266355),(280,8191192132827208745119),(281,127556302250144),(283,117657945514073),(287,2535585955985303265378411156332566),(288,1139547610023706784),(289,87421510402183),(290,842273745968218226),(292,8338910223695779127410),(293,7018189138991282721664266175774751),(299,15101264032),(301,11806208973589042167833),(302,75264229462674642682151064),(303,15089729417609763717145),(307,106114483224733),(308,87421510402187),(310,13490184327),(311,871585958027008451779867836448),(312,14429634702),(313,14698463374),(315,1013424278857834649),(317,16980582593),(318,86871888371745),(320,1135044008248418419),(322,1139547057784463475),(325,100615918420001),(329,10588723865274370228250),(331,60149335686491133622616095),(332,1826846),(334,7121285483450149871763),(335,16711590002),(346,11585118260681968443421),(348,8338932741693915963506),(351,999917329004953742),(353,16577388658),(359,986394431937814670),(361,1121511768487010418),(366,8191322748760469225625),(367,106113610784921),(368,127558181560496),(371,13959946379),(380,27506161814070003264380955),(381,220457719136328),(383,122060220735627),(387,29319808829438023770046493),(388,136905640812658),(390,9298140883638609731611),(392,9076779987191433584755),(402,11437373169657520111647),(405,1108019662846050418),(409,47688508760532865180161532891729436694),(411,1859698),(412,9335038907827155951770),(414,116561857282187),(415,14698520746),(416,106390084357094681826557981),(420,999920078253432971),(421,8302034746649475555481),(422,1013431976714305689),(424,12987052816778924843040),(425,856729468851143229779579912251),(426,13651113095329869389874),(427,37781108803955435071840278),(428,139104664330354),(429,16711868621),(430,16711958729),(431,14832738477),(432,14027432106),(433,68010158004608361229951128),(434,8265105217604838694970),(435,76170628670473784838586524),(436,123155906789409),(441,1121531561642688681),(446,9298167937122211668057),(447,136904298930385),(449,15101231313),(457,12987070831177367224352),(461,14430060686),(463,963886882650996851),(464,981902380672106611),(465,120407194779787),(466,1135043461982355571),(467,11584825526706189361181),(468,28110329535413350150782982),(469,139102181105837),(475,127558181658824),(476,13959946375),(477,7896075761092322623542),(480,9003002018649633071252),(487,136905641074802),(492,37783396492986988307562525),(493,14899667058),(494,1121511768218574962),(495,9076770979995400265878),(507,123709622509771),(509,136903762043084),(510,119311441690777),(511,9187491980683265704093),(512,14697603155),(513,9150593984536695742522),(514,846816881224440323224990384150),(515,123709622419609),(516,9150593986731289845789),(517,1139540463198052466),(518,37783396411922195417628697),(519,1117015867454570648),(520,13288915058),(521,122060556427411),(525,27808651527870649867649038),(526,15101288583),(527,1292583126337929242),(528,37783211944481459865616416),(529,284755528844466903997535723542),(531,4503237210804313755287719671758870),(532,15168020650),(533,139103321710745),(534,534850550051423518200377278598),(537,1139531116678127770),(539,139104059367485),(547,138553095626845),(548,968361891486474387),(550,123709756711122),(555,121510733349021),(556,139103053766856),(557,1139547060334706803),(559,139103322218672),(560,15570878578),(563,1108009767442727026),(564,139103053611165),(567,1135030266232520860),(568,113643639274792352479641625),(569,1135030266030686301),(571,1013430327044579443),(572,1747449987975569480),(575,120409946636442),(577,67103500542410331765948531),(579,8265006123571576201249),(582,29319845722928921377816598),(583,1121515066753458290),(594,9335169523761758806131),(597,139103389065402),(602,1108001519159402643),(603,16712040649),(605,139100301951148),(606,9335052403229385285789),(612,9150688572223633391731),(615,968380033428332691),(616,122060019417286),(620,1139547057717354611),(624,12617969311018801094687),(625,986406526565720217),(628,138546586230899),(632,2023629),(633,14698004615),(634,1139547060267753587),(636,1135044010127720563),(637,15168135341),(638,309521583664748077784295014425),(644,986405978688807027),(645,389297983337219435691833900675521799405574),(646,309521584070553915114050027549),(650,1013430327111737553),(652,76171477328791963172225138),(653,287236849089221411937397956634),(654,12987642854850899345440),(655,26296202859679909463449614),(657,9335169523759611019379),(658,1843314),(661,13872496542212319518776),(662,13355860106),(663,13909362977973501091862),(664,15168102569),(665,13557383282),(666,6936818044912748806259),(667,6936818045460960821362),(668,37222805907830878543908830464879026208),(669,1794162),(672,87971601784967),(673,6899902032168378056819),(674,981904029939548275),(675,67103463626397585247453299),(676,14564294770),(677,37782326473739374294351901),(678,1139547059126796403),(679,9150593986729276547159),(681,9150566944792560541789),(682,299616249482075199291347124249),(683,10671505551),(684,76473745632144475559690428),(688,8302034751047253360797),(694,963870386016215063),(695,41377211416037469320923458104017076246),(698,1067480668660351142),(703,118208171556999),(706,27808651527885493341773846),(707,37783396411922745173434393),(715,213856219643910),(716,130307229008043),(717,12618469225971206258775),(718,54429315596328),(719,123155906756641),(720,8191205651322672251039),(721,224853617901608),(722,3449143),(723,3514655),(724,3547451),(725,13688047119174080364604),(726,1135009371148263485),(730,3449113),(731,3514649),(732,3547417),(733,11807033203797764087840),(734,9187586561772730384537),(735,139102248206512),(736,3383583),(739,9298140884736309698590),(740,3547423),(741,1008927827197239452),(742,16980336849),(743,3187043),(745,3186995),(746,123158188458017),(747,96723215973969593341706272),(748,3383607),(749,2332704912893443004169322554933270),(750,8302012232498823790625),(752,3547447),(753,3383611),(754,3416379),(757,309521584070553912365539541018),(758,15838961803),(760,37782916774043986778521632),(763,3547457),(765,3099395317538511470598),(766,222656742391880),(767,3579060201952221806617),(768,1022605575507076218189836386391),(769,224306009833544),(772,12618009843415447429145),(774,134702725243034),(775,3383639),(777,284755528881373903497283764246),(778,3514711),(780,3383643),(781,139102986567852),(783,3514715),(785,11806208973589243494429),(787,83566574952471),(789,3514721),(790,1292580927314640918),(792,7896026202252887867535),(796,15839338695),(797,94912114086816708076716054),(798,123709756735688),(800,3416435),(801,3449203),(804,106115020071065),(805,86445058993852977741291542),(807,36574286124867380446691360),(808,4464634531228745654297),(811,963857191877664907),(812,225331384312115152915699851293),(814,16980582616),(815,16712106168),(819,3383667),(833,16711811245),(834,16711549101),(837,120406657843335),(858,11437526291493953937430),(863,8191223650876633850006),(869,14698619084),(885,8302034735101583270038),(888,123709823656089),(891,16980082864),(894,122059348320398),(895,1292568831210225696),(896,10551947470165694996502),(897,5801383230797183359292692140400662),(898,94018848546950),(899,19647110820264355939139598),(900,1072112597870639041122626953241),(901,3449209),(902,3088705),(903,71334297747797115429912608),(904,8264979067335235330075),(906,1544752266454679566),(907,36574286124865180886564896),(908,12618009843414642122777),(909,83022926962826),(910,8191201148272062488730),(911,2892063),(913,14765744338),(914,8191340768109532520602),(916,999918428516565134),(917,309521584070549423609117614102),(918,12765664862997775466522),(919,86441553801713007995387935),(920,1139540460647653546),(921,10551947470165694996494),(922,11621840609843316252698),(923,123158188507169),(924,1630294),(926,11437526296992653131814),(927,11806479192865622130736),(928,7084369463005371957271),(929,9076798001593903030422),(930,10551974489564368805902),(931,2015447),(933,2629947),(934,725165861937872960),(935,8154325639884241059904),(936,16980443344),(937,16980394186),(938,1013413282802032797),(940,12765664863547799822362),(941,3121505),(942,27506087995559712257204238),(943,1139513522008596634),(944,1818839),(945,1013428124329910414),(946,2892097),(947,106115221495968),(948,1013431975439237273),(949,139101174472872),(950,139101174472881),(951,1292586425543950368),(952,102814874558598),(953,29319845736440270149648410),(954,120410483187851),(955,2580767),(956,792349332072929274772731658272),(957,37783211917454912755327005),(958,139102248304828),(959,123709890978001),(960,1139534415682797728),(961,14430109898),(963,139103322218696),(965,15101149382),(966,120407194820742),(967,2398324453952576544793),(968,2629943),(969,1445686270402805782),(970,12654984380961251581974),(971,3449175),(973,26599578080260235488083990),(974,3088727),(975,2547999),(976,7896026205551691227270),(977,9150593984536427307062),(978,284755528844462396549617623062),(979,9150593972441799458873),(981,999901932352168075),(985,8191196629828960985235),(986,14698561690),(987,120409946546333),(988,869297543762387097),(989,102815008776326),(992,74959267578856266007511130),(993,3416411),(994,4503209975216312363331333216944154),(995,1544785255830536218),(998,139101174341792),(999,999913479774388363),(1000,8301989710652933456032),(1001,123708817064096),(1002,1134992872366907451),(1003,16979984445),(1005,1121502421899878560),(1006,13557538989),(1007,109411541598346),(1008,122059750490247),(1012,124527033810824856198184985),(1013,105565532856492),(1014,37783211921949166198521888),(1015,3039543),(1016,118208171532426),(1017,102816753819802),(1018,98967926169768),(1020,127243907094933251748798519),(1021,13872496542762679066649),(1022,9298275992726473170974),(1023,3088755),(1024,13651153631026661179442),(1025,609134810942670958924904456214),(1026,623989487837070846992120512666),(1027,1116976274834137143),(1028,19647258443765338347929626),(1029,284752808613717738307371589654),(1030,1736913),(1031,869298094256513184),(1032,12986944724889504055321),(1033,87971601760391),(1035,16980582604),(1036,37783396492986988307603485),(1037,14899822793),(1038,16980394154),(1039,1139514622124327080),(1040,42041297796418856933272514776873041942),(1041,16980541660),(1042,7084369466306188484638),(1043,309519768837001462063827255318),(1044,9335052420824927125704),(1045,16980246697),(1046,139104060407989),(1047,136903694557337),(1048,11585073225236054728730),(1049,136905708290214),(1050,716156463526002822),(1051,87421443301514),(1052,15839396041),(1053,7084252335878412132379),(1054,1013416029702013078),(1055,1013431976647655584),(1056,15101296856),(1057,124255954870343),(1059,1139540462862172328),(1060,122060489171086),(1061,91819892490375),(1063,123709890977992),(1064,7084252354570109820987),(1065,614086269754220192650973413528),(1066,36574286205931623916429337),(1067,1013428127618662560),(1069,118761685336198),(1072,13872496542762007986201),(1073,86871284768902),(1074,16979927089),(1075,9150422813657874776121),(1077,26297162157928485549760526),(1080,1013412731167121555),(1081,14698545350),(1082,1121531563521802409),(1083,12987052816778589241376),(1085,10551929440923711389721),(1087,139104597278893),(1088,16926990841650492131688462),(1089,76169411027718040785748122),(1091,11843354684208932642848),(1092,121510599254218),(1093,1544788004408262688),(1094,3579060207452397232153),(1095,121510599254216),(1096,13959503921),(1097,931027631282565655659077173273),(1098,29319698112917294823981070),(1100,299616551934913580619228512281),(1101,14430126230),(1102,1067475171706224782),(1103,122059750596747),(1104,986376289995956359),(1105,1544765462205054998),(1106,8302034753247350628509),(1107,27808651527870649867649046),(1108,26599578134303431016497166),(1109,29319698112917294823981078),(1110,26599578080272879938953242),(1111,8264843959346414444571),(1112,8191340771957823103115),(1113,1139516820946149533),(1114,16711524433),(1115,96718677800160054364004384),(1116,8356976741354039034996821630394400),(1118,128106058031264),(1119,123709554942105),(1120,1013416031648391321),(1121,10551929453568162258970),(1122,37481017459623294560436276),(1123,139102181204141),(1124,1581110),(1125,136904366080216),(1126,76473708544979550105477272),(1127,13557440685),(1129,16712106200),(1130,8043645190834743615543),(1131,1098993770350174322),(1132,14497276114),(1134,1022573837773095336522956595222),(1135,11437373169657520209951),(1137,230281330858954635311359008774),(1138,1062977068361744552),(1139,1013431976244936864),(1140,869297544366383261),(1141,98416425255046),(1142,1585381974309797920),(1143,2015451),(1144,16712040656),(1145,999918428717891737),(1147,139103322177696),(1148,916113412467674390415538610231),(1149,139104060145840),(1151,54427033616390),(1152,71334297747781722267123744),(1156,139103791808700),(1157,1139544860908806301),(1158,1139547060200743126),(1159,1666466567536140370),(1160,1818807),(1161,1589803657770450986),(1162,86748101947868244244430873),(1163,1499200),(1164,106115422855328),(1166,10552235715936553009183),(1168,12765709898993713274909),(1172,11806461196059701379097),(1176,116009685147786),(1177,15168397517),(1180,37783211944482009621430304),(1181,4464548965583463874585),(1186,29319845686869884500394006),(1187,16980320457),(1192,106115422855322),(1194,37782916796570231252451357),(1196,2040030),(1198,108862389870731),(1199,136903761952921),(1201,11806479192865622130720),(1202,11806479192865622065184),(1207,139102986281117),(1210,105564995936424),(1212,309514329630174497402702397472),(1217,1932097572362125344),(1223,14698619093),(1224,122059750981833),(1227,93696068076206599713513494),(1228,10551929453568162258958),(1229,121510599155912),(1231,122059751006406),(1232,16980320460),(1234,1117015867454570701),(1235,120410080493710),(1236,15839273129),(1241,14429675667),(1242,134702590951592),(1247,12618090910408166268950),(1249,309521584070535900715876286496),(1250,284753715345052483775252078606),(1251,27808651550416138681237526),(1252,14698545294),(1254,16926990841650492131713038),(1268,213309618290737),(1271,123709890822301),(1272,102816485294234),(1276,981904030141407378),(1278,999920078253801619),(1285,986407629500235915),(1286,122059348320454),(1287,9298023808193931870364),(1288,9298023808193931911324),(1290,124259243835526),(1291,968376734960574611),(1292,284755528844466903999347687453),(1293,111829918476942290041921591),(1294,11437499272096421175334),(1295,963870386017198219),(1299,8191340768108727459987),(1301,995415378779332754),(1302,1135026963334570077),(1306,16980443312),(1314,1139540462124204220),(1317,16980345013),(1318,16712040624),(1319,16980541628),(1324,1013416029702013070),(1325,139103322177736),(1326,9150422813659485626426),(1328,1117015863091470423),(1329,1117015867252736089),(1330,14698102926),(1332,16510574751),(1333,14765744209),(1336,846818694760842776950768074774),(1339,1103504516803125429),(1342,1013431426757615773),(1350,103367622207080622914215958),(1353,309521584070576447957808676896),(1354,11437499272096421175318),(1355,3039519),(1356,7896044219949998620695),(1358,1824026575072108616),(1365,13023919262985399754778),(1366,16980246704),(1368,1013431976714698841),(1369,15571099824),(1370,139104060121269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522864,get4 s2522864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c14285cd0755 0xb6c14241418282 0x64c165852283b7 0x26843c0809e8597) (w 0xb6c0e783ab06c2 0xc760ad87cd050a 0x11ec14282db013d 0xc760ad87cd063a)) (q (w 0x11ec3e684890e6d 0x203441c432982b6 0x13dc2c583590606 0x13dc2c7846b063a) (w 0xcb60ad87cd013e 0x12744a384630605 0x162c1ac832d0706 0xca40ad84f70b1e))) (q (q (w 0x102c0944329863a 0xb540ea809f09ee 0xc7618e832905b6 0x902194c27b013d) (w 0xca418e424182b6 0x11ac4af865c8653 0xca40b7820712de 0x9ec339831d04f6)) (q (w 0x9020b7c679063a 0x5be18e816f08f6 0x164429e880d0ab1 0x90616d865d09ee) (w 0x13dc12084b708d1 0x1fd411241db83b6 0x76c0c781930dee 0x141a0edc4f705b6)))) (q (q (q (w 0xa240c185cb148a 0x63c0c9858f0026 0x1f340f8827b09ee 0x6c4355401385aa) (w 0x1a6c36686cf06ca 0x8d400941838cea 0x15a2009c1db0282 0x20ec36c418f897e)) (q (w 0x163c1c485ca8483 0x130c47880db1212 0x124c36740db89ee 0x149c2c4843b08be) (w 0x17d4385862b0aca 0x87c36482eb0be6 0xa2628284bf0da6 0x20c424988af0dd1))) (q (q (w 0x17bc2fa85e30c56 0x124c0788aaa85ab 0xbac3bc86d90d3a 0x3c437642d585aa) (w 0x20c4120804f04aa 0x1e9c249862f0b52 0x10ec22f823505aa 0x7541d5837b0512)) (q (w 0x36c1658285054e 0x5bc009814103b6 0xeaa078c23509ee 0x76c06d8285070e) (w 0x1fe437442d58282 0x146c2f386ed0db2 0x79409f431d9062 0x178c333828f06aa))))) (q (q (q (q (w 0x90403d85ef0bb2 0xb540b58675063a 0x3c4252887f0a4e 0xdec25f828903f2) (w 0xa9c0ea83ab0a0a 0x8d406d82850596 0x76c0b7814109ee 0x73c11240138026)) (q (w 0x36e00984f711f6 0x162c1de835f08d9 0x36c0ea858f0282 0x1e1a06dc1db09ee) (w 0x102c1c180db118e 0x3c600980db09ee 0x3c42c781d50251 0x4c06d84f70816))) (q (q (w 0x38c0dc80e88027 0x1db452740db877e 0x35c33c40e3946a 0xe3c3e389be81d3) (w 0x4a6294865081e3 0x27454a413f8de6 0x28743f781368283 0x5be2d588f882d7)) (q (w 0x19e20dcc3e90071 0x10ec41041a38346 0x26d446941db8c26 0x124404a4225842a) (w 0x184a120c6150c56 0x72c37942898876 0xbae12a82ea85ab 0xee418985010971)))) (q (q (q (w 0xca60b88008863b 0xcb62d688510dbd 0xbaa1acc4450eb1 0x11f4375435f910e) (w 0xd9616082f486c3 0xe260af834b02b9 0xe821d5c05b0e35 0x15a21dfc3db0a12)) (q (w 0x1342205c3c90f3a 0xbfe24282ff067a 0x57a19ec48509a1 0x124a228c15b0272) (w 0xdec09c867901aa 0x18943c583710312 0xec22881490b82 0x121401780930086))) (q (q (w 0xe5402a866d0172 0x2419e83b1076a 0xde41e880c500f2 0x3ec20f403b890a) (w 0x19dc33881670173 0x4e60e0867281ab 0x31401d834710b5 0x2e4380403b87a2)) (q (w 0x3161d084108173 0x24062802104e5 0x626498803b00f2 0x1cdc24084530699) (w 0xcf60ad802f0516 0x56c24c802f0e6d 0xd3423d8736869b 0xbc19e89f91456)))))) (q (q (q (q (q (w 0xd3623d8000867b 0xe5601d81890cae 0xe2c049833501a9 0xefc3368657067a) (w 0x1e401d8189072a 0xde4382853281ab 0xe841ca80d50006 0xee0c480790076)) (q (w 0x9cc43983851161 0xee0c4803b0902 0x269c1e680550e29 0x19d41a283050716) (w 0x114c39b40d5884a 0x35601780d50516 0x4340af862d0289 0xe2c06a843501d6))) (q (q (w 0xd142408305005e 0xf5433680930cea 0x149400040d58076 0x32406a83a107b6) (w 0xec1ea80790052 0x1e401d80290012 0x334010868a8077 0x1be2064c03b00f2)) (q (w 0x16b436440d586fa 0x222c1e44189865a 0xcb638186dc8517 0x189419ec51d0cf1) (w 0xa4013841086fb 0x3241d0803b019a 0x2e435d403b80f2 0x20340dd40b98d82)))) (q (q (q (w 0xec1eb87468193 0x12241eb85948077 0xed624487aa872b 0x127424d884f13f1) (w 0x1e4065817904ee 0x12740a7837684ef 0xec24483d107aa 0x6ec13b414f870e)) (q (w 0xe1c01d8489029e 0xe7c1618a68829f 0x1e424b83b11456 0xec0a780c30912) (w 0xebc1cf852484ef 0x53c061807904ee 0x30c33a414f8076 0xe1c0a742778076))) (q (q (w 0xe7e1a289a6829f 0xea1d8c26f0dd1 0x68c14540bb8176 0x68e1c5837b0baa) (w 0x68c3ba83a107b5 0x53c24480790126 0x9dc06180b1005e 0x53c33c803b0176)) (q (w 0x9c1a180c48163 0x1e405880cb0052 0x20da058c03b072a 0x2c601d80b1068e) (w 0x269a05dc48901b9 0xec03c85570162 0x32e1d58378818b 0x544058848906f1))))) (q (q (q (q (w 0x45c3ef80c50076 0x31601d8079018a 0x3141d080bb0075 0x32a05dc3d500f2) (w 0x2c405d848900f2 0xfd4394403b8076 0x236203cc48507a6 0xbc00180cd0076)) (q (w 0xf4c1fa82fe8163 0xc06380cd0162 0x9fc3b340b1805e 0x26a425388e48177) (w 0x31e2788594818b 0xcaa065c09d0d69 0x238c06940cd8a4e 0x720a7c34f01a2))) (q (q (w 0xec0cd41518ec2 0x68e1fd819b91b2 0x7ac3eb427786b6 0x9fe12a82ef05d6) (w 0x66c187898f09a1 0xd6c252428b8686 0xcae0cd84eb1342 0x80c40e87f51559)) (q (w 0x84a101c3370a62 0xab41d342138912 0xd6e07587b4855b 0x1e0a1cac8890335) (w 0x7436d43a187ee 0x83400443a78dea 0x9d40e2420d88ce 0x1bfc0a241c58996)))) (q (q (q (w 0x2934165881e8757 0xb2e27580310dee 0xefe21a89fd023d 0x8f419280350431) (w 0x17242f088c31332 0xc96244859e8433 0xd3423d813b0a91 0x1d6c2bd413b890a)) (q (w 0xdca1a6c4410726 0x164c43a83cf101a 0x10f4462413b8276 0x24c1384373887e) (w 0x1c1a1e9c67507a3 0x235a0c6c149031a 0x83a1eac5270076 0x1e7c0a2420f8896))) (q (q (w 0xfe439b43d78472 0xb240df853487eb 0x299414b88728593 0x6f43bb82ac852f) (w 0x86c18f8372837b 0x159c2b484910726 0x17142e0870b0c4a 0xab60a288ab07ae)) (q (w 0x20ca15cc4850571 0x120442443738aa2 0x2c600380b087ef 0xb22145c4850515) (w 0xb0c10642c98326 0x25604a86e2841b 0x226a120c3c30481 0x10e2161c19b0a8a))))))) (q (q (q (q (q (q (w 0x120408b83a30076 0xc2c3e743a3868a 0xf6e24083da87f7 0x66c17f83af1415) (w 0x58c0af42ff861e 0x255433541638e6e 0x139433c867f0ce2 0x17b40af813106f6)) (q (w 0x151c0868043113e 0x12041d182ff0a12 0xf6c0178345000e 0xe8e3a1837085ff) (w 0x47420fc3950869 0xf6c1a284810a12 0x116419c83a2884b 0x10d42af84330076))) (q (q (w 0x1c24085470872 0xce617f83db068a 0xce402183450735 0x91c25980328747) (w 0x16341148223044e 0x120c1d9810d005e 0xbfc217803b06f2 0x12041ed84250746)) (q (w 0x88e19c8043068a 0x157411186fd08b1 0xd1424083390086 0x18b4461422385fe) (w 0x1dfc1fd4227814a 0x14ea114c481109e 0xd1400384810a8e 0x12041ca8348800f)))) (q (q (q (w 0xe7c02d8369068a 0x113c1c44247800e 0xbfe24084530efe 0xbfc21885150935) (w 0x12040ad8007048e 0x1e1cf805b068a 0x8a41a284810869 0x107a114c39f00b6)) (q (w 0x1dba123c481068a 0x19bc14b899906f6 0x10d421d866d0cea 0x1c12384390716) (w 0x88c1cf805500b6 0x8a433c8481068a 0x45c0868368800f 0x1bc40ae405b800e))) (q (q (w 0x4340af805b05fe 0x19b202dc007022e 0x14ca08bc007022e 0x8a60038049068a) (w 0x1b3c37a81f906ad 0x113421d89450d46 0x89c1c588290e46 0x47408680eb014a)) (q (w 0xdec1bc83050dfa 0x8a408b805b06ea 0x137c44e839b0cea 0x1c02183450092) (w 0x1e111866f0902 0x1c24084130011 0x16e12c814e8093 0x8e429581fb0bf5))))) (q (q (q (q (w 0x9ac25a89f8821b 0x20fa08bc48f07ba 0x265c2b3411d88f6 0xdc14841fb84aa) (w 0x8841514037851e 0x88608188e90582 0x18c1e580110a15 0x16dc2d3861501a6)) (q (w 0x4604c88df0bbe 0x34c031800d01f9 0x10fc1d44063806a 0x124424a8321001a) (w 0x16dc31580d301a2 0x8e41eb80350bbe 0x3f604c8165139a 0x125400680f9029d))) (q (q (w 0x34c0a287450922 0x5942db85a70c56 0x143c3b9400d8132 0xbec0ff80f9087e) (w 0x16bc2d885d30b2e 0x3c03283ad0102 0x59406980d10646 0x43403440658436)) (q (w 0x3e400a843f063e 0x5143a28491092a 0x16cc2dc85c10c5e 0x15a411d821b00ca) (w 0x3432985df0ff6 0xfbc0b2809901fa 0x233427f8ab4802b 0xb5c45982f504f6)))) (q (q (q (w 0x175401f80d702b6 0xee4223803f8916 0x19d400483eb01e2 0x24c3f880eb01fe) (w 0xb3c0ab81550cee 0x122c2ea82130912 0x1960ad80cf01ae 0x19f433b84e910a9)) (q (w 0x7cc3ed803100ea 0x3fc33a819502a6 0x17400484cf010e 0x84c13380dd00ca) (w 0x35c01784890cde 0x33c0b2866d0baa 0x19c2032c48b02b6 0x1a5434682a702de))) (q (q (w 0xbd41b28693088e 0x7cc3ed803100ea 0x19d40ca815301ba 0x133c04380ff04ce) (w 0xbc33780650012 0xca40ad82130912 0x1a60ad82130912 0x9341f1821514c1)) (q (w 0x111c33885db01e2 0x19d420880eb0206 0x1a340498027007e 0x6ec060802902aa) (w 0x150402e88a11026 0x194245815b00d2 0x9e244802f0cde 0xfe2cf815b05bd)))))) (q (q (q (q (q (w 0x1592013c0270916 0x7e427485130ffe 0x19f421484a1066e 0x73c11984bf0f9a) (w 0x246433881f105ea 0x93413c8283032a 0x35c05d802f0cde 0x1232034c15b004e)) (q (w 0xfa4239837b060a 0x19d400382e712ba 0x24c05480b30012 0x150432f80df0d4a) (w 0x35c13e848b02b6 0x19dc01d835a819f 0x7e41ec80df0bd6 0x112c06e85410cfa))) (q (q (w 0x19c4067867f0cbe 0xb4415e822f045a 0x40f882a7032a 0x2ec03482f705e6) (w 0xbc337848b02b6 0x9e013827d01ae 0x150400480a9090d 0x27c39b815b0426)) (q (w 0x122c0138065040e 0x10ec2c782008077 0x2ee0ea81d700d3 0x6540d981ad0095) (w 0x10ec034882d059a 0x1ac422186970402 0xf5a025c0bb0d66 0x1a60fc82590132)))) (q (q (q (w 0x266418874b05d5 0x1b4c03088990d0d 0x2ee0b0801480c3 0x71402282750339) (w 0x23a067c195008b 0x23e24283f114fa 0x1ce41c387d310ad 0x144a06fc15b0786)) (q (w 0x66a086c1990b3a 0xda203cc27100f2 0x9c33c403f807e 0x203a06fc0df004f) (w 0x15141f041578b42 0x204a0b2c48507be 0x1cda0b7c0c102b6 0x127439b419981be))) (q (q (w 0x5bc06f815b090a 0x5bc06f8138833b 0x5bc06f83f4835b 0x5bc06f8139033a) (w 0x57c1fc8560833b 0x56c24281390e6e 0x674197816f01be 0x67404583828367)) (q (w 0x6b41fc80b701c2 0x1262045c1b302b6 0x39c070808b0122 0x12140d680b707f2) (w 0x1cdc0d9800502b6 0x1262045c0df02de 0x1214229815b07f2 0x57c06f81390332))))) (q (q (q (q (w 0x12140a9409181be 0x114c1b18498816f 0x39e06f816881c3 0x2cc24280c301c2) (w 0x22c3c6815b016e 0x37c27185d4816f 0x37c04f8091016e 0x27a048c091016e)) (q (w 0x56c22440b781be 0x54a061c08b0012 0x56c24280c30202 0x2dc06f85d50166) (w 0x38606f8672816f 0x23a0b4c15b10ad 0x241fc810100a2 0x56c2328449093e))) (q (q (w 0x37c2ee40518116 0x56c242849d011f 0x40402881688203 0x56c10980c280a3) (w 0x1f41b781a48187 0x1d8c0a980430246 0x30c04780e70166 0x2440ad848500a2)) (q (w 0x1460cc8043816e 0x4e40af848502fd 0x10e028804301be 0x57a028c4a909b9) (w 0x37c24281c102fe 0x22047c0e10332 0x10c0478a17076a 0x1aa021c08b02b6)))) (q (q (q (w 0x202c27084950632 0x6c28f8035014a 0x237c2ef862b0c2a 0x7e411e403583f2) (w 0x19e4242823680d7 0x1cbc54b88f88117 0x1fcc3068572811f 0x11ec04540918b26)) (q (w 0x2ce4df86ec8117 0x242c0fb852706a9 0x10ec16a86a50ebe 0x184c211832d01d6) (w 0x26c2e4887b0c82 0x22435b86170c22 0x121437986ed0912 0x2de045810b005e))) (q (q (w 0x6a2061c38f03b5 0x37e2fb85c90b72 0x2044455862f01ee 0xdec275890081c3) (w 0x30c35886cd01c2 0x2402073c91704c6 0xdec45c410186f6 0x26fc3d2872b0c1e)) (q (w 0x270a091c2630116 0x1b343778169855e 0x5be04582630246 0xbc04580e70ce6) (w 0x12c25d40e78912 0x10ec2c984eb1496 0x1a5c0dc843b12de 0x12e358838f060e)))))))) (q (q (q (q (q (q (q (w 0x98c02581690d71 0x26c0178a990d5a 0x42c24280b701ce 0x137a025c4890116) (w 0xdb41b581b712ea 0x164c16584eb1202 0x98c017808b01cf 0x66602580b7122e)) (q (w 0x16e4104806310f5 0x11c40b686550b92 0x98c09186b10dde 0x7c36f41238116) (w 0xbc0cc81230db2 0xa3405b808b0216 0xdac3a941998096 0x1ff4100864e833b))) (q (q (w 0x26c356826301ce 0x22c085802f0332 0x12e244804b016e 0xf2407c80df0c2d) (w 0xe3c04d855504c6 0x1ba424486b30db6 0x42c01780b70096 0x3f2025c4810116)) (q (w 0x1d7c00e81f701b2 0x230c38080eb0da6 0x184c2e486a505aa 0x1adc04e86170362) (w 0x1bb436284890112 0x121402586750116 0x17641bd87e88113 0x1b3205bca9501c2)))) (q (q (q (w 0x1ac436080b701ce 0xb9424286750186 0x5bc1468122816f 0x19d404580b5016e) (w 0x1aea05bc485025e 0x184c07d84410776 0x36435486c10aaa 0x30e097867504b2)) (q (w 0x105c07d80150171 0xe3c30984230aaa 0x20441a780348173 0x2a542ef862b0482) (w 0xd605c86c10d9a 0x1aac05cc795137d 0xd601a86a90d62 0x1b6435e84230029))) (q (q (w 0x5436340df8d5a 0x2662073c4230e56 0x16e422588c300c6 0x14a432a864f0b92) (w 0x39c36086ef08e2 0x1ac43fe885480c7 0x37c00e80630d52 0x2dc0618035051a)) (q (w 0x12c33a808b025e 0xd62448089090a 0x16cc2e481a9074d 0x237430b86cf0bde) (w 0x25409480fb01f2 0x155442a812f04b2 0x1acc37986c3071e 0x22c01a86e90912))))) (q (q (q (q (w 0x1204242804b0cea 0xb3429b4035864a 0xaac12f80d08097 0x7f42d882910102) (w 0xd3c2e982fb0c06 0x124423c838d0722 0x189418c83c904b6 0x17942da87970bde)) (q (w 0x17142e085ff1156 0x1b4c19680fb0b86 0x58401786dd046a 0x18e35b86ed0136) (w 0x91415383d51271 0x1dc429b86f90396 0x1a94031804d0096 0x1b9435b809b02c2))) (q (q (w 0x18e24486ed090a 0x20619b819d0405 0xa9c31785f71251 0xdec1c2877d1022) (w 0x22613184eb1202 0x17dc385836d1125 0x12fc317862908c2 0x25613184fd0726)) (q (w 0x2540998333033d 0x19d4045866d0136 0x161c35c40b7890a 0x19d404d8a990402) (w 0x245c04080b68187 0x2de045803500c6 0x8241e58017029d 0x245430785b501ee)))) (q (q (q (w 0x17bc2f9893b0756 0x3844b182af06f6 0x2dc35886cd0dde 0x245c13180810186) (w 0x22c03184850cea 0xe2c46b4081806a 0x3bc32787730a4e 0xa9c20640b78886)) (q (w 0x1a7c02585370dce 0x1b843578263016e 0x82a025c02f0dae 0x12c33680b784c6) (w 0x2043398485009a 0x22c01a8063005e 0x1182025c4810912 0x1714182870b031e))) (q (q (w 0x26c07d87010f36 0x20624486b280c7 0x98c24286e300c6 0x1ba401786db0de6) (w 0x12c01a808b0d9e 0x30c05b80808187 0x1bcc24286e3006a 0x1204017804b0db6)) (q (w 0x200a025c02f0baa 0x49c00a4081866e 0x5635d81830d56 0x87405bc6370981) (w 0xe4c1c6843f0bfa 0x189418c83c90922 0x17fc455870b0f2e 0x1c0407d85c50b82)))))) (q (q (q (q (q (w 0x99436086bb0d52 0x18c35440c384b2 0x18e06186c10d76 0x5433680fb0559) (w 0x5633a80630186 0x8ec248800f00b5 0x16e42f0862501a6 0x223430b860f01ee)) (q (w 0x202007c719115a 0x3c182805b8b26 0x18c00a86b10d9a 0x19d4045812f0186) (w 0xd433e8489090a 0x78411d400f8096 0x342fa85df0bae 0x2d437686c50d6e))) (q (q (w 0x22404a86c6801b 0x5624286750d82 0xa34031c0bb0cd9 0x1fec1c580cc8103) (w 0x1c2430b86550c12 0x1bbc0b6801103ee 0x5404086b10112 0x22c2c9812f001a)) (q (w 0xa342428675006a 0x122402580b5001e 0x7dc4518718801b 0x16c15c8519060a) (w 0x96404e8593066e 0x560b982208023 0x1c6400b81e90431 0x18942e4860f1332)))) (q (q (q (w 0x1be435b83930c5e 0x1b7404e801d0912 0xa3424286750d8a 0x16e025866e802f) (w 0x274146808b00c5 0x122412c84850cea 0xd4045801700b6 0x5e006800f0096)) (q (w 0x19d401a808b0021 0x7402586c10dda 0x3400b86d9090a 0x1942408679001e) (w 0x36334847b0cf2 0x16943cb81fb0791 0x834181400f8e16 0x4841ae833b068e))) (q (q (w 0x2032008c0bf066e 0x5e341865f079e 0xd62428593022d 0x65429f800b1495) (w 0x2e00684850b26 0x7e366801f0da9 0x7c33f823f0ced 0x121404586750136)) (q (w 0x340ca826b0016 0x1160c880448017 0x29c437480770d9d 0x19d404d808b0016) (w 0x11ec0068045090a 0x1b3445a87a48017 0x22c33b80f50d9e 0x121433a809b001a))))) (q (q (q (q (w 0x652005c47b0016 0x3409d80350022 0x3e40d4400b8016 0x17242dc825310f6) (w 0x185c35d86c90bee 0x4604d89bf01ea 0x16dc2d385ef0351 0xf5c2ef85d901ee)) (q (w 0x1b3412981f9152a 0x26c00886d90d82 0x19d4005829f0023 0xd6242800d0116) (w 0x5e14380170329 0x4401a800d0276 0x22c24286750016 0x9ac53b865e8017))) (q (q (w 0x4600680cf001a 0x1a0c1b588cf0d09 0x46005800d0022 0xdec22087510cfd) (w 0x19e433b87a50c26 0x19d4006808b0986 0x11ec24280110ada 0xebc12e85708023)) (q (w 0x21ec07580910fe6 0xe2c1e486170b92 0x22c2c9830905a6 0x12142b68675001a) (w 0x121419b8248806b 0x11401a8016808b 0x34008813b0016 0x2e14c848108f6)))) (q (q (q (w 0x11f42ea40118272 0x1aea005c0110016 0x32008c6a901ea 0x7c367401784f6) (w 0x7dc0f4823c806b 0x178433782bd0542 0x4bc04589bf0c2e 0x654242802f0cea)) (q (w 0x3d443d80eb006a 0x3400b8281138a 0x22c4df86170b92 0x2c0178675025e) (w 0x171c3094045890a 0x3ac4a8404b8d66 0x3d443d8045006a 0x26fc30b85c90096))) (q (q (w 0x121409786750116 0x19dc0058017005e 0x34017802a802f 0x120424480170016) (w 0x19a423d832508f6 0x3638886e88017 0x2ca00bc0eb1129 0x1014015c797001e)) (q (w 0x9fc37740358f2e 0x1bb436c85f3116e 0x19d405280f5006a 0x12e052806a808b) (w 0x8fa02dc3e9020d 0xfa406a86b7014a 0x29407a40638f46 0xabc04c866e80cb))))))) (q (q (q (q (q (q (w 0x11ec000800a80d7 0x13240c881f48003 0x13ac14286f7149e 0xbb443281948017) (w 0x2c15382d905b6 0x2064b7884680ef 0x58a044c00101b9 0x20c2045c0010286)) (q (w 0x1b7436286f9055e 0x25600089108123 0x26204dc5530329 0x251c44740b3855e) (w 0x11a05ac19b0656 0x2a023c3870742 0x79c40480bb854e 0x17dc17640bf83c6))) (q (q (w 0xc428881eb0c8e 0x163c0408527054e 0xe421d81c71046 0x13ac36486cf0806) (w 0x20633a838f0942 0x1ccc20d84370525 0x3ec27580bf01f6 0x1e5c2cd8370817f)) (q (w 0x22542e2833506f6 0xe3c07d87330eba 0x42ca40c38002 0x192a067c55b019b) (w 0x17042018a5d02fe 0x2942f785f30056 0x1b2436986bb04fe 0x112068c0010cea)))) (q (q (q (w 0x1af436d86dd07d2 0x1161c780b5017e 0x13d441c89a114b5 0x19d40688045070e) (w 0x11604a84eb016a 0x2fe00087c506ed 0x219c130812507f9 0x10840e4864f056e)) (q (w 0xf8c367834d0882 0x346369819b008e 0x19d43678403020d 0x219c54c872a81a7) (w 0x1a6c069817f0d0e 0x34433a838f0ef6 0x436985290286 0x34602286c90daa))) (q (q (w 0x1c04397805507a5 0x2442f485a70e66 0x1a5206fc0fb0d8a 0x1a22070c00111e6) (w 0x1a407080b311e6 0x40cd830f0cde 0x7e412a801a8167 0x1ae07d806b0d8e)) (q (w 0x1ac35e808f0dbd 0x3ec06f80b30cea 0x374022809501a2 0x5fc34a40458002) (w 0x116022867680d7 0x12fc4b2870d0ac5 0x14a4283850303d6 0x25944488562811f))))) (q (q (q (q (w 0x199433085f70e16 0xabc04784e50afa 0x58c022408f8a52 0x100a022c0010286) (w 0x19d2059c3e30336 0x3461f183e90336 0x206a06fc17f0271 0xdec00b40e18002)) (q (w 0x24200bc4f300aa 0x9407585cd0e6a 0x6f435284570e4a 0xa2c0fc8675014a) (w 0x25436986c50de6 0x4022834301c2 0x109c2e2891c8123 0xa2c33a80a5001e))) (q (q (w 0x41a180b30d76 0x173422c802481cf 0x954075801a81eb 0x624363872503f2) (w 0x1b1a00dc001055e 0x6c1f48a9306be 0x12400b84348037 0x6c1f4843b004a)) (q (w 0x39c14580f50cea 0x1141a180e1012a 0x209a00bc0010122 0x3d433a86f5014a) (w 0x1b3c36187a70516 0x1141a180e1002e 0xcdc0194017812a 0x5e3398045002e)))) (q (q (q (w 0x264200dc0e10c79 0x246000884f0efe 0xd0c04883870049 0x5e0458045002e) (w 0x158c18f8a9d016d 0xfa4317865510ee 0x22e00080de808b 0x23a05bc4530091)) (q (w 0x5fa047c0011562 0x1a2434e80df8002 0x21dc21d8a6a81cf 0x3ac21340f786a2) (w 0x1aa07cc001028a 0x44ac406b8002 0x15c0e686f681fb 0x3e202bc4ab103a))) (q (q (w 0xfcc15f40f98e3e 0x62083c0010336 0x1ed430383170716 0x3ac07986990e4a) (w 0x5240a380ed0146 0x18bc31285c90c1e 0x1b1433a834301ee 0x4245802f0f46)) (q (w 0x20a410786c68033 0x42408f807d0d32 0x9cc53283f70626 0x1e8c00c80550686) (w 0x1c0a1802f0d8a 0x124200cc0010916 0x1ed203ec8a90802 0xa5428b80eb0716)))))) (q (q (q (q (q (w 0x28e01981e50942 0x170431280f70cf9 0x3b600c86751332 0x3ac024843b1289) (w 0x2724532831306f6 0x294076805504e6 0x12a00cc6750032 0x179432085a50146)) (q (w 0x7e44cc85c30b8a 0x1a8c2f282b48097 0x116422b85c30dea 0x3ac02488c30122) (w 0x9cc53283f70626 0x7e41a1804b00aa 0x22433a80191192 0x3dc1f480f88033))) (q (q (w 0x22941df404b8686 0x1b3c23b80910d96 0x1c0a183430096 0x19d401786bb014a) (w 0x6436980890002 0x218200cc0010ec2 0x22042e2850f0e16 0x96405289991152)) (q (w 0x1bbc29486ec8097 0xb5c01e40a38a26 0x5f440683810f9a 0x110434c80bf0d8e) (w 0x1dcc18380550876 0x441c780c3025e 0x1aec3d186c103de 0x19d42458143005e)))) (q (q (q (w 0xf603286768023 0x1614009812d0135 0x153c1f4838f00c6 0x122c0a1802f007a) (w 0x19d400c8011014a 0x1045258194807b 0x10ec312849506f6 0x26fc30980130c1e)) (q (w 0xf436680b3003e 0x6433a8011014a 0xc4443140118916 0xf62ad82710586) (w 0x14a412c852f0ff5 0x18e376868d0dde 0x2b2008c0cf0021 0x4406e409b8162))) (q (q (w 0x15e437a40118002 0x190442088311436 0xf8c2e1843b0bca 0xe3c032872f0b0a) (w 0x196052867701f6 0x149c2898a9702cd 0x116c250876b0b16 0x29403284eb025a)) (q (w 0x6400888c903f2 0x1a404d868e80cb 0xf4023800d0de6 0x23240a180650cea) (w 0x37433880190022 0x3600089590002 0x13e4365822b0e45 0x461a180e10422))))) (q (q (q (q (w 0x56c23b86cb0239 0x11142a540198086 0x9e013800c807b 0x3c2032c03b0cf1) (w 0xf8c21d867701f6 0x56c1c382570936 0x19bc0218675014a 0x3400c8001005e)) (q (w 0x360448671004e 0x1c20e805f1391 0x23fc09b4019870e 0x343364027814e) (w 0x44c03a8152801b 0x1504194405f8002 0x1a2a034c0010426 0x17c004881300ba))) (q (q (w 0x22f43b5409b800e 0x15c0e98a4f01c6 0x13ac31c8872814f 0x32056c5cd01ea) (w 0x9ec22d409b8136 0xb441c2877c8163 0x2c425380c50ea2 0x42ca80a709d6)) (q (w 0x2f44d98152814f 0x4187895d0012 0x76414480628163 0x24c03680c7003e) (w 0x3fc0b8815314c6 0x433a82130012 0x153c10786a0803f 0x1a92031c6cd0dda)))) (q (q (q (w 0x34c0fc854b00b6 0x7c2398063071e 0x2c404d867f0cea 0x1a4347401f801a) (w 0xe3c40c81290d46 0x1b3c37486f50de6 0x2c433a80fd003e 0x3404d80a701ba)) (q (w 0x16a431d401f8002 0x1cb41d840638bc2 0x7e403186210c5e 0xdec07583350a72) (w 0x19d4049815506f2 0x204c02e80290376 0x37400f81590a82 0x4053800d0136))) (q (q (w 0x64c118401f9192 0x28a031c00102ae 0x502034c1f9026e 0x1b6376868d04b2) (w 0x1a8204dc3e30335 0x14a403040a38072 0x1b5434d86d30896 0x163c2e5890880c3)) (q (w 0x15c3b584a7015a 0x42758595025a 0x52c2968272814f 0x1c27888050226) (w 0x2c600088ef0686 0x9042ef8a1900d9 0x33c33a8a630146 0x28b406e817700c2))))))))) (q (q (q (q (q (q (q (q (w 0x7c0b980a70162 0x44ac8001001a 0x18603386a4803f 0x126a033c00106ed) (w 0x41bc406d8002 0x2c60008374814f 0x55205fc00102a5 0x43d940c38002)) (q (w 0x31e0008600818b 0x232a069c001133d 0x43f040dd8002 0x3b6000871c81c7) (w 0x289a079c00106cd 0x43b440f58002 0x3ee00088e681f3 0x214a07fc00107fd))) (q (q (w 0x439241098002 0x44e00084d08217 0x1afa08bc0011419 0x40b8411d8002) (w 0x8e0008022823f 0x151a090c0011009 0x40dd41238002 0x49e0008130824b)) (q (w 0xd2a096c0010979 0x4064412f8002 0x4c600084128193 0x6ba099c00102a1) (w 0x416e41398002 0x26e04d8a628003 0x19d200fc01f0cf1 0x47c004413b8086)))) (q (q (q (w 0x7e032801e8283 0x30a032c03b0d9d 0x10c0ad80bf0c62 0x128409b83368287) (w 0xbc00f866e828b 0x1f442768050803f 0x3e420383b71336 0xe1c07d806d04ae)) (q (w 0x20e4185857480a3 0x14408484c501c2 0xee402080630342 0x5ec0178047070e) (w 0x3607e800d003e 0x7e1f4810110ed 0x17d4239862b01ed 0x1a9c3ea862306be))) (q (q (w 0xdfc07f405184aa 0x29a031c1750272 0x106402a8305066a 0x183c30c8149079a) (w 0x3e631786250b92 0x209a07dc2a7149d 0x2a3207fc253013a 0x1d9400f41018f2a)) (q (w 0x13ac05a827f0cea 0x209406881690d72 0x1ab435582350d6e 0x40200fc00d002e) (w 0x1ae03586ef013a 0xfb452580b90e9d 0x8d43448741032a 0x210a04ec0130aee))))) (q (q (q (q (w 0xf1c0a280ab032e 0x183c333870b0e7a 0x2ae2f785f30bb2 0x173c25181e102d5) (w 0xbac17782a913d2 0x9540fc838f0156 0x4141a181228157 0x16a40ee873e8173)) (q (w 0x40615785f70bc2 0x186a091c4a10065 0x199c08640138026 0xacc31786250bc2) (w 0x14a421083930562 0x2d414586df0db2 0x23b4009410d83f2 0xe4322843b0c56))) (q (q (w 0x128405686d9026e 0x34400686c900ae 0x414070810a8027 0x1b6434e81478686) (w 0x4c36f805b041e 0x1b6c068810d0cea 0x5c35686dd0d92 0x36404e4013801a)) (q (w 0x1b7411a842b1056 0x6a04ec3870916 0x11c23b83430d96 0x34642a80e68037) (w 0x14a400d86d907b2 0x11c33a809d0dbe 0x1b7435681f90026 0x4e00680170d92)))) (q (q (q (w 0x2d405680810d99 0x1b32040c00d00ae 0x10ec220837b004a 0x1b54294864f0e2e) (w 0x87c36780b30102 0xa3a012c00d0da6 0x144c0f2852701f6 0x17642f186670e7a)) (q (w 0x2060fc827f0bde 0x17dc30f807706a5 0xe3c09b86470c8a 0x2d405686750dda) (w 0x4c02b84a10102 0x27611a800d004a 0x3400b801f0d65 0xf8c0b4867e803f))) (q (q (w 0x1bba059c2550336 0x35402880ab028e 0x2002028c6750dea 0x209c08083c50c8e) (w 0x2cc33a805102d2 0x14600f81f904aa 0x25e41c981df1225 0x66c14583e30dda)) (q (w 0x41408540ab855e 0x39e02e84f28167 0xcfc17088cf0385 0x1f0423f81210952) (w 0x38405980e70092 0x105400383430066 0x178c01b80268067 0x4042f780a10c8e)))))) (q (q (q (q (q (w 0xabc0fc8963104e 0x27a427385f0804f 0x18d42e785fd0b46 0x7b424940378c66) (w 0x18ac32d89650143 0x191c32286670bee 0x93c01b84a300d2 0xf941f3802704a2)) (q (w 0xcc37682d50072 0x1bcc37c80ab0cea 0x7e404e801f00a2 0x7e0098235004a) (w 0x22fa012c3870a99 0x1c3c34384ed080e 0x9436a85290252 0x6c33a86cd071e))) (q (q (w 0x5c3558047070e 0x4c12a801f001a 0x15c2508080802f 0x6241868098804f) (w 0xce12a800d00d6 0xabc047843b0fd9 0x6c33a80330a52 0x5c0138047070e)) (q (w 0x5e00f801304aa 0xf434980df0d49 0x1bb437c838f01fe 0x11c00d80250cea) (w 0x7c00b86d303f2 0x1b6a009c00d0026 0x2ec17440178076 0x2b4374816b03c2)))) (q (q (q (w 0x51432385f70f4e 0x5c01d80ad0dd2 0x19409d80570942 0x7e11a800d0026) (w 0x23e428981230dd1 0x1bd429481010c8e 0x7e409d82550076 0x4c032801f002e)) (q (w 0xec3794017801a 0x193200bc013002e 0x10ec2948567018e 0x1b436686d507c6) (w 0xe1c00d802504ae 0x3411a86d3043e 0x5c009813b02b6 0x13d44d088f6803f))) (q (q (w 0x1b6440c80d0804f 0xce36f801b0a52 0x40432a806f0acd 0xcc12a867f0a52) (w 0x19f40ad80270276 0x340098017003e 0x284176400d8112 0x4e2f786250cb6)) (q (w 0x892006c0fd0019 0x19ba00bc95f105e 0xbf4083400d801a 0x214072401f8346) (w 0x3604a800c804f 0x260a019c211102d 0x1a2201bc5f506f6 0x1b7a01dc6d9151a))))) (q (q (q (q (w 0xf636e86db0682 0x32028c2050019 0xb1c0064057857a 0x1a6162800c80cb) (w 0x32035c1bf0019 0x464006406f8236 0x216081800c8103 0x32047c1110019)) (q (w 0xa8400640998582 0x286166800c813b 0x32055c2a50019 0x31400640b38536) (w 0x3163dd800c8177 0x32063c8710019 0x254400640d19232 0x39e076800c81cb))) (q (q (w 0x32076c4d90019 0x1fcc00640fb942e 0x40614e800c81ff 0x3207ac0f50019) (w 0x220c00641038eaa 0x5600a800c820b 0x32083c5350019 0x1ee4006410b8e62)) (q (w 0x4463db800c821b 0x3208ac1150019 0x13ec00641198a86 0x136026800c8237) (w 0x3200ec01d0019 0x4b4006412393e2 0x4de1da800c825b 0x320a2c3610019)))) (q (q (q (w 0xe9c00641338266 0x36164800c828f 0x2302032c0650329 0x25c33a414980ae) (w 0x112c549409783ee 0x1b1c34c87a30d86 0x42c0ca414b8d8a 0xe1c19e410b89d6)) (q (w 0x3fc178414f86f6 0x1942df415180ae 0x19ca032c031155a 0x9436d41538266) (w 0x1022012c6dd07d2 0xc1445383350f16 0x1a9443580ef0cb2 0x9fc3768077071e))) (q (q (w 0x4cc4cc85c10bde 0x1e442eb4077814a 0x201c0f481e30476 0x9543c9827e81df) (w 0x2b403b81e90cfa 0x2d433a80a502a6 0x1de337866d01fa 0x14b2025c3ed0095)) (q (w 0x1be532827300de 0x229c20c82f90925 0x19ca05ac44107ca 0x7c03c813381de) (w 0xe04069401f80aa 0x201c313818c80f3 0x9dc03c83fd0ce6 0x234a03cc30f0336))))))) (q (q (q (q (q (q (w 0x26fc1f180dd121e 0x16f446a40d3871e 0x34c36c818d049a 0x154426182110022) (w 0x1e5c2e18641014a 0x1be206ec9990b8a 0x3e36f80d5001e 0x1240c386cb01b5)) (q (w 0xc4c1c0880d0f42 0x44413989c914ca 0x1a72024c34301c2 0xf94009403d807a) (w 0x1f410b82bb07ce 0x63412a87a7009e 0x384088800f007a 0x171405283430036))) (q (q (w 0x3744cc85c10c4a 0x1e9c0c640138cea 0x21ac18d80b50db6 0x1f0c007854f071e) (w 0xd42e185c10c4a 0x19d44cc85c5014a 0x1be412a818c801f 0x1d34125403d8dbe)) (q (w 0xee36c86dd0076 0x1bb406f838f0299 0xec0c68255100e 0x3c2458257007a) (w 0x374009803507c6 0x170c2e287c30f2e 0x1e433a80a51332 0xf4400f400f80ee)))) (q (q (q (w 0x12842b7401380aa 0x19a400b895f0236 0x19cc3c78677071e 0x154426182110022) (w 0x4ca008c675014a 0x4c02a801b0092 0x1bd409586f8802f 0x16c36e401b8dbe)) (q (w 0x1bb200fc6d90db6 0x271a01dc6e90256 0x2c40338335060a 0xf602a80f9029e) (w 0xf416a82550105 0x6c00f803b071e 0x69c335401b814a 0x19cc07780df0cee))) (q (q (w 0x5c00d8127066a 0x4c33a80a50022 0x3c02a81e903c6 0x3dc33c400f80ee) (w 0x170431280fd0cfa 0x4606786751332 0x4e37780d5137d 0xf9c2a7838f0169)) (q (w 0x170431285c30f86 0x1140d58562802f 0x124437685290ace 0x1c2c2e48017137e) (w 0x170431285c50f2e 0x19240068194802f 0x248404d86a3021a 0x5c3748a71071e))))) (q (q (q (q (w 0x29407e80110026 0x1e5c2e187c300ee 0x33c33a89990b8a 0x2a3434a4011801e) (w 0x1a32009c6ef0df2 0x4e200bc6ed0096 0x26fc03083e30302 0x4c00b838f1242)) (q (w 0x441c38019025e 0x17143e1870b0f2e 0x3f403b89990b86 0x19d405280cd09e2) (w 0x1ba008c00f019e 0x16c33c4007800e 0x4e33e86770cfe 0x19441c3812f0cd1))) (q (q (w 0x19f4274838f0026 0x4402a80070cee 0x3f406784f10cea 0x19b403b800f019a) (w 0x1b7a003c0950cde 0x5240ca400f803e 0x4e0af80068023 0x4a00bc737000d)) (q (w 0x4e00b80070116 0x572005c0a10015 0x134c01140118022 0x43c01780e11072) (w 0x1b44f78331064e 0x440ad8257070e 0x34401f810f03e6 0x1e003815b0026)))) (q (q (q (w 0x22008c31502c9 0x21404f4013822a 0x4e0098006802f 0x26940c880ff0859) (w 0x11d417182fd0422 0x1f7409a818b015a 0xe741cc8073017e 0x1d41a1813101ea)) (q (w 0x2843be40198f6a 0x2042ad80108037 0xaa008c0c1011e 0x7e04980af14c6) (w 0xcc07185bb1489 0x1c02e826d09d6 0x44c26b80aa8047 0xc3c44d839700fe))) (q (q (w 0x1c00980bd142a 0x4f401280388057 0x2032012c6db0db2 0x7d43f581b5004e) (w 0x26c05480650a9a 0x9e00380fd01da 0xa9c415803700f5 0x13ac525858f032a)) (q (w 0x293c2fb85ba806f 0x11b424883bd0c5e 0x3b401380370876 0x2c01280cd09e2) (w 0x19d4486867901fa 0xe4377400b81fa 0x18bc2fb807b0576 0x28b40e884910146)))))) (q (q (q (q (q (w 0x19a2013c675001e 0x784337867d0196 0x18bc2fb85e10bae 0x47c53184470922) (w 0x9e33a800f004e 0x47c239850d0d45 0x1bd41c781290d1e 0x9c36186e90de6)) (q (w 0x1c07e800b001e 0x1c00980190cea 0x1b02005c0950056 0x184c3148019803e) (w 0x19d4057809304de 0x1bcc1c7840a803f 0x23421d801f0dd2 0x12fc263819500d2))) (q (q (w 0x12e404d80d9001e 0x19d4049884b06e6 0x4941bd857f009a 0x17406180af0316) (w 0xa4180800300a6 0x3400d84d70486 0x29c0c581190172 0x3240578029024a)) (q (w 0x90c2bf804d0186 0x2c002826d00ba 0x3140034003800e 0x1cb400c802c8017) (w 0x12c40188619036a 0x207408585ef0be6 0x1df401280b30046 0x20407580cd01da)))) (q (q (q (w 0x3f4071826d010a 0x17418980a7066a 0x2c008804d0cea 0x19da006c0070006) (w 0x18641be400f8e5a 0xcd433a800d001e 0xc4c008837b014e 0x17404080eb01c6)) (q (w 0xe00380030016 0x8404f81410ba9 0x56c09b80bf0186 0xe0038003002e) (w 0x24cc06684af08fd 0x741a1812105fa 0x36054811c8017 0x6541d283c10081))) (q (q (w 0x3e028807f00e2 0x198c2c081850d29 0x104272824106f6 0x15c0a581951352) (w 0x103c007809d054e 0xbc33a80fd0136 0x2c239846f01ca 0x34067801d002a)) (q (w 0xbc00980070006 0x5440ca400b8006 0x212c072831d1352 0xa405384d509ae) (w 0x1408c805d0486 0xc01780070016 0x4dc0bb8a1e800b 0x2e004802f04d2))))) (q (q (q (q (w 0x3600380c50009 0x11c2007c1770a81 0x1bbc34686ed04b2 0x186438587590d82) (w 0x298c24886250c52 0xbc00e80fd0cea 0x3f41c7813e8023 0x51c36186e90d1e)) (q (w 0xbc33a82e50022 0x34007801d08e6 0x140758081010a 0x160018007019e) (w 0x264043880f0201 0x56c017814301d2 0x8409b88eb106a 0xc00380bf0186))) (q (q (w 0x34a006c00502b6 0x187453187970c86 0x1a8c374835901e2 0x204c04980d7028e) (w 0x4ec0ad82e5018a 0x204042847301d6 0x140068043003a 0x312001c0070006)) (q (w 0x340ad80030a82 0x283a001c005000e 0x2ac08384db09de 0x11c00140058246) (w 0xd0c0488130801b 0x1532007c0130006 0x4600183870066 0x1d0436c872b0db9)))) (q (q (q (w 0x5e06c86890dbe 0x1450884a71565 0x33409180ab020e 0x141c2568598800b) (w 0x25a00cc3871566 0x6442f781050cce 0x640f581f50bae 0x3f400b800500d6)) (q (w 0x19d40668011001e 0xd2002c003001a 0x1ec2f9825707c6 0xa9c0498675002e) (w 0x18c05b866f01f6 0x5d4081812d028a 0x1c0018013000a 0xe1c0924005812a))) (q (q (w 0x1400180070486 0x2bc09b8008800b 0xc0bc80c7017e 0x422002c005000e) (w 0x17c07980fd070e 0x5407380fb00b2 0x840bd802f0026 0xc003883d14b2)) (q (w 0x31c000800a801b 0x20f452c8021001a 0x140a000c003000e 0xc9c198811709aa) (w 0x3f41c382570212 0x23ac05580090176 0x840218003026e 0x140ad80bf0186)))))))) (w 0x1c06280070002 0xc1c380070772 0x112 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h87 h95 h103 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u23 := (R (R (R Z3900 u8 8) u72 72) u87 87)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u53 := (R u63 (R u55 (R u23 Z2821 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have u115 := (R (R (R Z3912 u8 8) u51 51) u72 72)
  have u117 := (R (R (R Z3913 u8 8) u53 53) u72 72)
  have u120 := (R (R (R Z3914 u8 8) u56 56) u72 72)
  have good : Claims4 f s2522864 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1262,Z2262,Z3639⟩,⟨(R Z484 u2 2),Z1438,(R u127 (R u103 Z2422 103) 127),Z3918⟩,⟨Z646,(R u98 Z1739 98),(R u120 Z2904 120),Z646⟩,⟨Z819,(R u120 (R u103 Z2040 103) 120),(R (R Z3201 u61 61) u64 64),Z819⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),Z2303,Z3741⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),Z2488,Z3951⟩,⟨Z666,(R u34 Z1812 34),(R Z2960 u125 125),Z666⟩,⟨(R (R Z964 u81 81) u87 87),(R Z2114 u97 97),Z3327,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1381,Z2332,Z3835⟩,⟨Z556,Z1529,(R (R (R Z2670 u50 50) u51 51) u56 56),Z4040⟩,⟨Z723,(R u117 Z1888 117),Z3007,Z723⟩,⟨(R u117 Z1069 117),Z2166,Z3460,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z408 1),Z1412,Z2368,Z3876⟩,⟨Z613,Z1551,(R (R u117 Z2751 117) u125 125),Z4114⟩,⟨Z781,(R u98 Z1943 98),Z3071,Z781⟩,⟨(R u55 (R u23 Z1136 23) 55),Z2222,Z3579,(R u55 (R u23 Z1136 23) 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1273,Z2269,Z3661⟩,⟨Z497,Z1444,(R u127 (R u103 Z2428 103) 127),Z3925⟩,⟨Z651,(R u103 Z1777 103),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z651⟩,⟨(R Z828 u72 72),(R u120 Z2054 120),(R (R Z3224 u125 125) u128 128),(R Z828 u72 72)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1328 82),Z2313,Z3760⟩,⟨Z539,Z1501,(R u115 Z2623 115),Z3964⟩,⟨Z694,(R u98 Z1828 98),Z2966,Z694⟩,⟨(R u18 Z982 18),(R u34 Z2122 34),Z3339,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1392 u95 95),Z2343,Z3848⟩,⟨Z560,Z1534,(R u115 Z2681 115),Z4050⟩,⟨(R (R Z749 u31 31) u47 47),(R u117 Z1898 117),(R Z3015 u114 114),(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),Z3467,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1423,Z2374,(R (R Z3895 u8 8) u72 72)⟩,⟨Z617,(R (R Z1628 u31 31) u64 64),(R (R (R Z2776 u50 50) u53 53) u56 56),Z4124⟩,⟨Z789,(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64),Z789⟩,⟨(R u55 (R u23 Z1148 23) 55),Z2229,Z3595,(R u55 (R u23 Z1148 23) 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1282 u81 81),Z2273,Z3718⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3937⟩,⟨Z656,(R u103 Z1790 103),(R (R Z2933 u59 59) u61 61),Z656⟩,⟨(R u82 Z907 82),Z2077,(R Z3229 u128 128),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1334 82),Z2324,Z3765⟩,⟨Z544,Z1507,(R u115 Z2635 115),Z3971⟩,⟨Z701,(R u98 Z1839 98),(R Z2990 u50 50),Z701⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3417,(R u82 Z1000 82)⟩⟩,⟨⟨Z282,Z1399,Z2358,Z3861⟩,⟨Z588,Z1539,Z2693,Z4062⟩,⟨Z761,(R u34 Z1917 34),(R u127 (R u115 Z3049 115) 127),Z761⟩,⟨(R u82 Z1108 82),Z2200,Z3496,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1427,Z2379,(R (R Z3902 u8 8) u72 72)⟩,⟨Z628,(R (R Z1654 u95 95) u128 128),(R u117 Z2787 117),Z4138⟩,⟨Z804,(R (R u103 Z2005 103) u119 119),(R Z3119 u128 128),Z804⟩,⟨(R u120 Z1223 120),Z2250,Z3615,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1290 18),(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨Z518,Z1479,(R Z2484 u128 128),Z3944⟩,⟨Z660,(R u34 Z1800 34),Z2940,Z660⟩,⟨(R u23 Z922 23),Z2097,Z3318,(R u23 Z922 23)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R Z2328 u125 125),Z3813⟩,⟨Z548,Z1515,(R (R u115 Z2643 115) u119 119),Z3980⟩,⟨Z719,(R u103 Z1880 103),Z2997,Z719⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),Z3439,(R u82 Z1010 82)⟩⟩,⟨⟨(R u23 Z317 23),Z1404,Z2363,Z3868⟩,⟨Z603,Z1545,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4069⟩,⟨(R Z776 u95 95),(R u98 Z1936 98),(R u127 Z3057 127),(R Z776 u95 95)⟩,⟨(R u82 Z1119 82),Z2217,Z3572,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1432,(R u127 Z2414 127),(R (R Z3909 u8 8) u72 72)⟩,⟨Z633,(R u34 Z1719 34),(R u120 Z2795 120),Z4167⟩,⟨Z810,(R (R u103 Z2010 103) u119 119),Z3196,Z810⟩,⟨Z1248,Z2256,Z3620,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,Z2265,Z3641⟩,⟨Z486,Z1439,(R u127 Z2424 127),Z3919⟩,⟨Z647,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z647⟩,⟨Z822,(R u103 Z2042 103),Z3220,Z822⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),Z2306,Z3756⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z3952⟩,⟨Z669,(R u34 Z1815 34),(R Z2961 u125 125),Z669⟩,⟨Z970,(R Z2115 u97 97),Z3328,Z970⟩⟩,⟨⟨(R u65 Z231 65),(R Z1389 u95 95),Z2333,Z3837⟩,⟨Z557,Z1530,(R u120 (R u115 Z2678 115) 120),Z4041⟩,⟨Z724,(R u117 (R u103 Z1892 103) 117),Z3010,Z724⟩,⟨(R (R Z1070 u81 81) u87 87),Z2170,Z3462,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z411 1),Z1413,Z2369,Z3878⟩,⟨Z614,Z1552,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4115⟩,⟨Z783,(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z783⟩,⟨(R u55 (R u23 Z1139 23) 55),Z2223,Z3589,(R u55 (R u23 Z1139 23) 55)⟩⟩⟩,⟨⟨⟨Z88,Z1274,Z2270,Z3670⟩,⟨Z498,Z1446,Z2435,Z3929⟩,⟨Z652,(R u115 (R u103 Z1778 103) 115),(R (R u120 Z2911 120) u128 128),Z652⟩,⟨(R Z829 u72 72),Z2064,(R (R Z3225 u125 125) u128 128),(R Z829 u72 72)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),Z2315,Z3762⟩,⟨Z541,Z1502,(R u115 Z2624 115),Z3965⟩,⟨Z695,(R u98 Z1836 98),Z2968,Z695⟩,⟨(R u18 Z985 18),(R u34 Z2135 34),Z3341,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1393 u95 95),Z2345,Z3854⟩,⟨Z562,Z1535,(R u115 Z2682 115),Z4054⟩,⟨Z752,Z1905,(R Z3016 u114 114),Z752⟩,⟨(R u18 Z1095 18),(R (R Z2195 u47 47) u59 59),Z3488,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1424,Z2375,(R (R Z3896 u8 8) u72 72)⟩,⟨Z618,(R (R Z1629 u31 31) u64 64),(R u120 (R u117 Z2781 117) 120),Z4130⟩,⟨Z790,(R u103 Z1986 103),Z3111,Z790⟩,⟨Z1182,Z2230,Z3596,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1283 u81 81),Z2274,Z3719⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3938⟩,⟨Z657,(R u115 (R u103 Z1791 103) 115),(R (R Z2934 u59 59) u61 61),Z657⟩,⟨(R u82 Z910 82),Z2080,(R u127 Z3258 127),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1337,(R Z2325 u125 125),Z3773⟩,⟨Z545,Z1509,(R u115 Z2636 115),Z3972⟩,⟨Z704,(R u98 Z1840 98),Z2992,Z704⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3432,(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1400,Z2359,Z3863⟩,⟨Z590,Z1540,(R u117 Z2732 117),Z4063⟩,⟨(R Z773 u95 95),(R u34 Z1918 34),(R u127 Z3051 127),(R Z773 u95 95)⟩,⟨(R u82 Z1109 82),Z2205,Z3553,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z441 65),Z1428,Z2380,(R (R Z3903 u8 8) u72 72)⟩,⟨Z630,(R (R Z1655 u95 95) u128 128),(R u117 Z2788 117),Z4139⟩,⟨Z806,(R (R u103 Z2007 103) u119 119),(R Z3120 u128 128),Z806⟩,⟨(R u120 Z1226 120),Z2252,Z3616,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨Z519,Z1481,(R Z2485 u128 128),Z3945⟩,⟨Z663,(R u34 Z1801 34),Z2947,Z663⟩,⟨Z951,Z2102,Z3321,Z951⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1366 u31 31) u59 59),Z2329,Z3816⟩,⟨Z550,Z1516,(R (R u115 Z2645 115) u119 119),Z4034⟩,⟨Z720,(R u117 (R u103 Z1881 103) 117),Z2998,Z720⟩,⟨(R u82 Z1011 82),(R u98 Z2158 98),Z3445,(R u82 Z1011 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1406,Z2364,Z3873⟩,⟨Z604,Z1546,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4070⟩,⟨Z777,(R u98 Z1937 98),(R u127 (R u115 Z3061 115) 127),Z777⟩,⟨(R u82 Z1120 82),Z2218,Z3574,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1433,(R u127 (R u103 Z2416 103) 127),(R (R Z3915 u8 8) u72 72)⟩,⟨Z634,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2799,Z634⟩,⟨Z813,Z2011,(R (R Z3198 u61 61) u64 64),Z813⟩,⟨Z1251,Z2257,Z3632,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,Z2266,Z3642⟩,⟨Z489,Z1440,(R u127 (R u103 Z2425 103) 127),Z3923⟩,⟨Z648,Z1746,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z648⟩,⟨(R Z825 u72 72),(R u120 (R u103 Z2043 103) 120),Z3221,(R Z825 u72 72)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),Z2309,Z3758⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R u117 (R u115 Z2525 115) 117),Z3959⟩,⟨Z670,(R u98 Z1826 98),(R Z2964 u125 125),Z670⟩,⟨(R u18 Z972 18),(R Z2116 u97 97),Z3333,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1390 u95 95),Z2339,Z3840⟩,⟨Z558,Z1532,(R u120 (R u115 Z2679 115) 120),Z4048⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1893 103),(R Z3012 u114 114),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1087 18),Z2174,Z3463,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1414,Z2370,Z3879⟩,⟨Z615,Z1606,Z2753,Z4122⟩,⟨Z784,(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z784⟩,⟨(R u55 (R u23 Z1142 23) 55),Z2224,Z3591,(R u55 (R u23 Z1142 23) 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1277,Z2271,Z3690⟩,⟨Z504,Z1447,(R (R Z2456 u47 47) u64 64),Z3930⟩,⟨Z653,(R u103 Z1779 103),Z2912,Z653⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2065,(R (R Z3226 u125 125) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z139,(R u82 Z1331 82),Z2320,Z3763⟩,⟨Z542,Z1503,(R u115 Z2628 115),Z3966⟩,⟨Z698,(R u98 Z1837 98),Z2978,Z698⟩,⟨(R u82 Z997 82),(R u34 Z2137 34),Z3375,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2356,Z3858⟩,⟨Z564,Z1536,(R u120 Z2690 120),Z4055⟩,⟨Z754,(R u34 Z1906 34),(R Z3017 u114 114),Z754⟩,⟨(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3491,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1425,Z2377,(R (R Z3897 u8 8) u72 72)⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),(R u120 (R u117 Z2782 117) 120),Z4131⟩,⟨Z793,(R u103 Z1989 103),Z3112,Z793⟩,⟨(R u23 Z1184 23),Z2233,Z3613,(R u23 Z1184 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1285 u81 81),Z2276,Z3722⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3939⟩,⟨Z658,(R u115 Z1792 115),(R (R Z2935 u59 59) u61 61),Z658⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2091,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R Z2326 u125 125),Z3774⟩,⟨Z546,Z1510,(R (R u115 Z2641 115) u119 119),Z3978⟩,⟨Z713,Z1852,Z2994,Z713⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),Z3434,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,Z1401,Z2361,Z3864⟩,⟨Z596,Z1541,(R u117 Z2736 117),Z4064⟩,⟨(R Z774 u95 95),(R u34 Z1924 34),(R u127 (R u115 Z3055 115) 127),(R Z774 u95 95)⟩,⟨(R u82 Z1113 82),Z2211,Z3559,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1429,Z2381,(R (R Z3907 u8 8) u72 72)⟩,⟨Z631,(R (R Z1656 u95 95) u128 128),(R u120 Z2793 120),Z4140⟩,⟨Z807,(R (R u103 Z2008 103) u119 119),(R Z3122 u128 128),Z807⟩,⟨(R (R Z1229 u72 72) u87 87),Z2253,Z3618,(R (R Z1229 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3737⟩,⟨Z522,(R Z1494 u95 95),(R Z2486 u128 128),Z3946⟩,⟨Z664,(R u34 Z1810 34),Z2948,Z664⟩,⟨(R u115 Z952 115),Z2103,Z3323,(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),Z2330,Z3823⟩,⟨Z551,Z1527,(R (R u115 Z2646 115) u119 119),Z4035⟩,⟨Z721,(R u103 Z1882 103),Z3003,Z721⟩,⟨Z1021,(R u98 Z2160 98),Z3456,Z1021⟩⟩,⟨⟨(R u103 Z344 103),Z1407,Z2365,Z3874⟩,⟨Z609,Z1547,(R (R u117 Z2749 117) u119 119),Z4077⟩,⟨Z778,(R u98 Z1938 98),(R u127 (R u115 Z3062 115) 127),Z778⟩,⟨(R u23 Z1130 23),Z2220,Z3575,(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z450 65),Z1436,(R u127 Z2418 127),(R (R Z3916 u8 8) u72 72)⟩,⟨Z643,(R u98 Z1735 98),(R u120 Z2897 120),Z643⟩,⟨Z815,(R (R (R Z2034 u8 8) u39 39) u56 56),(R (R Z3199 u61 61) u64 64),Z815⟩,⟨(R Z1259 u17 17),Z2258,Z3633,(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1268,Z2267,Z3651⟩,⟨Z491,Z1441,(R u127 Z2427 127),Z3924⟩,⟨Z650,(R (R (R Z1769 u33 33) u39 39) u51 51),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z650⟩,⟨(R Z827 u72 72),(R u120 (R u103 Z2045 103) 120),Z3223,(R Z827 u72 72)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),Z2311,Z3759⟩,⟨Z532,Z1500,(R u115 Z2622 115),Z3960⟩,⟨Z671,(R u98 Z1827 98),Z2965,Z671⟩,⟨(R u18 Z981 18),(R u34 Z2119 34),Z3337,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1391,Z2341,Z3841⟩,⟨Z559,Z1533,(R u120 (R u115 Z2680 115) 120),Z4049⟩,⟨(R (R Z748 u31 31) u47 47),(R u117 (R u103 Z1894 103) 117),(R Z3013 u114 114),(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),Z3465,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1421,Z2371,Z3881⟩,⟨Z616,Z1617,Z2773,Z4123⟩,⟨Z787,(R u98 Z1949 98),(R (R Z3094 u59 59) u64 64),Z787⟩,⟨(R u55 (R u23 Z1145 23) 55),Z2228,Z3593,(R u55 (R u23 Z1145 23) 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1280,Z2272,Z3716⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),(R Z2457 u47 47),Z3931⟩,⟨Z654,(R u115 (R u103 Z1789 103) 115),Z2922,Z654⟩,⟨(R u82 Z906 82),Z2076,(R (R Z3227 u125 125) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u82 Z1332 82),(R Z2323 u125 125),Z3764⟩,⟨Z543,Z1504,(R u115 Z2634 115),Z3970⟩,⟨Z700,(R u98 Z1838 98),(R Z2989 u50 50),Z700⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3412,(R u82 Z998 82)⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),Z1395,Z2357,Z3860⟩,⟨Z565,Z1538,(R u120 Z2691 120),Z4056⟩,⟨Z755,(R u34 Z1916 34),(R u127 Z3045 127),Z755⟩,⟨(R u82 Z1107 82),Z2197,Z3495,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1426,Z2378,(R (R Z3901 u8 8) u72 72)⟩,⟨Z622,(R (R Z1631 u31 31) u64 64),(R u120 (R u117 Z2783 117) 120),Z4132⟩,⟨Z796,(R u103 Z1991 103),(R Z3118 u128 128),Z796⟩,⟨(R u23 Z1187 23),Z2242,Z3614,(R u23 Z1187 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u81 81),Z2285,Z3724⟩,⟨Z517,Z1478,(R Z2482 u128 128),Z3940⟩,⟨Z659,Z1799,(R (R Z2938 u59 59) u61 61),Z659⟩,⟨Z917,Z2094,Z3317,Z917⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3799⟩,⟨Z547,Z1513,(R (R u115 Z2642 115) u119 119),Z3979⟩,⟨Z718,(R (R (R Z1875 u33 33) u39 39) u53 53),Z2995,Z718⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3437,(R u82 Z1009 82)⟩⟩,⟨⟨(R u23 Z314 23),Z1403,Z2362,Z3866⟩,⟨Z598,Z1542,(R u117 Z2745 117),Z4068⟩,⟨(R Z775 u95 95),(R u98 Z1932 98),(R u127 Z3056 127),(R Z775 u95 95)⟩,⟨(R u82 Z1115 82),Z2212,Z3560,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1430,(R u127 Z2411 127),(R (R Z3908 u8 8) u72 72)⟩,⟨Z632,(R (R Z1657 u95 95) u128 128),(R u120 Z2794 120),Z4165⟩,⟨Z809,(R (R u103 Z2009 103) u119 119),Z3177,Z809⟩,⟨Z1235,Z2254,Z3619,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1305 18),(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨Z525,(R (R Z1495 u95 95) u125 125),(R Z2487 u128 128),Z3950⟩,⟨Z665,(R u34 Z1811 34),(R Z2959 u125 125),Z665⟩,⟨(R u115 Z963 115),(R Z2112 u97 97),Z3325,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1370,Z2331,Z3833⟩,⟨Z555,Z1528,Z2647,Z4039⟩,⟨Z722,(R u117 Z1886 117),Z3004,Z722⟩,⟨(R u117 Z1058 117),(R u98 Z2161 98),Z3458,(R u117 Z1058 117)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z1411,Z2367,Z3875⟩,⟨Z612,Z1548,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4078⟩,⟨Z780,(R u98 Z1942 98),(R u127 Z3063 127),Z780⟩,⟨(R u55 (R u23 Z1133 23) 55),Z2221,Z3578,(R u55 (R u23 Z1133 23) 55)⟩⟩,⟨⟨(R u65 Z452 65),Z1437,(R u127 Z2420 127),(R (R Z3917 u8 8) u72 72)⟩,⟨Z645,(R u98 Z1736 98),(R u120 Z2901 120),Z645⟩,⟨Z816,(R u103 Z2039 103),(R (R Z3200 u61 61) u64 64),Z816⟩,⟨(R Z1260 u17 17),Z2261,Z3637,(R Z1260 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
