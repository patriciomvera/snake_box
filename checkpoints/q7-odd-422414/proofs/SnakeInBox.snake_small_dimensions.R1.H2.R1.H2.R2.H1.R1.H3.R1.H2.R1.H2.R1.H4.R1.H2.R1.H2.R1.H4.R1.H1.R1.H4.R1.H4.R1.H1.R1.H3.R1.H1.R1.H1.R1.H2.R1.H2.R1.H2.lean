import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s791320 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15638143177) (lf 139104597409980) (lf 9518817198302440800262)) (node (lf 14161436819) (lf 133605361377491) (lf 3506545) (lf 14161436819)) (node (lf 18143888220177) (lf 139103322218709) (lf 119857371365406) (lf 18143888220177)) (node (lf 16308986035) (lf 139104127639757) (lf 16913031292) (lf 16308986035))) (node (node (lf 11208351879) (lf 8634004080183119200394) (lf 3359007) (lf 11208351879)) (node (lf 48929945346057) (lf 14832803989) (lf 95667175669776) (lf 48929945346057)) (node (lf 1368227) (lf 123709823844560) (lf 14362632278) (lf 1368227)) (node (lf 12685107357) (lf 1695919) (lf 133055269191766) (lf 12685107357))) (node (node (lf 24740957921293) (lf 1504246261309063238) (lf 3342661) (lf 24740957921293)) (node (lf 120409073868947) (lf 123709622509781) (lf 12482723864) (lf 120409073868947)) (node (lf 58827831894059) (lf 1941733) (lf 119858445107246) (lf 58827831894059)) (node (lf 811075) (lf 134156727894194) (lf 15705350250) (lf 811075))) (node (node (lf 113809185431687) (lf 132506252353743) (lf 3473761) (lf 113809185431687)) (node (lf 1288047087694594070) (lf 1810525) (lf 13087506460) (lf 1288047087694594070)) (node (lf 15906218125) (lf 128108541542600) (lf 128655343566906) (lf 15906218125)) (node (lf 47834058006599) (lf 206715971502168) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1597575) (lf 50033081294923) (lf 3162371) (lf 1597575)) (node (lf 1237015) (lf 8929188018558074372242) (lf 3424633) (lf 1237015)) (node (lf 10805829789) (lf 139103322218653) (lf 128653464518686) (lf 10805829789)) (node (lf 1466519) (lf 139104127393965) (lf 15369617486) (lf 1466519))) (node (node (lf 1122313) (lf 7315497035) (lf 3178789) (lf 1122313)) (node (lf 50029859676187) (lf 1540279456911376406) (lf 117657408552976) (lf 50029859676187)) (node (lf 10773348927599370633250) (lf 1859683) (lf 15435874339) (lf 10773348927599370633250)) (node (lf 12684992669) (lf 1657386792527724592) (lf 126458467762266) (lf 12684992669))) (node (node (lf 95118293082253) (lf 14027448523) (lf 3359055) (lf 95118293082253)) (node (lf 8043618171440365453450) (lf 1794139) (lf 14630469656) (lf 8043618171440365453450)) (node (lf 129205167022219) (lf 1612345848116068390) (lf 126455514972206) (lf 129205167022219)) (node (lf 1859779) (lf 2007157) (lf 128658296356966) (lf 1859779))) (node (node (lf 113811198828687) (lf 123709085524113) (lf 3162467) (lf 113811198828687)) (node (lf 88521357615247) (lf 68725718605853) (lf 123155772080156) (lf 88521357615247)) (node (lf 1360113478899417102) (lf 15906726115) (lf 13826023502) (lf 1360113478899417102)) (node (lf 127008023060679) (lf 1024059) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1597587) (lf 58829174300683) (lf 3350935) (lf 1597587)) (node (lf 47830836371475) (lf 7852433491) (lf 3539321) (lf 47830836371475)) (node (lf 10805813393) (lf 9298154428528259072156) (lf 11677319203) (lf 10805813393)) (node (lf 3959775259) (lf 1974503) (lf 133054732320846) (lf 3959775259))) (node (node (lf 9597722763) (lf 14832738507) (lf 3309863) (lf 9597722763)) (node (lf 87421711769739) (lf 118761685926038) (lf 128652524994576) (lf 87421711769739)) (node (lf 1368103) (lf 8929260084949279064226) (lf 16241680498) (lf 1368103)) (node (lf 1548465) (lf 1990771) (lf 138553095848026) (lf 1548465))) (node (node (lf 43432789811215) (lf 1712209) (lf 3342675) (lf 43432789811215)) (node (lf 103914654638235) (lf 6107586587) (lf 15704342552) (lf 103914654638235)) (node (lf 7315267629) (lf 15503777959) (lf 138550143057966) (lf 7315267629)) (node (lf 1679561) (lf 139104664576213) (lf 131957099724906) (lf 1679561))) (node (node (lf 7674638247921714299016) (lf 50033618231379) (lf 3457383) (lf 7674638247921714299016)) (node (lf 87421510402190) (lf 123709890978005) (lf 131951865233436) (lf 87421510402190)) (node (lf 1450033) (lf 15772442795) (lf 15033983072) (lf 1450033)) (node (lf 127008023044231) (lf 876635) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 4765048839) (lf 120410282221707) (lf 3424537) (lf 4765048839)) (node (lf 10671546503) (lf 14832836821) (lf 9663873040) (lf 10671546503)) (node (lf 1335331) (lf 12986944727638820388896) (lf 1335363) (lf 1335331)) (node (lf 103366643826842) (lf 1925327) (lf 15369683030) (lf 103366643826842))) (node (node (lf 11476885643) (lf 14027432077) (lf 3350935) (lf 11476885643)) (node (lf 120407194820755) (lf 6510288983) (lf 10469212184) (lf 120407194820755)) (node (lf 3288670247) (lf 893029) (lf 11677491246) (lf 3288670247)) (node (lf 1597507) (lf 134706483716275) (lf 131956428636256) (lf 1597507))) (node (node (lf 87420906365067) (lf 62127843434513) (lf 3539287) (lf 87420906365067)) (node (lf 8117414157133615939724) (lf 120960977617098) (lf 86871887822876) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 62129454243913) (lf 119859250413626) (lf 11879686285)) (node (lf 1876173) (lf 206715971502168) (lf 138554572243056) (lf 1876173))) (node (node (lf 10403111059) (lf 102158438020455122562727954) (lf 3375473) (lf 10403111059)) (node (lf 53328528793629) (lf 121510733455517) (lf 102265185058846) (lf 53328528793629)) (node (lf 16174686381) (lf 68727060930667) (lf 15705071722) (lf 16174686381)) (node (lf 14564270279) (lf 8389566573) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1138823) (lf 14564270217) (lf 139104597278908) (lf 1138823)) (node (lf 15944596496403) (lf 133605092909203) (lf 3539313) (lf 15944596496403)) (node (lf 53328528777241) (lf 123709890928797) (lf 123155906297886) (lf 53328528777241)) (node (lf 16308920467) (lf 139104127639725) (lf 117661569302606) (lf 16308920467))) (node (node (lf 13355835527) (lf 8634058123378647646346) (lf 3440927) (lf 13355835527)) (node (lf 10330573015638421454856) (lf 1761367) (lf 102264245534736) (lf 10330573015638421454856)) (node (lf 1400995) (lf 123709823844512) (lf 14631067738) (lf 1400995)) (node (lf 16980091067) (lf 1080992568866095278) (lf 138552827412566) (lf 16980091067))) (node (node (lf 95117487743115) (lf 1504246261309063182) (lf 3195211) (lf 95117487743115)) (node (lf 120409073868939) (lf 123709622509769) (lf 1597464) (lf 120409073868939)) (node (lf 102816082665643) (lf 2007269) (lf 123156980039726) (lf 102816082665643)) (node (lf 1630403) (lf 134156727763122) (lf 16108003440) (lf 1630403))) (node (node (lf 113810124972175) (lf 132506252353741) (lf 3490145) (lf 113810124972175)) (node (lf 1288047087694594062) (lf 53332555817045) (lf 113260167282716) (lf 1288047087694594062)) (node (lf 8707709976289488486540) (lf 131957033566408) (lf 131953878499386) (lf 8707709976289488486540)) (node (lf 56630687948871) (lf 1024115) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1204363) (lf 58829174317131) (lf 3227907) (lf 1204363)) (node (lf 17044108140563) (lf 8929206032956583854226) (lf 3449251) (lf 17044108140563)) (node (lf 10805829777) (lf 139103053717661) (lf 131951999451166) (lf 10805829777)) (node (lf 1368215) (lf 9298240007368016167116) (lf 126457662455886) (lf 1368215))) (node (node (lf 13422895238) (lf 6241787981) (lf 3326245) (lf 13422895238)) (node (lf 50031738740763) (lf 119311441748119) (lf 119856431841296) (lf 50031738740763)) (node (lf 1417379) (lf 106994141370980030466244642) (lf 15436374118) (lf 1417379)) (node (lf 16980091053) (lf 1657386792259289136) (lf 128657491050586) (lf 16980091053))) (node (node (lf 918820095555379338) (lf 13893198023) (lf 3440975) (lf 918820095555379338)) (node (lf 1286173) (lf 6241869907) (lf 15033171992) (lf 1286173)) (node (lf 6862972516324592599178) (lf 15504007367) (lf 128654538260526) (lf 6862972516324592599178)) (node (lf 696397) (lf 8389566579) (lf 131956831289446) (lf 696397))) (node (node (lf 7600842263877932630150) (lf 132506252353681) (lf 3309923) (lf 7600842263877932630150)) (node (lf 87971601793174) (lf 53332555767837) (lf 15369207836) (lf 87971601793174)) (node (lf 1360113478899384334) (lf 15906726059) (lf 14362001475) (lf 1360113478899384334)) (node (lf 118210990497927) (lf 942187) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 873787397950750854) (lf 99740291233316286277107722) (lf 3482023) (lf 873787397950750854)) (node (lf 10671546515) (lf 14564368595) (lf 3187075) (lf 10671546515)) (node (lf 15100813469) (lf 9298167940976408625308) (lf 11678277678) (lf 15100813469)) (node (lf 103916399648923) (lf 1974479) (lf 138552290541646) (lf 103916399648923))) (node (node (lf 10403045515) (lf 15906480331) (lf 3457327) (lf 10403045515)) (node (lf 120407194837147) (lf 118761685827734) (lf 131951059927056) (lf 120407194837147)) (node (lf 10847144904496058220550) (lf 8929278099347788546210) (lf 16912449571) (lf 10847144904496058220550)) (node (lf 1548449) (lf 7852679267) (lf 15369764960) (lf 1548449))) (node (node (lf 43433863553039) (lf 53331750412361) (lf 3359063) (lf 43433863553039)) (node (lf 121506840682651) (lf 121510733439131) (lf 16107044888) (lf 121506840682651)) (node (lf 11879686315) (lf 1044962122311188646) (lf 13087752250) (lf 11879686315)) (node (lf 1745097) (lf 138554908754148) (lf 133056611369066) (lf 1745097))) (node (node (lf 7674638256168252850316) (lf 47834460741651) (lf 3506535) (lf 7674638256168252850316)) (node (lf 1318945) (lf 123709890977997) (lf 138548935098396) (lf 1318945)) (node (lf 62125695688721) (lf 129207851638955) (lf 1876163) (lf 62125695688721)) (node (lf 8486430125394151096454) (lf 876603) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 9597689991) (lf 129207314800843) (lf 3522841) (lf 9597689991)) (node (lf 118208171532423) (lf 16443449557) (lf 85771570872336) (lf 118208171532423)) (node (lf 319523) (lf 1585320401323098144) (lf 1597603) (lf 319523)) (node (lf 103366643761306) (lf 1925295) (lf 126458199326806) (lf 103366643761306))) (node (node (lf 13624369291) (lf 15906611405) (lf 3547567) (lf 13624369291)) (node (lf 102815008776331) (lf 53332287348761) (lf 10603446296) (lf 102815008776331)) (node (lf 1400875) (lf 958565) (lf 13087653934) (lf 1400875)) (node (lf 581699) (lf 134706483585203) (lf 133055940280416) (lf 581699))) (node (node (lf 113809185431691) (lf 62128917192721) (lf 3318163) (lf 113809185431691)) (node (lf 8117414155484147122316) (lf 120960977617050) (lf 10940022812) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 7584161865) (lf 123157785346106) (lf 15906250925)) (node (lf 1876181) (lf 25233883240) (lf 138554706460786) (lf 1876181))) (node (node (lf 14161207443) (lf 120410953392339) (lf 3441009) (lf 14161207443)) (node (lf 18144022437905) (lf 139103053766861) (lf 13087522846) (lf 18144022437905)) (node (lf 16174686353) (lf 110016824868412175078228012) (lf 16107724912) (lf 16174686353)) (node (lf 15638012103) (lf 139104664527037) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1204359) (lf 8560262142083443769480) (lf 139104060407996) (lf 1204359)) (node (lf 29139004497941) (lf 133605361344659) (lf 3252619) (lf 29139004497941)) (node (lf 53328528777233) (lf 139103322218701) (lf 15369224222) (lf 53328528777233)) (node (lf 1089973376418857106) (lf 130307900154029) (lf 119860592590926) (lf 1089973376418857106))) (node (node (lf 11208417415) (lf 1679437) (lf 3473695) (lf 11208417415)) (node (lf 1269787) (lf 1540279456911474758) (lf 9664225296) (lf 1269787)) (node (lf 1466531) (lf 123709823778976) (lf 15033720928) (lf 1466531)) (node (lf 139100906021037) (lf 1657386792527921232) (lf 123159932829786) (lf 139100906021037))) (node (node (lf 95118293049483) (lf 1504246261309030414) (lf 3293515) (lf 95118293049483)) (node (lf 6862900449933387776138) (lf 119311374647496) (lf 13825064984) (lf 6862900449933387776138)) (node (lf 102815948431499) (lf 1892455) (lf 11677769774) (lf 102815948431499)) (node (lf 1663171) (lf 1099011914909499570) (lf 16242221170) (lf 1663171))) (node (node (lf 113810124955787) (lf 123709085556881) (lf 3514795) (lf 113810124955787)) (node (lf 1288047087694561294) (lf 68725987057755) (lf 117658213859356) (lf 1288047087694561294)) (node (lf 1433647) (lf 1925227) (lf 133053390143546) (lf 1433647)) (node (lf 47834057990151) (lf 1024107) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 1335435) (lf 58829979639883) (lf 3293443) (lf 1335435)) (node (lf 17044108140551) (lf 1744981) (lf 3473785) (lf 17044108140551)) (node (lf 123705863954577) (lf 139103053652125) (lf 133051511095326) (lf 123705863954577)) (node (lf 11946737814) (lf 8855504637150434525356) (lf 128656685744206) (lf 11946737814))) (node (node (lf 5033287691) (lf 7315628109) (lf 3162407) (lf 5033287691)) (node (lf 85232590957988797898440714) (lf 118211661586583) (lf 123154966773776) (lf 85232590957988797898440714)) (node (lf 1876141) (lf 133606435250403) (lf 15704809578) (lf 1876141)) (node (lf 16980091037) (lf 132507057660081) (lf 131956025983066) (lf 16980091037))) (node (node (lf 1171471) (lf 13893197967) (lf 3457359) (lf 1171471)) (node (lf 85837127663781805736280084) (lf 6241869851) (lf 1875992) (lf 85837127663781805736280084)) (node (lf 8633859947400709554314) (lf 15504007335) (lf 131953073193006) (lf 8633859947400709554314)) (node (lf 11953940565911115726914) (lf 7852679253) (lf 133056342933606) (lf 11953940565911115726914))) (node (node (lf 82209907429036952849072136) (lf 8855378520966094717072) (lf 3359079) (lf 82209907429036952849072136)) (node (lf 87971601793166) (lf 53332555702301) (lf 126454307012636) (lf 87971601793166)) (node (lf 1360112928808026126) (lf 130307900334283) (lf 14362894422) (lf 1360112928808026126)) (node (lf 127008023109831) (lf 942171) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1105927) (lf 120410416455883) (lf 3547567) (lf 1105927)) (node (lf 118208171532435) (lf 14832804051) (lf 3219847) (lf 118208171532435)) (node (lf 15100813457) (lf 1843297) (lf 12483584058) (lf 15100813457)) (node (lf 102816351084699) (lf 1974447) (lf 119861129461846) (lf 102816351084699))) (node (node (lf 11476787339) (lf 14832771277) (lf 3506479) (lf 11476787339)) (node (lf 120409073885339) (lf 118211594469526) (lf 133050571571216) (lf 120409073885339)) (node (lf 15503515783) (lf 827491) (lf 16912769148) (lf 15503515783)) (node (lf 1450145) (lf 7852679251) (lf 126458870415456) (lf 1450145))) (node (node (lf 43432789794827) (lf 62128917192783) (lf 3424599) (lf 43432789794827)) (node (lf 121508719730843) (lf 121510733373595) (lf 16241279000) (lf 121508719730843)) (node (lf 12684992683) (lf 1908841) (lf 113262180548666) (lf 12684992683)) (node (lf 1876169) (lf 134706416615636) (lf 138554169589866) (lf 1876169))) (node (node (lf 7674638256168252833928) (lf 63228026216531) (lf 3178861) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 139103322218715) (lf 10940039198) (lf 18144022470681)) (node (lf 11879702701) (lf 1062978719843958954) (lf 15435874371) (lf 11879702701)) (node (lf 1646665) (lf 745531) (lf 1646665) (lf 1646665)))) (node (node (node (lf 13355786375) (lf 120410416439435) (lf 3244315) (lf 13355786375)) (node (lf 14429708439) (lf 14564368533) (lf 86871082516496) (lf 14429708439)) (node (lf 352291) (lf 1585320401323032608) (lf 13825761358) (lf 352291)) (node (lf 102816283967642) (lf 1892559) (lf 128657222615126) (lf 102816283967642))) (node (node (lf 13624500363) (lf 8707854109071898132620) (lf 3178821) (lf 13624500363)) (node (lf 120407194820747) (lf 5973401625) (lf 1335320) (lf 120407194820747)) (node (lf 32438747504683) (lf 1876195) (lf 113261375242286) (lf 32438747504683)) (node (lf 614467) (lf 133605898215603) (lf 138553498501216) (lf 614467))) (node (node (lf 87420906365063) (lf 123709085573325) (lf 3375457) (lf 87420906365063)) (node (lf 8117414157133615890572) (lf 120960977551514) (lf 95667980976156) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 7584161833) (lf 15369453626) (lf 12684992653)) (node (lf 1026937276964864194) (lf 25233883224) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 12013756563) (lf 133605092925651) (lf 3457393) (lf 12013756563)) (node (lf 53328528793625) (lf 121510733389981) (lf 113260301500446) (lf 53328528793625)) (node (lf 1080961229026328720) (lf 139104396091627) (lf 16241942642) (lf 1080961229026328720)) (node (lf 13490512009) (lf 139104664395965) (lf 13490512009) (lf 13490512009))))) (node (node (node (node (lf 1335431) (lf 1663051) (lf 1139544861982818492) (lf 1335431)) (node (lf 14228299922) (lf 8043744303020015894674) (lf 3375481) (lf 14228299922)) (node (lf 53328528744465) (lf 123709890863261) (lf 126454441230366) (lf 53328528744465)) (node (lf 1466535) (lf 139104396091565) (lf 123159127523406) (lf 1466535))) (node (node (lf 13356032135) (lf 6241755211) (lf 3522847) (lf 13356032135)) (node (lf 32437673631771) (lf 1540279456911474710) (lf 113259361976336) (lf 32437673631771)) (node (lf 1859747) (lf 123709555343520) (lf 1876131) (lf 1859747)) (node (lf 139100906021021) (lf 1657386792527921200) (lf 15369715802) (lf 139100906021021))) (node (node (lf 112711552835723) (lf 1504245711217672206) (lf 3342667) (lf 112711552835723)) (node (lf 8043492070650799079562) (lf 123159866671304) (lf 14362001432) (lf 8043492070650799079562)) (node (lf 129205167038635) (lf 1612345848116297798) (lf 15369355310) (lf 129205167038635)) (node (lf 1728707) (lf 133605831098546) (lf 16913309820) (lf 1728707))) (node (node (lf 113810124955783) (lf 132506252353737) (lf 3539297) (lf 113810124955783)) (node (lf 88521357615255) (lf 53332555816989) (lf 119857237147676) (lf 88521357615255)) (node (lf 26941189316623) (lf 7315742795) (lf 138550948364346) (lf 26941189316623)) (node (lf 118211393167559) (lf 1024091) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1335443) (lf 50033081278475) (lf 3326211) (lf 1335443)) (node (lf 47830836387863) (lf 6241820755) (lf 3506553) (lf 47830836387863)) (node (lf 15100813471) (lf 8265136760400524181660) (lf 138549069316126) (lf 15100813471)) (node (lf 4094124075) (lf 1974507) (lf 131955220676686) (lf 4094124075))) (node (node (lf 2885902347) (lf 14027432139) (lf 3211559) (lf 2885902347)) (node (lf 87421711769747) (lf 118761685926086) (lf 126453501706256) (lf 87421711769747)) (node (lf 15302230178) (lf 8634112179769926238370) (lf 16107462768) (lf 15302230178)) (node (lf 139100905906333) (lf 1085497268139327664) (lf 133055537627226) (lf 139100905906333))) (node (node (lf 25840603766799) (lf 936862535504150670) (lf 3490127) (lf 25840603766799)) (node (lf 85837127663781805736280076) (lf 6107586635) (lf 15435874328) (lf 85837127663781805736280076)) (node (lf 1417261) (lf 127008828350631) (lf 133052584837166) (lf 1417261)) (node (lf 1745091) (lf 7852679221) (lf 138553901154406) (lf 1745091))) (node (node (lf 6493974569610265067656) (lf 1728595) (lf 3424615) (lf 6493974569610265067656)) (node (lf 87971601760398) (lf 68725987057693) (lf 128653330300956) (lf 87971601760398)) (node (lf 792729753094504590) (lf 15772442827) (lf 14631329882) (lf 792729753094504590)) (node (lf 118211393151111) (lf 942139) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 1543626759) (lf 129207314784459) (lf 3522833) (lf 1543626759)) (node (lf 14429642899) (lf 16443416787) (lf 3383707) (lf 14429642899)) (node (lf 1008894837821505680) (lf 1585320401323098192) (lf 1597475) (lf 1008894837821505680)) (node (lf 103366643826858) (lf 1925351) (lf 123159664394326) (lf 103366643826858))) (node (node (lf 13624270987) (lf 15906513101) (lf 3522863) (lf 13624270987)) (node (lf 102815008776339) (lf 1777753) (lf 138548129792016) (lf 102815008776339)) (node (lf 1035923583015338118) (lf 860261) (lf 102266258800686) (lf 1035923583015338118)) (node (lf 12617908384) (lf 134706483716307) (lf 128657893703776) (lf 12617908384))) (node (node (lf 43433863667727) (lf 53331750412305) (lf 3473751) (lf 43433863667727)) (node (lf 6936696433977169445004) (lf 120410684874907) (lf 16912449560) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 7584161895) (lf 117660227125306) (lf 15906218155)) (node (lf 1745101) (lf 138554908639444) (lf 133057014022256) (lf 1745101))) (node (node (lf 5570224147) (lf 50033618214931) (lf 3244397) (lf 5570224147)) (node (lf 18144022470673) (lf 139103053766869) (lf 95668115193886) (lf 18144022470673)) (node (lf 11879686289) (lf 1941613) (lf 15436636262) (lf 11879686289)) (node (lf 14027399367) (lf 2072701) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 10134610055) (lf 129207314768011) (lf 3522845) (lf 10134610055)) (node (lf 14429642887) (lf 16443482325) (lf 9663963152) (lf 14429642887)) (node (lf 811043) (lf 1585320401054597152) (lf 14362001443) (lf 811043)) (node (lf 12685107373) (lf 1892527) (lf 131955757547606) (lf 12685107373))) (node (node (lf 15944059559947) (lf 1695823) (lf 3227973) (lf 15944059559947)) (node (lf 120409073901723) (lf 6510288921) (lf 11677319192) (lf 120409073901723)) (node (lf 32438747488267) (lf 1908965) (lf 117659421818926) (lf 32438747488267)) (node (lf 680003) (lf 134156727894226) (lf 15436914790) (lf 680003))) (node (node (lf 96216999387271) (lf 123709085573321) (lf 3440993) (lf 96216999387271)) (node (lf 10551681742394114621454) (lf 120410617757850) (lf 102265050841116) (lf 10551681742394114621454)) (node (lf 15906349229) (lf 131957033582820) (lf 126456320278586) (lf 15906349229)) (node (lf 1630279) (lf 25233784920) (lf 1630279) (lf 1630279))) (node (node (lf 14161240211) (lf 133605361361107) (lf 3482023) (lf 14161240211)) (node (lf 53328528793617) (lf 139103053766813) (lf 117658348077086) (lf 53328528793617)) (node (lf 12550824083) (lf 132507057873101) (lf 16912449603) (lf 12550824083)) (node (lf 14564335817) (lf 139104597410012) (lf 14564335817) (lf 14564335817))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a2eec281055d 0xdea2efc4ad02e6 0x95412043398672 0x178e0ff81dc8bc3) (w 0x10822f2c49708d9 0xd5c2da4421892e 0x16e415f84d28bcf 0x17ae24584888bd3)) (q (w 0x17b6244848b08f5 0x7fc16345ef8756 0x17ce21084868be3 0x17d6244848b08bd) (w 0x17e61ee85f7863e 0x11722fdc35707b1 0x17fe07285fd8842 0x121a300c497090d))) (q (q (w 0x17ec1a386038bca 0x104c238460586ae 0x182610d82d88c0f 0x11e22f1c22f0bc5) (w 0x17d41ee460b892e 0x183e22e831e8c1b 0x11da213c415084d 0x7341bd843f090a)) (q (w 0x11de0c08196887f 0x18462d682e709e1 0x184e219847f0849 0x18561f883f30ab1) (w 0xb7230bc0ab01c5 0x27407846198066 0x7dc0ff82b28c37 0xf7c2f683a68c3b)))) (q (q (q (w 0x18861a882b28c3f 0x1002311c61301c5 0x3ba312c15502ae 0x14840094627821e) (w 0x119423146298ada 0x113623f844c8c57 0x10d621a8465089d 0x113e2ac83e70acd)) (q (w 0x148e2b785230025 0x15be29a85810025 0x149629285710025 0x14562a985150025) (w 0xc14180825f03b9 0x7722a9c323064e 0x6da2c0c3050602 0x18b60d5840502b6))) (q (q (w 0x18be17d821505b9 0x772219c4130865 0x149c009463184ba 0x7140e382d88a4f) (w 0xd041a183fe8c67 0x115624584548c6b 0x18e615486378846 0x121c31dc49708a5)) (q (w 0x105421b463d8552 0x10de22a844a882b 0x5d60d58175036d 0x117217dc2fb03b9) (w 0x18e406f444b8c76 0x1664290812e8c7f 0xd041a184008a43 0x171c29a812e8b33))))) (q (q (q (q (w 0x4a4208842a8a6b 0x10ae05f80f08823 0x190609081250319 0x190e0e181c70569) (w 0x1174322c4970891 0x1092324c2450c8f 0x1936122864b889a 0x193e0d58179036d)) (q (w 0x13dc29e864d01c9 0x18e631c80e48ca3 0x18542b083f50b55 0x13dc31c853e8c2b) (w 0x14340c084f88ca7 0x195628783e307d2 0x195e289853b0025 0x190632186410025))) (q (q (w 0x14762b4851d0025 0x196619e8343077d 0x13b232dc121026d 0x19762af8507014e) (w 0x14fa209c41308f9 0xba42d2447d8572 0xf7a174c4e90b7a 0x121c1ef44e98bda)) (q (w 0x26c04a80128cbf 0x102624984088cc3 0x4a609480010852 0xcc6093833d0661) (w 0xeaa214c5f507bd 0xf7a331c25b02e6 0x182c224466586ae 0x199e1be83fe8c17)))) (q (q (q (w 0xb6417bc2f705f5 0x19a614d83d485f7 0xe32335c2970511 0xddc20243ad875a) (w 0x19be0d1819a8cdb 0xb7a338c29f0809 0xc82339c1c5038e 0x1a432b426184c2)) (q (w 0x80c03a406980ce 0x19de31d84788ceb 0xac40f382c103b9 0x79c1594679856a) (w 0xa0416f467b8586 0x11be245846e8cfb 0x19fe01280270569 0x93a340c29903b9))) (q (q (w 0x1122341c021004e 0x80c0ee46018c02 0xb0c0ee46858536 0x1a2615886878582) (w 0xaca345c1ef0569 0xaf41ee468d8d0e 0x1a461e483da8d1f 0x190a12fc25f0c61)) (q (w 0x6322b6c56d013a 0x3ac03e86318cb6 0x12f400946938126 0x11ec1d544bd8986) (w 0x4204843c8d2b 0xe6c1974409839a 0xff41eb443d873e 0x68c0d0831087fb)))))) (q (q (q (q (q (w 0x1a6613381dc8d2f 0x1a4a34dc1810319 0x24c0754693800a 0xc8a05cc0b90d3b) (w 0x6722f1c3250bc6 0xe5c2c5469f8302 0x67c0cd46a186ae 0xc940ff83228d47)) (q (w 0x1a9e14d83fe8d4b 0xc7a197c33d065d 0x119424046a984b6 0x1ab608780ea8d57) (w 0x1a7a357c29f077d 0x152c1f6854f0292 0xbd4201414987e2 0x38431b82a68d63))) (q (q (w 0x57c1b6838c8d67 0x100c1ff83bf0466 0x3842fe831a86db 0x1ad616c80a505c2) (w 0xb6a33ec2810cfa 0x382118c2df0462 0x6041e346b7811e 0x45413283248d73)) (q (w 0xb6401d82208d77 0xeec1ea46bd85b6 0x740fe802a8d7f 0xaa4225831e803b) (w 0x1b0605580e083fb 0x9c613b82710811 0xc7a34cc2630d31 0x1b1607186c38bfa)))) (q (q (q (w 0xf7a363c0a701c1 0x17de1ab82bf0bee 0x1b2624c80f70971 0x1d4039801b0055) (w 0x1ce0f682b48037 0xf0203ac6ab08c5 0xa042a041ed8302 0x1aae1f183e70a9e)) (q (w 0x1b2e18f86470481 0x1b36153863701c9 0x1372367c6c301c1 0x3f408184f70162) (w 0x1b4e07e84be8da3 0xd1a36ac0f909b9 0x137236bc46b0656 0xb941738551034e))) (q (q (w 0x1b6e04784be8db3 0x12fa369c6d309ed 0xf9c2a846dd857e 0x732370c3d10dbf) (w 0xfa42a841cd8882 0x382371c3d10883 0x1b5605280b50daa 0x14da372c2bd097d)) (q (w 0x1b8e1df86b90dc6 0xd5c1a3860307bd 0xefa373c5490a9a 0x43413646e986d2) (w 0x4361c783230642 0xe92375c5fd01c1 0x15341ab85fb0bda 0x27c15845ed8a92))))) (q (q (q (q (w 0xee61dc86e28ddb 0x1ba41dc8369078d 0x153412a85ec8773 0xe9403a83168bdb) (w 0x1bb40f982ae8dc7 0x1bbe289812e8dd3 0x14ec1dc81dd070a 0x1b7437143858a8e)) (q (w 0xb941cc853d04aa 0xd5c1bb83810aa2 0xee62a4854d0a86 0x78c1d286770549) (w 0xe6429e467784aa 0x11f4379c6770de3 0xee40ee827d0a7e 0x14ec2a3854d06ae))) (q (q (w 0x15241c2826f06ee 0x1bca1dcc38f0a86 0xdfc2a6847d06ae 0xa0413f853f03ba) (w 0x151c2a183b90a82 0xe1413783770a76 0x8dc190437f8a92 0x43c27b43b98476)) (q (w 0xb1435585508de7 0xe040eb83850642 0x1bd61bf82370476 0xc8c37bc11504d9) (w 0xa541cc86f98642 0x151c37a81dd0526 0xe3c1bf83850a76 0xe161ab834686ff)))) (q (q (q (w 0xa9a37ac6e50549 0xe5c1bf46fb88aa 0x144c33086d286ff 0xe6437446618a76) (w 0x85c17982d88da7 0x1b5a37fc5410dfb 0x9c4206835908b6 0x83c13b80170002)) (q (w 0x178412282a50552 0x125c239844908a6 0xc5c231845d08ca 0x13da107c25503c6) (w 0x112c18b427180a2 0xb1c15742778552 0x10a6214831686b3 0x112e12a844986ae))) (q (q (w 0xb942a0821705b1 0x1ba415b844b05c2 0x15242a183990a7a 0x15342a3853b03ba) (w 0x11961eb83be88c7 0x77423183e70dfd 0x112a231c5470a76 0xe642a1853d08fa)) (q (w 0x85c16c82e105e6 0x152423183e70a82 0x15342a3853b03ba 0x122c0a8869488c7) (w 0x17b423a848906f6 0x11a41e4849307b2 0x14e4194832b077e 0xd941d885450a22))))))) (q (q (q (q (q (q (w 0x153412a854906ae 0xc5c17083fe86f7 0x11b41e4849708ba 0x15241ab83470c0a) (w 0xd621a3c54d04aa 0xadc1bd834703be 0x150c1cc853d0dd2 0x14ec0ee822506fe)) (q (w 0xd6623185510a8e 0x10141fa81a30a6d 0xd64236c58108d3 0x15442a3853b06fe) (w 0x85c17d435988c6 0x78c1bd834685f7 0xdfc23e83990a7a 0x154429f82250a92))) (q (q (w 0x8942368542844b 0x154417d854106b2 0x14ec0ee837f08c6 0x54421f42258a8e) (w 0xc5c2fa83d882a3 0x101420082e10792 0xd1e07c831a85f7 0x8921acc649063d)) (q (w 0xa6416c4225871e 0x10fe06182de86f7 0x892231c38f0a99 0x18042fd446d8dc2) (w 0x78c23184738bc2 0x14f4374853f08fa 0x150416c82070436 0xf242a4853b08da)))) (q (q (q (w 0x11b6112829f0536 0xf62244c53b0da5 0xd5c15e808f0c7a 0x153425f84f703c6) (w 0xe641c7810d0a7a 0x11b42a184890a7e 0xa6c1e4854903ae 0x112a086c225053e)) (q (w 0x153416c854105ca 0xe6429e838f06de 0xefc2a482c10a86 0xa641ff8551056e) (w 0x8961bf810d044a 0xe3c29e81e30dcd 0xefc19485490732 0x434112853f056e))) (q (q (w 0x78c37286e6844b 0xefc19485490a7e 0x1ba41cc853d071e 0x894086853b0732) (w 0x15241c2854c821b 0xb062c083fe844b 0x432236c1e30bc1 0xa5437c410d872e)) (q (w 0x4341cc81d70526 0xf9c2a04489871e 0xedc16085510c03 0x151c29d837f021a) (w 0x11fc22b86f48c0b 0x14fc0f1822508e2 0x152413786050502 0x43419483990a7a))))) (q (q (q (q (w 0x4dc0c64471871e 0xa1c002807b0102 0x43429d85130912 0xf9c2348550826f) (w 0x77418286de88d3 0x15042a3853b04fa 0x14408a84a0860b 0x434182813688ff)) (q (w 0xc1602880e2826f 0x1502244c1a30809 0x4de1bf813708d2 0x65416084410a6d) (w 0xb0629d85470776 0x114c24b84870bf5 0x114e15b8441854a 0x11a6028864d01c5))) (q (q (w 0xfa40aa84050aa1 0x13dc05f85370296 0x99407984a108d2 0x144c190832304a2) (w 0x294179854903c6 0xf041e484530072 0xbcc1ba82dd0582 0x14fc0ee81e3042e)) (q (w 0x151c09b828104fe 0x434137837f0a76 0x15341cc853d0a92 0xcc209bc471071e) (w 0x49c197414b8392 0x61609281848583 0xf52143c1c7050d 0x49c199432f8686)))) (q (q (q (w 0xa2e0e3828a8663 0xa220a6c1230299 0x70c0f94289838e 0x7ce1a183d28387) (w 0x88a199c34307ad 0xd041c64223838a 0x8860e28220871b 0xd8a1afc33f06bd)) (q (w 0xd041c54363867e 0xcfe19f83608717 0x1a12032c06500d1 0x71c33540698686) (w 0xf4e1a1866886c3 0x1afa1eac1270879 0xa7c1fe43d78686 0x6f60de821287fb))) (q (q (w 0x4ca0dfc1bf04f1 0x47c195411b8236 0x4ce1a083ac823f 0x522109c1c50bc5) (w 0x190c33c41498176 0x1e003812e84f3 0x2195c40d0001 0x102c00043ad881e)) (q (w 0x102e24584188003 0x106a206c43b082d 0x10ec20f440f8876 0x1066249842c882f) (w 0x220dc4950885 0x116c2224001890a 0xcae22d832a883f 0x4a1d6c4390759)))))) (q (q (q (q (q (w 0x49c00941218242 0x46608c8012824f 0x4a091c1230025 0x4ac0094125824a) (w 0x10b628c80128257 0x4a21cc4f50025 0x14c4009443b8a56 0x110e2978012887b)) (q (w 0x4a222c4db0025 0x3409740138a5a 0x3e007812e801b 0x47a097c51b025d) (w 0x149a08fc3350382 0x72416041c18ae6 0xcc619e8330866b 0xf5a1eac33d07a9))) (q (q (w 0xd0c1fe43d7852e 0x49e0e4812687fb 0x10b208cc5170231 0x15cc09741b98372) (w 0x4ce11b8132825f 0x10ea216c4fb0871 0x15f421e44398aee 0x10f62bd84428877)) (q (w 0x4a221c4e10889 0x68c0cc40138af2 0x1ec0408630888b 0xe5c09b4453800a) (w 0x116e1f88540826f 0x121609b84718a96 0x4dc245c3f10a95 0xa6c12483208927)))) (q (q (q (w 0xbc41df82d90d7a 0x151c0ee848504fe 0x125609b853b0582 0x49224bc0810781) (w 0xa1a26dc00d000e 0x9741d14497892e 0x5540a644e184c6 0x1fc0ce81558332)) (q (w 0x43c062400b8016 0x1194202819301a2 0xc941e3807d0a8e 0xb6410c8233045e) (w 0x75c29d82c10462 0xb1419040d185e6 0xa0417981d709c2 0x121409b849501a2))) (q (q (w 0x12162f583de81a3 0x1aba123c437048d 0xa5c1e34495852a 0x192c07144e18782) (w 0x144e1ce853c89eb 0x11c228bc3910a99 0x1af422d447185e2 0x774238854b047e)) (q (w 0x144c09b853b0a8e 0xe4437b451981a2 0xa4c191832101a2 0x151c0ee84710a32) (w 0x3441ce81370a76 0x14660d481b688e3 0x7b228dc0350299 0x13d412141ed8792))))) (q (q (q (q (w 0x1ada27ac05104b2 0x44c25f84dd0152 0x3ec27a452781e6 0x108c15e86fa8a57) (w 0x22406f84bf0a5b 0x3dc02881350d36 0x2d427b865709ba 0x14be05280bf0186)) (q (w 0x14bc298c3f30a6d 0x150406881370a96 0xa1429f84a10926 0xb7429e826f0502) (w 0x994117825d05b2 0x11c4249854105e6 0x14f42958516826f 0xb640528207042a))) (q (q (w 0x12fc16282810462 0x1aec08784a109ee 0xc8419281d701a2 0x27c32b40d185e6) (w 0x3442a04215812e 0x34609b84710926 0xa9c052826f05b5 0x55434f41378d6e)) (q (w 0x23c35941558302 0x9760f882b4845f 0xbc4162c3ed0a81 0x153c29d854703ba) (w 0xfb42a742f181a2 0xe5c2a542f381a2 0x151c31686ee88e3 0x37e31b80de8927)))) (q (q (q (w 0x14b228bc2f10df1 0x13dc13a8527011e 0x1b32293c4bf021e 0x14b615e808f01f6) (w 0x3ba297c3930a79 0x14431f457380ba 0x1e432b457783c6 0xb6c01d82b10dda)) (q (w 0x15ee13d857985b2 0xbc429d854703ba 0x178e1f5854a8afb 0x86c2f146058c12) (w 0x109c35b80a505ba 0x1bcc04782a708b2 0x145c302826f097e 0x3cc2be853f0dca))) (q (q (w 0x3442a782f10646 0x152210dc2f30a82 0xaf404785770722 0x3cc08784bf09ee) (w 0x98429e82db014a 0xc8413584a10646 0x144296451785e2 0x15de08784bf09ee)) (q (w 0x14f428b857d84de 0x9ac250832304c2 0x14fa130c2f10642 0x77410d82610af6) (w 0x1504178853b0a8e 0xfbc29b421b85e6 0xf8c2a886b10346 0xbcc2a0821b0536)))))))) (q (q (q (q (q (q (q (w 0x153c29d854703ba 0x224077421b81a2 0x98612282a9009a 0x9ae0bc819f036d) (w 0xffa178c0230569 0xe3c2a542f3865e 0x18161c882c08a2f 0x77217dc1a305f5)) (q (w 0xb1a185c30b061a 0xa64353430d83ae 0x6b40db4299858e 0x1ec145463782e2) (w 0x6da31ec2b3055e 0x128426e81ad02f6 0x12fc07981070206 0xcb6196846482f7))) (q (q (w 0x18fe1e8827d077d 0x89e11582270481 0x90401680170759 0x1dc0df8451048a) (w 0x6da03bc2a50552 0x40c25f41bf8222 0xbcc14d857a8457 0x6f2228c37d0cce)) (q (w 0x15ee1228241005a 0xb1a12ec09f04b9 0x8b40a8464983f2 0x5461ab83a50756) (w 0xb02116c2810af1 0x74c0864579871e 0x1a7a196c547065a 0x8ac26e464b807a)))) (q (q (q (w 0x38c02a83ac8457 0x2440f08427039a 0xc7c36786cb08ce 0xbac17680f9002a) (w 0x30426e84f70cae 0x87c05280b5017e 0xb8416c82db040e 0x78628885390a8a)) (q (w 0x153c176c3eb08e1 0x199e1f5851688e3 0xa94334c3b50bf5 0x117422f863b0bd6) (w 0xecc30382248cd7 0x9bc152844108ae 0x954335831703c2 0x15240f186670a9a))) (q (q (w 0x14dc23e853f08e2 0x153c1f5854b07de 0xece09a869a83c3 0x1af4119c2330911) (w 0x154411f853b05b2 0x152c1f9853707ca 0x8cc1104471872e 0x1acc04483b28467)) (q (w 0x2fc26e84f701f2 0x8cc16e80a5016a 0x14dc1f285510cae 0xa14137854b07e6) (w 0x30c32582dc8767 0x14dc23e853f0766 0xe5c11f854b07e6 0xc5a1d9c1e108e2))))) (q (q (q (q (w 0xf2412a84718c1a 0x6041c883c30a9a 0x14dc0f0847d0c1b 0x152c1d982e107e6) (w 0xf4110466b872e 0x19e60c083c2807b 0x19ac16981810889 0xfcc2a885370766)) (q (w 0x7841cb854b07ca 0xdb41e484728767 0x81c2a3838f0a9a 0x152c16c836d8a92) (w 0x14dc1f483f30aa2 0xcca222c54903c6 0xb04086836d03a6 0x14ec0c086b90786))) (q (q (w 0x11142a481e305b2 0x14fc23e81e10766 0xa9414885fa86db 0x191431d85eb00ee) (w 0x95418b845d08be 0x2d40cc429183c6 0x74c1e1831307fa 0x14dc086818103a2)) (q (w 0x15441f283e90a96 0x11ce1f98516888b 0x11cc29b85790d71 0xb84148854d0a76) (w 0xec41d9854906da 0x14fc23e82c903c2 0x11121b6c5390a22 0xccc1e04445862a)))) (q (q (q (w 0x60416e819d06e6 0x13dc177834686e7 0xd1e05a80bf09ba 0x152c0f0827f06e5) (w 0xfa429b834707ca 0xa9422a845f0aa2 0x15240f1836d04de 0xd1e23e853f0766)) (q (w 0x89c235841f0af5 0x89412a8291023e 0x14e42a5838f0a9a 0x11341d882c90a22) (w 0x9bc15284570c0e 0x8ca08fc54903c6 0x8ce11f82dd0c96 0xbac12980550811))) (q (q (w 0xc6c18f80e3044e 0x5436a80f90122 0x2fc32b84dd09ee 0x8cc05280c3016a) (w 0x47c1b283f30a6e 0xa1428885390a8a 0x115c2268459084e 0x9bc152845508be)) (q (w 0x7841a3854903c6 0x14fc1d9847d06da 0x15441f2851680ab 0xc6c2a6817b0123) (w 0x117c02a82e10522 0xdb413782a508aa 0xec41d9854903c6 0x144429c82c903c2)))))) (q (q (q (q (q (w 0x10a202ac47d0a7e 0x1b6418b411f8596 0xf241bb845f080e 0xa94220867708aa) (w 0x15240f18357023e 0xe3c2a68255072e 0xf9c2a883f50a6e 0x14fc2a083f10a96)) (q (w 0x11b208fc05508fa 0xe5c2a4820f0412 0x95418b845d0c8a 0x14e42a2838f0a9a) (w 0xfb423e853f0a22 0x1542a083f10a96 0xad202ac11f05c2 0x1b2c36781df0112))) (q (q (w 0x81c26e84f701f2 0xb6405280b5017e 0x8ac18f411f85b6 0x1204201862b034e) (w 0xddc2f683a50792 0x15241ab825505e6 0x47c13d82ed0a9a 0x14dc228854d04aa)) (q (w 0x15441f5854b07de 0x5ee02a854f07c6 0x5ea0f0c1f10565 0x1b3c27b417b8dba) (w 0x153432b82550136 0xe3c04480790cc2 0x152c08681f9056a 0x43605282b707e6)))) (q (q (q (w 0xadc08f825508c5 0xc3208fc281045a 0x14dc08f86bd03a2 0xb6c16c803b021a) (w 0x14ec0bd8281045a 0x43602a8315047e 0x95408fc6dd0891 0xe5c2a484730a9a)) (q (w 0x5ee17083f30a96 0xbea107c6670a9d 0x15241ab83a506ee 0x9541f1855105da) (w 0xc5c23084130a9a 0x83c36e854d04aa 0x5ec29b82e10a9e 0xa04222420f821a))) (q (q (w 0x60430283c6844f 0x8ae140838f0a76 0xf242fd860d0a91 0x117c2f581810786) (w 0xb8415782b7062e 0x112c2a4423384aa 0x8cc0f486dd0a9a 0x8ac2a6822705ee)) (q (w 0x5ec29b820f0502 0x151c29d810d05c2 0x13a40a8405580aa 0x1b741ab844905c6) (w 0x4360fa83970a92 0x12220a8c37d0911 0x954086855106fe 0x14e42a281510a9a))))) (q (q (q (q (w 0xf9c2a883f50a6e 0xfb42a783f10a96 0x1522086c0550a82 0xb842a58397023e) (w 0x9542a5838f0a9a 0xfc42a5838f0a9a 0x15608680550a82 0xa92086c6990649)) (q (w 0x9bc152411f83c6 0x2e040800a82a3 0x121c232863b02a1 0x151c37383df0652) (w 0x5462a6854906ae 0x5ee0cf81470335 0x18ec122826104e1 0x12fc15e865f0c8a))) (q (q (w 0xc9c12882690942 0x5420fac0550a86 0x78c1ab81f5056e 0x152c29f83970a92) (w 0x153c06881d307ca 0x1542a1855107c6 0x15220a8c0910a9a 0x194413781e3065a)) (q (w 0x23c02882590aee 0x45427b84bf0942 0x15340a880f3021e 0xf942a7854b0122) (w 0x150c11f853f07c6 0x86a048c55100aa 0x546190826704c6 0x7d60e981f70c79)))) (q (q (q (w 0xca40ef81e90449 0x151c1408465055e 0xf8c2a7420f83a6 0x1aac15742258aa2) (w 0xb0c2a8832703ee 0x150c048822501a2 0x8b4300422780aa 0x83a115c0d10586)) (q (w 0x394211846f071e 0xac40f480890582 0xc441408465055e 0x13dc25080510456) (w 0x3cc089810f022a 0x7440e982c3044e 0x1544048822501a2 0x1542a185470a76))) (q (q (w 0x8dc0eb82f28123 0x83e35283250436 0x83c112c2f50589 0x153c02a85430122) (w 0xbcc1c085e2841f 0x86c0eb854f0122 0x1ac2113c0550a86 0xfbc29b81a3065e)) (q (w 0x153c02a85430122 0x1502115c22703a6 0x150c29f822b0a4e 0x83e107854f00aa) (w 0xb0c190822b03e9 0x1542a18227041e 0x1542a18091044a 0x1b6c15341f58a9e))))))) (q (q (q (q (q (q (w 0xe3c245420f856e 0x34435282f50a82 0x24402a854303ea 0x89e3488400844b) (w 0x5f423d83830bd6 0x1a5c0db81710756 0x9a41cb854906ae 0xbd40e981d104a2)) (q (w 0x8ae2a680d10d4a 0xd2404481310d35 0x121c31d85e50552 0x15241ab81e307be) (w 0xadc161853f072e 0x14dc2a5822b064e 0xbd42a083f507e2 0x150c0fa80d10d4a))) (q (q (w 0x8942a6809100aa 0xb7401e819c844b 0xf2115c0bf007b 0x8ac27b822f014a) (w 0x14dc35e826f0302 0x152c1f883f30a82 0xb0c1c7853f097e 0x8fc29d8151056e)) (q (w 0x150c0fa80d103a2 0xf611280f300aa 0x19420a8c57d0d79 0x43c27b80510db6) (w 0x8fc1cb854903c6 0x1284128822501e6 0x150c0fa80d104d2 0x12840a8822b80aa)))) (q (q (q (w 0x8fc29d832104d2 0x150c0fa80d103a2 0xc820a8c22500aa 0x15041f8854b0456) (w 0x54602a854302a2 0x14dc0a4809b0cad 0x68c336409b87ea 0x3942128413074a)) (q (w 0xd5c04d84f700a2 0x14dc14183970a92 0x128415780890a96 0x7dc30e83f107ea) (w 0xc842a0825104d2 0x3440a8853f045a 0x2440fa80550a86 0xf42a6822501e6))) (q (q (w 0x78c23f8652807b 0x43c27b808f01e6 0xb0c29f8225056e 0x7d4068803d097e) (w 0x88204dc0550a86 0x8bc05282dd0c96 0x74429d86bd04de 0xb0c29f82b701e6)) (q (w 0x14dc22d80d1097e 0x15241cb854b07e6 0xf408784f70136 0x1542a181f5047e) (w 0x43c112403d844a 0x89a04dc0550a86 0x17ac20983a506ee 0xc1412c8423084a))))) (q (q (q (q (w 0xd5c08a86970942 0xe5c2a4838f0a9a 0x14dc04d84f70152 0x15041f883f50a96) (w 0xf418482f509ba 0x7440e9822501e6 0x150c04881f501a2 0xbe40ee403d80aa)) (q (w 0x41c250405585fa 0x3b433084bf00b2 0x3cc29f84f701d6 0x26e0c2818c8123) (w 0x3920a4c099026a 0xd4a036c06d0142 0x1012050c2b30316 0x111a0a8c383034a))) (q (q (w 0x6bc202418b875a 0x75c10d41af8706 0x9d408f41f583a6 0x9cc0c581bc823f) (w 0xa9401680170396 0x18ec2f0824500ee 0xc5c13b845d0c8a 0x124037401784aa)) (q (w 0x1261c38400805b 0x1bc2037c497077d 0x1984077418b807a 0x24425086d100c6) (w 0x3cc07e810709ee 0x2cc03180ec8123 0x41c27b84dd0942 0x18e07980fd0206)))) (q (q (q (w 0x195a048c2a30121 0x100202dc06100b6 0xf428940618706 0x86e03a83a88397) (w 0x153a110c5f50635 0x382112c18b0bc6 0x19f2113c2a705a2 0x12fc10e84f70122)) (q (w 0xf429e8215013a 0xe6424540918112 0x14da10ac03d0a7a 0x17ac1f985fb03da) (w 0x18c25f41ed88be 0xb040f6831b00c7 0x8542a083990a96 0x14f429d81cb0a92))) (q (q (w 0x15341128543007a 0xa0c04b82b08457 0x150c36e822a8467 0x8ac01e852e8457) (w 0xe9403a831e8457 0x62c1f2854a846f 0xa4c145423f8aa2 0x1fc03c807284a7)) (q (w 0x9860eb838c80e7 0xad210ac2150a81 0x18fc16381e70122 0xadc304839d0582) (w 0x150c29d822d0502 0x8fc112822b05c2 0x24601e853d042a 0x96c35480750755)))))) (q (q (q (q (q (w 0x18bc0c9853080eb 0x100c1e0815f071a 0x152c01e853d07fe 0x87416b815482bf) (w 0x110402d81df049e 0x128435c826f050a 0x14dc18f86a904a2 0x57c1e483f303da)) (q (w 0x152c16083930a9a 0x72c2a4847d0316 0x89410a80910a7e 0xf429e853b047e) (w 0x16e11582e10a86 0x154417280630a81 0x8ac02d803d0a7a 0x9d415340638a86))) (q (q (w 0x18c07984928123 0x16e11582e100b6 0x10aa031c0af0d39 0xa9c27b808900ca) (w 0x1ae41378285041e 0xfcc24385370c76 0x15340af83c90bf6 0xe741c985490582)) (q (w 0x89406882c30a7e 0xc841cc82b70a96 0x97c11f821505ea 0xf429e805b03ea) (w 0x1aa201ec5470a76 0x48202dc25b0436 0x912012c02500f6 0x2d40cd40658c8a)))) (q (q (q (w 0xa6c14983be80f7 0x3460478638815f 0x47e0f18247023d 0x14620aac6470485) (w 0x180c1a4415f82ee 0x17ac2fd418b87be 0x1b8c22f83f90327 0x65a0e5c357062e)) (q (w 0x38a0f3c19b00fa 0x6042dd41ed8152 0x7d61f483e30ab6 0xaca107c2f705b5) (w 0x5a2012c2af004a 0x94c1594215882a 0x87603e818c8437 0xac40e1c1f90385))) (q (q (w 0x17ac1ed4225856a 0x8b614083c68457 0x3aa11fc3990b6d 0x2f40764095812a) (w 0x93e17f80d8848f 0xc3a129c65b0135 0x98e20184010476 0xaca133c1730945)) (q (w 0xdea0fdc20103f6 0x8c0e1427186de 0x26a0e1c2b50562 0xac2129c2530042) (w 0xa5416e4273858e 0x83a13bc43f0512 0x4a2107c1dd04fe 0x11a201fc03f0082))))) (q (q (q (q (w 0x15c24e404184b2 0x13c253412980a6 0x912094c12909fa 0x9641d5427b83c6) (w 0x8de12a823684ff 0xa1612a8155063d 0x155427e80a709c5 0x142c05384f08513)) (q (w 0x1c21d42918ac6 0x1452160c5c5001a 0x3c2ae800d000e 0xb4c14a828a858b) (w 0x1c006842c85a3 0xb5e282800f0a0a 0xb8e200829f065d 0x138419942eb880a))) (q (q (w 0x8841ee42ed8782 0xe0c171815085e7 0x191c18f4151834a 0xb8e338832e834b) (w 0x53411d83950719 0xbe631284030802 0x55c1c683950299 0xbe40eb829f080a)) (q (w 0x7ce17181f285f7 0xb8e12b825b0b1d 0xb9617282e709e5 0x6da17ec25d0385) (w 0xafc264430d82a6 0xcb60fd833e862f 0xcfe083825b0bed 0x3721a3c20d0485)))) (q (q (q (w 0x8e618383250472 0x86a04ac0b70129 0x1902183c67f004e 0x17604e805900ba) (w 0x19c011821b05f9 0x86e05d80bf0c82 0x9ca17ec0bf0335 0x9ce0e881d70516)) (q (w 0xb9427382ef0b61 0xdb60ab848885cb 0x2ec07680350335 0xe3c1c8833486e7) (w 0xdfe11d838c86fb 0xc460e881d30621 0x1a92172c2e505d1 0xdfc20142e98622))) (q (q (w 0x9a40ee43118802 0xbdc187426584ca 0xa7c18582350b02 0x9a612a831c846b) (w 0x902185c357074d 0x1ea120c2a5086e 0x8d4202407b834e 0xec06241a78802)) (q (w 0x8061008362846b 0x13021b1c47d0a85 0xaf4265437f857a 0xafc26343a58572) (w 0x87434e43a78b2e 0x2040c2421d8126 0x104c13f41858776 0xe9e1d283a6875b))))))))) (q (q (q (q (q (q (q (q (w 0x2dc1d9c6410c51 0xfe604e861b0176 0xffe34c826502f9 0x93a203c255063d) (w 0x724198424f8166 0xf560e483d48663 0xb42099c15b0265 0x3c26d42d180fe)) (q (w 0x107e31986bc8813 0x522214c65908c9 0x4bc2044149800a 0xe360ab838c8813) (w 0x78c12b80530489 0xb162ae82c48857 0x312178c01f05e1 0x173a062c003000a))) (q (q (w 0x1272216c59303c6 0x95412c8503022a 0x10ee1ab85ce886f 0x75c14a826d0641) (w 0x9642c341d383a6 0xd5c2e6426d895a 0x10fe007843c852b 0x65a220c2970561)) (q (w 0x6041764445830e 0xe1c0f98048888f 0x112e1ab827e8893 0x58a226c3d5088d) (w 0x5ba025c38b0096 0x3c0934163888a 0x5be19e8007001a 0x3340418085007d)))) (q (q (q (w 0xa041df403f819e 0x21614086ec8107 0x3361eb82d10805 0xad432181f90d01) (w 0x11dc0a840cf8562 0x2421c5c19f028e 0x9841974091857a 0xbaa130c31105d6)) (q (w 0x1272222c26102b6 0x78c03b445182e6 0xf941cb850880ef 0xe7c1b5814c88af) (w 0x3c25e436b82ae 0x133400384cd001a 0x34003801288b3 0x79a22dc5c1001e))) (q (q (w 0x1c09141e78286 0x5bc1764463801e 0x34003851c88cb 0xc62235c589001e) (w 0x556029820d02aa 0x185c18cc0a709cd 0xb9c0aa446d81c6 0x156c2ac84a30aaa)) (q (w 0x16920aac56109be 0xc62237c587041a 0x68c0cb43198156 0xfbc1f5856088e7) (w 0x1494173852288fb 0x3400780070886 0x3c003852488ff 0x40c24c4481801a))))) (q (q (q (q (w 0x23c2ab448b820a 0x12b2249c4c109f2 0x185a24bc0fb01fa 0x120225ec1690c26) (w 0x3c16044818b66 0x5a421a82428583 0x12f602784bc886b 0xc542aa825702a9)) (q (w 0x41626f84a3020a 0xa0411880cf05b5 0x7dc0ff85dc82ab 0x9a402b85fe83ef) (w 0x9a608581b683ff 0x10a20a3c14708ed 0x73e0e481c7039e 0x131e0cf814508ed))) (q (q (w 0xf561ea83710299 0x38a266c177036d 0x13c605584db809e 0xa1a272c0a709c9) (w 0x372143c3c709c2 0xfcc2ce40dd853a 0x141612a85f6853b 0x185a289c1ab0a41)) (q (w 0x144c266451580ae 0xf9c2d544cd8a42 0xf8c2d7451387ca 0x146612b860e8a2f) (w 0x2b2290c5ff063d 0x1aca000c001083a 0xf9c28b40ad8596 0xf941f185d28597)))) (q (q (q (w 0x129c12a84b2883b 0xfb42ed42e385c6 0x1baa165c2cb0b62 0x15c0724517814a) (w 0x342314527811e 0xd042004463825e 0xfb41f885d28a5f 0xf2417082f28a63)) (q (w 0xfac2c842f3880a 0x171416045378b1a 0x16b41f885d08583 0x151e1f485b08a77) (w 0xcde19d833707b1 0x89a056c2cd0159 0x119c22e84270c76 0x89c056831a844f))) (q (q (w 0x16ac1f585ae815b 0x1406342278a62 0xf8c25a42cd8006 0xfd42a3433b896e) (w 0x191431d80768a63 0x17641f285d080ef 0x16c41f885d48a8f 0x3c22145138a26)) (q (w 0x10fa221c00d000e 0xa9221fc00d000e 0x11e431d8077051e 0x9541ab80170756) (w 0x101200bc1e30572 0xfcc22d428f861e 0xfcc2e9445b858a 0x167223cc47d0aca)))))) (q (q (q (q (q (w 0x112223ec5a107d6 0xfac2ea44498356 0x3e405380e28a93 0x13d605484f48aa3) (w 0x13c42584577841a 0x129a2bcc5610a12 0x1542278c4fd09e2 0x163428484ef00ae)) (q (w 0x3e423644ef8ac2 0x161428084e700ae 0x10ac25844e78ab2 0x10ac25145518b92) (w 0x15441f9857b8abe 0x15f60d5816e8aa3 0x13e22c4c1ab08b5 0x142a2d8c50907e6))) (q (q (w 0x5ac071845188a2 0x15822e0c415084e 0x7b427345c587d2 0xfcc1f2856683db) (w 0x178620484648ba7 0x178e28483e50a1d 0x17b62aa805709f1 0x113a133c2670ac5)) (q (w 0x3e4363444f8a62 0x7b60f684de8a63 0xfa429a446d88da 0xfa42ed45f5858a) (w 0xf8c2b245fb87de 0x18062fd85670bff 0x180e25180a70935 0x155a302c29102e6)))) (q (q (q (w 0x15e42d544e589ca 0xfb41fa85648af3 0x15641f785ae8acb 0x145425d45658aca) (w 0x16be26284c90982 0x132626483f50981 0x2b604782bb0159 0x3c00680070a45)) (q (w 0x3f407c84b88c0f 0x12ec08184d881f3 0x170c21f44d981f2 0x170e1f98554887f) (w 0x183629382550d85 0x108c2f586a107bd 0x1554271858d0a62 0x1b12298c08f0c1a))) (q (q (w 0x130402b8255014e 0x183e25c84d3098a 0x183406881e30b95 0x170c298461380ae) (w 0xafc26245318b1e 0x139c10684ee8b87 0xa1418f8467084e 0x15c277c53b04aa)) (q (w 0xd260b383488a77 0x65a30bc1730751 0x12aa312c40908c6 0x16b2314c4a30a2a) (w 0x181a317c5630a2a 0xafc2d745a78b4e 0x109c206806c8b5f 0x103622281b680db))))) (q (q (q (q (w 0x11ca134c17704d1 0x1664303c40908c6 0x12e4083849a8c73 0x40c221448b8916) (w 0x6ac134444388b2 0x13e42f681ec84d3 0x126e15f84c083db 0x18f626b85270a1d)) (q (w 0xfa427c85270981 0x18f623384270c7a 0x191e26282890d6d 0x192e27182ef0b25) (w 0x136e25484db09fd 0xc742e182550bd1 0x12ea18ec3150636 0x12aa083c0ff020e))) (q (q (w 0x5aa328c58500a6 0x16b4255865102e6 0x195e1f182c08ca7 0x197e29a816f088e) (w 0x110c22c810309d5 0x163c19f858a8207 0x46a221c4c5094e 0xa8404341398272)) (q (w 0x7fa06bc0d701b2 0x5e417140d98112 0xfa425141ff82ee 0x13ae1f484de8543) (w 0x6fa330c3e90aa9 0x17d415081ff0352 0xc7c330825709d6 0x18f433041bf85de)))) (q (q (q (w 0x174c2e241bf837e 0xa862fd85fe83ff 0x6fc275c39903fd 0x17161f484f8837f) (w 0x3f424e815f05ad 0x6fc07984d9020e 0xa40bb802c837f 0x4a408880a308d6)) (q (w 0x149c0728647009a 0x18f427e402d811e 0x119c2078427005a 0xb627581bf0636) (w 0xb601680fd0b89 0x3442ec83910859 0x3f42c980570c1a 0x174c1cc85d4837f))) (q (q (w 0xb6016850f037e 0x1482207c60d0b59 0x175a275c12905c6 0xaec07e85910c1a) (w 0xb615d802c8a4f 0x17162e883f30ac5 0x78c06845ff8c1a 0x4442ff85308c7b)) (q (w 0x116c2758177036e 0x3f41cb83910b12 0x17fe016808f0576 0x101434782e10441) (w 0x116c02483870792 0x88615d838f0b12 0x3f429881af08d5 0x3f430946478576))))))) (q (q (q (q (q (q (w 0xbfc32346138576 0x8841d186130a62 0xaec07e81650bfe 0xe3c30a4221805a) (w 0x8842c2860d0b5a 0x88607e80ad0576 0x121c213863b026d 0x100c1e4868f0922)) (q (w 0xd5c32e4137811e 0x17ac35b83df0522 0xc6c233845f084e 0x162409b82e105fe) (w 0xe7430a82bb01fa 0xb411083990726 0x8861be8446805b 0x11ac148c19f028d))) (q (q (w 0x14c611083970c26 0x14c42c6860d0a8d 0xaec07e81bf07ca 0xe7419a45318442) (w 0x14c41cc85ff85da 0x149a298c02d0302 0x15c31e464787c6 0xe441f185910b9a)) (q (w 0xaec07e81bf0c8e 0x10742a485da837f 0x6fc31ec3990a93 0xb841b641bf8a62) (w 0x117435c831b07aa 0x1adc117842104de 0x11dc0cc80a50072 0x68c15d80fd0302)))) (q (q (q (w 0x1664224862486db 0xed40c943d58346 0x29435b822f0846 0x16640a884090332) (w 0x184c2c5858f0346 0x149c15d80fd072e 0x18342e8419386da 0x149c1f581930a6e)) (q (w 0xdb41ea82bb01fa 0xb620c9c02d037e 0xa41708071049a 0x102c22e80a30636) (w 0x1b3c211842104a2 0x45c05280cd0d6e 0x6dc351807b032e 0x11140b08389071a))) (q (q (w 0xaec07e82eb04c2 0xf541cc81a3011e 0x6fc1b68193062a 0x103c2c2407b805a) (w 0x2b615d80fd015a 0xf540568399044d 0xb40df836d00f6 0x174c0ff85d4805b)) (q (w 0x157c1f985c880f7 0x3842fe831c815b 0x64e16c80a505c2 0xb7a0dfc3510569) (w 0x15c14441938326 0xb62126c0e501c2 0xf0c1b78333053e 0xdbc16c428985da))))) (q (q (q (q (w 0x7ac1638055015e 0xad41588225018a 0xe5c144818902aa 0x1561408659039e) (w 0xccc0eb829f083d 0x7ae0ff85a283af 0x7fe2d183e90aad 0xb1a02ac31500a9)) (q (w 0x19040f4803b06f6 0x9740aa82b50562 0xf0c19a81830312 0x196402a81d7077e) (w 0xb418a81ff0502 0x7ae1cc81ea80ab 0x12542ee824b05b1 0xcd42148281015e))) (q (q (w 0x7ac1cc8281073a 0x139a02ac02d00aa 0x119c21381ed0d82 0x7ae18a82e5063a) (w 0x5ac31481730c5d 0xc7c2338415084e 0x7b609482e30886 0x11ac21f85050b7d)) (q (w 0x15422741ff8812 0xb8c1ac844280ab 0x109c236425d8252 0xc6c0388467009a) (w 0xd4a14fc2b70406 0xa6c1e241fb83f6 0xaee19a82ec8537 0x1160d4804501b5)))) (q (q (q (w 0xaca06dc11102bd 0x76015801d0406 0x604015c29108c9 0x167c1d3840682bf) (w 0x108404f845d0b06 0x29403c80e1024e 0x5bc0cf84c70332 0xc54044822105da)) (q (w 0xd3419a42038302 0xb9634d844705bf 0x57c17285ff0405 0x27c09342038302) (w 0x80c02a4333812e 0x1ad202ac02d01fa 0x168a101c2310432 0xafc27542198542))) (q (q (w 0x195c29a423181fa 0x87c30c80708543 0x944319812b0086 0xc7418f802905c2) (w 0x1084205845d0146 0x5dc06d824d0846 0x7aa10fc0fd0542 0xafc150821f01b6)) (q (w 0xe3c07e83990462 0xb410c8097013e 0x15423c808900aa 0x1554278858483d7) (w 0x168c1f185a0843f 0xd461c78478863b 0xe64112435980aa 0x140408397063a)))))) (q (q (q (q (q (w 0x1540f5809b031a 0xf8c2eb4081805a 0x954325436d8bb2 0x21bdc31b063e) (w 0x47401780cb0bf6 0x17040b5816d0c0a 0xc7c0458467082a 0x97417182310376)) (q (w 0x616480fd0252 0xa12017c37b06d9 0xf8c2c940cb80ae 0xdb4065811d8b22) (w 0x31418982dd040e 0x754003800101b6 0xa2c163839903a2 0x19fc15982b70526))) (q (q (w 0x1400a80270432 0x20409883970cb6 0x1540f5831502ca 0x11e41ac80fd005a) (w 0x4d41d9400180aa 0xe3c2a440158136 0x148204dc0550103 0x167c2c1805704aa)) (q (w 0x66428b802e8377 0x624150819f01b6 0x26c07e808909d6 0xd4a0f5c0550002) (w 0xecc0f881e10402 0x66c0bf8187028a 0x38c05281458332 0xc7c233842703c3)))) (q (q (q (w 0xc74198812905c6 0x15c0f041f1833e 0xbc2338427023a 0xa840cf81f101b6) (w 0xe5c19881eb063a 0x3f401680550002 0x5ea017c39d0136 0x109c07183a3014a)) (q (w 0x15c12a831f08ce 0x3f408e82a106da 0x26c017800100aa 0xafc02a863d02ca) (w 0xbe14e85568003 0x5e41d7861d034d 0xbcc0244055870e 0xe3c22d8589070e))) (q (q (w 0x102400386308093 0x1c0d58054800f 0x1561c8832d0c86 0x26e06982d30599) (w 0x53413583870912 0x71c22980390246 0x68c35c84730332 0xe441be80490302)) (q (w 0xd4408ec38f02ca 0x4741ea80fd0002 0x47615f800101fa 0x83c03481f700e1) (w 0x5dc021803b006e 0x64c10182af0786 0xcf41a5833302de 0xe7411682810392))))) (q (q (q (q (w 0xfcc2c640438112 0xc7c30882550aaa 0x934210845d0636 0x1a6275816f01b6) (w 0x15c2f680ab0b09 0x2820bcc0e501c2 0xaac15683e106aa 0x1a420183c70792)) (q (w 0xb8421185eb072e 0x5e4210845d0636 0x6ac23f40698112 0x18d403480a1835a) (w 0x108422e831b05c2 0x6ec275804302f2 0xe7418a80890312 0x5b409c81688087))) (q (q (w 0x119c19584150862 0x954065831f0422 0x22c046814100ae 0x6ec2ab859d0b06) (w 0x3f428f856b0b3e 0xd2c31f82c680d3 0x22e15882b503f2 0x11423380a50b81)) (q (w 0xb8c08b8129063e 0xb9c2714045862a 0xa7c02684ef0b0a 0x58402280db00e2) (w 0x6ac3168405036a 0x15e41a3821e808b 0x105421386450ca6 0x119c22e82e30252)))) (q (q (q (w 0xb84187831b01b6 0xd0c0e8800d008a 0x741e082c70be2 0x4d41a681210c42) (w 0xe741cb818d0262 0x9f404382810c86 0x3618a808b0506 0xc4423581ad0a75)) (q (w 0x7740f481fa803b 0x6ac20184010476 0xef40c2801d025a 0x9f4140800d030e) (w 0x10c03486430116 0xc541a28397073a 0x408e802d01fa 0x8b41b78192801b))) (q (q (w 0xda4202401d8502 0x28420240438afa 0xab410281dd0702 0xf1c27081c70556) (w 0xb8412886350086 0x28c18d831f0052 0x108c210840b08ba 0xe8c0dd801d02f2)) (q (w 0x22407e831502ca 0x8b430a401d86be 0x741cc8335005e 0x408e802d0312) (w 0x6ac030401d801a 0xac432482b48053 0x7441118682808b 0x7bc01282c70be2)))))))) (q (q (q (q (q (q (q (w 0x14142c140618006 0x6ba034c59b0b3e 0x1c0fc80c505ee 0x89415882b502aa) (w 0x1c632182810cb2 0x6ac1c180db051d 0xb1c0e881d5000e 0xc01381ed004a)) (q (w 0xc540c686310262 0x5941d180710c86 0x7fc0c28028804b 0xe8c00e827d004a) (w 0x34034800102ca 0x9607e802d023a 0x1c0fc83830531 0x9432c82b1056a))) (q (q (w 0xc540b283a300d2 0x408e802d01fa 0x18c2012c01d001a 0x9e321818d00c2) (w 0x157c2b1833f0945 0x236140861480d3 0xcd4017863f008a 0x3400e80250732)) (q (w 0x36000802d062a 0x9540ef864d0b5d 0x170c03882b300ae 0x5941d185e9074e) (w 0x3200ec2b7062a 0xe5c23c400d857e 0x107a038c00d004b 0x10141978389052e)))) (q (q (q (w 0x7cc01440a18806 0xb12051c1ab0706 0xe8a065c2c107de 0x40b280cb0146) (w 0x1c6038800d023a 0x4e61e98441065d 0x34038839908f1 0x4840058044801b)) (q (w 0x1a6c2c18569026a 0x384071808900ae 0xb8418d8467084e 0xe5c1b582fb0912) (w 0xe4052831502ca 0x68c23b81810332 0xe8c14884628017 0x1c60d184770b32))) (q (q (w 0x59403882bf0015 0x26c091400b81fa 0x114c04dc489036e 0x1ae40ab8153038e) (w 0xe641ce8335029a 0x11dc0cc80390016 0x47401681650302 0x2e000800d0346)) (q (w 0x38609c80cf0805 0x19bc0c480cd08fa 0xbac1c48157032e 0x68c2cc80e384c2) (w 0x54430340fd872e 0x68c2cc81650746 0x3408e802d01fa 0x38a07ec00b0002))))) (q (q (q (q (w 0x3f40d185990732 0x408e800d0016 0xfa42874001805a 0x16c2005c00109f2) (w 0x1272006c001072e 0xb626c810701b6 0x16c412a839909f9 0xafc024850b0bee)) (q (w 0x141c00582d7005a 0x143a005c001001a 0x111a006c00108ae 0x1260a3802d866a) (w 0x67c00683e30a1a 0x2c000850f05ae 0x6dc07985f8801b 0x11dc17c81530792))) (q (q (w 0x9541c581a3098e 0xe44285839d09fa 0x3f61f5850c81c7 0x38e1c5850901c6) (w 0x54c0ab807f0135 0x131c23b86b90332 0x3f404dc1a30302 0xe2c28480e3066a)) (q (w 0x2c00682d7057e 0x5f2000c00109f6 0x139426d400b82b6 0x38e1ab8662801b) (w 0x426083e909ad 0x41e1f984d081fb 0x47600084c1071e 0xfcc17f81af09a1)))) (q (q (q (w 0x422c84c10992 0xb8406c412181fa 0x13143078405003a 0x3e41cb83990706) (w 0x47426981210976 0x3f400084590356 0x7600084c1020e 0x130400e83ef09a9)) (q (w 0xae40d2401d8002 0x5cc03a40f98aa2 0xe5c1f284d081fb 0xcd2083c00109ae) (w 0x135208ec44702be 0x74083811d07c6 0x5a2083c00109ae 0x5860b981218c46))) (q (q (w 0x66409d84d3014a 0x60423b809b06fa 0x5b602784c30346 0x5b40bcc3eb09a9) (w 0x11641c584d101fe 0x3fe0008107003a 0xb8426280d90d35 0x134c244839d069a)) (q (w 0x26c1be8157066a 0x5e426181a308ee 0x3fc24c80db09b2 0x41c22c838b09a2) (w 0x425d801d0002 0x155c2bd85548003 0x12dc07e85d8803b 0x96c17781ca81b3)))))) (q (q (q (q (q (w 0x128c26f85630abe 0x10ec06c40ff87d2 0x16412340d98bb2 0x41e04c857280b3) (w 0x5b6093818905d9 0x3ac05983e70a45 0x424031856f02da 0x6a4232416d8002)) (q (w 0x3b40c4803101ae 0x42403180b101d6 0x3ac059844e8063 0x424018816d0132) (w 0x1a426040318002 0xe3c1c882ba80d3 0x2ce1cb807a8163 0x2cc06bc0ff01b1))) (q (q (w 0x6241d380b101b3 0x122c0008315013a 0xd3c14d40b18062 0x4a07fc2b5008a) (w 0x6340c1856f07ca 0x5941c783910cb6 0xe9c06c40138162 0x366018848b062a)) (q (w 0x8cc0c680ff0c61 0x36432081830506 0x2c418a81650026 0x3661c7807a8027) (w 0xa0405e865902a9 0xc541d380d6817b 0x2f422740d78916 0x4c06c80b301ae)))) (q (q (q (w 0x4e01880010162 0x2140228271015d 0xc5422780858502 0x1a2c0eb40b18132) (w 0xe8a05ec2810106 0x324078806780ce 0x35c0588335017a 0x1404c80b301b2)) (q (w 0x40b280130006 0x1cc32040038062 0x1782002c03300d6 0x4e0e081cf0256) (w 0x42c08380590172 0xe0008003089e 0x274349825301dd 0xe00186008063))) (q (q (w 0xfe2039c1770541 0x68c2c440b18546 0x2f614981d28173 0x1b206bc0f70aed) (w 0x40401f406d81f6 0x36612b8242807f 0xb2a01bc03704ed 0x88404040f1817e)) (q (w 0x86c07740f78006 0xb9207fc09501d6 0x6cc0a3819901ce 0x48a080c18108ca) (w 0x1522049c0990126 0x51e00080030202 0x3c6078817b0541 0x40018101028e))))) (q (q (q (q (w 0x24c092819c828f 0x3ac34e801f006e 0xb2c05f867301da 0xc0008147003f) (w 0x67c1868476806f 0x51c01b818108ca 0xc1c05840378006 0x24e04e80e9017e)) (q (w 0x5fc0a280670c81 0x66c0cc851b006a 0xd630d809d0546 0xa82033c1650662) (w 0x9cc0c681950096 0x2fc05d80b70126 0x42404e831500ce 0x3c40d981b50216))) (q (q (w 0xdc07b80030002 0xdc04e800301fe 0x2dc009404b8002 0x131c0248199026a) (w 0x60434d8465033e 0xc01b809d0096 0x55c23140038002 0x10240a88226806f)) (q (w 0xbac01b819705fa 0xc0d185990002 0x158c02d84a28093 0x5cc1ab80748097) (w 0x19e2b1855f0946 0x32a03ac04908f1 0xc03a80938146 0x191428c40498092)))) (q (q (q (w 0xb7a00ec01d0aaa 0x2dc0c6828706e2 0x11dc0cc80e7017e 0x36203ac1a30302) (w 0x2c6251855500a6 0x1744268833f0b91 0x19c05dc3f30962 0x39e18a83a701b3)) (q (w 0x128c2b181730095 0x12c430b85d08097 0x10041bb804b07e6 0x118420985f90792) (w 0x39c1ce82e3063e 0x1d408580f30366 0x41d380030092 0x7425140e7862a))) (q (q (w 0x163412b80f8803b 0x741f9802f0962 0x42c07983910726 0xe9c001804900ea) (w 0x7607383150002 0x9ec0f18349002d 0x127c25784a706ae 0xb8c25484b3094a)) (q (w 0x63c0c8803e81cf 0x9140b482e103ca 0x162c1bb8053080a 0x133c2ba852909da) (w 0x38c07e835d00b6 0x19142338417082a 0xc7c230841308ba 0x172c215858e807f))))))) (q (q (q (q (q (w 0x1174322803f01db 0x38c2cd403f863e 0x6cc01f40f18b3e 0x39c07880ed02e6) (w 0x179420985eb066e 0x118422f83f50c8a 0x19c171831f08ba 0xd941cb8399071e)) (q (w 0xec418a83a7003a 0x1d4085810901e6 0x7600080030092 0x6dc1b981530299) (w 0x36401fc1a308ee 0x40018049003a 0xd9c05840d982ca 0x10ba025c5610096))) (q (q (w 0x46c09f81bd0836 0x5ac0b4822903ca 0x2c60298243048a 0x3f40b9835d00b6) (w 0xfcc25885d10b1a 0x185401782c90096 0x119c22e84150c8a 0xd141ce82e3063e)) (q (w 0x12400e803f01b2 0x12e0b280010006 0x5f40ac824f0c29 0x12c24581ad036e) (w 0x7401f8315074e 0x59400080030092 0x366327845a8097 0x12400e803f0096)))) (q (q (q (w 0x12e0b280010006 0xfc025826908b5 0x74024800102ca 0xd74058404b8006) (w 0x38c07e805b0b16 0x39c07880ed02e6 0x19142f2841307ea 0x119c22e8461082a)) (q (w 0x16e1718067063e 0xa417083c908e1 0x6b40db817d035e 0xec4171805b0916) (w 0xe5c1cc807106ca 0x124025838f074e 0x59418a8003003a 0x164332843880b7))) (q (q (w 0x117c1fa85eb0b4e 0x18dc08140b1863e 0x10e408c81b9002e 0x2c41fa85a700b2) (w 0xb14349846b04aa 0x41c2668269087e 0xe3c03883a700b6 0x12c1b283970732)) (q (w 0xec4000831502ca 0x5e001801d0092 0x8ec01a82d1019d 0x4e417583310806) (w 0x760d18599013a 0x190409a80610745 0xe417d80bf016e 0x60434d84770332))))) (q (q (w 0x15b404e81a3003a 0x5c23c801d8546 0x59418a80010006 0x1261fa8316806b) (w 0x9c1dd81b304c5 0xe8c31f80450502 0x4084809d066a 0x5c01a8165062a)) (q (w 0xfd4329404b8006 0x98c1eb818d0262 0xc7c23384150366 0xa0413e82e3020a) (w 0x274025808b073a 0x74085810901e6 0xd40b283150002 0x25c003002e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10603995183),(1,16912228399),(2,571993284332815051387739168902),(3,1035953270299132054),(5,1080994214576504976),(6,47524241745527376853850783857548460063),(7,15302230163),(9,1135040706559164550),(10,73148535320199122744590422),(11,14362091567),(13,7674746351356409421964),(14,626470204061664447872091144351),(15,9298249001919732514975),(18,16242237626),(19,38884584385580661156708053453335019670),(20,139104597401773),(21,1135040712532254898),(22,1135040712465498299),(23,128657223270486),(24,73148498557335157607760031),(26,1090003066923261999),(27,15906668715),(30,1425454),(31,76473524262190246962397343),(32,34155069304946488477171729),(33,139103993356508),(34,1008924528259776662),(36,119853277716539),(37,8855491086210585788463),(42,9335137994165984805014),(46,968361340858146959),(49,87971601817747),(50,1860030631871299598),(51,4868347813514835887944825139748896),(52,8855473085559125844026),(54,1072082975572320985181528924174),(55,9003105606939157643476),(56,76473524289235486374322350),(57,138554706894993),(58,9335146993666778996895),(59,562165413741641321675455296180960576946210),(61,16913350842),(64,16913416433),(65,1099011914909573335),(66,73450914520230093336526983),(69,76473524248699791797272726),(70,1094503366741614778),(72,12618090910408098652182),(73,139104463184058),(74,968376734960574611),(77,76473524226165299106652318),(80,626470808524556242988467454125),(81,139104463184045),(86,128658297012326),(87,133605831155925),(89,16913326266),(92,16980459709),(93,8855491124146891137083),(94,8855450582408893153424),(98,837756402579759239),(101,16241868972),(102,9335142488417951441051),(104,26599578080260235488075790),(107,34156102417216046910119953),(108,1139543212580880544),(109,11611119761),(110,66498926925102680015872140),(111,12654610566797003505678),(112,626470808303172791157879439510),(113,13577312601639481630737),(128,1135040709310816415),(134,72846193360509895997669536),(141,1324114368224616454),(142,138554774438075),(143,284757342233196325944452268046),(144,14508844018487257410519054),(145,873792345753075846),(147,124804368777350),(148,927828394320977935),(149,873793445264703622),(151,1597612),(153,130307833077937),(155,5131994389536783180616870408740889),(156,134706416509078),(164,1089998115900219527),(165,16242229475),(166,1053937981860438154),(168,1139543762403811501),(175,138554774479035),(176,279788655306547048443858264078),(177,6936818041613878378638),(183,1859756),(186,139099966382240),(189,129205167038618),(197,468430992001515558),(215,1139539913106366621),(223,1040449725516800150),(225,8486470663288824971407),(230,15052993570294320398402),(231,16913424579),(235,9298262523715878797518),(243,846779546028318867),(250,123157315821664),(251,1094495120404390089),(254,29319698144468883111936022),(265,8412728728488221696160),(266,1950085030084952078),(270,91270203826323),(272,138554774528187),(274,8486470663288824971398),(275,16242262234),(277,28253782120),(278,1094498968963571890),(279,26599578134303431016529945),(282,7490215850328657715346),(283,34156139369260888915304480),(284,8301958174457740894356),(287,123159194714208),(288,26599578134329822517215302),(294,5801279234161443803717103689916438),(303,8412728724089973891266),(304,9335142504363957125292),(305,76473561110659443088392348),(306,8412728724089973784721),(307,8855274904080005603375),(308,139099832049809),(309,132503701921952),(310,8265069165717538734161),(316,68917073721256414755258518),(317,12322888959833724805134),(319,13577312602188029493265),(323,8966135553199758000274),(324,9298253517066379870386),(325,1089990970819895442),(330,1089997561312190569),(336,16913416364),(352,16241754226),(354,12483657786),(357,16913416410),(363,11544018974),(367,15705333927),(369,1080977169931051089),(370,1135040712465146006),(372,9298172442926029996188),(373,139104463192252),(374,138554774405298),(376,118211594018951),(380,9335151508261589835914),(382,986391685037899935),(386,10551893412126692425745),(389,1657386792527913008),(392,9335151511563211866284),(396,981870484633411611),(398,138554707198038),(408,16242262243),(409,124808999395466),(410,15705358563),(412,13429788191944845393964),(413,138554706624528),(424,16242319546),(432,1103514963975757970),(433,1008923975952834606),(438,138554707411056),(446,1974499),(447,102260554784826),(450,1612350795918622790),(453,139103993028781),(466,15033114711),(467,15034138713),(470,15680241426590918377489),(476,130307229155533),(489,16443654361),(490,139104463233211),(510,16443482301),(511,564568667813847574484555776172),(516,15302287532),(518,9335142504363957125280),(520,15089887040847405711394),(521,3481969),(524,3186983),(526,16242262141),(527,8634067138824709456076),(531,3547423),(532,1135040711928479954),(534,9298194954321929101383),(537,3481903),(538,24181431311148993462222862),(539,5940563222603443593246),(540,1035908187906162790),(541,1135033558256984169),(542,1080944184179867760),(546,9335142504363957125297),(547,138554774405307),(548,139104463233197),(549,13577312601638273679377),(550,138554774085807),(551,16913219770),(552,8855148803289835233310),(553,126457998590099),(554,3449175),(557,15704998060),(561,15302230187),(562,138554774012076),(564,24181431293125797785845777),(567,8265123242997524987979),(569,139100771729578),(571,133603280773290),(572,16242262202),(576,15033794656),(578,28253683800),(580,139104060407995),(585,963872585442344983),(587,1008885483583037465),(589,102261091672122),(606,225322920576877649162462814225),(611,133603213549707),(612,14631256088),(624,133605831123122),(628,24764022872),(634,279801954855811022553727868945),(649,16913350874),(650,86441553765684210439553055),(654,927821796849270862),(658,1008886590141939808),(661,34155069322960336895287313),(662,3210102781039014453262),(663,139104597352636),(666,16912842876),(675,138554573144176),(676,16913416426),(681,76472970819351584162988192),(690,16242131130),(700,5801348568476083368658189708288032),(702,16980402365),(704,9335079445721964413122),(708,139103925936314),(716,16980418748),(723,14631141466),(728,128655343992862),(738,131957100331120),(751,8264925050529462878257),(752,138554774421676),(753,138554169868318),(754,3383655),(755,1035951067181686880),(757,3449209),(759,1697919188905623600),(761,3088671),(762,16912957612),(764,522470888995160096),(768,16913416378),(769,6862891436128740794384),(772,1058466873409683663),(773,3023183),(778,15705260218),(783,508966138500808752),(787,123705729663118),(789,3514721),(790,139102986281120),(794,16980418780),(796,139100838912172),(797,3383639),(799,1139544311555875029),(800,968356393055764614),(801,14430003350),(802,3383631),(807,139104395567264),(808,8043708236831480209423),(810,138550478880798),(815,16912965804),(820,13872469519516050325587),(823,139100771664026),(826,65591900464948588764602508),(828,134156727763131),(829,1013428127551529110),(835,8412728726839155589314),(836,68917073721256414553850006),(837,968389382498336903),(838,68917073721253115616313494),(839,206715971362841),(841,1035923582545551507),(849,102815948423322),(854,123705729695894),(856,1139544861244612796),(857,26599578134303431016529942),(859,10551929440923711389721),(860,133605831098555),(868,702640708921843736),(869,29319698112943136233275424),(884,69521204589670402503540930),(894,1058469622188753101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s791320,get4 s791320 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s791320 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x12c15b808d0561 0xc540b2801d006a 0x400b809d0006 0x16641c58006806b) (w 0x274065804b8346 0xe5c05181650002 0x1660018017006a 0x16a425580e30b59)) (q (w 0xa04042822480b7 0x104c1fa805a80c3 0xb8c033831f08c2 0x16c024849a80b7) (w 0xe5c025805900c2 0xc540b280350732 0x3cc00b809d0006 0x15201ac0010216))) (q (q (w 0x1a024c1a30b32 0x112409c81b30a5e 0x1541a18262800f 0x18fc02282810366) (w 0x42418a8335000e 0x404e8035071e 0xe440b28003002e 0x1740be4007806a)) (q (w 0xbac04a81b702b6 0x76c00740358346 0x1403f8269008a 0xd40188149002a) (w 0x3ac07780330546 0xe5c0254005813a 0x6da00ac09d007e 0xeec0d684010016)))) (q (q (q (w 0x84140818d0192 0xcc02e864105e2 0x8604e80eb01de 0x84141808b0d25) (w 0x1604e8005002a 0xc3a00ac3910061 0x18d4041840101aa 0x18fc1a181d90682)) (q (w 0x1240b7801500aa 0x27407580050c9e 0x40018017000e 0x161a000c165062a) (w 0xc2c13f8379047e 0x16d41ec848d0826 0xf942db40038bce 0x177c2568003072e))) (q (q (w 0x42c2de83cb02ca 0x42cb83a50b76 0x43c00085b9021e 0x4041f4855a8007) (w 0x408785bd0006 0x1694237811e8007 0xf8c2dd40058b0e 0x408780078b7a)) (q (w 0x5e1f9855a802b 0xe3c11080318b6e 0x40878003002a 0x11bc0ef82408007) (w 0xe741a9858704da 0x9d430f83550bce 0x61c2d285b70662 0x12040cb82fd02a2))))) (q (q (q (q (w 0x68c1758377006e 0x177c2dd83a50b66 0x56087810b0b72 0x5401ac3ef0ab5) (w 0x408785bb02ca 0xfe1f585b6802b 0x165c00a85bb071e 0x56000810f0006)) (q (w 0xeac025c60b04f5 0x9b42da85e700a6 0x16dc1cc83970b0e 0x12b40b285df07e6) (w 0xe3c1f985b680ab 0x156c02a85b900b3 0x165c001801500ea 0xe000810f0216))) (q (q (w 0x34200ac001000d 0x143c26b842d0252 0x15241f18399072e 0xe5c14a83de80b7) (w 0x394211841d0bd6 0x13542eb804f011e 0x16c28685db096a 0xf8c26b405b863a)) (q (w 0xc74033c2bd09aa 0xe64216405b80b6 0x12dc26b804f01a2 0x15241f183910a1e) (w 0xe642c8407f80b6 0x15241c885cd03c6 0x12d426a804f01a2 0x19c02d807f0a1a)))) (q (q (q (w 0x3cc00a8115063a 0xac2ad40158006 0xf941f481f50b6e 0x19e00080150b7a) (w 0xfa432a802b09f1 0x19e2015c50f0bc6 0x294359826f03ae 0x5bc1ce819f0332)) (q (w 0x1ec0c082ed066a 0x78c2aa407f8a26 0x10b41f4815f0abe 0x39421184550552) (w 0x1fc1cb83990252 0x13440af849280ff 0x23c26b83e507d2 0x12dc1f284b0810b))) (q (q (w 0x4ec052812102e6 0x67c09484770332 0xcd40b78547073a 0x1ec0c082ed06fa) (w 0xfa415e84d68117 0x1fc045815f06fe 0x19c08a802b010a 0xae0798003002a)) (q (w 0xfa42ce815f0aad 0x5401585a307ca 0x14341f58508802b 0x28c16b402b8006) (w 0xae00180150056 0xe7424881290429 0xdf419a868f08a2 0xbe40a683c90136)))))) (q (q (q (q (q (w 0x11dc0cc813b0072 0x13ec0b281a30302 0x1fe17a806e80cf 0x45427f80670b61) (w 0xac00085030976 0x9fa015c0150006 0x4a41ab84370096 0x141c228850b09fa)) (q (w 0xac1cb838f0732 0x13fc2818115093a 0x16ea015c0030002 0x19ba01fc001007e) (w 0x68c1758599006e 0xb64124841e8097 0xf4c1b083b90642 0xbac17a80c10d62))) (q (q (w 0x89c033c04b0346 0xfe23c8015007e 0x78c042c3990b0d 0x34402b80848117) (w 0x16d41d384cb0116 0xac0798085872e 0x22e0008597007e 0x2360d18599006d)) (q (w 0x236046840908e5 0x28c0d182eb0b32 0x128a058c015007e 0xa9a05bc4b507de) (w 0xdfc2b1855f0cd2 0x18242c840c187de 0x14b40b9827f04de 0x104c06085d7052a)))) (q (q (q (w 0x108c21285eb08aa 0x3062b2808f01ca 0x32626a83ef0981 0x2dc064804f0181) (w 0x155a05bc56505ea 0xe5c05b85a107de 0x22c08a80b1071e 0xac00a80f3007e)) (q (w 0x16dc1cb85b4807f 0xf742f986b68117 0x2941e483a70996 0x11dc0cc803905f2) (w 0x5c2cb81a30302 0xfc01580f30b6e 0x165c0428001002a 0x21601580f30002))) (q (q (w 0x1e404d82df0319 0x122417a80c70022 0x66401c814d02ae 0x460d1818108ee) (w 0x2c62968603045d 0x2de26883f30981 0xb6c16c81830469 0x13c30140c1878e)) (q (w 0x13e15e822f0162 0x49c03e80790319 0x31401d8335069a 0x9bc16d82d90182) (w 0x185417a80b7009e 0x1e60b28011005e 0x1f625183f50955 0x158c2aa82cf09e9))))) (q (q (q (q (w 0x112a058c4df0ab2 0x16b42d4858502e6 0x2c603e80b107ea 0xbd416c836f0181) (w 0x104c027826f0162 0x13e047824d084a 0x131405381e30081 0x126426784c109a6)) (q (w 0xeb2020c04f0972 0x10941ab804f82e6 0x342cf859b0b06 0xe6403880410952) (w 0x45403c838f072e 0xac01f80850226 0x5400180f302ca 0xf7c12885ee8007))) (q (q (w 0x561bf8556801b 0x7e001801f0c01 0xc8a015c03300d5 0x12ea01fc30301ba) (w 0x3d427940418d92 0x16c02083e30a1e 0x54c35180b50083 0xc0b281b702fa)) (q (w 0x102035c01f0596 0x10600f806b0342 0xa82035c073036d 0xc020806b033e) (w 0x12d407d805a8083 0xb0202dc50d09aa 0x10402d806b033e 0x7e300801f0006)))) (q (q (q (w 0xc00f826b0541 0xac356401f8c02 0xe0c046402b8c4e 0x1062cc82eb088a) (w 0x100a01ac0350b75 0x159202dc32307a6 0x10401a805b05ea 0xc00f8001036e)) (q (w 0x68c0d580ca806b 0x169a01ac01f006a 0x120402d82f507da 0x10632782c10002) (w 0xd402081a306a1 0x119200fc003003e 0xd60c0847702a6 0xd5c020c4e904fd))) (q (q (w 0xdfc251855f0aaa 0x10202dc5570ac6 0x12dc21d8593057a 0x1061f485a309ae) (w 0x16c02083e90bb1 0x5dc03d83970732 0x6dc01a81710bea 0x1ea01ac01f0006)) (q (w 0xd4035c38f0442 0x191413d4035803e 0x1e60d8803480e7 0x2160c0819f08c9) (w 0x23600f803500f6 0x94421480af064d 0xe141d5826f0652 0x18ec2f28413054a))))))) (q (q (q (q (q (q (w 0x78c1ef8487091a 0xdfc2af855506ae 0x6a057c5570ab6 0x3200dc3270cea) (w 0x135c21d801b057a 0x1041f485bd0b46 0x42fa815d015e 0xd40018079010a)) (q (w 0x7c04683970732 0x121c0b38064801b 0x6c1ef818b04a2 0x99c0ae835703c6) (w 0xb141bf855f0aaa 0x1da020c5570ab6 0x9941fa8487051a 0xaf400d83df04a2))) (q (q (w 0x10ec2e7859302ba 0x168c29a84b709ae 0x15fc2e385bd0a66 0x1040e783b107d2) (w 0x214000800d02e6 0xe6401a800300f2 0x3600f808d072e 0x342ec83e90ac5)) (q (w 0x1ac01a801f010a 0xaf4268400d803e 0x54c31c401b8b3a 0xd60d18477036e) (w 0x156c240817700a9 0x1852020c5970b72 0x10422d862d05ea 0x400f8035036e)))) (q (q (q (w 0x3405c8003001a 0xb140bb805a80ab 0x1cc243405b82e2 0x19442c2868f04b2) (w 0xfd42ca85ad0b52 0xbd41e4807d0992 0x5940be862d0052 0x1ac4180806e80cb)) (q (w 0xbd4192406b8806 0x102400783ff050e 0x4bc035834307a2 0x16c032817702de) (w 0xc00081b70082 0x1541cb839900e2 0x1060b2800d003e 0xd0c0ed807f0c69))) (q (q (w 0xff4109837480b7 0x102427083c107f6 0x15f4240805b08c6 0x402a80410356) (w 0x106001800d003e 0x138414382f50219 0x4bc02d8409001e 0x104327837d0902)) (q (w 0x7c0018001001a 0x16dc00285b48007 0x37a002c5970b76 0x17c08b400d8152) (w 0x66c06180b50256 0x50c0f382fd02c6 0xf41cd8548801f 0xc01e401f8006))))) (q (q (q (q (w 0x156226803c8083 0x15401e839b00f5 0xb200fc01f0006 0x8ac23d402d871e) (w 0x43c2ef85b880ab 0x1b4242405b8216 0x96413f848308f6 0x12d414a859100cb)) (q (w 0x164a035c4d50a1a 0x10ec28784b700ca 0x19603583e309ae 0xc8a035c1730675) (w 0x71416a82170d0e 0x54c0ad817b06ea 0x1c16582a1025a 0x7c2a4814b036a))) (q (q (w 0x2f4145406f8002 0x25402e81c3017e 0x1c08786270d5a 0x19202ec01f013a) (w 0x454094836d00d6 0x197a003c001000e 0x17400381b7033e 0x15241cc800100de)) (q (w 0x15602a827e800f 0x1e08e80070079 0x152202ec35700a9 0x1c1cd8335088e) (w 0x1092032c07b000f 0x164a027c4b7009e 0x12dc05383050732 0x3cc08781150a1e)))) (q (q (q (w 0x1be003860080d7 0xa2437e81890d11 0x15742ad844f0502 0x7dc1934073839e) (w 0x1ba203bc2c305d2 0x1e614086fd0d0e 0x400f83e900e5 0x194037839b007a)) (q (w 0x13c0354073800e 0x1e4227404f822a 0x164c2de804f00ee 0x176421d856709e6) (w 0x73c00080730b8e 0x1bc1cd8399007a 0x1e0328007003e 0x21c01182390d19))) (q (q (w 0x27403186270056 0x1b41ef40238226 0x11ec01185eb0a1e 0x14c13f803f0906) (w 0x12dc0b8815904b2 0x135c0d480db036e 0x164c2de81130bc2 0x1cc2e385d90876)) (q (w 0xe6401e81cf0002 0x7c003806f0736 0xe5c2a4400780ca 0x131c0094023800e) (w 0x27c04b82ed02de 0x2cc1cb818105ca 0x1e00f80070046 0xb403d40138102)))))) (q (q (q (q (q (w 0xe440038013071e 0x3340704007800e 0xe2401b84730312 0x1664025826105d6) (w 0x28c31c40138346 0x1c0d180410026 0x43c00e8074803f 0x1ae40e380350136)) (q (w 0xe41cc8335029a 0x60423b80710332 0x7e00381a3003e 0x26c04c804900e9) (w 0x5340e384530246 0xcd40cc83c70072 0xe3c0c08477006a 0x1c0d1801f07aa))) (q (q (w 0x8e0d18444803f 0x12c01b80e902c5 0x6d40d1859905d6 0x14741ab82368057) (w 0xb621e84390a4a 0xb8c20183c90bf1 0x3c08b800501a6 0xe9c016800900be)) (q (w 0xcc02681e701e6 0x31c17a80a0800b 0xcc1d080050226 0xddc01b81e702c6) (w 0x6d417586390096 0x1c0d185990056 0x3340e14005803e 0xdc23981630312)))) (q (q (q (w 0xe8401182eb0096 0x261cd81a30b32 0x68c00480050819 0x16003801f0736) (w 0x1423b81430c71 0x1c0d1801f072a 0x24c004c479000b 0x302007c007000a)) (q (w 0xeec131401f85ea 0x4240228281004e 0xcd431f809d021e 0x4b433d85808047) (w 0xc4420181c70312 0x7a013c3bf0782 0xae30a801f8502 0x11c11e402d866a))) (q (q (w 0x1604320824b0712 0x1a2c15a827904be 0xeec20486430cf6 0xce1a181890306) (w 0x8c01881130059 0xf400180010746 0x8e003800f000a 0xb62b1805d0aa9)) (q (w 0xfd42d6805d0b09 0xf2402a4037805a 0x120425685e70052 0x42c02d85b90b0e) (w 0x224030403f821e 0x109c28a80e50b4a 0xa41e483db0922 0x140c24085e700ae))))) (q (q (q (q (w 0x1162ad85b90b0e 0x5bc1a084090781 0x128a014c0290802 0x7a016c267005a) (w 0xda021c2f50086 0xfd403e85ad02e6 0xfd42d4402d805a 0x10c016c02d0abe)) (q (w 0x44c08a80290792 0x8c1cc803f008a 0x1401e80030002 0x6cc0798007001e) (w 0xde34980208047 0x97c16185810649 0xcc1e381c70aa6 0x9a019c63f0686))) (q (q (w 0xe8c01880330b12 0xf40018001066a 0x1c011800f000a 0x132c0bb8496804f) (w 0xce2818481008a 0xb1401fc3f50b4d 0xc021802d02ee 0x4bc132402d807a)) (q (w 0x101419281af0016 0xf44019802d0612 0x6dc01483c90686 0xdc01383990002) (w 0xf4001800f0046 0xfa005c007000a 0x6ac24082c50086 0x9c01b800b035a)))) (q (q (q (w 0x4001800f0046 0x2e0028007007a 0xe6c01880bb00d1 0x2c002810f0216) (w 0x5d41cd845a801f 0x14003800f0047 0xe6c004400f8016 0x3404840098016)) (q (w 0x3cc0d98136801b 0x78c12a81fc804f 0xb62ad85550053 0xfcc2c680290b6d) (w 0x23c05b4029805a 0xbc2d880ad0052 0xa61d385c501e6 0x185405b82f5004d))) (q (q (w 0x1c1cd802f0b62 0x3c1cd83a10052 0x6a007c0050016 0xe6c007801507e6) (w 0x1c011800b000a 0x302007c00b000a 0xb8c17081110216 0xc4079831f0636)) (q (w 0xf241ec848f0c56 0x2b4140808306ae 0xe6c19a80050c2a 0x2c00483a1001e) (w 0x2c1cd80050b8a 0x6e0ba845a802b 0x2c1cd8005002a 0x6241584015800e)))))))) (q (q (q (q (q (w 0x1852011c281045a 0x1400480230736 0x2c007839b066a 0x2200ac015056e) (w 0xe6c19a80050056 0x43c003800b001e 0x1400d80150226 0x26003800b0736)) (q (w 0x400480590ab5 0xd42005c005007a 0xcd408781130056 0x240038003071e) (w 0x3640058005007a 0x240028007071e 0x1b2a002c009072a 0x10440e681df0416))) (q (q (w 0xd6c1e783cd06a6 0x17e40c3835506ba 0x153c2398255046e 0x152c1b185430a7a) (w 0x151428885390a9a 0xc1bb814f02ae 0xcc400982eb04c2 0x1c1ce83970346)) (q (w 0xedc15a4009800a 0x15c404d834b0666 0x10400e803d0002 0x66401c814d05f2) (w 0x68c004818108ee 0x3cc0038005072e 0x400b808a8013 0xd140048001807a)))) (q (q (q (w 0xd42224009800a 0x4005c1a3036e 0x141cb83450012 0x1440064001800e) (w 0x13dc2508541011e 0x14f42a784dd097e 0x4c001853f00ce 0x141cb8011073a)) (q (w 0x44c08780f3000e 0x12004c001022a 0x14aa006c009004a 0xb6c16c80a5040e) (w 0x35c2ac828105ea 0x137c26084a30aaa 0x3e2b1856109f2 0x140414082f505b1))) (q (q (w 0x114421a8207041a 0x4a428584fd086e 0x12aa008c10f022a 0xad2009c31902c2) (w 0xb641a5803b0666 0xa0417a801f05b6 0xfc400985ac802b 0x44c07981410022)) (q (w 0x4608781150252 0xd7408d841908e9 0xea40b580190672 0x11a409e820904fe) (w 0x12f429584130866 0x2ac212817304b2 0x163428484d10962 0x442d585790ba2))))) (q (q (q (w 0xe74094800f002a 0x2401e8003001a 0x3cc0878113022a 0x141cb834507ee) (w 0x11e2004c001000e 0x141cb80090016 0x6fc10e400d800e 0x3e04e80210506)) (q (w 0xc00780150c29 0xe5c004800b007a 0x1c0068001000a 0x6dc09984048007) (w 0xc18481ad064a 0x141cb80010012 0xe44002839f000e 0xa))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h91 h92 h96 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s791320 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z452 65),Z2102,Z3831,(R u65 Z452 65)⟩,⟨Z788,Z2367,Z3971,Z788⟩,⟨(R u91 Z1274 91),Z2787,Z4102,(R u91 Z1274 91)⟩⟩,⟨⟨(R u65 Z126 65),Z1901,Z3460,(R u65 Z126 65)⟩,⟨Z574,(R u98 Z2161 98),Z3900,Z574⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2482 u111 111) u128 128),Z3996,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1529 96),(R u127 (R u119 Z2852 119) 127),Z4121,(R u96 Z1529 96)⟩⟩,⟨⟨Z261,(R (R Z1979 u47 47) u55 55),Z3641,Z261⟩,⟨Z663,Z2250,(R Z3924 u76 76),Z663⟩,⟨Z1038,(R u98 (R u82 Z2586 82) 98),Z4024,Z1038⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4144,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z333,Z2045,Z3761,Z333⟩,⟨(R (R Z747 u31 31) u47 47),Z2329,Z3948,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1121 82),(R (R Z2697 u84 84) u124 124),Z4060,(R u82 Z1121 82)⟩,⟨Z1751,(R (R u60 (R Z3097 u28 28) 60) u64 64),Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1854,Z3317,(R u65 Z27 65)⟩,⟨Z512,Z2114,Z3860,Z512⟩,⟨(R u96 Z806 96),Z2371,Z3976,(R u96 Z806 96)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z2799,Z4107,(R u92 (R u91 Z1370 91) 92)⟩⟩,⟨⟨Z141,(R u34 Z1911 34),Z3488,Z141⟩,⟨Z622,(R (R Z2195 u47 47) u59 59),Z3907,Z622⟩,⟨(R u18 (R Z900 u2 2) 18),Z2488,Z4005,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1540 96),(R (R Z2883 u55 55) u64 64),Z4127,(R u96 Z1540 96)⟩⟩,⟨⟨Z287,(R u119 Z1987 119),Z3680,Z287⟩,⟨Z669,Z2276,(R Z3930 u76 76),Z669⟩,⟨Z1069,(R (R Z2619 u55 55) u59 59),Z4028,Z1069⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2965,Z4153,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z346,Z2055,Z3765,Z346⟩,⟨Z752,Z2339,Z3952,Z752⟩,⟨(R (R Z1153 u31 31) u55 55),(R u119 Z2727 119),Z4080,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1780,(R u63 (R u61 Z3128 61) 63),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1868,Z3328,(R u65 Z32 65)⟩,⟨Z525,(R u34 Z2125 34),Z3864,Z525⟩,⟨(R u96 Z817 96),Z2380,Z3981,(R u96 Z817 96)⟩,⟨(R u61 Z1467 61),(R u127 (R u119 Z2837 119) 127),Z4111,(R u61 Z1467 61)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1936 98),Z3505,(R u65 Z221 65)⟩,⟨Z646,(R (R Z2219 u111 111) u123 123),Z3913,Z646⟩,⟨Z917,Z2538,Z4012,Z917⟩,⟨(R u96 (R u92 Z1643 92) 96),Z2912,Z4132,(R u96 (R u92 Z1643 92) 96)⟩⟩,⟨⟨Z309,Z2011,Z3706,Z309⟩,⟨Z700,(R u61 Z2295 61),(R Z3935 u76 76),Z700⟩,⟨(R u18 Z1089 18),(R u119 Z2639 119),Z4033,(R u18 Z1089 18)⟩,⟨(R u98 Z1735 98),Z2997,Z4158,(R u98 Z1735 98)⟩⟩,⟨⟨Z402,Z2065,Z3789,Z402⟩,⟨(R (R Z776 u95 95) u111 111),Z2356,Z3957,(R (R Z776 u95 95) u111 111)⟩,⟨Z1182,(R u119 Z2739 119),Z4086,Z1182⟩,⟨Z1792,(R u63 (R u61 Z3138 61) 63),Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1887,Z3434,(R u1 Z104 1)⟩,⟨(R u91 Z555 91),(R u98 Z2154 98),(R Z3895 u76 76),(R u91 Z555 91)⟩,⟨Z830,(R Z2457 u47 47),Z3991,Z830⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2846 119) 127),Z4117,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1944 98),Z3613,(R u65 Z237 65)⟩,⟨Z657,(R u60 Z2229 60),(R Z3918 u76 76),Z657⟩,⟨(R u18 Z971 18),(R u34 (R u18 Z2560 18) 34),Z4020,(R u18 Z971 18)⟩,⟨Z1659,Z2947,Z4137,Z1659⟩⟩,⟨⟨Z328,Z2021,Z3724,Z328⟩,⟨Z721,(R (R Z2323 u111 111) u125 125),Z3940,Z721⟩,⟨(R u82 Z1114 82),Z2653,Z4055,(R u82 Z1114 82)⟩,⟨(R u98 Z1740 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4164,(R u98 Z1740 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2089,Z3826,(R u65 Z443 65)⟩,⟨Z781,Z2362,Z3965,Z781⟩,⟨(R u96 Z1223 96),Z2755,Z4094,(R u96 Z1223 96)⟩,⟨(R u98 Z1827 98),(R u61 Z3182 61),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1840 98),(R (R Z3226 u125 125) u128 128),(R u65 Z24 65)⟩,⟨Z460,Z2106,Z3832,Z460⟩,⟨Z790,Z2368,Z3972,Z790⟩,⟨(R u91 Z1277 91),Z2788,Z4103,(R u91 Z1277 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1903,Z3463,(R u65 Z127 65)⟩,⟨(R Z590 u28 28),Z2170,Z3902,(R Z590 u28 28)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2484 u111 111) u128 128),Z3998,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1530 96),(R u119 Z2855 119),Z4123,(R u96 Z1530 96)⟩⟩,⟨⟨Z276,(R (R Z1982 u47 47) u55 55),Z3663,Z276⟩,⟨Z664,Z2254,(R Z3927 u76 76),Z664⟩,⟨Z1051,(R u98 (R u82 Z2587 82) 98),Z4025,Z1051⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z2961 u123 123) u125 125),Z4146,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z335,Z2051,Z3762,Z335⟩,⟨(R (R Z748 u31 31) u47 47),Z2330,Z3949,(R (R Z748 u31 31) u47 47)⟩,⟨Z1126,(R (R Z2699 u84 84) u124 124),Z4061,Z1126⟩,⟨Z1763,(R u63 (R u61 Z3125 61) 63),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1855,Z3321,(R u65 Z28 65)⟩,⟨Z513,Z2115,Z3861,Z513⟩,⟨(R u96 Z811 96),Z2374,Z3977,(R u96 Z811 96)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2800,Z4108,(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R u34 Z1916 34),Z3496,(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z634,Z2200,Z3908,Z634⟩,⟨(R u82 Z902 82),Z2513,Z4006,(R u82 Z902 82)⟩,⟨(R u96 Z1541 96),(R (R Z2884 u55 55) u64 64),Z4128,(R u96 Z1541 96)⟩⟩,⟨⟨(R Z295 u66 66),(R u119 Z1996 119),Z3683,(R Z295 u66 66)⟩,⟨Z671,(R u61 Z2282 61),(R Z3931 u76 76),Z671⟩,⟨Z1070,(R u119 Z2632 119),Z4029,Z1070⟩,⟨(R u34 Z1723 34),(R u60 Z2966 60),Z4154,(R u34 Z1723 34)⟩⟩,⟨⟨Z349,Z2057,Z3773,Z349⟩,⟨(R (R Z773 u95 95) u111 111),Z2342,Z3954,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u119 Z2730 119),Z4081,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1781,(R u63 (R u61 Z3135 61) 63),Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1877,Z3335,(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z550 91),(R u98 Z2145 98),Z3866,(R u91 Z550 91)⟩,⟨(R u96 Z819 96),Z2381,Z3982,(R u96 Z819 96)⟩,⟨Z1479,(R u127 (R u119 Z2840 119) 127),Z4113,Z1479⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1937 98),Z3540,(R u65 Z231 65)⟩,⟨Z648,(R (R Z2221 u111 111) u123 123),Z3914,Z648⟩,⟨(R Z941 u27 27),Z2539,Z4015,(R Z941 u27 27)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R u61 Z2917 61),Z4134,(R u96 (R u92 Z1644 92) 96)⟩⟩,⟨⟨Z310,Z2016,Z3716,Z310⟩,⟨Z701,Z2309,(R Z3936 u76 76),Z701⟩,⟨(R u82 Z1103 82),(R Z2644 u123 123),Z4052,(R u82 Z1103 82)⟩,⟨(R u98 Z1736 98),(R (R Z3013 u90 90) u124 124),Z4159,(R u98 Z1736 98)⟩⟩,⟨⟨Z403,Z2068,Z3791,Z403⟩,⟨Z777,Z2357,Z3960,Z777⟩,⟨Z1192,Z2745,Z4090,Z1192⟩,⟨Z1795,(R u63 (R u61 Z3139 61) 63),Z1795,Z1795⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1892,Z3439,(R u65 Z115 65)⟩,⟨Z556,(R u98 Z2157 98),Z3896,Z556⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2458 u47 47) u64 64),Z3992,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2847 119) 127),Z4118,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1948 98),Z3620,(R u65 Z238 65)⟩,⟨Z658,Z2230,(R Z3919 u76 76),Z658⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),Z4021,Z1023⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2948,Z4138,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z330,Z2031,Z3756,Z330⟩,⟨Z722,(R (R Z2325 u111 111) u125 125),Z3942,Z722⟩,⟨(R u82 Z1115 82),(R u60 Z2664 60),Z4056,(R u82 Z1115 82)⟩,⟨(R u98 Z1742 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4166,(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2091,Z3828,(R u65 Z447 65)⟩,⟨Z782,Z2363,Z3968,Z782⟩,⟨(R u96 Z1228 96),Z2778,Z4096,(R u96 Z1228 96)⟩,⟨(R u98 Z1828 98),Z3221,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1850,(R (R Z3227 u125 125) u128 128),(R u65 Z25 65)⟩,⟨Z471,Z2109,Z3854,Z471⟩,⟨Z792,Z2369,Z3974,Z792⟩,⟨(R Z1286 u90 90),Z2789,Z4104,(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z128 65),Z1905,Z3464,(R u65 Z128 65)⟩,⟨Z618,(R (R Z2191 u47 47) u59 59),Z3904,Z618⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2485 u111 111) u128 128),Z4000,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1535,(R (R Z2880 u55 55) u64 64),Z4124,Z1535⟩⟩,⟨⟨Z281,(R (R Z1983 u47 47) u55 55),Z3668,Z281⟩,⟨Z665,(R (R Z2273 u76 76) u124 124),(R Z3928 u76 76),Z665⟩,⟨Z1057,Z2594,Z4026,Z1057⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z2962 u123 123),Z4148,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z341,Z2052,Z3763,Z341⟩,⟨(R (R Z749 u31 31) u47 47),Z2332,Z3950,(R (R Z749 u31 31) u47 47)⟩,⟨Z1129,Z2700,Z4062,Z1129⟩,⟨Z1764,(R u63 (R u61 Z3126 61) 63),Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1866,Z3325,(R u65 Z29 65)⟩,⟨Z517,Z2117,Z3862,Z517⟩,⟨Z812,Z2375,Z3978,Z812⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2802,Z4109,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1922 34),Z3498,(R u1 Z207 1)⟩,⟨Z643,Z2211,Z3909,Z643⟩,⟨(R u82 Z912 82),Z2525,Z4008,(R u82 Z912 82)⟩,⟨(R u96 Z1542 96),Z2901,Z4129,(R u96 Z1542 96)⟩⟩,⟨⟨Z300,(R u119 Z2000 119),Z3684,Z300⟩,⟨Z694,(R u61 Z2286 61),(R Z3933 u76 76),Z694⟩,⟨Z1072,(R u119 Z2633 119),Z4030,Z1072⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u60 Z2968 60),Z4155,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z378,Z2060,Z3784,Z378⟩,⟨(R (R Z774 u95 95) u111 111),Z2344,Z3955,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2732,Z4082,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1789,(R u63 (R u61 Z3136 61) 63),Z1789,Z1789⟩⟩⟩,⟨⟨⟨Z88,Z1880,Z3339,Z88⟩,⟨Z551,(R u98 Z2148 98),Z3868,Z551⟩,⟨(R u96 Z823 96),Z2435,Z3986,(R u96 Z823 96)⟩,⟨Z1490,(R u127 (R u119 Z2841 119) 127),Z4114,Z1490⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1942 98),Z3542,(R u65 Z232 65)⟩,⟨Z654,(R (R Z2222 u111 111) u123 123),Z3915,Z654⟩,⟨(R u91 Z963 91),(R u34 (R u18 Z2551 18) 34),Z4016,(R u91 Z963 91)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R u61 Z2918 61),Z4135,(R u96 (R u92 Z1649 92) 96)⟩⟩,⟨⟨Z315,Z2019,Z3719,Z315⟩,⟨Z707,Z2311,(R Z3937 u76 76),Z707⟩,⟨(R u82 Z1107 82),Z2647,Z4053,(R u82 Z1107 82)⟩,⟨(R u98 Z1737 98),(R (R Z3015 u90 90) u124 124),Z4161,(R u98 Z1737 98)⟩⟩,⟨⟨Z405,Z2076,Z3810,Z405⟩,⟨Z778,Z2358,Z3962,Z778⟩,⟨(R u96 Z1210 96),(R Z2751 u125 125),Z4091,(R u96 Z1210 96)⟩,⟨Z1799,(R u63 (R u61 Z3140 61) 63),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1893,Z3445,(R u65 Z118 65)⟩,⟨(R u91 Z557 91),(R u98 Z2158 98),Z3897,(R u91 Z557 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2459 u47 47) u64 64),Z3994,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2849 119) 127),Z4119,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),Z1955,Z3632,(R u65 Z239 65)⟩,⟨Z659,(R u60 Z2233 60),(R Z3921 u76 76),Z659⟩,⟨Z1025,(R u98 (R u82 Z2577 82) 98),Z4022,Z1025⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2958,Z4140,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z331,Z2039,Z3758,Z331⟩,⟨Z723,(R (R Z2326 u111 111) u125 125),Z3943,Z723⟩,⟨(R u82 Z1119 82),(R u60 Z2665 60),Z4058,(R u82 Z1119 82)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2093,Z3829,(R u65 Z449 65)⟩,⟨Z784,Z2364,Z3969,Z784⟩,⟨(R Z1231 u84 84),Z2781,Z4098,(R Z1231 u84 84)⟩,⟨(R u98 Z1829 98),Z3222,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1852,(R Z3228 u125 125),(R u65 Z26 65)⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z2112,Z3858,(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z795,Z2370,Z3975,Z795⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2794,Z4105,(R u92 (R u91 Z1369 91) 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 Z1910 34),Z3467,(R u65 Z130 65)⟩,⟨Z621,(R (R Z2193 u47 47) u59 59),Z3906,Z621⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2486 u111 111) u128 128),Z4004,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1536,(R (R Z2881 u55 55) u64 64),Z4126,Z1536⟩⟩,⟨⟨Z283,(R (R Z1984 u47 47) u55 55),Z3670,Z283⟩,⟨Z666,(R (R Z2275 u76 76) u124 124),(R Z3929 u76 76),Z666⟩,⟨Z1058,(R (R Z2615 u55 55) u59 59),Z4027,Z1058⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z2964 u123 123) u125 125),Z4152,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z344,Z2054,Z3764,Z344⟩,⟨Z751,Z2333,Z3951,Z751⟩,⟨Z1135,(R u61 Z2708 61),Z4064,Z1135⟩,⟨Z1777,(R u63 (R u61 Z3127 61) 63),Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1867,Z3327,(R u65 Z31 65)⟩,⟨Z519,(R u34 Z2122 34),Z3863,Z519⟩,⟨(R u96 Z813 96),Z2377,Z3980,(R u96 Z813 96)⟩,⟨(R u61 Z1456 61),(R u127 (R u119 Z2834 119) 127),Z4110,(R u61 Z1456 61)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1932 98),Z3500,(R u1 Z211 1)⟩,⟨Z645,(R (R Z2217 u111 111) u123 123),Z3912,Z645⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2537,Z4010,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨Z1546,(R Z2911 u128 128),Z4130,Z1546⟩⟩,⟨⟨Z308,(R Z2006 u111 111),Z3686,Z308⟩,⟨Z695,(R u61 Z2293 61),(R Z3934 u76 76),Z695⟩,⟨Z1076,Z2636,Z4031,Z1076⟩,⟨(R u98 Z1732 98),(R u60 Z2969 60),Z4157,(R u98 Z1732 98)⟩⟩,⟨⟨Z400,Z2064,Z3787,Z400⟩,⟨(R (R Z775 u95 95) u111 111),Z2345,Z3956,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1176 u95 95),(R u119 Z2738 119),Z4084,(R Z1176 u95 95)⟩,⟨Z1790,(R u63 (R u61 Z3137 61) 63),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1886,Z3399,(R u1 Z99 1)⟩,⟨(R u91 Z554 91),(R u98 Z2151 98),Z3881,(R u91 Z554 91)⟩,⟨(R Z825 u76 76),(R (R Z2456 u47 47) u64 64),Z3990,(R Z825 u76 76)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u119 Z2843 119) 127),Z4115,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1943 98),Z3543,(R u65 Z233 65)⟩,⟨Z656,Z2223,Z3917,Z656⟩,⟨(R Z966 u84 84),(R u34 (R u18 Z2557 18) 34),Z4018,(R Z966 u84 84)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2946,Z4136,(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩⟩,⟨⟨Z320,Z2020,Z3721,Z320⟩,⟨Z718,Z2320,(R Z3939 u76 76),Z718⟩,⟨(R u82 Z1109 82),(R u60 Z2652 60),Z4054,(R u82 Z1109 82)⟩,⟨(R u98 Z1739 98),(R (R Z3017 u90 90) u124 124),Z4162,(R u98 Z1739 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2077,Z3813,(R u1 Z421 1)⟩,⟨Z779,Z2361,Z3963,Z779⟩,⟨(R u96 Z1222 96),Z2753,Z4092,(R u96 Z1222 96)⟩,⟨(R u98 Z1826 98),Z3177,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1898,Z3458,(R u65 Z125 65)⟩,⟨(R u91 Z558 91),(R u98 Z2160 98),Z3898,(R u91 Z558 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2460 u47 47) u64 64),Z3995,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1528 96),(R u127 (R u119 Z2850 119) 127),Z4120,(R u96 Z1528 96)⟩⟩,⟨⟨Z249,Z1958,Z3635,Z249⟩,⟨Z660,(R u60 Z2242 60),(R Z3922 u76 76),Z660⟩,⟨Z1037,(R u98 (R u82 Z2583 82) 98),Z4023,Z1037⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4142,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z332,Z2042,Z3760,Z332⟩,⟨(R Z746 u47 47),(R (R Z2328 u111 111) u125 125),Z3945,(R Z746 u47 47)⟩,⟨(R u82 Z1120 82),(R (R Z2695 u84 84) u124 124),Z4059,(R u82 Z1120 82)⟩,⟨Z1746,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z1746,Z1746⟩⟩,⟨⟨(R u65 Z450 65),Z2096,Z3830,(R u65 Z450 65)⟩,⟨Z786,Z2365,Z3970,Z786⟩,⟨(R u91 Z1273 91),Z2782,Z4101,(R u91 Z1273 91)⟩,⟨(R u98 Z1836 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
