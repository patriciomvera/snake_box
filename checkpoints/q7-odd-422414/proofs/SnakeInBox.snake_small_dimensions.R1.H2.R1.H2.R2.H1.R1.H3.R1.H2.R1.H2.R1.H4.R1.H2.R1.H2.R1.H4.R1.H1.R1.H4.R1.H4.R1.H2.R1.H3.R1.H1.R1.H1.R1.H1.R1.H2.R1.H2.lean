import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899384334) (lf 1117012018828214424) (lf 100065222246416)) (node (lf 88520417992845) (lf 1396146674501828630) (lf 1925227) (lf 16241680498)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 9150688575524852891828) (lf 737358)) (node (lf 127004935774343) (lf 58829174300683) (lf 3522863) (lf 127004935774343))) (node (node (lf 11208351879) (lf 106114751783081) (lf 121510263619740) (lf 10201333784)) (node (lf 46731190542357) (lf 31339772715033) (lf 132507057873101) (lf 12214550582)) (node (lf 35736342749201) (lf 106115288670369) (lf 8389566573) (lf 15704342624)) (node (lf 15637749927) (lf 1504246261309030414) (lf 3293509) (lf 15637749927))) (node (node (lf 10403045515) (lf 32439284441139) (lf 893029) (lf 128653330300956)) (node (lf 819738705199775878) (lf 136902151184537) (lf 132507057856721) (lf 138550948364346)) (node (lf 105563922071704) (lf 1679555) (lf 991297) (lf 138553901154406)) (node (lf 102816082665643) (lf 63228026183699) (lf 3342691) (lf 102816082665643))) (node (node (lf 918828892453732493) (lf 8929061900174174208146) (lf 127558852591782) (lf 11678277678)) (node (lf 50031738724379) (lf 103366643826842) (lf 134156727894226) (lf 1597530)) (node (lf 1482921) (lf 1646665) (lf 3375389) (lf 1482921)) (node (lf 4094042157) (lf 14564352151) (lf 3391859) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 96768768688294) (lf 1558296054712582170) (lf 9664462864)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 1630362445917274154) (lf 16912769148)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 8121131065) (lf 16107044942)) (node (lf 127005875298439) (lf 1679437) (lf 3506487) (lf 127005875298439))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 12986944727638820388896) (lf 136349643374616)) (node (lf 954862087250813074) (lf 136901614297269) (lf 130307900154029) (lf 131953610063926)) (node (lf 35736342732817) (lf 106115221553312) (lf 139104127525053) (lf 16912449632)) (node (lf 12416524425) (lf 62128917192783) (lf 3539279) (lf 12416524425))) (node (node (lf 13624369291) (lf 63225610002451) (lf 1941733) (lf 1335326)) (node (lf 119307817394325) (lf 9150449853405433594008) (lf 132506990739632) (lf 12885639232)) (node (lf 352291) (lf 1876169) (lf 3162371) (lf 133057014022256)) (node (lf 129205167038635) (lf 1089987672217763986) (lf 3506535) (lf 129205167038635))) (node (node (lf 43433863553039) (lf 12416622771) (lf 136905372803303) (lf 12886237248)) (node (lf 85772310036618) (lf 35738222026805) (lf 2007157) (lf 1597541)) (node (lf 1876149) (lf 15638012103) (lf 3473695) (lf 1876149)) (node (lf 15906218155) (lf 1728711) (lf 3539315) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 1450033) (lf 53332555817037) (lf 85772107743256)) (node (lf 12013707411) (lf 101167352135846) (lf 129758144512170) (lf 15369355310)) (node (lf 1318945) (lf 139100905906333) (lf 136905641107641) (lf 1876058)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 3440955) (lf 8486322021408760414342))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 106994141370980030466244642) (lf 100066027552796)) (node (lf 30238650327059) (lf 101717107875993) (lf 139104127393965) (lf 13087752250)) (node (lf 53328528744465) (lf 680003) (lf 139104060407996) (lf 16108003440)) (node (lf 32438747504683) (lf 132505178579089) (lf 3473755) (lf 32438747504683))) (node (node (lf 24740957921293) (lf 133603213615283) (lf 1612345848116297766) (lf 639006)) (node (lf 7969822190145161576596) (lf 1531963) (lf 1990771) (lf 126456722931776)) (node (lf 1466531) (lf 1026937276964864194) (lf 3482023) (lf 138554706460786)) (node (lf 129205167022219) (lf 16443416787) (lf 3391851) (lf 129205167022219))) (node (node (lf 783705509597364358) (lf 12685090997) (lf 136904835915945) (lf 1335386)) (node (lf 1286173) (lf 68723570860061) (lf 136905641320629) (lf 15705071722)) (node (lf 30239724199943) (lf 14564270217) (lf 3195173) (lf 30239724199943)) (node (lf 12684992653) (lf 1777753) (lf 3187075) (lf 12684992653)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 68725987057693) (lf 105563317338136)) (node (lf 12013756563) (lf 1515577) (lf 1941613) (lf 102266795671606)) (node (lf 53328528793629) (lf 4362477601) (lf 136905573990584) (lf 16912449626)) (node (lf 7046897705) (lf 15906611405) (lf 3326269) (lf 7046897705))) (node (node (lf 900812294652502150) (lf 7084346957107568115856) (lf 8929278099347788546210) (lf 10469621788)) (node (lf 10268893319) (lf 136902151184565) (lf 1974385) (lf 15369453626)) (node (lf 106113677893785) (lf 1728707) (lf 1024097) (lf 16912449637)) (node (lf 58827831894059) (lf 131955422757008) (lf 3375457) (lf 58827831894059))) (node (node (lf 112711552966797) (lf 133603213598867) (lf 128108608413863) (lf 15704342558)) (node (lf 1269787) (lf 1414162721943142426) (lf 134706483716307) (lf 136352327729216)) (node (lf 1384611) (lf 15503794375) (lf 3293449) (lf 1384611)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3539307) (lf 8633913990596238000266))) (node (node (lf 95667109314694) (lf 16443154581) (lf 136904835670185) (lf 15436374118)) (node (lf 121506840682637) (lf 106115557187741) (lf 139104933028021) (lf 16643981379)) (node (lf 96218610196615) (lf 50033081294923) (lf 3408175) (lf 96218610196615)) (node (lf 1433647) (lf 14564270233) (lf 83572547584016) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 1360112928808026126) (lf 50033349713947) (lf 105562780467216)) (node (lf 114909770817679) (lf 1396146674501730326) (lf 58830516477995) (lf 16643981347)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 9298262528114529304756) (lf 786510)) (node (lf 100617059360903) (lf 58829979607051) (lf 3408183) (lf 100617059360903))) (node (node (lf 13355835527) (lf 132503030849705) (lf 138553297895580) (lf 126454038577176)) (node (lf 86321931657363) (lf 66524279136281) (lf 132507057873069) (lf 12214599734)) (node (lf 53328528793617) (lf 106115490054320) (lf 139104664527069) (lf 16107044960)) (node (lf 12416589993) (lf 1504245711217672206) (lf 3342661) (lf 12416589993))) (node (node (lf 11476787339) (lf 63225610018867) (lf 958565) (lf 131951865233436)) (node (lf 1253401) (lf 136901614182553) (lf 132507057856689) (lf 12885450816)) (node (lf 105563922071696) (lf 1745091) (lf 925793) (lf 131957099724906)) (node (lf 96218878664843) (lf 12470512450370236071954) (lf 3408231) (lf 96218878664843))) (node (node (lf 1171471) (lf 1482805) (lf 127008761233574) (lf 12215148598)) (node (lf 50031738740763) (lf 103366643761306) (lf 134156727894194) (lf 786499)) (node (lf 1876137) (lf 7047028807) (lf 3359007) (lf 1876137)) (node (lf 11879686315) (lf 1777863) (lf 3424627) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 96768768688270) (lf 1558295504352788506) (lf 131951059927056)) (node (lf 1204243) (lf 101717107859607) (lf 1630361895557480490) (lf 105564793733166)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 8121032761) (lf 16643981390)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 3522871) (lf 6715398561535624495238))) (node (node (lf 9740205152083657170950) (lf 106114751766673) (lf 1859683) (lf 138548666662936)) (node (lf 954862087519248530) (lf 106115288719529) (lf 139104396091597) (lf 136351656640566)) (node (lf 53328528777233) (lf 1597507) (lf 139104597410012) (lf 15436914790)) (node (lf 15637881001) (lf 53331750412305) (lf 3162451) (lf 15637881001))) (node (node (lf 13624500363) (lf 102816619602099) (lf 2007269) (lf 12482723870)) (node (lf 119309428072601) (lf 9150418326558640242840) (lf 132506990543024) (lf 12885688384)) (node (lf 811043) (lf 1745101) (lf 3293443) (lf 136355548954736)) (node (lf 102816082649227) (lf 5973385299) (lf 3539303) (lf 102816082649227))) (node (node (lf 43433863667727) (lf 12685058227) (lf 132506789404873) (lf 1335363)) (node (lf 102265051635858) (lf 35738222026781) (lf 112434676557187076642734132) (lf 1876163)) (node (lf 1026919682631073954) (lf 14564335817) (lf 3490079) (lf 1026919682631073954)) (node (lf 12685025453) (lf 1728663) (lf 3309941) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 26941189333009) (lf 68725987057755) (lf 10200793112)) (node (lf 14161191059) (lf 101167352135830) (lf 129758144315562) (lf 131953073193006)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 136904835801273) (lf 15435874394)) (node (lf 1384489) (lf 13758980237) (lf 3473723) (lf 1384489))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 133606435250403) (lf 102265050841116)) (node (lf 30238650327047) (lf 136901614297257) (lf 8855504637150434525356) (lf 12482887738)) (node (lf 53330676293657) (lf 811075) (lf 1139544861982818492) (lf 16242221170)) (node (lf 58827026571307) (lf 132505178546321) (lf 3490139) (lf 58827026571307))) (node (node (lf 9887797121271134789642) (lf 102816619585683) (lf 1612345298024710182) (lf 737310)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 1666395641519816786) (lf 128655746220096)) (node (lf 1859747) (lf 1630279) (lf 3514795) (lf 138555109113976)) (node (lf 6862972516324592599178) (lf 14832836821) (lf 3441003) (lf 6862972516324592599178))) (node (node (lf 79174434898054) (lf 16443187381) (lf 128108608430249) (lf 786467)) (node (lf 85837127663781805736280084) (lf 95509714830349899516968988) (lf 139104664576213) (lf 16107044931)) (node (lf 56628540203047) (lf 15638012041) (lf 3309861) (lf 56628540203047)) (node (lf 15906349229) (lf 16711885013) (lf 3219847) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 106114751783085) (lf 139103053717661) (lf 13087473688)) (node (lf 14161240211) (lf 31339772813337) (lf 68727060930667) (lf 105565330604086)) (node (lf 18144022437905) (lf 106115557171377) (lf 136904768684216) (lf 827488)) (node (lf 11879653543) (lf 14832738445) (lf 3350935) (lf 11879653543))) (node (node (lf 80396297311661228071944203) (lf 8855301943827497320616) (lf 1876069) (lf 10469720092)) (node (lf 12282175639) (lf 136901614280857) (lf 7584194665) (lf 128655343566906)) (node (lf 106113677893777) (lf 1859779) (lf 1024065) (lf 16913309820)) (node (lf 58827026554891) (lf 131955422724240) (lf 3514795) (lf 58827026554891))) (node (node (lf 918820095555379338) (lf 6863008549520194945170) (lf 127008828350631) (lf 16107044894)) (node (lf 32437673631771) (lf 103916399648939) (lf 134706483716275) (lf 138551351017536)) (node (lf 1417379) (lf 13490512007) (lf 3457291) (lf 1417379)) (node (lf 1417261) (lf 14832803989) (lf 3342701) (lf 1417261))) (node (node (lf 1187857) (lf 1499191) (lf 8855486620552901755048) (lf 15704809578)) (node (lf 121508719763613) (lf 139101174472891) (lf 136905641074869) (lf 16644595832)) (node (lf 127005338443943) (lf 58829174317131) (lf 3440943) (lf 127005338443943)) (node (lf 26941189349415) (lf 16711884953) (lf 85771570872336) (lf 26941189349415))))) (node (node (node (node (lf 1204359) (lf 97318524510375) (lf 1558296054712647754) (lf 13087408144)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 1630362445917470794) (lf 16644333688)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 9298276040562678857908) (lf 1876046)) (node (lf 127005875364007) (lf 128656552321218) (lf 3424567) (lf 127005875364007))) (node (node (lf 11208417415) (lf 106114751783057) (lf 138553297830044) (lf 128653061865496)) (node (lf 99516339658901) (lf 106115288719541) (lf 139104127639757) (lf 15369420854)) (node (lf 53330676293663) (lf 106115490054304) (lf 139104664527037) (lf 16241279072)) (node (lf 11879653513) (lf 1712209) (lf 3457359) (lf 11879653513))) (node (node (lf 13624270987) (lf 32439284424723) (lf 1876195) (lf 136349911810076)) (node (lf 101715631349911) (lf 7084382990303170461848) (lf 132507057660081) (lf 13087801408)) (node (lf 105563922038928) (lf 1679561) (lf 925761) (lf 136355146301546)) (node (lf 129204361732267) (lf 16309199059) (lf 3424615) (lf 129204361732267))) (node (node (lf 25840603766799) (lf 3825639475) (lf 1908841) (lf 12483584058)) (node (lf 102814874558611) (lf 102816283967642) (lf 134156727763122) (lf 1597536)) (node (lf 1482925) (lf 4899528713) (lf 3408159) (lf 1482925)) (node (lf 12684992683) (lf 1777815) (lf 3473779) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 96768768655502) (lf 1810525) (lf 136349106503696)) (node (lf 5570224147) (lf 100617327796375) (lf 130307900334251) (lf 13087653934)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 136905641238745) (lf 16912449614)) (node (lf 8486322024707362447522) (lf 14027432139) (lf 3359035) (lf 8486322024707362447522))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 63229100089443) (lf 10469228572)) (node (lf 1237015) (lf 106115288719513) (lf 139104396091565) (lf 138550679928886)) (node (lf 53330676293661) (lf 581699) (lf 139104597409980) (lf 15705350250)) (node (lf 15637749897) (lf 62127843434513) (lf 3359067) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 1892455) (lf 12885426206)) (node (lf 6789122479188201341064) (lf 9150449853405433495704) (lf 132506722107568) (lf 12885729344)) (node (lf 1368227) (lf 1876173) (lf 3350935) (lf 138554572243056)) (node (lf 129205167055019) (lf 7852433491) (lf 3211625) (lf 129205167055019))) (node (node (lf 96216999387275) (lf 12148170901) (lf 132506789404841) (lf 1597603)) (node (lf 102265051635850) (lf 33539064504349) (lf 139104933028083) (lf 15436636262)) (node (lf 1368103) (lf 15638077641) (lf 3522847) (lf 1368103)) (node (lf 11879686285) (lf 1630359) (lf 3342709) (lf 11879686285)))) (node (node (node (lf 873787397950750854) (lf 35737416622097) (lf 53332555816989) (lf 10939990040)) (node (lf 10403111059) (lf 101167352037526) (lf 1062978719843958954) (lf 136351119769646)) (node (lf 18144022470673) (lf 1581121) (lf 136905574121688) (lf 16107044954)) (node (lf 2751782921) (lf 14832771277) (lf 3506491) (lf 2751782921))) (node (node (lf 110512261243017) (lf 132503030800529) (lf 8634112179769926238370) (lf 105563585773596)) (node (lf 100615582834835) (lf 136901614297241) (lf 9298226494919463764140) (lf 12482986042)) (node (lf 53330676293649) (lf 1630403) (lf 1024121) (lf 16643981413)) (node (lf 58827831877675) (lf 131955422757064) (lf 3539291) (lf 58827831877675))) (node (node (lf 86321394720907) (lf 133603213631667) (lf 128108608643271) (lf 786462)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 1666395641519816754) (lf 131954281152576)) (node (lf 434217) (lf 56630151028807) (lf 3547567) (lf 434217)) (node (lf 8633913991695816810658) (lf 16443449557) (lf 3457387) (lf 8633913991695816810658))) (node (node (lf 95667176464522) (lf 12685058197) (lf 136905372803273) (lf 1335392)) (node (lf 121506840682651) (lf 106115557187765) (lf 139104664576181) (lf 16107724912)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 3326245) (lf 56628540137479)) (node (lf 15906218125) (lf 14564368537) (lf 3416479) (lf 15906218125)))) (node (node (node (lf 11208302727) (lf 97318524526737) (lf 139103053652125) (lf 10201186328)) (node (lf 14161436819) (lf 35737953558553) (lf 110016824881924623227781164) (lf 13087719478)) (node (lf 35736342749209) (lf 106115557171361) (lf 1121530463204868280) (lf 1876064)) (node (lf 12416524455) (lf 1504246261309063238) (lf 3547567) (lf 12416524455))) (node (node (lf 10403029131) (lf 8855234388183685070992) (lf 827491) (lf 10469769244)) (node (lf 12282159251) (lf 106115288604825) (lf 7584194609) (lf 131953878499386)) (node (lf 106113677861009) (lf 11953940565911115726914) (lf 991345) (lf 131956831289446)) (node (lf 58827831861259) (lf 1728595) (lf 3539297) (lf 58827831861259))) (node (node (lf 918828891648401546) (lf 8929061901273753084066) (lf 127558852821190) (lf 16643981342)) (node (lf 50029859676187) (lf 102816351084699) (lf 134706483585203) (lf 639043)) (node (lf 1482915) (lf 15503777927) (lf 3326221) (lf 1482915)) (node (lf 4094009387) (lf 16443416725) (lf 3457393) (lf 4094009387))) (node (node (lf 82209907429036952849072140) (lf 11437233557518980268054) (lf 9150634525732254580904) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 139104664330421) (lf 16912449603)) (node (lf 100616656707719) (lf 58829979639883) (lf 3457327) (lf 100616656707719)) (node (lf 1360113478899417126) (lf 136903762026649) (lf 9663922192) (lf 1360113478899417126))))) (node (node (node (node (lf 1335431) (lf 792729753094504590) (lf 1558296054712647706) (lf 9664315408)) (node (lf 7674638256168252850316) (lf 101717107957927) (lf 1630362445917470762) (lf 16912449571)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 2039929) (lf 15704342606)) (node (lf 127005338427527) (lf 112163810721930) (lf 3473719) (lf 127005338427527))) (node (node (lf 13356032135) (lf 132504104607919) (lf 6510321745) (lf 131951596797976)) (node (lf 117108525703317) (lf 101717107974297) (lf 139104127639725) (lf 128655075131446)) (node (lf 53328528777241) (lf 106115489988768) (lf 139104664395965) (lf 16643981408)) (node (lf 15637815465) (lf 53331750412361) (lf 3490127) (lf 15637815465))) (node (node (lf 11476885643) (lf 63225878470707) (lf 1908965) (lf 138548935098396)) (node (lf 119307817394327) (lf 9150449853405433594024) (lf 132506990739664) (lf 12885540928)) (node (lf 864779649611399312) (lf 1745097) (lf 794689) (lf 138554169589866)) (node (lf 102815948431499) (lf 16309182611) (lf 3457383) (lf 102815948431499))) (node (node (lf 43432789811215) (lf 7852204085) (lf 108807751488355205353373736) (lf 12885426211)) (node (lf 102814874558603) (lf 1548349) (lf 133605831098546) (lf 1876035)) (node (lf 1876141) (lf 14027399367) (lf 3440927) (lf 1876141)) (node (lf 11611234445) (lf 14564253847) (lf 3506547) (lf 11611234445)))) (node (node (node (lf 1597579) (lf 96218677297294) (lf 53332555817045) (lf 138548129792016)) (node (lf 5570453523) (lf 828762948696850582) (lf 129758144512202) (lf 11677728814)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 136905641238713) (lf 786522)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 3391803) (lf 8486285992611741450374))) (node (node (lf 110512261111943) (lf 132503030833297) (lf 106993846205060452603936802) (lf 10940022812)) (node (lf 30238650343447) (lf 136902151184567) (lf 132507057627309) (lf 105565599039546)) (node (lf 35736342700049) (lf 614467) (lf 139104597278908) (lf 16107044965)) (node (lf 1400875) (lf 62128917192721) (lf 3391835) (lf 1400875))) (node (node (lf 15944059559947) (lf 133602945179827) (lf 56631493189671) (lf 1597470)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 1085497268139327664) (lf 15369502784)) (node (lf 1400995) (lf 1876181) (lf 3449251) (lf 136355683172466)) (node (lf 129204361715851) (lf 14832804051) (lf 3309929) (lf 129204361715851))) (node (node (lf 96216999387271) (lf 16443154611) (lf 136904835915977) (lf 1335374)) (node (lf 102264984453258) (lf 33539064438813) (lf 136905641320661) (lf 15704342595)) (node (lf 30239724216359) (lf 15638143177) (lf 3178789) (lf 30239724216359)) (node (lf 15906250925) (lf 118761350283414) (lf 3449251) (lf 15906250925)))) (node (node (node (lf 2617319431) (lf 62126769446959) (lf 68725718605853) (lf 102264782405656)) (node (lf 12013723795) (lf 100617260679318) (lf 129207784521898) (lf 138550143057966)) (node (lf 35736342749213) (lf 4362543137) (lf 136905574121656) (lf 16643981402)) (node (lf 7046832169) (lf 15906513101) (lf 3522875) (lf 7046832169))) (node (node (lf 900812294115631238) (lf 132504104607889) (lf 8929260084949279064226) (lf 13087506460)) (node (lf 10268893331) (lf 106115288703129) (lf 9298240007367613317292) (lf 12483035194)) (node (lf 88521223381137) (lf 1663171) (lf 1024113) (lf 16644874360)) (node (lf 32438747488267) (lf 114912656949392) (lf 3318163) (lf 32438747488267))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 128108608643239) (lf 1875998)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 3211529) (lf 10773348927599370633250)) (node (lf 8633859947400709554314) (lf 14564368533) (lf 3506539) (lf 8633859947400709554314))) (node (node (lf 95667176464518) (lf 16443220149) (lf 136905372803241) (lf 1335397)) (node (lf 121506840682645) (lf 106115557187757) (lf 139104933028053) (lf 16241942642)) (node (lf 100617059377319) (lf 1663051) (lf 3326251) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 16711885001) (lf 3383707) (lf 8707709976289488486540)))) (node (node (node (lf 10134610055) (lf 132503030849709) (lf 138553297895628) (lf 10201284632)) (node (lf 15944596496403) (lf 66524816023607) (lf 139104396091627) (lf 12214452278)) (node (lf 53328528793625) (lf 106115557105825) (lf 2072701) (lf 15435874400)) (node (lf 11342766217) (lf 1504246261309063182) (lf 3178821) (lf 11342766217))) (node (node (lf 11476770955) (lf 1466419) (lf 860261) (lf 15369207836)) (node (lf 12282159239) (lf 136902151184553) (lf 13577312604388730732592) (lf 136351925076026)) (node (lf 88521156264080) (lf 1646787) (lf 991329) (lf 136354877866086)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 3162467) (lf 90068884478223274941366282))) (node (node (lf 918828892453707914) (lf 8929043885775664726162) (lf 127558852821158) (lf 16912449566)) (node (lf 50029725442067) (lf 103366643826858) (lf 133605898215603) (lf 1597518)) (node (lf 1417385) (lf 1035937878814244998) (lf 3457297) (lf 1417385)) (node (lf 3020251149) (lf 1777875) (lf 3482023) (lf 3020251149))) (node (node (lf 82209907429036952849072136) (lf 1396146674501828646) (lf 9150666052578913616040) (lf 16107462768)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 9298276040563618513076) (lf 16913031292)) (node (lf 127005875314855) (lf 50033081278475) (lf 3506479) (lf 127005875314855)) (node (lf 1360113478899417102) (lf 136903761928345) (lf 10939924496) (lf 1360113478899417102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86630482190d1d 0x158a3aac36b06a1 0x17bc2bd45638bee 0x4223abc5c50af7) (w 0x10c038475981c6 0xfe61fc83508eb7 0x171a2c6c5f70b19 0x67414945c78aa2)) (q (w 0xcdc19d848e8ebb 0x1d860d0847e8ebf 0x139a3b1c38d0ea9 0x15542b647658132) (w 0x1d9e0b981fc8adb 0x1da638a84150c85 0x1dae2be85df0ad1 0x7fa3b6c0e30215))) (q (q (w 0x484304476f8372 0x96400a4121824a 0xd640c7477182a2 0xd9c1af4773804e) (w 0x1dde10f84c88eeb 0x1de610580450925 0x4323bdc76b0215 0x96a3bec11f015e)) (q (w 0x7a4296477f84d2 0x127c263478183ca 0x1e161fd851a8f07 0x123a3c3c4ed09c9) (w 0xadc0b54789893e 0x16962ef85a48f17 0x169a3c6c2330651 0x1e3e2bf85a78b76)))) (q (q (q (w 0x16b22a7c54f0b09 0x154c2ca45ad8bee 0x1e462fa858e8bef 0x17dc2d947938aca) (w 0x1adc18187288bef 0x1abc2a386b68f2b 0x1e6629d87288f2f 0x1e6e38785470d91)) (q (w 0x19c637086710029 0x1b8634486ff0029 0x19a636286690029 0x19d633a86e50029) (w 0x199635886650029 0xc9419481eb0625 0x14c40f783268d63 0xaf43c5479d8616))) (q (q (w 0xfe61fa83f88f17 0x3aa2bec5510af9 0x1622075c0ed0016 0x15ac14180ed8aa6) (w 0x1124225852a8f3f 0x1e8e2a785668f43 0x3b62b580ed0509 0x198e34e86630029)) (q (w 0x82a2c0c5550b01 0x86c193469d8386 0x15aa3d3c30b0f4b 0xfec28c45538aa6) (w 0x1b2c14f87268ad7 0x1a243c5429f8d46 0x1ea617b82fb0e76 0xcf23d5c21b02d5))))) (q (q (q (q (w 0x54416f47ad8b3e 0x112c29647af829e 0x1ebc3c587b18892 0x1cec344816a8f17) (w 0xadc15e878b0d13 0x55c2a685748f5f 0x15d6020820e8a9b 0x1eaa3d9c4ed0a31)) (q (w 0x78c16f47ab8442 0xb823dac2f70646 0x11c16f47b785f6 0x73424947b985c2) (w 0x1ef611383228f77 0xb543dfc7910b05 0x13b427147c1850a 0x1f1621984908f87))) (q (q (w 0x1d323e3c5f50b5d 0x1d323e4c74108d2 0x14523e5c697044e 0x16942b447cd89da) (w 0x1c9a3e8c3a10f9f 0x19723e9c5390a6a 0x1c9a3eac6550a7e 0x132a3ebc53d0a86)) (q (w 0x14fc36c47d98956 0x150439346d98d96 0x118236cc6d90a8e 0x1aaa3edc17b08da) (w 0x16123eec6a30a7e 0x1616100857b8af6 0xa423efc22d064d 0xa423f0c14d02a2)))) (q (q (q (w 0x1f840c287ab04d6 0xcd419d84628f57 0x72c2ba82e28fc3 0x198434680148aeb) (w 0x1b7c33780148cc3 0x1b7e21687208cdf 0x1c3a3f1c26d0155 0x1cfa3f2c63d01ba)) (q (w 0x13823f3c71f0a7e 0x4323f4c4450896 0x13323f5c2010ed6 0xc4408247758eea) (w 0x5340c747ed883a 0x13241b6847c831f 0x88410647ef8996 0x14fc3a547f182ee))) (q (q (w 0xb7a3f9c7d70e46 0x145a3fac2f50496 0xa4a3fbc4470896 0x13323fcc0b504a6) (w 0x17723fdc36b06de 0x124c21c45518aa2 0x1c3a2eec00f0092 0x1ff631e8729082e)) (q (w 0x1ffe0f281f30925 0x200617881b905ad 0xb2616681610591 0xb360af81650595) (w 0x8e2401c5ef0bc5 0x8fc16f42398346 0x201e22484b4900b 0x2026134827105c1)))))) (q (q (q (q (q (w 0x1522405c57b0405 0x42b785498be2 0x6cc0dd880d82ae 0x203e2fa85e08377) (w 0x7621b8c371006d 0x17d42bc481183c6 0x6322c7c58f1027 0xc4c191418d829a)) (q (w 0x20560af81610466 0x205e35f81b90d29 0x10da2aac5550b2d 0x1ada21bc153088a) (w 0x165e11f824705ca 0x20660218045092d 0x108240dc49f0921 0x1efc13f481d87b2))) (q (q (w 0x207e24f852a8f7f 0x17522f0c8130bc1 0x208e2c988218bbe 0x209629882770a55) (w 0x209e0f281eb0415 0xb52414c19b0415 0x17d42e8482b848e 0xc8a417c583105b)) (q (w 0x131425948318556 0x178c2f785d29067 0x178e23584c68ba7 0x14c22e8c8130ba1) (w 0x17c42d5481387b2 0xbec29745ab8b3e 0x17162f785c4906b 0xb622f7c75d031d)))) (q (q (q (w 0xf4c1a848378b1e 0x132c0d3847c9073 0x15ec0fe447d898e 0x20ee0af82ce8af7) (w 0x140a41ec3cf06a1 0x20fe28a851b04e6 0x11ea420c2690589 0x210e28a85190356)) (q (w 0x52422c5ef052d 0xc9a30ac61b0c2a 0x167a30dc32904e2 0x152619e80010a92) (w 0x167e12082451019 0x211e29382770a09 0xb2a0acc1590029 0x212619383250346))) (q (q (w 0x145a425c255052d 0xbdc171484d88ca 0xca40f58324909f 0x214e1ea852a90a3) (w 0x10d22bdc57b0509 0x151c36d4435888a 0xd2c21248558a72 0xf6427044238846)) (q (w 0x11e41fb8514884b 0x14540d5851890af 0x216e12a84e690b3 0x42a2fac5f50ac9) (w 0x151c391485d8f26 0xde41bf854890bf 0xdb41b384608a93 0xa043d1810c90c3))))) (q (q (q (q (w 0x12d61cc84b48f47 0x1332431c2330991 0x4e4192486588d2 0x16be2fa85ae90cf) (w 0x17d607184090eb2 0x21a61be80dd0811 0x133426381ef0969 0x17542ef85b090d7)) (q (w 0x132425783508bab 0x9dc16f486d8ff6 0x36c084486f84de 0x21c00d803890e3) (w 0x20a4107401b8112 0x134c2dd85e6810f 0x95427148298b66 0x21d6158829490e7))) (q (q (w 0xcf243bc2f910cd 0xc3443345a38b46 0x21ee260851490f3 0x162a43ec1d10ee1) (w 0x8cc191458b8b3a 0x21fe159851a8b3b 0xa441498025031d 0x117c0ce851a9103)) (q (w 0x93c271488388e2 0x1d84231488589e2 0x11a428a476188ba 0x2226276852a910f) (w 0x222e0d783770925 0xfba446c0e305b1 0xad414a488f804e 0x224e0d0847a9123)))) (q (q (q (w 0xcf244ac0e30811 0x9bc28245a18b42 0xcf244bc4e109ce 0x16ec2d9433d8b56) (w 0x123c02583868b57 0xb9c19145b38922 0x226623484c68b77 0xa4244dc0670215)) (q (w 0x42a44ec293004a 0x14623e8c0670fa2 0xcec21b489f855e 0x1f8e04887e2886f) (w 0x98221ac1530869 0x5340c5426182a2 0x140622585008317 0x10e2281c44b0a05))) (q (q (w 0x54412f443982a6 0xf2619c83c884bf 0x7520e9c14f03a5 0x53c0ec41d5829e) (w 0x75e0a781d683b3 0x6421c3c337070d 0xcd41af4191829a 0x13fe22584fe86bf)) (q (w 0x96a12ec15104b9 0x112c282425b82a2 0x12ce22484b28a0b 0x1d8a1c2c3370709) (w 0x111c23d4763866e 0x11fe223847e88f7 0x1dfa25bc449096d 0x53c408477f82a2))))))) (q (q (q (q (q (q (w 0x211e1ec88469023 0x6fa42fc54510bd 0x5343b941bf8292 0x119e21f84668ee7) (w 0x1272275c44309d5 0xcc41e1449d8882 0x10be0a5842e8787 0x1fb2218c14b0861)) (q (w 0x112441947ed80b2 0x1ea63d487ae9067 0x17723d5c31b0f55 0x5240dd45dd82a6) (w 0x152619785488377 0x23bac3350ee9 0x156c01d40018a96 0x152e2b781568077))) (q (q (w 0x55a2adc57102ad 0x177c2af41578ae6 0xee2ef803a8abf 0x156a2b7c5f10b7d) (w 0x16dc2ac455b8be6 0x62db80008ab3 0x15722b8c5b70b41 0x166c2bb455d8b36)) (q (w 0x15de2cd85988ae7 0x520a6c14d0029 0x54c00a415d82ba 0x53e0a7801482a7) (w 0x520a8c1510029 0x19ac00a415b82b6 0x166e33b80148b33 0x522d0c6490029)))) (q (q (q (w 0x1a0400a45b78cf2 0x177e33f80148b7f 0x522f8c62f0029 0x19ec00a45f38d0a) (w 0x562ff80148c5f 0x5aa003c00702d5 0x440b5400d801a 0x5ae336816a8023)) (q (w 0x10c2217c333085d 0x10f421744318666 0x10c621e8430885f 0x10e221ac33b0869) (w 0x112c4234439888a 0x54e19d8152887b 0x166a195c32b0b31 0x1bac0b545998dd2))) (q (q (w 0x166e1cb883282d7 0x16da2d0c64f0b41 0x1bdc2df45b78dda 0x177e37a85de8b7f) (w 0x17ca2f8c6370be1 0x1bc431745f38df6 0x5630280148bff 0x1772302c2fb0f15)) (q (w 0x1e4416a45dd808e 0x18de144877e8c5f 0x1926006800702a1 0x75a335c3990995) (w 0x11c074466d808e 0x7940eb467785c2 0xa4a33cc2e505c2 0x18bc2b243e187c2))))) (q (q (q (q (w 0x19fe255847c8cf7 0x139a212c3cf0849 0x42a340c4e307a2 0x7bc40346858f9e) (w 0x221a374c4c7099a 0xc2419346eb89de 0x1bc620b88688ddb 0xb5a37bc50509c9)) (q (w 0x1c330478b90ba 0x1392330c00d0022 0xb3a3d7c23f077a 0x20ce425829302fe) (w 0xeb4342c685073d 0x11a4435484780ce 0x228617d853090d7 0x15222ddc2990b75))) (q (q (w 0xafc33048a38782 0x532452c6910572 0x15c42e748a78042 0xc940f5823c9153) (w 0xbdc19348ab8652 0x128c26448ad845a 0x22c6157851a915f 0x1012459c2770a01)) (q (w 0xab443348299052 0x14ac4598530916b 0x198634886609167 0x101219ec33d0785) (w 0x10741a843c386fa 0x7ac29844058836 0x176e2a685da916f 0x214a43ac17f10e9)))) (q (q (q (w 0xc34193485387a6 0xd64235845c9173 0x22f611b83269177 0x131a45fc35908b9) (w 0x1322460c36906ce 0x1332461c4cb06da 0x10cc24748c5846e 0x23261e284e0918f)) (q (w 0x13cc46448cb87aa 0x233627a84e29193 0x4ec467c2370651 0x234e3f180d291a3) (w 0xda6231836908bd 0x16ca46ac2fb05c5 0x16ce21988c7071e 0x1e0a463c4db0a59))) (q (q (w 0xa0246bc36b06de 0x39c17148d9847e 0x19b246ec1d111b7 0x12da46fc2e103c6) (w 0x238624b848f0392 0xbdc471c1c905c5 0x239e12a829091cb 0x145a474c1af05a5)) (q (w 0xabc19148eb89d2 0x1174013818a91db 0x11d41a8402788be 0xfdc1f9835091df) (w 0x22fe23788be91e3 0x23ce1ff83fd06a1 0x1d5247ac2c10651 0x20fa3aac3d3072a)))))) (q (q (q (q (q (w 0x146241fc34708ea 0x12941a848f78a06 0x23ee160851a91f3 0x23f625383010a61) (w 0x23fe171809904bd 0x94c14b490185be 0xf4422c83ee9207 0x2ec28d8519052a)) (q (w 0xaa428c43d1856a 0x241e1de83ee920b 0x146a484c2770a05 0x127c23b84c90346) (w 0x243627c86609217 0x11721dfc3bf1145 0x13c448248a387c6 0x9540e482de920b))) (q (q (w 0x24464418026921f 0xb82489c0af0211 0x944272491584aa 0xc0c210491789e2) (w 0x246627688890a5a 0xc8a48dc4ad0a59 0x69c23d491d85ee 0x24862508350923f)) (q (w 0x1462491c1e903a5 0x11a40c7492589f6 0x13dc1a8492788ee 0x24ae253852c9253) (w 0x128c496c22f0995 0x146c15a8910925f 0x24c6071810e9223 0x1982499c13f0651)))) (q (q (q (w 0x108249ac30b060e 0x3640854937868e 0x24ee49a852e9273 0x20e249ec13b0649) (w 0x13bc2704839871e 0x17bc425493f878a 0x214c1a8494184aa 0x96a429c49f11ae)) (q (w 0x11b4431494384d6 0x251e2d7810e928b 0x244241ec38f1079 0x12ac459491188d2) (w 0xb0c28d48b38696 0xd2c259494988e2 0x25363b882e09297 0xa422fbc5f705ad))) (q (q (w 0x13e428c494f847e 0x11dc286893a92a3 0x24d427c852e9277 0x133425682330cc2) (w 0x14b249dc93b098e 0x14341a889350732 0x1a44346836f08ee 0x12ac478495387a6)) (q (w 0x24ec4a984c712ab 0x151c34586910d1a 0x150c349853f0d2a 0x24a249dc5390d2e) (w 0x24d4298852f0956 0x1a44346847508ee 0x198427c851c9253 0x13342568233114a))))) (q (q (q (q (w 0x8b44864953898e 0x243649a84cb0a5a 0x12b426188a50645 0x254c23b8935121a) (w 0x151c345893b121b 0x150c349853f0d2a 0x17d249dc5390d2e 0x218c49a4953815e)) (q (w 0x1d5449489550a62 0x151c34586910d1a 0x150c349853f0d2a 0x255e49d85390d2e) (w 0xe5429683d906a1 0x130423b8929126a 0x1a36348868d06da 0x24d433084f90a59))) (q (q (w 0x1a462648863045a 0x1474494c5250645 0x1a4426284ad114a 0x1a2c49d89570d1a) (w 0x1a4c29f86950a8e 0x1a3c29c86970a86 0x198427c8516898b 0x1a461168233114a)) (q (w 0x1a4e29587550a29 0x14b234ac0af0f45 0x169c2eb469789ea 0x147415f89349277) (w 0x146a28ec68d0a5e 0x42f5468d857e 0x17ae0f7852c8003 0x140a49ac2110645)))) (q (q (q (w 0x256628b895787aa 0x121a4adc3e50525 0x384203495d835e 0x25860d781fe92bf) (w 0x1f624b1c433092d 0x3433147d98762 0x8224b2c6a50022 0x1c4b24967844e)) (q (w 0x1be037820c92cb 0x14ba4b4c21f0415 0x2044107496b84d6 0x5ec22f4811841a) (w 0x25be12882de92db 0x125c2488391070d 0x1a96352896492e3 0x259611882bd0651))) (q (q (w 0x1bb24b9c2b70649 0x96417046ed8456 0x25de182832492eb 0x2240d683730035) (w 0x7ac0f785308037 0xdce0d08190835b 0x25e612884f109c5 0xb7a4bdc17b0411)) (q (w 0x132a4bec2e30132 0xe6423e497f83d6 0x260e06e810a9303 0xa7414f83fb0c41) (w 0x4ae095862c853f 0x118a4c2c2e705ad 0x1714228498782da 0x262e137825e9313)))))))) (q (q (q (q (q (q (q (w 0x26360af821f0fdd 0xeda4c7c58103fd 0x25c0a84991871a 0x1384137825a9327) (w 0xf1c3b2499589ce 0x265e47885188ecb 0x83a4ccc1850529 0x13224cdc14f029a)) (q (w 0x89c0a3499d83d2 0x118c0d0818a828f 0x163c16b499f88ba 0x268e0dc87209343) (w 0x1ada14fc29f0d45 0x1efc16a49a39346 0x163e2c782d28f7f 0x248e24b8923091d))) (q (q (w 0x14b44d2c3990841 0x1fdc39b49a78a5e 0x26ae123827e9353 0x170a4d6c22d1239) (w 0x163c10149af905a 0x8401184628b1f 0x6c40db880c8047 0x253e0b6894e9363)) (q (w 0x16042aa81fd05a6 0x26d60b9871e9367 0x24824dbc4b10a61 0x14440649218ff6) (w 0x27c079404f809e 0x13b4439405181be 0x37e23a84c6813f 0x9ac24a82db04b5)))) (q (q (q (w 0x1294295852d071e 0x125419c88f0892b 0x13b427184e1013a 0x112448c825a9373) (w 0x125446589b902d2 0x13b427184e1013a 0x129c180852c892b 0x1dfc13484470c92)) (q (w 0x125428c88590a2a 0x138c2708339013a 0xe4424b449589da 0x1ac2fe43918922) (w 0x19430348cb80d2 0x1a8a465c8cb0ca2 0x48c30149b9936a 0x18e24ddc6cb0c9a))) (q (q (w 0x26f6359865101b6 0x1af432d80db0c85 0x27060d18516937f 0x19324e1c4a30921) (w 0x16fa4e2c6c700d6 0x271e399800d000e 0x2726110821b000d 0x1ae400680070cc9)) (q (w 0x53c0a682089397 0x27360b5800d000e 0x1a4e7c6570019 0x273c2d049d18cae) (w 0x10445349cf93a2 0x272a453c20b0412 0x25f445349cb8022 0x273600889cc914f))))) (q (q (q (q (w 0x704453c8a705c5 0x274e1e783c893a3 0x273e32b8011139d 0x14c429683d90a01) (w 0x34008866893ab 0x201a4ebc6cf000e 0x201e26484cd072e 0xb1a4ecc37d0d91)) (q (w 0x276e0ce8269050e 0x8224eec27105bd 0x118a4efc1a3033a 0x204c28049e186a6) (w 0x2636256898c9027 0x27724f1c4a70921 0x67410349dd84d2 0x204c27f42078346))) (q (q (w 0xeac1d7870889ff 0x104c20a8646875f 0x1adc20a86329027 0x279e24f84c893cb) (w 0xe7a4f4c37d0739 0xd4c1d149eb86fa 0x27be0c1829693db 0x27c615c82bf000d)) (q (w 0x2026404825f05c1 0x204c31d84190e31 0x1c2c1d5860c8833 0x27ce276852c9027) (w 0x12ca4fac2f50649 0x7344b849f78732 0x106620c87fc93f3 0x14ba3fec2bf0651)))) (q (q (q (w 0x8324fbc52d13ee 0x264c4fdc01f004a 0x27f614a82911327 0x10824ffc5470ca9) (w 0xf642028a01872a 0x7a429887811407 0xdbc4494a0583ca 0x146a503c5170a32)) (q (w 0x140c1ea83471126 0x15640ab4893940e 0xee41a283ba82af 0xeee1a583b68773) (w 0x104e32f84130ca5 0x9dc437804705c1 0x7bc104455984de 0x10c0ec4a0983d2))) (q (q (w 0x57c4ef8a0b841a 0xc8a506c1a3033a 0x280c2984a0f85f6 0x11a42644a038a5a) (w 0x284e2a3864c9423 0x12b44618655045a 0x285e4ff864c942b 0x193c50a8a030616)) (q (w 0x14b250ac4ad0cae 0x133a50cc4f905fa 0xafc5074a1b8346 0x193c4aa852a943b) (w 0x193c4aa4a1f8cae 0xf9414a4a218cae 0x8cc15f89289447 0x11dc2a3864d10c6)))))) (q (q (q (q (q (w 0x285a494c65510b2 0x127c2964a258572 0x13e45128518944f 0x287a494c929139e) (w 0xc1c5094a1f8a1a 0xf4c1a884ab0a5a 0x14344e78655143e 0x195c327847708ea)) (q (w 0x9c428b4a139252 0x1d5451084c6943f 0x284c494864f0cae 0x285e1198a169443) (w 0x193c50b89550991 0x284c49489cf0cae 0x13e450f8532942f 0x284c5108a1712aa))) (q (q (w 0x14ce32b864f1252 0x1022327c37d0ca5 0xecc1a8465786fa 0x284e0dc84869253) (w 0x139a50bc47108bd 0xabc48e4a1f878e 0x1ca429f87529443 0x1e643654a258fa6)) (q (w 0xabc148479990aa 0x28a6155832890ab 0xc8a515c37d0e8d 0x822516c21b0616) (w 0x25c13040438086 0x257a517c2950522 0xfba518c3bd0b56 0x2ec14a4a3386be)))) (q (q (q (w 0x1de251bc19b146b 0x10c10641cf839e 0x8cc11689ce8087 0x145c1ea89208ef3) (w 0x8321eac51b100e 0x201a490c1a70342 0x44c4894a3988ee 0x3400885fe9477)) (q (w 0xafc15c872d13e2 0xb0417c8324947b 0x17f409a8654947f 0x8b435241218242) (w 0x13ec1a84a418466 0xaec05280d689f7 0xcec21c40a591e6 0x166e0f7859a8873))) (q (q (w 0x12d24e9c09b13a5 0x4844dd44b58892 0x20e619b88389377 0x28fa41ec3391079) (w 0x443244a3f8272 0x26360b3898c8c93 0x17724f7c0bf13dd 0xd2441f45dd888a)) (q (w 0xa7e18a829e907f 0xcf244bc7e9112d 0x1fdc50343318662 0x281e0af8a38867b) (w 0x21b2052c1690149 0xfcc1e8486d82ce 0x1d4001807687a3 0x1244025838680eb))))) (q (q (q (q (w 0x5ac3244077891e 0x1a4611386908c93 0x12ca28ec51d1219 0x1ae44e5490d83d2) (w 0x1a0428284e29397 0x291628984c89487 0x1982523c42d08a1 0x132c22381f3139a)) (q (w 0xc1c1914a49899a 0xeac3074a4b854a 0x7a40ec4a4d8e1a 0xc8a527c2090086) (w 0x294e4e68a51854a 0xe1a52ac16d0419 0x112403b4a57871a 0x111452dc34d14b3))) (q (q (w 0x984002818e94bb 0x111c22484c884c3 0x10c039820c94bf 0xefe1df84d294c3) (w 0x298e14a81850679 0x11fe22f836908fd 0x1244247804b03a5 0x299618d852c8097)) (q (w 0x1c0a533c4690a2d 0xa4a1d6c609075a 0x12da534c51704de 0x266a25bc4910722) (w 0x5ac4e4800d0022 0x17ca4cdc21b0442 0x1cdc003800d0022 0x29b61be840a94d7)))) (q (q (q (w 0x3a2537c37d0915 0xfcc44f4a71812a 0x29d617c813e94e7 0x273253bc0f5027d) (w 0xb8253cc2f705ea 0x19b41704095812a 0xbd40b287f50cdb 0x29f624f88a094f7)) (q (w 0xa4a418c2331061 0x13cc5004a7f8176 0x17542454a018996 0x2a0625685308bab) (w 0x2a0e25684ff1235 0x54a542c1e905bd 0x1114003800d0022 0x2a261258648950f))) (q (q (w 0x2472545c0110299 0x8841914a8d8436 0x3a2548c2bf151f 0x1264be82e30092) (w 0xcec19b834111c1 0x2a4e5448a7a91c3 0x2a5611582311511 0xa4a54bc25505bd)) (q (w 0x941494a99817a 0xfba54dc25511ce 0x140254ec35f0136 0x252e4fb89d51296) (w 0x2a7e21a835d08c1 0x2a8627b83d30a31 0xdae1b6836b0a35 0x140e12a824b0a05))))))) (q (q (q (q (q (q (w 0x2a62551c1eb0085 0x7bc4ea4aa584a6 0xa424a5c94b154f 0x5fc5444aa9830a) (w 0x22c2555c293052a 0x2abe23b8aad92b2 0x1952558c5390cbd 0x146a559c65f0a72)) (q (w 0x145a55ac51712ae 0x91c1404ab7857e 0x2adc15c8a869573 0xacc5434abb8a2e) (w 0xbf41704abd8552 0x26864d081fe957f 0x17fa560c2c50a31 0x1cb4008800d000e))) (q (q (w 0xac40bb82948bff 0x44003814e8e5b 0x2b165438a429587 0x4400680070cdd) (w 0x12ac1db47058e0a 0x284a563c4c9099a 0x26be0b98451135e 0x2b2629684c30a2d)) (q (w 0x1db4565c0db0c75 0x2b241914acd8216 0x284c2e984d49593 0xa4452045d3885a) (w 0x2b3e12385d29483 0x7f2568c469004d 0x5cc2f0c4d50bc2 0x91c56885b7085a)))) (q (q (q (w 0x2a1c1088a4104f6 0x19840dc816b029a 0x17fc16f8665045a 0x1c4e3814f1036) (w 0x19240b58011001a 0x112c27684f9150e 0x16743de8ac909d2 0x23aa2cec323045a)) (q (w 0x1144332c4d508ca 0x10b40b985c71006 0xb4c2db85930b22 0x9ec0fc81b915a2) (w 0x259c33048eb848e 0xb9c40d85ff11d6 0x271c0a782fb1396 0x53454386490f86))) (q (q (w 0x26a4008800d000e 0xc1c185816b0a0e 0xa4435248eb8b3a 0x44003814d11d6) (w 0x141c4d4800d0c92 0x1674183830b02d6 0x6e406d864091d7 0x15943c882d305aa)) (q (w 0x14944314641959a 0x23ac2ce84770a2e 0x23ae27685168b3b 0x259e381837d0e1d) (w 0x272a520c0e31595 0x273416f851d135e 0x5ac0a78499063a 0x130c23282af0d4a))))) (q (q (q (q (w 0x16dc21685130a1e 0x4400385bf08d2 0x112432487c3001a 0x127c25685ff150e) (w 0x144e2ce82bf0572 0x5cc509882f04fd 0x272c52482470a3b 0x1a9424c829905f6)) (q (w 0x10b426084c3055e 0x1c2df84690b6e 0x19243e1800d0022 0x12b42ff8a870892) (w 0x167415f82b9093e 0x130c2898326905f 0xdf42fa4513905e 0x284c41182d8935f))) (q (q (w 0x3844e688a50372 0x144c20286710be2 0x20bc16f89cb048e 0x11d423485b7085a) (w 0xabc35284990986 0x127c2ff816b029e 0x3400880070b7e 0x2a1c22486490f86)) (q (w 0x167415c82bf095a 0x198434882088a27 0x34003814f029a 0x1124256801102d6) (w 0x144c2ce82bf0572 0x91c216851c8d23 0x208e17d82de8a3b 0x9c2db851d1396)))) (q (q (q (w 0x53c289869103f2 0x1c2ff87c30b7e 0x5ac00686490022 0x127c25686a5150e) (w 0xae414c84490932 0x144e2ce82bf055e 0x119c1c583cd1151 0x135c26a8363032e)) (q (w 0x7f422884530916 0x15f421681b90a3a 0x203c2c388210b8e 0x5cc123827f0b06) (w 0x65c40d8a3c832f 0x271c41189cb04ff 0x166419585b70f86 0x141c25c8151029e))) (q (q (w 0x2a1c15786a50532 0x167415c82bf02d6 0x1f0c13f89c68657 0x12e4168877f03a6) (w 0xabc35282990a0e 0x167415c82bf150e 0xbec296427f83f2 0x1cac13f86b90717)) (q (w 0x1c225843b0dce 0x167415f82b90656 0x29944f3427f8a26 0x1f0c4e38197147a) (w 0x1cac1c589cb0efe 0x112c21d84470dce 0x141c25c827f001a 0xabc35285130532)))))) (q (q (q (q (q (w 0x167415c82bf150e 0x111c18d84c884ff 0xafc289827f0022 0x112c296859d0572) (w 0xae4289827f0022 0x7e4568859d057e 0xae415f8a87055e 0x297c4e6427f8b3a)) (q (w 0x9fc33082270657 0x9fe2ce82bf0572 0x10ee0b681af0411 0x1674264850f1235) (w 0x144c13f830b045a 0x44003867484ff 0x7641054513801a 0x18b228ec0030042))) (q (q (w 0x18ca2c1c0e101c6 0x14740c8458781ba 0x5cc05786228a3b 0x1a9c4f5869e8b33) (w 0x46c08f86088b3b 0x198629f87168c47 0x1dac3b646918e1e 0x1c7428946b983fe)) (q (w 0x1b9e18383248a27 0xe7a395c1730fd5 0x1ae23c7c1ff0f1e 0x5cc39f482f80ca) (w 0x48c417473f8d56 0x36c51d48a58372 0x271e12888cc9153 0x8224f1c1c913c5)))) (q (q (q (w 0x13e436c49eb83d6 0x2540a64a3d8f32 0xa4c01282770ab2 0x292613782730522) (w 0x1ca2532c06b0fd5 0x1c8c3f9853709f2 0x195453287029593 0xc9419181110422)) (q (w 0x5b43478277147a 0x9bc14980ad0522 0x1ac4984acb84e6 0x1c82498c6550e1e) (w 0x1dbc21581af1036 0x203c2be84d503fe 0x4342b285690fe6 0xc9419181110422))) (q (q (w 0x13e43928247147a 0x9cc13b84e909ea 0x2b4e56586a30d1e 0x135438f842b15a1) (w 0x1c94532824702e6 0xc8c27887230422 0x5843cc8a250a6e 0x1a8c139827709d2)) (q (w 0x24c42b2880f1596 0x1a3c0358ad30e52 0x21bc2be89609263 0x24c408686b70ad2) (w 0xc94088868f00d6 0x9dc13983230422 0x26c435b49318e06 0x7fc0b781af05be))))) (q (q (q (q (w 0x260c2b4857d0402 0x1884433863d0e1e 0x24c405780b10166 0x19cc38d86e300ca) (w 0x1a8c347826f04c6 0x84419281111596 0xc8c56482370c12 0x2c632a827704e6)) (q (w 0x111c28a40b3947a 0x68c11d468f8896 0x258611283269263 0x26c616f82870411) (w 0xcec19c8343112d 0x2b2612a84e494cb 0x102241dc1651075 0x61450445f78bee))) (q (q (w 0x5e60bc820c9597 0x2b4e07180650215 0x114256ac1b9105d 0x5ec50b4ad782e6) (w 0xc1415b8866942f 0xb5c3c9810e95b3 0x13c415c851895b7 0x9ac13487bc95bb)) (q (w 0x14c4461840495bf 0x741b84ae1895a 0x9c413a80d1019a 0xdc62d7886884eb) (w 0x257a1b9c02106e5 0xf342754ae3882a 0x11dc479851a95cb 0x14ba573c2c30956)))) (q (q (q (w 0x279c5064ae989da 0x1e444154aeb8356 0x114c1b1846695db 0xe641a8436388a2) (w 0x9a233c4cb0ff6 0x15f41014aef8986 0x5c40b7859e95e3 0xc92579c1b1036e)) (q (w 0x2b9426b4af58572 0x17b42178ae589aa 0x10be2a5854d0ade 0x96a2a5c4330929) (w 0x127c2654af7813a 0x119e1e9846695f3 0x7fa2c2c5851355 0xdf444a4afb8ed6))) (q (q (w 0x78c0f7849295fb 0x133425788ee95ff 0xec449448ef8996 0x264a580c8ef1253) (w 0x6144cc82910086 0xcf413788929327 0x2666138852c9127 0x2662575c22315d5)) (q (w 0x10c4fe499984e6 0x2c0e4618a0293fb 0x1ecc475836f123d 0x2ba41b78404923f) (w 0x1272582c7b311d6 0x20b4245449d8bb6 0x9ac13882908bb7 0x2c26035876c960f))))))))) (q (q (q (q (q (q (q (q (w 0x2682585c177145d 0x9d414749a18372 0x132213ac26b02c2 0x74069428f87aa) (w 0x240c189fc87ab 0x236e0e588da961b 0x1c006814d052d 0x2c3e544816b0022)) (q (w 0x80a588c1e70209 0x2c560868b138ed6 0xb8a58bc1e905c5 0x12a42494b119622) (w 0x2c6623b828e8953 0x284258dc8f30a31 0x12a258ec1f303d6 0x8cc58c4b1f8392))) (q (q (w 0x181c1d4860a9633 0x78c42743af875e 0x15640064b21923a 0x2c9623884609647) (w 0x2c9e07d80f505c1 0x82a594c5370e45 0x270a10ec1c1043a 0x1ac08649c38392)) (q (w 0x5ac0068ac29657 0x13e415d85189587 0x414252805c965b 0x7a400580a303ae) (w 0x176574853104be 0x28e57489a513e5 0x3a24d2c859150d 0x34a597c011001a)))) (q (q (q (w 0xc0400640ab8156 0x12ac2984b318f72 0x13dc23a840506a2 0x144a599c5190a36) (w 0x9a59ac30105fa 0x127c3a24b378336 0xa9c5874b398e96 0xc0454242b18562)) (q (w 0xbf4524852c950b 0xac615882929493 0x23fa02ec05d05c1 0x25f247fc16503d2) (w 0xb7a587c00b03ae 0x8d4264466d8cda 0x2b0c248423588ee 0xc044714b3b950e))) (q (q (w 0x2c5e1808b1691c7 0x216259ec4a511e5 0x1114543838f11e6 0x13b424a84930676) (w 0x2c0c4774b3f9112 0xb8c48d81e309ee 0x2a0258bc301162e 0x2b9c11a4a818602)) (q (w 0x340a682909683 0x1a43014b43800e 0x1fec0554b458d8e 0x1e82055cac7068e) (w 0x2d1e1a6834f0842 0x1f8a5a4c5390e19 0xe541db43dd87ba 0x1c525a5c8c30996))))) (q (q (q (q (w 0x2a725a6c64301ba 0x2a760748005016e 0x176181805d05c5 0x242c24981c913ad) (w 0xddc1be86d3093e 0xb0c01a80d2969f 0x1744eb80f7080a 0x43406c80ad162e)) (q (w 0xe7c2d4856d0216 0x50c326879b169e 0xfec1d58069165a 0x1b1c30186c50daa) (w 0x1b642a385430d9e 0xd63cc84c50222 0x1c7457384ad0a25 0x8e428d405d8dca))) (q (q (w 0x101423a8b171186 0x1c8c02e853101ea 0x1c741fd8b2d0a8a 0x50c18186cb0dca) (w 0xd636c8799006a 0x1ac085841506e1 0x196c5a687150e86 0xec421040f78c86)) (q (w 0x8bc27b82398996 0xec6540891b095a 0x10541b8c3711305 0x2b0c59782e4969b) (w 0x275c18083b0969f 0x1b541fd8b41165a 0x151c2a186cf0d8a 0x2cd41d84b51826e)))) (q (q (q (w 0x15143918b410a26 0x1b9436583fb165a 0xec609b8b510e3a 0x12b454083d90471) (w 0x1b6211cc22f1236 0xd63cc80350762 0xf4405383d5031d 0x2ec14a81a107f6)) (q (w 0x140c053c2b50f0a 0x29fc1fd81430a32 0x11ea1d8c035056a 0xcd43b984591666) (w 0x29c18183c907de 0x50c12a82950342 0x29fc1fd80bb0f0a 0xad43fb87f90762))) (q (q (w 0xf241f740a7806a 0xb40c783d108b2 0xa540d083dd01a6 0x2ec3c282550a32) (w 0x29c09b8a7f07f6 0xb601a82b50ff2 0x1b6201ac56d1305 0x2cb44eb402d805a)) (q (w 0x246c1cc8ae711e6 0x1b14367852f0a5a 0xec60bf8a2e814f 0xf4602e892d0a25) (w 0x146a1eac19b0991 0xa4444e80c7124e 0x10d2063c2b50526 0x230c4c8477394ce)))))) (q (q (q (q (q (w 0x1fe624f849315f2 0x152c174842f0e49 0x5bc579871f05aa 0x19cc38d86a302e6) (w 0x1ca40d887210dc6 0x2ec44842e98a0e 0x14ec36c816d05d2 0x1e44407857d0402)) (q (w 0x15942b48ad50d72 0x18240718b09042a 0x151c35b87030e1e 0xb426281111196) (w 0xddc1d2839e85d3 0x174485849307a2 0x10be38183fb165a 0x1e642a287230db2))) (q (q (w 0xb5c0d781b90e42 0x15942b487910b4a 0x1f940358b0905d6 0x1adc381870f0c7a) (w 0x44417481370a8e 0xba64ff802d098a 0x275c1888aff15c1 0xfec59686d51216)) (q (w 0x1b4c3cc86d90a86 0xeac1cf837706fa 0x1b2c36786030286 0x224636486c70d8a) (w 0x8bc3ff8b0315f1 0x127c1fd8b2d13ae 0x1b543cc86d91682 0x22542a186d306ee)))) (q (q (q (w 0x4dc31a841510d2 0x15a43e385a51122 0x2714364876d0aca 0x1b14357864d0d8e) (w 0x131417486cf0d96 0x260a016c111005a 0x2a1456141378aa6 0x23fc32442e985be)) (q (w 0x1172174c7b105d2 0x2402448c33b066a 0x152c1748b3b0392 0x24b6128866c91ff) (w 0x28e3d983fd0145 0x3a2599c1c705c5 0x2afa5a8c003000a 0x2d3a5a9c00d1512))) (q (q (w 0xbfc5994b4f8c92 0x2d5613786489667 0x2d5e46189910995 0x2a1c0068ad10b6d) (w 0x14625acc0070022 0x294479803309f6 0x29611788ae8067 0xc3c019841d0a5d)) (q (w 0x146a019c2bb09f2 0x13ee479835108ea 0x16fa5adc4770a35 0x10744db45bf848e) (w 0x68451749b78622 0x2d0a5aec51b0f66 0x205c3a24b438c92 0x2d8623b878496bf))))) (q (q (q (q (w 0xc1af4b638586 0x13325b2c38707de 0xc044874b6788da 0x8e6570823896d3) (w 0x29fa158c2550561 0xa12153c2a7049e 0x2cc27f480b9016 0xb4c4a7820296d7)) (q (w 0xe8c21589e0929f 0x278638189670916 0x106c20e82c309f5 0x1e5458b85310a26) (w 0x260c085863d01b2 0x147c35b86e50e3a 0x218450144fb80ba 0x252444c8b3516db))) (q (q (w 0x8040b681730e3e 0x17427d85690afa 0x15141fd8723165a 0x1c3c372871d0db2) (w 0x13ee35b870300d6 0x14c41e883b30809 0xcc391805d1682 0x18f43ca86d90a8a)) (q (w 0x1c7427d81170242 0xce28f86a30dca 0x2cb459a82390a25 0x1b64372871d1682) (w 0x1c8c30487d907f2 0xcc1088217042a 0x1b9438e802d0f32 0xce2a386b7098a)))) (q (q (q (w 0x35414a801d124d 0xad43c2872301ab 0x2ec36c854507f6 0xb42a380330243) (w 0x129c1c384928067 0x117a11cc9b70392 0x1db227dc1ab033a 0x16142bf83170aa6)) (q (w 0x2db444c43178402 0xc5c0b681730e3e 0x1c8c02e89f30e4a 0x1b642a283fb165a) (w 0x1ac38786e50e3a 0x10ba18bc6a30e06 0x1fe408b89830f9e 0xc440f581e50c7a))) (q (q (w 0x2cb4391890b0a26 0x1c8436c854507f6 0x1ac18b82e71342 0xc5e38780e30e06) (w 0xc5a2c2c5b30a61 0xcc262802d0242 0xf42090c7990a8e 0x2cb45a0805d1606)) (q (w 0xfe436c86e50e3a 0x84410b87230fb2 0x1c7437282150c12 0xc5e4b3872080bb) (w 0xe942d2842f073e 0x144c1e8856903ca 0xc645968b410eda 0x1f641fc805d0db2))))))) (q (q (q (q (q (q (w 0x85c10a87230c12 0xcc3cc81210422 0x1b94381870f00d6 0xce26285470e3a) (w 0x2cb2018c0310199 0x269202eca19167a 0x129c25288f3165a 0x33627689f3092a)) (q (w 0x15e2090c90f0561 0xb0c5ad42158bb6 0xac62788518842f 0xc66383849b0e11) (w 0x3400380110be1 0x1c00885de87a3 0x129458d442f801a 0x12a24dc7f70a4a))) (q (q (w 0x1dfa2edc49103ca 0x17c627084e3013a 0x1e562708af709c5 0x248a3ecc4370bb5) (w 0x248e19d800f066e 0x6e4216821503f9 0xe3c29841fd92ce 0xb9c4744215891e)) (q (w 0xdac3b18a030926 0x1d8e34984f70a36 0x852474cb6b0a59 0x231c16f42158bb6) (w 0x1b942c288e8918f 0xce01989fe8b0b 0xb0c0538b1d13ad 0x29e47584ed0576)))) (q (q (q (w 0x1e0a10ac21500ed 0x1a4e234849f0d26 0x29457f88611321 0xb0c4d58b5902da) (w 0x113412387630532 0x127c44c8a1108d2 0x2d6418088fe814b 0xfec3e642c3889a)) (q (w 0x1f3623c83508ec7 0x33442c830113ad 0x1b3c1fd805d09da 0x8bc301405d8d8a) (w 0x23fe1d283ab0996 0x230c35783011405 0x80c10881b90996 0xe7c2d485810402))) (q (q (w 0x85c4eb84ad11fe 0x1b241fd837d165a 0x1b1c36286cb0d9e 0x1e643688173138a) (w 0x1b2c2a186d50db2 0x85247fc69b0da6 0x8fc3df492793c6 0x1ffc41e80e30f0e)) (q (w 0x1abc23a829905ce 0x1d8c3d980cd1112 0x275c493843700ba 0x1b3c1fd8b2d1216) (w 0x1b440b9864d0d8a 0x1b2424f868b0d36 0x150c36a86d90f32 0xcc34588ff0d96))))) (q (q (q (q (w 0x33611f828480bb 0xb7a345c4f10a2d 0x278c4eb4763819a 0x21f643e839091ff) (w 0x29a485c3fb1221 0x66c50840a788d2 0x11a4568845f15ce 0x162c2aa80a49223)) (q (w 0x10ac12384d50bd2 0x29634984e91222 0x1abc16183fb1291 0x10e43498a3d014a) (w 0x1b5405386d71222 0x1743cc86d90a86 0x1b1436586cf0d36 0x46431a405d8066))) (q (q (w 0x2ec06a8784814b 0x150c36a82b507f6 0x17436c80330d96 0x6e4446402d805a) (w 0x17620a88688067 0x29e0dc85d51129 0x444e785bf0065 0x272c003800d0bfe)) (q (w 0x78c56140d58d4a 0x291a2dfc1a70587 0x155401945d582e6 0x122c2ec865b0d27) (w 0x6e4216870906fa 0x1c542a186a9048e 0x3da352c5430d7a 0x28fc446c3250222)))) (q (q (q (w 0x1cf43a186a505f6 0x150c13f87090e92 0x1764349865c8d4b 0x14fc385837d0916) (w 0x1c5c3ee8247085a 0x244629f86bf102e 0x15e43e3805d0d21 0x1914465865d0402)) (q (w 0x283c4338211046e 0x1d143a7891105f6 0x1fcc3f3873f0e16 0x1314016853f0d4a) (w 0x12f42748ace8d4b 0x1a8c0b981fd0ad6 0x42a0fec27f0e46 0x8042bf85530fca))) (q (q (w 0x44409e88cb0caa 0x283c51f83250422 0x5cc0fe86b705f6 0x1a4c32a41fd8d46) (w 0x24461be848b0bb2 0x91c0dc842d0e06 0x21a2493c70f0d46 0x14bc3e3870f081a)) (q (w 0x195410080b10af2 0x8cc31e88cb0a26 0x219c1088237045a 0x249c35b82fb141e) (w 0x1c7c0b981fd0fe6 0x1c0c39086a30e4a 0x7f6262802d0d4a 0xba617d82e913a9)))))) (q (q (q (q (q (w 0x1d143a781970d7d 0x2a0a352c6f90e6a 0x14fc28986f98616 0x1f5c3f987e70d4a) (w 0xaf415b82e90fba 0xb40fe82990582 0x9bc33641fd898a 0xff44ab890902ca)) (q (w 0x2b0a174c8fb0a2e 0xff617082e505ee 0x122c2ec86930cbd 0x91c0dc842d06fa) (w 0x1a4e38c86ad0d82 0x1c6429c805d0cbd 0x119422885c90b56 0x1a4c51f82e90c8e))) (q (q (w 0x1c343a38173085a 0x14e435687410ea2 0x2442349ca250582 0x1c3c12381b9085a) (w 0x3642cb84d48d4b 0x121432b81af0a42 0x1c3c1be84170916 0x170c2d5882d101e)) (q (w 0x18f423284510b92 0x1a9435b8a3f05d2 0x1c7c3948173085a 0x1c0c39086a30e4a) (w 0x7f451282c10d26 0x3520fec4c5005a 0xaf40138447154e 0xc3443383270582)))) (q (q (q (w 0x35621c8ad90272 0x464174c0db0215 0x1ea4541894a8a43 0xc9c19282c1056e) (w 0xb0a2cbc2fb0a3e 0xadc0138901088e 0x4e41938325057a 0x261c10145c385f2)) (q (w 0xd601a85b48d27 0x1d12352c05d0232 0x24263a3874304fe 0x1af407081b90bed) (w 0x17da3b4c6430ed2 0x191440b80e1082a 0x13143b4827f0d7e 0x1c2413f870a8ed3))) (q (q (w 0x1afc035876e9223 0x15f416082110faa 0xc342c98325064e 0x14e4484813901aa) (w 0x223206ac5430a7e 0xb62446c2c104fe 0x17412385b50aaa 0x1afc322881701c6)) (q (w 0xb9c44687d50d56 0x13141be80d50ed2 0x150c29f85391212 0x150c29f8911005a) (w 0x1e1206ac1fd005a 0x35451287c90582 0x150c29c81fd089a 0x9fc38a40d5805a))))) (q (q (q (q (w 0x3542a1853f0e2e 0x242c3a640d5805a 0x113629c8543144a 0x3543a4827f0e9d) (w 0xb42a1853f089a 0x144a06ac1fd0872 0x5b44f046ab857a 0x15f42d288210406)) (q (w 0x195403580330b26 0x91c38781b90e06 0x242c39147698e4a 0x22363948a250a6e) (w 0x1c8435187690d6d 0x3560fe84c501aa 0x3de13f80f70e11 0x19143ea8b4d0e2d))) (q (q (w 0x4f446580f70e16 0x113448485970222 0x13142a1853f0a72 0x10e40fe80d50b86) (w 0x374423444d805a 0x242e387876986fa 0x1c0c13f89118e46 0x2bba2e1c5c30c7a)) (q (w 0x12b43028a0f0466 0x19542e187f311d2 0x165c088813d0c12 0x2234390843905f6) (w 0x10e40fe80d5089a 0x58423d40d5805a 0x13b447583ff0f2a 0x7f6160827f0f66)))) (q (q (q (w 0xffe3288ad30c0d 0x18ec03581191599 0x113638086b50ca6 0xaf42cbc22d14d5) (w 0x4e41868879064e 0x148432245c395b2 0x80c2bf85530b86 0x1c2c40b87d500d6)) (q (w 0x1fcc0b986bf0e8a 0x7f43f3853f0fba 0x354262802d086a 0xc94183879483fb) (w 0xc2c1838a868a43 0xc9419482330b87 0x170c3ef8a868ca7 0x194e32982bd056e))) (q (q (w 0x2de05b83c707dd 0x23ac19284710b85 0x66c22f488d8582 0x23a615e8329034e) (w 0x17ee08c81230bf5 0x249e185830714d5 0xc9419382b70b2d 0x14822cbc27f124e)) (q (w 0x165c3f982c109da 0x22343f9452191d2 0x1a4a290c5210ca6 0x1f442b483530afa) (w 0x1f541d580db0216 0x1c2c32288170c1a 0x1314465853f0d7e 0x59418389f68b2f)))))))) (q (q (q (q (q (q (q (w 0x9fc27687950d27 0x147c29f89090b2e 0x84c24e45978a86 0x7fc17682ef06f6) (w 0x15f416b8a130916 0x15942b48791105a 0x18343ea80db0216 0x1cd43418645102e)) (q (w 0x131446586bf0e16 0x4f42cb842b01ee 0x242429081110272 0xb40fe85430a7e) (w 0x3de28f80d5098a 0x8cc11686490cd9 0xbbe116892d03fb 0x1ea42568b4b1501))) (q (q (w 0x1ec428f82ef141e 0x4f4193437b85f6 0xbec3d882ef06f6 0xb0451f80a285df) (w 0x3dc17d82ef0fe6 0x138a051c0d5005a 0x34207bc26b04ee 0x3da068c3eb07be)) (q (w 0x8b434484f10ee6 0xb0447a83250466 0x232c5a6871886f7 0x4e409e86470cbe) (w 0x1c343a3837b0222 0x13140168539144a 0x1d321bdc0a301aa 0x1d0a290c5430a72)))) (q (q (q (w 0x197a2cbc6bd0372 0x1482341c6c10eda 0x1ba2051c0a306f6 0xd241a68447076e) (w 0xdee3248ac48693 0x1ba652f8329057a 0x2a1c52183490c91 0x1ba63748233046e)) (q (w 0x1aaa3b6c2f512e5 0xc9c194861b0616 0x1dce18389728d57 0x1aac119822d0a26) (w 0x223606d8654902f 0x2682474c8f51449 0xc9431e82e7111a 0x182415b8ad900d2))) (q (q (w 0x8cc11682370a26 0x1adc40b88e90422 0x167c1c0803a91d3 0x9141098171009e) (w 0x7fc10181e105da 0x1e442be82d705b2 0x36c08585650ad2 0x18f430486551196)) (q (w 0x1c6c0888139027a 0x6e438186e30ce6 0x69c47587f28077 0x1adc01d86ab057a) (w 0x27cc3f9404f8e42 0x13c289830b03de 0x1adc01d86ab0ee6 0x14dc394404f8e42))))) (q (q (q (q (w 0x23a4391804f03c3 0x131401686b70076 0x1a8c390870301aa 0xb043f9403b8146) (w 0x205c17d8325009f 0x144c11988f4848b 0x2ca43b688ad0dd2 0x35401682450e52)) (q (w 0x2442122c03b0146 0x1c8438180d505de 0x4e431e81110076 0x4f405186550c12) (w 0x1bc201dc02d048a 0xec394870f006a 0x4f431e86551196 0x1c8412281110272))) (q (q (w 0x131401680a30e06 0xee5a38648806b 0x273c5a180db0c7d 0xb4c11f8293016a) (w 0x273a051c16b05ae 0x164c2be81ff00d6 0x17fc4e581b90146 0xb9c3b988790e0a)) (q (w 0xca410883250616 0xca451b80a3855a 0x14fc3a240b5855a 0x5ac0088b4281ab) (w 0x2ec4698a7e848b 0x2b1c1a387fb05df 0x4f451781a1033e 0x91443c84c5016a)))) (q (q (q (w 0x297c191830b060e 0xe0601a802d055a 0x95c0d0819f0155 0xe0405d8a7f052a) (w 0xc1c1228879027a 0x2d452f83230616 0xd401682ad098a 0xf3c447815c8157)) (q (w 0x1084026834307a6 0x14b41cc8061070a 0xa54126826f0a5e 0xec05d8a7f01d6) (w 0x8b411981d514fe 0xab443c80ab063e 0xd405a813d00ea 0x1d0a01dc02d098a))) (q (q (w 0x1e2c32d404d8a86 0x150c35e8597137e 0x4f401d88cb05ce 0xab443c80b50222) (w 0x186262802d006a 0x2ae0b081650479 0x26fc32d877b0edd 0xc8c10885430d7a)) (q (w 0x232c01d804d00c2 0x21e405a8111027a 0xb401a82ad098a 0x13609e88ce8077) (w 0x36c11f885d05a5 0x191c32f80c70372 0x14e451289090d82 0x4e417388cb0a7e)))))) (q (q (q (q (q (w 0x131419483230222 0xab402684b90076 0x17f2030c02d006a 0x9d205ac5fb0256) (w 0xd24122831f0176 0x8cc116803b009a 0xb401a82ad00c2 0x36c11f883681d7)) (q (w 0x197c06381b90ede 0x289448486c10c8e 0xc94465853f0a72 0xd241228ad901d6) (w 0x184108822d0466 0xab426284b9009a 0x18601d802d006a 0x31e359806b0c95))) (q (q (w 0x15943c881b9129d 0x163a075c5690afa 0x184290412b8372 0x92c336403b8076) (w 0x283c3d8822d03fa 0x68451a406185f6 0x201c17a824503ab 0x1341a4891d0646)) (q (w 0x29ec1224275855a 0x9d411682331512 0xab402680610692 0x9d601d802d006a) (w 0x42c1a4c5430cb5 0x15fc590855301b2 0x5b40cd82011512 0x232c05d8293052a)))) (q (q (q (w 0xc941088111027a 0x131417d8a0f0f62 0xec0168035055a 0xee13a852104ea) (w 0x15f417389350edd 0x226a13ac56901d6 0x4e431e865501b6 0x223431e43818222)) (q (w 0x8cc4d0851315b2 0xca417381eb0422 0x1a413a8381064a 0xe16156804d0c12) (w 0x201c17a81d50a25 0x756156891d0646 0x8b41198a930a25 0xe1435b806103aa))) (q (q (w 0x1c7401682ad098a 0x3ac1c040618e42 0x4f417386091196 0x1c0c15683290646) (w 0x259405181e081d7 0x36c4c240a3827a 0x15e431e83250f22 0x9d43b788790702)) (q (w 0x14dc03486550e52 0x3ac10880a30c12 0xb415686b70372 0x1c0c03087230e42) (w 0x28e01d84c5006a 0x3ae0168a0f03c1 0x2594115876d0a25 0x45448541d5827a))))) (q (q (q (q (w 0x195407581d50c12 0x1c8c05188770c7a 0xec381872100c2 0xd60168035055a) (w 0x85201dc4490bb5 0x1a22030c49f0ca6 0x7ac56c80a38a72 0x15ac51240eb8466)) (q (w 0x7ac075831304ee 0xc9401a80610652 0x2bcc10040eb805a 0x1e442be82d705aa) (w 0x36c44d85650ad2 0x195456c863d022a 0x1a8c35b85130c12 0x1c6c33986e30e06))) (q (q (w 0x13411988cb01d6 0xc940f582e7098a 0x3ae01683290422 0x170c2ed849b0fe5) (w 0xca40f5896502d6 0x7560168325060e 0x42c3a48aed0ac9 0x1aa432d89bf11d6)) (q (w 0x69c2a187f30d7a 0x75445580b51196 0xc941738329006a 0xb443c84c501d6) (w 0x11844da820083ab 0x1f442b483530afa 0x195406d81150216 0x66c1d6860900d2)))) (q (q (q (w 0x1c8c31e8965034e 0x1c0c35186b70a26 0x7ac43c830703aa 0x3ac1948211064a) (w 0x14820eac02d098a 0x1ca20f0c1d501d6 0x7540f083859652 0x5cc57840eb81d6)) (q (w 0x1a8422687130ad2 0x1cfc5898ad283ab 0x14fc3ea86bf0c1a 0x6bc2e1846d03aa) (w 0x232c3fc89e70646 0x2b4c30641d584fe 0x113429f87d50d7e 0x6bc0ff857f0aa6))) (q (q (w 0x13f4210838f0926 0x8b4298852d150e 0x754108831f0466 0x44413f849f042a) (w 0x1ffa0eac4c51196 0x15aa0f0c4a316ae 0xc8c0f0831304ee 0xac13181568937)) (q (w 0x77c00b819506ca 0x1fc0ff82010d12 0x844119822d00fa 0x15a42af857d0936) (w 0x197c06d810b0fa2 0x1c343078a4d0c8e 0x289436086870e72 0xd406181d50a72))))))) (q (q (q (q (q (q (w 0x4f446581390222 0x55e01684c501d6 0x1ecc59f83391679 0x1d240d7823f0f0e) (w 0x1e4441582d705aa 0x196c4df810b0aca 0x1fcc35e87310d52 0xb9c18583070a86)) (q (w 0x4e408880350646 0x1314075813d1196 0x156a0eac157005a 0x2bcc2ab82d505da) (w 0x5c0ca83650056 0x1fc10081ff03be 0x1e442af857d00fa 0x1f4408585650ad2))) (q (q (w 0x190c305865b137e 0x1aa433e872f0de6 0x8442a186bd0e12 0x4e408880c303aa) (w 0x55c1d784c51196 0xae01680eb027a 0x65606d8377108d 0xae0ab802b0a41)) (q (w 0x1fe419181af1309 0x8042c289b482af 0x127c0ab8211063e 0x55e35b86a304fe) (w 0x10cc38f835708a5 0xc4c2e080f70862 0xc8c0f0859f0a9a 0x1c9410082110426)))) (q (q (q (w 0x6dc0d8824115e6 0xbc416b82d51056 0x1c6c24081570e52 0x1adc35186e30ce6) (w 0x55e38186090c7a 0x12642308465097d 0x5cc1a984930e3e 0x1f441bb81af02da)) (q (w 0xeb442381ff0402 0x15f40ab87230432 0x15a43c885c50aa2 0xe0406d85650ace) (w 0x1adc31e86090caa 0x232c01587030d46 0x3ac0888139027a 0xae01684c5006a))) (q (q (w 0x1fe457c88c31409 0x4f41908445150e 0xaf424f8061042a 0xd45128923056e) (w 0x186016802b0582 0x125c2ef81950029 0x1c008800d07a2 0x2a1c02584491586)) (q (w 0x564e58705139e 0xac16080610fe5 0xe3c40e402b805a 0xbe45a740618a5a) (w 0x1db4456832714be 0x3ae09e823712ca 0x55e17c8139064d 0x283c30281c90ff1))))) (q (q (q (q (w 0x2d8c512419581d6 0x247419182f5169e 0x6560ca815714be 0x240402489630fdd) (w 0x2d3c17b81c90946 0xb0415e82b714be 0xb820abc157032a 0x15642348475153a)) (q (w 0x1e141fd82f504de 0x1fdc43b8b4f0ad6 0x6560ab8233045a 0x16f4214853f1025) (w 0xdc06983f1131e 0x10840748345012a 0x4440d782e116a2 0x156427e827904de))) (q (q (w 0x2cec20680b110de 0x14c429683250f62 0x232c10882fb093e 0x3ac0ab8233045a) (w 0x1314015819510ee 0x2d3a058c02d006a 0x2892069ca8714b6 0xd401581950162)) (q (w 0x296c56140b1805a 0x2374075ca8712e2 0x2c415b831b01a6 0xd40ab8233045a) (w 0x34a058c02b005a 0x2bfa0abc2f505ee 0x8f40cac1c90092 0x55c1928323027a)))) (q (q (q (w 0xac016803510ee 0xb4058804f0162 0x6c609e8964809f 0x2c41c282fb0a41) (w 0xae015802d05f6 0xc8c0d387850fe5 0x2c402782bd0056 0x784122402b805a)) (q (w 0xec324404f94be 0x13c0f5803b950e 0x45431e404f84d6 0x1340278a7e8163) (w 0xb401a802b055a 0x29fc135803a809b 0xac156803503d6 0x1f94423403b805a))) (q (q (w 0x1c0c32a87230c12 0x1ffc18583770a42 0x4f453f826b002a 0xec19481110272) (w 0xd401582ad009a 0x2d542964015805a 0x1a0a01dc49f168e 0x15fc2a9844d0a72)) (q (w 0x13646582011196 0x18f4178867b1599 0x1adc32a87e50e52 0xea026c8cb009a) (w 0x184298403b845a 0xec11e81ef15fe 0xa5411f816d009a 0xd426280bb14fe)))))) (q (q (q (q (q (w 0xc9409e811110ce 0xab400a83230422 0x34a00ac02d0056 0xc8c53f824b032a) (w 0xd400a887702ae 0x56016802b055a 0x4e418989e70fe5 0x66c0d083290f0a)) (q (w 0xab401a80bb052a 0xac00a815f02c2 0x28dc191403b805a 0xac00a82ad0076) (w 0xd1c177403b805a 0x133419b83f91322 0xb6c25b84970722 0x67c21b8a0f0646))) (q (q (w 0x21d412a819b0342 0x57c05d8a7f052a 0xab443b81b102c6 0xd401580150076) (w 0x10b45094015805a 0x59427a89f68057 0xb843dc80e8805b 0xee1168322806b)) (q (w 0x136092811f0c31 0x13e09281330c25 0x19c2030c8a31105 0x46008800d000e) (w 0x5fc23888eb145d 0x47c08c861081a7 0x184c093862c8233 0x127c4a241198232)))) (q (q (q (w 0xc8c11b813e82af 0x1cc42174195864a 0x1af45848714833f 0x1c5c07186be836f) (w 0x46388801083ab 0x25420efc0f50a61 0x280429841e18552 0x85656188228427)) (q (w 0x2202120c7b11512 0x9e6442824f0866 0xbb6118813b0ff9 0xbbe09181310c25) (w 0xbbc2fe811f0bf1 0xc7e155878c85df 0x195a19bc53f0e15 0x3641b2c10b0b5e))) (q (q (w 0x40c1ed80a88703 0xc3449e43af81fa 0xfe632487c287b7 0x12a217c1650df1) (w 0xbdc487444d893e 0x5841d88436892f 0x42403589bc8763 0x7b4082449b821a)) (q (w 0x1c6225bc3090646 0x38c38c44bf8d06 0xe5420f45518d82 0x156609d86ec8aaf) (w 0x161605e80bf02a5 0x1c022c7c30514a1 0x1d1a1ffc6b307fe 0x29ea2cfc6c10372))))) (q (w 0xdbc47b45c18496 0x92c556847b068e 0x2aba2fdc2af1102 0xea2fec2ab02c2) (w 0x1c422403b8616 0x6138c92 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,13761568335255637671942),(3,1026919682631073927),(6,1026919682631073931),(8,98967590600794),(10,1425561),(13,70427603630808318149271692),(17,127008760782983),(19,8560329705972183711912),(21,109412029912708484048576559),(22,9335147007963584495797),(24,55616823422429918951276689),(25,94904624852840169098043423),(26,846779546229506194),(29,1139543209829400749),(33,96768768655499),(36,914334090999971996),(37,8707921672960638042284),(38,864774697848676383),(39,83569393803297),(40,703177750965524787600633831443),(46,104576031436796394391986205),(48,1121523866068074665),(55,792729752825897095),(58,11678122127),(59,129758144512204),(67,96218677321870),(74,846779546229465235),(79,9335174031210079281335),(81,1135006073687965793),(82,7084252339176946802719),(83,264948790484262715057731133471),(85,1080963428250927248),(88,702614320642777105),(89,134702322532448),(90,85771571437601),(91,1094493469995638931),(99,102258474082319),(102,1396214294466838550),(104,950360687183601812),(105,626472924033906962516938227881),(106,136355146186849),(111,1121528814205796553),(117,1058444880022667402),(118,1292563332980850710),(123,133605830926517),(140,85772108308513),(144,601709891897159250223108923542),(149,32340979549720044529565710),(155,15827716260403152658446),(163,72844311567401956903420048),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(171,9335137998015349399721),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(188,792729753027199111),(197,819750800968704134),(198,1035927981531660455),(199,1035923583082487942),(200,1035927981128999046),(202,8892199941622528704664),(203,163354646046384696539016463816118745096239),(207,1080962878159519856),(214,139102986313901),(216,106114214731921),(219,708174244883107637004863799327),(221,2170465435547780508135207559380998),(223,10994736874783114616842),(231,1062978716488294539),(233,837765199746654346),(234,1116994970222583835),(235,1053937981860438154),(236,1053944578930204810),(239,9335115454173991379099),(240,1139547609419407541),(254,4888640139334331138165801559138478),(259,833262149740863630),(265,626471715551056932223935971484),(266,626466575771405937512113602728),(267,1121528812863299737),(268,783705507583754289),(270,842269349196734606),(282,1121528814205477009),(284,9335110950025413501066),(288,626455997486016870419141066920),(290,8412544060560386654376),(301,837769598330101906),(302,1089973376620331187),(303,1089971177462849682),(304,599232499111751435999570624679),(314,710635920009830720334532567054),(316,616567590478459443214514765992),(319,139104932995265),(327,5111783787106126014170596113776812),(335,977381181140508729),(339,133602945179801),(344,1121529912375050421),(353,1026919682966642856),(356,1116998273120780440),(358,1116994424628682904),(372,10551803340134145040398),(374,1121502421430018193),(375,83572548182049),(395,15704260683),(396,1080992561818869838),(399,1085473625350676640),(405,8892141388229699272872),(408,34458075586179676921987090),(411,16643792974),(414,9187577558973266985127),(420,16106922014),(431,126457260597382),(433,891425031574052344718489354278),(434,264946977058585738679398121486),(436,127008761258150),(437,136903225057464),(440,264946977058585738679398146062),(441,1049465169229701263),(445,76171477315282263801692328),(448,383793754338753357110657146894),(450,16913399904),(451,13691871370),(453,1139544861982597307),(456,129207784546474),(470,79172421288017),(471,465519862336850895076083253388),(472,8929246551057766998185),(476,16107839632),(477,117112015749264),(479,503637179181652529255790942815741739810822),(481,12765628834750780817487),(484,133055135768722),(488,8412526040113757782044),(490,1085497268139008167),(493,1139516820946133137),(494,134702188167317),(496,977397129965658290),(508,626472924476817994559859818664),(510,68915893003518413156712602),(511,10552375358862626512928),(514,9335079443521531822237),(521,138544975421470),(524,16912711773),(529,16913244316),(530,133605831188693),(535,9335169527061702779053),(536,194621209395299),(538,15705358563),(539,16242229475),(540,16242262243),(541,96768767647783),(542,136355885326525),(550,76473450479738993033724076),(563,72846193342493847952310448),(573,1080992019110232232),(574,74962293209726508034818248),(575,9150666051479267508390),(586,9335174031210683580598),(587,8966176071850697089197),(589,86445058993828788485480470),(590,2515296122368525333366585419956258),(596,1058458625931321514),(601,1080994218401956012),(602,1135037413930541228),(603,66498041350774506225090708),(607,10552672619530864033806),(610,1425454),(629,13724936103172250435636),(637,127008761127081),(639,9150688575525389566132),(640,1117027414004367540),(641,9298262511619103187123),(642,1135043461982617780),(649,98967590600800),(654,4746653355894328173782950527434919),(656,16913399905),(665,1139547611097038878),(676,2028466290842674116885172300431366),(677,9335174031210683621558),(678,15089887040847405711394),(679,3449143),(680,1135009369000501275),(681,3514655),(682,3547451),(683,138553297895633),(684,106114483200145),(685,14499591230488700059682),(686,3350797),(687,3481873),(689,3383583),(693,136905573728409),(694,3547423),(695,3187043),(696,14942313105852063088706),(697,3350827),(698,846779546028261515),(699,3350845),(701,16624574910307145563291670),(702,3481903),(704,3547439),(705,85768014356507),(706,124806851911818),(707,6862891406993494630427),(709,3547447),(710,3383611),(711,869295345544593565),(715,8855491099955487432747),(716,69518842685763405895426071),(717,130307833077937),(718,100953939833753197487767566),(719,9298212957725321977899),(720,80273610948638),(721,15052993570294320398402),(722,3481935),(723,3514703),(725,3514715),(726,3383643),(727,2842911),(729,8966180598543021744322),(731,1035908187906162790),(733,106114683740217),(735,1049464069583937707),(736,8633945524040772264110),(737,1139535513248047272),(738,3449191),(739,3481959),(744,2973999),(745,287236849716500806075570077743),(746,108203104088588605979025455),(749,8707921672960839467182),(750,1090000867430719627),(751,1080944184179867760),(752,287236849347309189185243791398),(753,1085497268072218825),(757,1139544858761240749),(759,69519986937908557633470598),(760,9003105606937009922230),(761,1116972981198831736),(762,27808651491856696322809878),(763,27808651491857247890653210),(765,41875732786451682312077987517155360936),(766,76171514204273959291510953),(767,1053941280395296874),(770,9334921798841869369497),(777,569521333595312034896233693334),(778,684627416971264024),(781,106115020226720),(785,79167052046361),(791,1878034033922162714),(795,837771247530205330),(800,4746470102682812153075382714884110),(804,1026919683100868776),(807,58829174300702),(811,12765628834750780792858),(816,16643792986),(817,819735405792378934),(818,111834825621627466419028018),(820,864771402066083904),(821,1085489020191482032),(822,8633923006042299809964),(823,80273610948686),(826,80273610948704),(827,6936818042713121456274),(828,8633918497494601515146),(831,626472622171585122908373622984),(832,133605831123122),(834,24181431311140196295327758),(837,1121529913448792245),(838,1121523865061171369),(839,16711983320),(840,2031706),(841,9335151511563211907253),(842,16926990841650492131713038),(843,1139544312226742453),(846,792729753295634571),(850,32342344752912628957028366),(856,76169447916704787734986908),(860,225322920576877649162462814222),(876,2031808),(879,1053905541636317280),(880,1134987379708313724),(883,1139516820946329760),(885,9187573055923462799573),(891,76171477315273469722001586),(917,255032272593907155633241767950),(918,824254950418882710),(938,1026942225639678146),(939,2941231),(940,10551947470165694996502),(941,783720353071489158),(942,824256599686439062),(943,15839617219),(944,74962256293719262832951494),(945,93698687838172068329078806),(946,133605830647955),(947,11142297321521979711530),(948,279806791001833856837592784913),(949,2482463),(951,11142315338119512449038),(952,8965991420966902775942),(954,8892375605098747134086),(955,1085497268139057325),(956,1085473625149415454),(958,10551974489564368805902),(959,837771247731761298),(960,139104596893867),(961,1139543212648366288),(962,136904768422041),(963,1139547611231568050),(964,1139543212648317130),(967,24181431311148993462222862),(968,3416379),(969,2580767),(970,9003105606937009897652),(971,12886425658),(972,2064576),(973,1572954),(974,1139531664957218976),(975,1292563883072208918),(976,16980418780),(977,16926990841650492131688462),(978,869298093920985248),(979,1139516820342284448),(980,7121285487298574753916),(981,69823878667341090608521391),(982,14315123807345938333762),(983,134156726722611),(984,16980418748),(985,1139547611231617208),(986,869297544769192109),(987,1139516821147631770),(988,103366643826827),(989,1062978718233223343),(990,1085473625686343855),(991,18136064262251954405949466),(992,18136064257745605194104854),(993,1139547611231699122),(994,1094504467595583658),(995,3416411),(996,9298280537558256320614),(997,9298028305192797995054),(998,75264229480686291741327529),(999,2744607),(1000,24181431293125797785845777),(1001,2031741),(1002,2031646),(1003,2031729),(1004,73148720008360224932446382),(1005,1085494517078286505),(1006,16644489270),(1007,1085473625686253728),(1008,15503745190),(1009,116560246309013),(1010,85768349671451),(1011,16644882534),(1012,16309330130),(1013,14508844000472858901004302),(1014,9334975834338937225364),(1015,74962293209726508034556072),(1016,869295345141883022),(1017,2031856),(1018,869297544702107818),(1019,16711983288),(1020,9335137998011658223760),(1021,132505715417264),(1022,1121502421899878560),(1023,129206173802669),(1024,94905289007684416478355482),(1025,3449203),(1026,103366643761203),(1027,9298244509318241452204),(1028,73146948904731627220058258),(1029,16624574905800796888285198),(1030,2028404384168011861222355525255174),(1031,3416435),(1032,8633913992245169733770),(1034,76171218835662161023672476),(1036,129207784038539),(1037,1139543212648317098),(1039,1139544862318485724),(1040,3481963),(1041,1139516821147631786),(1042,139104060407989),(1043,103915594293390),(1044,35063091961364546388115530),(1045,11585073225236054728730),(1046,3416427),(1047,225322920576877649162462814225),(1048,1085473625686335657),(1049,41210997066852412905024768521708699798),(1050,1139544860908855483),(1052,1026942225639629000),(1053,1116998273120706712),(1054,1026942225236975816),(1055,9298280542513911234761),(1056,7084382990303103352984),(1057,75264635363109006095352008),(1058,8486326530506415587462),(1060,74960522106096258303393944),(1061,1094477526070509718),(1062,136905573728361),(1063,869297544030929050),(1064,106115221528736),(1065,76473450479740094625972418),(1066,1121502422369714342),(1067,136905573867689),(1068,136905573990569),(1069,1094498968359362743),(1071,1966145),(1072,127007620407462),(1073,1085497268139204777),(1074,1121528813870252208),(1075,869298094524833945),(1076,104576031414278396255133725),(1077,623997044324487282064988283088),(1078,72846340898429289400500397),(1079,134702725243050),(1080,10551803340134145040406),(1081,1099011914909311159),(1083,869297544769020057),(1085,9187577559523492823249),(1086,601709891823448838970495361158),(1087,1121523865061089449),(1088,8486331036855090659496),(1089,1121523315976634537),(1091,1121530463808970968),(1092,1139547611231781084),(1093,129758143275051),(1095,972892979441352839),(1096,15571148995),(1097,5111783787408652626005323712716967),(1098,12765561280205473407007),(1099,9298276039463033012434),(1100,1121528814205984976),(1101,10551893412126692425745),(1102,101167352135815),(1103,1121530462130938039),(1104,1139540462862344379),(1106,264948488215770193770485899281),(1107,7158183480145401471146),(1108,10551803352778528759833),(1109,72542670448848202592682128),(1110,1085473625619144864),(1111,1085496718383251629),(1112,1121523865061171383),(1113,9335169527061703000269),(1114,869298094457725081),(1115,1139540462862213293),(1116,1139516820409286813),(1117,132506655146185),(1118,1085473625686147217),(1119,136904701657289),(1120,132506990485703),(1121,132506990485680),(1122,1085495067505336465),(1123,76473524271219437389439146),(1124,139104530219221),(1125,9664061455),(1126,1139544311555596466),(1128,1085473625417687185),(1130,1139516821147566234),(1131,1139543212648243401),(1132,1396214294534086678),(1133,846779546028187787),(1134,1058449279075721355),(1135,70729097265498520244568235),(1136,1135039063264878779),(1137,1139539910891774106),(1138,1058452027854921882),(1139,1094477526137757862),(1141,1139547611231748280),(1142,1121502422705299632),(1143,616566985757421333402327842989),(1144,1121521666105114818),(1145,9187505488733100589209),(1146,1121502421899804825),(1148,76473302905787504613982402),(1149,1121523865061171353),(1150,1139539913106481325),(1151,626468692609097893824561479744),(1152,8929070911221921120426),(1153,842273746773524627),(1154,1121529912375042229),(1155,118760544583763),(1156,8633945489401927565418),(1158,1080994218401956011),(1161,10551785325735635533849),(1162,1094478076094898330),(1163,1121529911972421813),(1164,76473745663678468708729019),(1165,1139544862318100653),(1166,869297544769175725),(1167,76473745663680668939780273),(1168,128104850071694),(1169,129205704016046),(1170,1121515068766748853),(1171,9335169500120178032760),(1172,8892357580805304238225),(1173,1139544861915447469),(1174,73450877464594764864536748),(1175,1085496716772614289),(1176,8855301948225745174700),(1177,7121271971550816567440),(1179,121509726724252),(1180,1288114707726852110),(1181,2974031),(1183,136905506963669),(1184,73450729886136376067539078),(1185,851282596369686674),(1186,1085497268072095913),(1187,1562766114872803342),(1189,626472622208523650349258932401),(1190,73449401725068866288173190),(1192,1139547609419415733),(1193,227808473021290068920909422617),(1194,76473745654671820283650242),(1196,76171514204269013099806900),(1197,119309361143986),(1198,1630397080600928354),(1199,12765561280206010277917),(1200,869298093920878737),(1203,7181434955),(1204,1085463729074946190),(1205,1139544860908757171),(1206,1044962122311000233),(1207,1094478076094881962),(1208,129207784259722),(1210,1094478076094660755),(1211,869295895300276381),(1212,1121529913046163637),(1213,1040428282691272873),(1214,103366643761299),(1215,1085497266528559277),(1216,614091105752709613889171071176),(1217,10551947455322220896270),(1220,1896072624640639014),(1221,1103514961828012178),(1222,9335169526511208620205),(1224,114912589840528),(1225,8523269561548874842287),(1226,8966135548799832473746),(1227,9187577552374452469944),(1228,139104060121269),(1229,8412584591307564245134),(1230,1085495065357689003),(1231,8523413684433464967302),(1233,1053944573828915243),(1234,9187577551825501847724),(1235,1139544860371943580),(1236,15369437304),(1237,11437499272096421175334),(1238,1085473625619234989),(1239,264946977058585753522872246294),(1240,56826413437437686773571754),(1241,1072111691360620170398830813226),(1243,139101979648157),(1244,1035927976296177703),(1245,12886081569),(1248,1121530463204548777),(1249,1085496717980688557),(1250,105557411618831),(1251,1139544311555645621),(1252,8412584591307564245127),(1254,8412526042313250930856),(1256,7158183480145401471149),(1257,133055739748507),(1258,9335169527061367193780),(1259,864790096045736000),(1260,864749957629435968),(1261,1116998273120755879),(1262,102816753819818),(1263,101716571013289),(1265,1139539913509134509),(1266,837755298839748666),(1267,1139543212648366256),(1268,12322906976431257542726),(1269,851276548451680422),(1270,1504311682250915854),(1271,100617260753031),(1272,9187505475537685807239),(1273,1139547611231781052),(1274,869297544769216672),(1275,9335151511563211866284),(1276,1058470169796796554),(1277,96768768532615),(1278,7158165463547868733606),(1281,76473265980763713637466300),(1283,9298280541963685331113),(1284,130303873360038),(1285,70729023428980979902275750),(1286,1053944579802652841),(1287,1139516821147680944),(1288,1121528814205984944),(1290,1139543210903052318),(1291,1121523315976298665),(1293,8892393620597372297385),(1294,9335174003719671251113),(1295,133605830836371),(1296,9187347846252058771629),(1297,119309361143974),(1298,2064632),(1299,1139544862318485692),(1300,869295345208991904),(1301,9298212923638247186507),(1302,1139516820946280621),(1303,8929061902373466046630),(1304,15828256725347812728861),(1305,8486475166888049688710),(1308,76171514199766510232502441),(1309,10551785325185745502233),(1310,16443244725),(1311,1121502422637977753),(1312,85765866643483),(1314,9187564045974489211056),(1315,13208386729564038815782),(1316,9335115457474271305909),(1317,1139516820879220912),(1318,1134986279256858705),(1319,8744810635517526139046),(1320,869298094457921712),(1321,564558995521729838427049132200),(1322,96768768458791),(1323,14027415690),(1324,129207986045132),(1326,1925349),(1327,16175112368),(1328,792729752825888902),(1329,75264635363083714307678358),(1330,138555110088899),(1331,1121530463808970936),(1332,9187523484988258820246),(1333,1116991675178483832),(1334,12765628834200420999194),(1335,13355924648408021327914),(1336,85772310077578),(1337,1121530461929611447),(1338,7121294495596602917008),(1339,995384038738034832),(1340,68915893012529460567990440),(1342,9335137998014611202235),(1343,101167352135833),(1344,1139543211641364653),(1346,1139541010403442861),(1347,124806650757288),(1348,8412557571359201657000),(1349,564559297457987292910505246854),(1350,869297544769167533),(1351,869298094524981417),(1352,1121502422705234089),(1354,68915893003520062491336849),(1355,1094478076094898346),(1356,101167352135827),(1357,1094477526137757831),(1359,1053969871388590215),(1360,1139547609755197624),(1361,851276548451647627),(1362,102816686727315),(1364,1040432681274720431),(1365,69823878640316744065187990),(1368,16912228382),(1369,2064414),(1370,9298280542513306992820),(1371,1121530463204679849),(1372,11437499272096421175318),(1373,9187577554575019221164),(1374,1121521114201645228),(1375,1139513522210095258),(1376,616567892008974100318041473176),(1377,1026919682631098536),(1380,1099011913835569335),(1381,1067480117562171565),(1382,10552240204141474078734),(1383,287236849716500806075570118703),(1384,75264524642109965081100456),(1385,86441553675605619815735313),(1386,264946673646399610962649014289),(1387,13208337187768711438383),(1388,106115020071065),(1389,18136064199188363872485390),(1390,1121529912375124149),(1391,1085473625216540847),(1392,626470506071623299811903905949),(1393,12765583798204147130397),(1394,921139219441970303187357696050),(1396,1139547611231649980),(1397,9335137971074227364009),(1402,1121502422705283232),(1404,1139543212648169648),(1405,1292559484488859662),(1406,104576031414278396255363103),(1407,129206173704365),(1408,616566985757421325704538464401),(1410,626472924476817976968210743453),(1411,103916131229862),(1412,86441553765684210439553055),(1413,73146875104243433854066857),(1414,828762948562706567),(1415,8633923006042031358099),(1416,66497856896844568011686036),(1418,14206428078128464511811598),(1419,626472924403031000673305338010),(1420,5111783787105978287095069350920361),(1422,1121528813870096557),(1423,1058458625931436205),(1424,869297544769151130),(1425,9039931519648602062987),(1426,1121523314097201318),(1427,995398333932773533),(1428,16107151456),(1429,10551893420373096783894),(1430,1139547609419391129),(1431,8412526040113757782171),(1432,76472970648195005167239307),(1433,842268248611438731),(1434,1139514622124294240),(1435,70126220951324129169359015),(1436,9335169524304802873450),(1437,8707921674059747000488),(1442,864770297587687439),(1443,16980418716),(1444,16912228430),(1447,8412557569709464420508),(1448,10470252679),(1449,626466575550026989830371754123),(1450,1103507265045233832),(1454,626472923480504640305651679401),(1455,9150639005139001606187),(1456,1121528810715816089),(1458,69521204567149105630478486),(1459,1085494517749383337),(1460,9335147005211651268781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2a329c82f0c19 0x5ae006816b000e 0x1ac06380e30e01 0x27da338c10d0212) (w 0xc2c49545eb8bd6 0x19f6276833c8cf7 0x2a22341c9e50d69 0x283c14982950336)) (q (w 0x184a344c2fb0f62 0x11b440346138556 0x1ba60af82330d57 0x1ad211ec1ef0479) (w 0x22c2376c63301ba 0x98451746f188d2 0x1d6431d42619102 0x18fc1e846f390e2))) (q (q (w 0x18fe18487de87a3 0x2c8a37cc0e71665 0x11c403047058896 0x10be13f842e80c3) (w 0x252388c2a914d1 0x1be411c4095812e 0x17f613f85fc8473 0x2c5a389ca5f0fdd)) (q (w 0xacc5ae473182ce 0x34e15980d28e7f 0x127208ac1150ed1 0x59c47744418882) (w 0x1da60b38b00893b 0x2b823b6c7f71125 0x9fc58c477382ce 0xa3e52f828e8ef7)))) (q (q (q (w 0x34a39fc1610e7d 0x297c23340d382c2 0x8be117876888cf 0x1dea3b4c3110ee5) (w 0xeac1cf477382c6 0xeee1a383ba8ef7 0x8523c5c1e91585 0x2ac52842158c92)) (q (w 0x78c0eb478d860e 0x1fbe1188a288fbf 0x1a22373c2a50dcd 0x184e17d87b10c26) (w 0x902403c33909c1 0xbec54b832703c6 0x61423f42418dce 0x73447088a69027))) (q (q (w 0x18240588654902f 0x186c19540b1816a 0xcae18f84c5044e 0x18f23d2c3090f49) (w 0xc24289481d8226 0xb543d7895e905f 0x2c2a2c6c58d0b5a 0x86c191483782c2)) (q (w 0xb5242ec309108f 0x264a43ac2f101b6 0x25da43cc2ab0442 0x8fc0194885854a) (w 0x112432484e28067 0x223633d852d150e 0xca2449ca0b0411 0xaac12048a38442))))) (q (q (q (q (w 0xbec19383251296 0x154c56948cf8dce 0xa4410282de91a7 0x23a60e08ac2840b) (w 0x10a102ca890409 0x95c54c48ef82ee 0x134027864c91ef 0x94c2f78902809f)) (q (w 0xb8c1808b528bdf 0x5dc10388e69217 0xbf41808041165e 0x9540e58a9705ca) (w 0x242c0e38b52840f 0x296052864c85cb 0x18b21e2c3c509c9 0x296052812d024a))) (q (q (w 0x49633481250b41 0xd42067c143019d 0x88c477412d8cfe 0x206c0f2844c8cd3) (w 0x239e137896a8cff 0x1b44357802b0dad 0x4cc2fc402b8da6 0x10b45374133826a)) (q (w 0x1b5c36486d30d8e 0x23be212841e826b 0x83410781a311d1 0xf1627983c49217) (w 0x1a764cd869d0019 0x287a487c0a90209 0x1124263425784ae 0x12d42654911888e)))) (q (q (q (w 0x24ae2c08202896b 0x138a49ac22d1585 0x210628c88591082 0x11a422f819b140d) (w 0x4c4ca493d95a2 0xc92009c33b0672 0x1124247494993e2 0x127c03b494b888a)) (q (w 0x14f429a874c929f 0x1c3432b871892af 0x293c265495f8e8e 0x1b44395869a92c7) (w 0x1d2a395c64d138a 0x101a3a5c5350a6e 0x19c307496581c6 0x16bc4b2496b873e))) (q (q (w 0x8dc25a49738eb2 0x254c32a44b58c7e 0x1a8c390862112ce 0x1c04452860692a7) (w 0x181e38186510e0e 0xbbc31086230ca9 0x188e1828af485df 0x22961be85830bed)) (q (w 0x25de07082f10bed 0x196a4c2c0690f1d 0x22924c3c71515fa 0x111452c48a58372) (w 0xd141a3841e931f 0x18840978608868f 0x8cc3fe412f8266 0x264e44d860c8267)))))) (q (q (q (q (q (w 0x16cc219839911dd 0x26861aa833091df 0x155a335c3950cd5 0x25922abc86b0dd6) (w 0x4ec25a43318662 0x16d42b6889b0c12 0x103438187210cae 0x181c26244b581c6)) (q (w 0x181e1088237044e 0x182426280670edd 0x1c0c1088237044e 0x186c28949b58caa) (w 0x26d426784770c7e 0xe541cc84b50222 0x16d42128581083e 0x19542ab8895086a))) (q (q (w 0x1f4c38e872112ce 0x1e64211840d0a72 0x26061ca8980896b 0x26d61c78aff0cd5) (w 0xf6423b841f0a26 0x241644f89051162 0x2a1a30dc2370c35 0x8cc11683210562)) (q (w 0xac61cc866b091e 0x139414c823f0d29 0xac420f83d90a32 0x17d44b98377077a) (w 0x18243108067015e 0x108c206813b0272 0x144a482c9050d46 0x188e099863f0c46)))) (q (q (q (w 0x19543818423120a 0x24140888622920b 0x108c25a85390fa6 0x25c51944b58f32) (w 0x23d400d47d3800a 0xe5411b813b099e 0x1c3a00dc39b0732 0x21fa25ac4b50a72)) (q (w 0x1f4c3bf44cf88ee 0x6c526896a8eff 0x10d42d28425083e 0x257c2ab837d0b62) (w 0x1ca4211840d0e8e 0x16c638c870d0e76 0x55403e81fb06c5 0x7741798053037e))) (q (q (w 0x23c21882d905aa 0x15cc2bb856f0b9e 0x1eb42b885490aba 0xdfc1bc83cb0b46) (w 0x16e444a89650852 0x1e443e385c50abe 0x15942b385690ac6 0x19c44d835706aa)) (q (w 0x1a1c526860f0fa2 0x38c38687390dfa 0x227c3bf851880a7 0x1f61e783d909ca) (w 0x6c307812300a5 0x23bc3a0807d083e 0x289428385b10902 0x197c0718799062a))))) (q (q (q (q (w 0xd1c25a87290e32 0x103425c842301e2 0x96a03ec2d109a2 0x25c31b408f878e) (w 0x55615a8a7e8247 0x1b520dfc68f1085 0x13820eec5370a76 0x138a0fdc51508aa)) (q (w 0x16d421585550066 0x38c1be8657014e 0x138c15c808e8067 0x23e44f851909c2) (w 0x2ca2053c5370e11 0xd5603e82f38a72 0xd5e3a685450db5 0x1ca21bcc9570ea5))) (q (q (w 0x1f603e83550a42 0x1c521aac3c30cb1 0xaf4451437f8a86 0x2b643d28a870787) (w 0x143427043cb8272 0x1fa443584c7086a 0x12d64c387428863 0x1fa43aa843105e5)) (q (w 0xf4c20f839907be 0x195229dca2500fa 0x14e42a4c70f1612 0x7fc2bf855307fe) (w 0x84411384c51196 0xb4400d846705de 0x124c0d7879905e6 0xe6451283fb0a76)))) (q (q (q (w 0xd1c20f87551072 0xf4c1ef87e90846 0xf2c44b42f380fa 0x108c20083df002a) (w 0x1e6403e83d3068e 0x10c42a1874c87ff 0x14a218c39907be 0x47c29085430036)) (q (w 0x120447787410cbe 0x141c1fd862b0862 0x3c43cc831507fe 0x1d542118729083e) (w 0xf4c179873b0e32 0x6e268840d00fa 0xef42ca85ab15c5 0xbac2fb405385ae))) (q (q (w 0x18f44b381b901c2 0x45c32a407d8e42 0x29605286cb0c7a 0x832078c96506a9) (w 0x27ac29641178452 0xa5c26d8acb0f02 0x1cb40c28813150e 0x8a600a82a70176)) (q (w 0x117214bc79f0211 0x111422387e907d2 0xbae24f88c2854f 0x10cc1cc88c90841) (w 0xd1449b42f38b66 0x19441d4865a862b 0xea627a8a8686ab 0xffe2a185470da9))))))) (q (q (q (q (q (q (w 0x10c636585450e45 0x48e1f581230f0d 0x10c20fdc1fb07dd 0x1454234843187fe) (w 0x7ac335448189da 0x10844d382690c92 0x10d40df88c909c6 0x1a3c3d983150902)) (q (w 0x1952240c4ed10b2 0x1c8438787030066 0x82426283ff0a77 0x192418887810bd6) (w 0x138c2f8828704d2 0x101423a846f086a 0x1a3c168840d0902 0x13b428a87b310b2))) (q (q (w 0x2d92143c01b0db2 0x2cec3ff838f107a 0x6fc24f89f31332 0x1a3c3d9831505e6) (w 0x10c2240c4ed10b2 0xa1c240840508ea 0x1ecc34785150246 0x6c16886d909da)) (q (w 0x1c2c0198908850f 0x14fc38b853f0faa 0xcdc38140338a76 0x144c29f8a6a866f) (w 0x17fc35285128863 0x1de446583d10022 0x19ac11b8607045a 0x2bc58a4011928a)))) (q (q (q (w 0x2d7c29f872087a3 0x120616884c50372 0x14ee07880e3128d 0x115422d8a4f0991) (w 0x2b7c12d809707de 0x19ac2108425078a 0x44210455d844e 0x46279852309ea)) (q (w 0x15742b1c4c50066 0xb4425c851f081a 0x26543e984e68abb 0xc54168855d086a) (w 0x4b411385628abb 0xf3c21083950cd6 0xa1c28f840d0aba 0x12e418a801b168e))) (q (q (w 0xc1c3e9825a8abb 0x108450183cf078a 0xbcc24f898108fa 0x2d1c14382d10aba) (w 0x15763f983150036 0x25c4a2852309c9 0x118401280c10316 0x54235835907de)) (q (w 0x25c46083ee804b 0x13844ca84e70a46 0x1fa42028025086a 0x15be05782968ac7) (w 0x293c29f816d0c52 0x44409c88c312a6 0x297c1938299080a 0xb4420682270f7a))))) (q (q (q (q (w 0x1f5407187dd061a 0x16d42cc892a8ae3 0x3c429d84051176 0x1ac1de844b09b2) (w 0x542b184810066 0xcdc3ea8571098a 0x6c28f840d0fba 0x12e4168855d050e)) (q (w 0x258417740f18d22 0x3c43f9453b8222 0x8cc11683a881e3 0x127c17580770a5a) (w 0x263c20287f30753 0x158e00d841d061a 0x3c22b8c37f0e1d 0x3c6143855d0ac6))) (q (q (w 0x19245048a0312c5 0x10d443c81850b86 0x19ac2108425078a 0xc545a382271496) (w 0x158e501847c8abb 0xc54291843d0022 0x10342ae84c50066 0x6c5a3851f05a2)) (q (w 0x1bcc3ea40118972 0x160c16a455d8aa6 0x15742ca86910ae7 0x6840888295015a) (w 0x8fc4f3831f0556 0xf1411b82e70b86 0x108403b83bb1406 0xbcc4c0849f08fa)))) (q (q (q (w 0xc5400d8b470022 0x4607882870fe6 0x292c52f87691399 0x11f61868831044e) (w 0x84411b82ef0d71 0x112c29184051186 0x1f54240803300d6 0x22d428f840d066e)) (q (w 0x3c423e84c50972 0x6c1438011061a 0x263c1d4840481e3 0x1a421d4c30d083a) (w 0xa1c00d83a901e2 0x4ec4b040118022 0x4600887f281e3 0xd441e7812307dd))) (q (q (w 0x10d41cc846f08aa 0x2a1c2e1867b13e6 0x145442c808f0572 0x4427687b30d1e) (w 0x4600d82d1050e 0x214a03ec07d0d95 0x89c00a408f931e 0xc5421084010cd6)) (q (w 0x48e36c801107a6 0x1fca22ac5430c85 0xcc26241238246 0x1fec26382270a46) (w 0x1d5428f840d0972 0xc343d8840506de 0x44091801b0db2 0x23c3f940338fe6)))))) (q (q (q (q (q (w 0x6c0198123083a 0xf7c27240338022 0x155416a823f011f 0x18f407086570b6a) (w 0x48e27687030e42 0x160c2b987af080d 0x16e42d685bd0aaa 0x10d444c83fe86df)) (q (w 0xe641ca83df09c2 0x269c17381230842 0x4401984ed07a6 0x1632091c40d0036) (w 0x11c455d440781c2 0x19242aec43508fb 0xc2c1ef878709c2 0xd34091827f0d26))) (q (q (w 0x13b41e989a70842 0x48e00880330036 0x9fc1bf45778f36 0x48c387857706ff) (w 0x1b3a091c01b0066 0x1c743d8830d0a8e 0xfdc00d8123080a 0x1652091c0110066)) (q (w 0x9ac16b84e51462 0x124c3ff8513035e 0xb9c276878308ee 0x18f4365885f01c2) (w 0x2a1c135808e8aef 0x1e0c23b848f0ffe 0x15de2bb83ff09da 0x1f1c2b987af12c9)))) (q (q (q (w 0x44c2a485650f22 0x18f438184c50caa 0x18c0578ada8ae7 0x248432a86a3035e) (w 0x19f42b989fd0926 0x38415f88eb123e 0x9fc310863d0a26 0x11522b9c4ed0cf6)) (q (w 0x1f1c1984407880e 0x3cc02885650142 0x190c31381b7074e 0x150c1aa87090e5e) (w 0x16e408c85830852 0xb4426884070ac2 0x165409b864280a3 0xb5c2a1835500c6))) (q (q (w 0x6bc214867d041a 0x160c1b782bf0442 0x131459d84930232 0x19ec183857300a2) (w 0x13b41f8857704fe 0x1e6c028c2e707f6 0xe241ca8399071e 0xf4c4d38421069a)) (q (w 0x6c09182f309da 0xdfc0088033081a 0xe641c780510e1e 0x269c1a68389072a) (w 0xf4c20682f30842 0x44019801b09da 0x263c20240518246 0xfdc0918051083a))))) (q (q (q (q (w 0x4600d80110066 0x6e1a08343083d 0xce37d853f0dc9 0xce4270801b09da) (w 0x46008801b8676 0x28ea028c74b06f1 0xd3443540a181ba 0xd1c1e98401083e)) (q (w 0x9440e0864881bb 0x3ec59382e301e7 0x57c35540fb81ea 0x4de46d894c8247) (w 0xb820dbc68f0aad 0x1ba079c2e301e6 0x1dc433c406f830e 0x62405f884a8663))) (q (q (w 0x11c072814e8313 0x3721a0ca97122a 0xf4c1fd841f072a 0x5431040dd836e) (w 0x107c1a68980836f 0xd1e21a8425068e 0xf4c21a86eb1449 0x89c335841f084a)) (q (w 0x4429a86c086ab 0xdea1b7c0110d7e 0xb321bcc66d04a2 0x18fc48e80f5122a) (w 0x541538379045a 0xdbc1a382f90dd2 0xd1e211879906aa 0xdbe36085390d6d)))) (q (q (q (w 0x19aa1bccb490e05 0x25e420f834d03fa 0x10d4212836f05f2 0x441aa834701ba) (w 0xc9a06ec7990846 0xfac42540fb81f6 0x1af20fecac902fe 0x121a1a3c6c10a6e)) (q (w 0xc6638687070632 0x118a1aac17b1649 0xb7a1bdc35d030e 0x3963b880e5029e) (w 0xa4209bc8db026e 0x5fe12a8abd02fe 0x26121bfc1890681 0x1c8c304837d075a))) (q (q (w 0x39c07243a78e42 0xfc637c800c81cb 0x142203c0e50661 0x1e944a4405181ba) (w 0x4dc15380f301ea 0x1c32079c2f91522 0x8641d340a7814e 0x29c29083a78e46)) (q (w 0xfc12883af0276 0xb8c4ba82e1035e 0x28fc17c80e5080e 0x6bc1d340e5898a) (w 0xbe407a813b05c6 0xb8c1778380874f 0xc944f881e30ab2 0x195403583a7064e)))))))) (q (q (q (q (q (q (q (w 0xbe4206871d0e42 0x3940538521147e 0xd1c07980a7898a 0x443cc80510ae2) (w 0xd5a072c0dd0846 0xc9a079c0dd03ba 0x272407d41dd81ea 0x29c17c81371522)) (q (w 0x25e420f834d01e6 0x3742118011068e 0x1440728435084a 0x1c5429b871880a3) (w 0x1eea028c05101ba 0x107a053c399071e 0x2b2206ec34d069e 0x1aa2072c3cf07b2))) (q (q (w 0xe12079c73d02e6 0x216456040fb8a42 0xd3e1e783d9122e 0x2a1a1abc01106dd) (w 0x2c7c158823315ea 0xe641c7866b091e 0x239407a863e8563 0x109448b89a48703)) (q (w 0xac420f83cf07b2 0x245c1198b3a8563 0x1d541ef84670732 0x3741c082b111e2) (w 0x1e641ab80fb05f2 0x1460288a250846 0x1afa06ec0110f2d 0x44158c6b70a7e)))) (q (q (q (w 0x9fc2a186bc86af 0x14406e83570703 0x1ada1d3c0110d6e 0x1e7c59543818702) (w 0x18d41b886d2875f 0x107e0218770880f 0xeba211c2f300a1 0x282446343af815e)) (q (w 0x11cc01680070382 0x61c1bd8a9f08d6 0x61e18187b1026e 0x109632a83af0c41) (w 0xeba214c56d0bb1 0x19dc41143af82e6 0xf1c26e845585f6 0x14d629f862888e7))) (q (q (w 0x1f740b98695084a 0x1962212c7e70faa 0xe841ce806b0c9e 0x1a5429a87e4873b) (w 0x1f543ee806b0216 0xcdc1ce85a90ada 0x20c1a9820d098a 0x6744628461074a)) (q (w 0x8fc128864908da 0xc843358421078a 0xa643d88111027e 0xe7617d8195059a) (w 0xc9c42482271259 0xbec0ca82cd073a 0x1441d386d90fe6 0xe5409687f2832b))))) (q (q (q (q (w 0x65421a88c90842 0xe9c36c82fb0f62 0x18120cac31500a2 0x1ef411382cd93a2) (w 0x8845a7439d85f6 0xb3450745578436 0x541ce802d0aae 0x1b6417d87b1032a)) (q (w 0x1882016c051074e 0x1f543ee86950a6a 0x2c9c0bc823f00c6 0xa6419389c7139a) (w 0x1ef41138435131a 0x101409b81870a76 0x1b6417d87b1005a 0x1fea09bc051074e))) (q (q (w 0xe2c012878b0466 0x235412884db09be 0xbec3d880f5164e 0x22b449640259176) (w 0x8cc49a41799092 0x283c14c8424830f 0x8fc1288337030e 0x2c9c01288d51196)) (q (w 0x5e408880f50276 0xb42028137098a 0xe9c36c82fb0f62 0x1812012c7f300a2) (w 0x4e443b80150f4a 0x1b641d3802d004a 0x127c2b1402580a2 0x9442ab402d8f62)))) (q (q (q (w 0x1ec40e68823114e 0x254519413785f6 0x11542008b51078e 0x5e617d83c505c2) (w 0x61e118822b169d 0x1041cc83b50109 0x124074803d0926 0x65618a82fb11aa)) (q (w 0xb3626d848d0715 0x10841c78399091d 0x6a40ca439d9192 0x4fc4468187141e) (w 0x96442484db059a 0xbec3d8817904a2 0x4dc00a839d062a 0xbec18a8423005a))) (q (q (w 0x9402883a70db2 0x9441108648805b 0x1ec40e68823114e 0x12344cc413785f6) (w 0xc944248179938e 0x61e17d8823164e 0xfac1ba81a10051 0x1dc29184e107be)) (q (w 0x23541dc8075059a 0xd6c01780f50276 0x9443b886491092 0x1ec4202841d030e) (w 0x4dc17d88dd0752 0x1b64012802d0472 0x4dc00a8051074e 0x144012802d0472)))))) (q (q (q (q (q (w 0x247a012c6d9074e 0x45432a402d8346 0x18f439087230c12 0xf4c1a7402f8e1e) (w 0x4de1ff8702822b 0x192423b8a1b11d5 0x61e44c84350f86 0x4dc04483ff005d)) (q (w 0x11c447589310352 0x2a1c1fc40898282 0x10d41aa8088826f 0x21641ef83e309c2) (w 0xe541cd8b4f030e 0x108429482fd0602 0x2d1c2768115134e 0x27cc0f788a68113))) (q (q (w 0x21645a783010382 0x2241fd8b2d002a 0x9427683a7168e 0x11dc263408980a2) (w 0x61e1ef8786822b 0x124c5a782db10b2 0x14a417e8301071e 0x65627689a70842)) (q (w 0x6fc5a783011235 0xf3c1e9891710b2 0x12542228315032a 0x13b41d380890846) (w 0x302044c051004a 0x6fc1e781fb16a2 0x23544be8315134e 0x216415c82c10f16)))) (q (q (q (w 0x1ec41cc88f10f66 0x22413f82fb0716 0x14401284ed074e 0x210445380148113) (w 0x11d42f5890d086a 0x1ec4478851508de 0x2a1a0cac4ed0606 0x1254253848d13ba)) (q (w 0x10745828857032a 0xc0c3d8840509da 0x17ac0ee88d4832b 0x65415c888d0f16) (w 0x2c1442b851508ea 0x24643d8840511e2 0x22420e841b0606 0x1441d3802509da))) (q (q (w 0x1abc2a086be804b 0x11c54b40898022 0x26645a74047922a 0x56a0cac21f1552) (w 0x2d3c59882cf11ee 0x11b40ca80151492 0x19ac09684c70312 0xe641ca80e504aa)) (q (w 0xfb42c28760825b 0x6560c282071096 0x1ee4598852703f9 0x95441941bf84aa) (w 0x77405e80e883bb 0x65452481bf0662 0xc545a381890452 0x65607284210732))))) (q (q (q (q (w 0x10f448a804701d1 0x65421a825710e6 0x2d1c18a8421025a 0x9404480e500a2) (w 0x75c00a883a81d3 0x2a5c02389ef1536 0x95407483030682 0x3a601280510112)) (q (w 0x1614425817d1281 0x124c52481d1169e 0x10841cc838f014e 0x3945a3839d05e6) (w 0x29e028802516d2 0x4840be8179059d 0x2a5c05f8a9b1096 0x1074181898f0682))) (q (q (w 0x1440748089014e 0x14fc35b4089804a 0x116c20083ee81d3 0x95c48182ad086a) (w 0x11542398aa5017a 0x39412a89a7062a 0xc7c12040e585f6 0x2240728b27119e)) (q (w 0x941ab825500a2 0x1b9c05f861281cb 0x29c593837f0682 0x208c0728497039a) (w 0x2241ab825505f6 0x2a1a044c02500a2 0x11c17e830102fe 0xf1c04f818902a6)))) (q (q (q (w 0x1eca023c4ed1592 0x10d45b48abd07c2 0x27c12a8ac9008e 0x150c35b404789da) (w 0xe0406e409f8d7a 0x1440128089008e 0x15d2008c01b0022 0x9fc3a8401b9546)) (q (w 0x962a185390e92 0x1312023c90b0989 0x14603180690416 0x2492034c4770d19) (w 0x256403440898572 0x9fc0b08477057e 0x37619d8806814f 0x202a072c41712ed))) (q (q (w 0x8b424e412182e6 0x5e62778858825b 0x1acc35d83710c65 0x840c8417f8d6a) (w 0x220413782608313 0x65615786f1113e 0x27320dfc19114c1 0x82a0eec2bf0572)) (q (w 0x161a0fdc20906e6 0x24020fec1090eb2 0x81e50782fb0572 0x81c15c87b111d1) (w 0x8a650782fb143a 0x3fa11cc0670219 0x9cc162405580aa 0x90621c846281ff))))))) (q (q (q (q (q (q (w 0xe82126c24d1531 0x2bec08642cd80d6 0xa3a179c065059f 0xacc26784c912aa) (w 0x25fa198c15f08ee 0x7bc4324341895a 0xe5c249434f9132 0x21e0e6808686ab)) (q (w 0xf5c13680c90151 0xb8401f81050206 0x326073800b05c6 0x9629f80250e9d) (w 0x872081c0490925 0x87c130426d80da 0x131c23b850f13ae 0xd5e27c84cb1132))) (q (q (w 0x87c2628b450edd 0x230c267821113ae 0xd5c4948a030eaa 0x1b2c1ff86c50d9e) (w 0x14b427b84f90a62 0xd6e35786d90f32 0x275c162821f0029 0x280c461836b0346)) (q (w 0x14b427c86c50d9e 0xa6c150844086eb 0x65c015829b8c32 0x87c36984c5002a) (w 0x275c1c489b503b6 0x37c368847706a2 0xdd42658899098e 0x1b3c28f85070d36)))) (q (q (q (w 0x1b0c33386cd0d8a 0x1b2c1ff85430dae 0x14b427b84f90a62 0xae35786d90f32) (w 0x11740dc81350da1 0xd9c35784390da6 0x275c10f84c506da 0x13e42988755099e)) (q (w 0xac1ab8a031186 0x1b3c3cc86d90a5a 0x4d636583ff0d8a 0x1184414828b120d) (w 0x10ac21b86c906ee 0x78c09a881b15fe 0xdb41b584cf13ae 0x280c1b387551186))) (q (q (w 0x1b14367802b06ae 0x13a436583ff0dae 0x103436c852d09f2 0xe7a015c7990a62) (w 0x2bfc2628377168a 0xd6c4eb86d3043e 0x169c46186c7099e 0x24a450187550b02)) (q (w 0xd5c2ec85d7074a 0xffc36286cf0056 0x13e429889f30d96 0x1b643cc852d09ee) (w 0x2bfc2ee83868057 0x133c4eb88e313c6 0x280c1ca87551186 0x14c44f986c50d9e))))) (q (q (q (q (w 0x23fa09ac52d09f2 0x4d444c8115086e 0x45629684f913e6 0x179c2d586570d8d) (w 0xb7c06c823f09aa 0x275c36481e30e62 0x131c3688477085a 0x1b5c36284cb1132)) (q (w 0x14b427c84e913e6 0x4543698531081a 0x1e6436583ff0056 0xa241f741158db2) (w 0x78c39882df13a6 0x230c1b584cf13ae 0x45450183670eaa 0xffc36286cf0056))) (q (q (w 0x13e429889f30d96 0xae36c87990a5a 0x1abc0cb829b159d 0x240426280150da6) (w 0x76c0f1821f136a 0x11dc1a889d70712 0x226426380df0da2 0xac34d83750996)) (q (w 0x1b5c27484f909ee 0x141c4f9852d0a62 0x1b3c3cc851f0db2 0x1b0c33386cd0d8a) (w 0xae36583ff0a86 0x5d41e083830001 0x1144571840915ca 0x16442e385ab1006)))) (q (q (q (w 0x20ac21685930b2a 0x10d407b86d7048e 0x147c36c85070da6 0xb9c36586c30cce) (w 0x18d407082630da2 0x1392000c799061e 0x124c21b81af00a6 0x1b240708001091e)) (q (w 0x146431a840d1072 0x9c4187826b104a 0x119423b89d704ee 0x226426380df0682) (w 0xffc36787990db2 0x601582e70d96 0x9c441287550a31 0x2bc395405384ee))) (q (q (w 0x4c41f1864d08c2 0x131400a851b0c32 0x8440cd82230346 0x11dc11a84c90c06) (w 0x1a6c36583ff0db2 0x20ac06d864c81ef 0x10b426a85e90aaa 0x1b5c3fc82470da6)) (q (w 0x13a427b84ed1252 0x1b1436787990db2 0x82208ac6cb07fe 0xb1400a896906e6) (w 0x45429587550a32 0x1b1402982e704f6 0x13240f2815f0d9e 0x1b4418086af03d6)))))) (q (q (q (q (q (w 0x1b6436583ff163a 0x1e6401583110c6a 0x60c1458a32822b 0x19fc20341318412) (w 0xa1c36389c5086e 0x49c09884c50c9a 0x14641e782b50c32 0xe543aa86c906a2)) (q (w 0x1b14367852b081a 0x1abc0f588c303ca 0x1b2c1ff8b1d0602 0xac18886350db2) (w 0x49e08a869b0f32 0x17242d389d9073d 0x144369842d08a2 0x180c36387f902da))) (q (q (w 0x143c49486d7145e 0x1a6c09384f709da 0x13243688465022a 0x7940f58301163a) (w 0x14c1d286cb07fe 0x1e6436786c50056 0x66c51140518db2 0x3dc26482b3099e)) (q (w 0x14c02889d708ee 0x1b1436787990db2 0x14601586cb07fe 0x1464000895b0d35) (w 0x9dc138826b0d5e 0xd0423b89d705fa 0xffc0158051098e 0x63cc86d90d96)))) (q (q (q (w 0xa4c21b848f12a5 0x15ac1f28011014a 0x9c413585191072 0x10143cb85130e1e) (w 0x14ac59a8341081a 0x1e64372871d0a5a 0x131c23b80df1132 0x42a385450e46)) (q (w 0x232c1b8402b8db2 0x103438787030caa 0x131431e81290e42 0x26dc30483910a62) (w 0x10dc0f181eb043e 0x13b42898351045e 0x11dc01584f909ee 0x132c44c84c701be))) (q (q (w 0x1b9438e87990db2 0x42a385450e46 0x28f4029852c8057 0x1b9438e87990db2) (w 0x14601580010a8e 0x1a8c14f83af0e3d 0xf8c32a829508c2 0x4bc310870307ca)) (q (w 0x68c26280150a36 0x8d4264819b0446 0x151c2a2872308ee 0x5c22783be80a7) (w 0x1fc166839f0e3e 0x203c2af85a510c2 0x1fac2b2856902da 0xe94339871b1656))))) (q (q (q (q (w 0x3f200bc36100ce 0xfbc4e983c90126 0xc540a28017015a 0x131400a87551182) (w 0x7b410f85311406 0x1c94274821103d6 0x1c3c381860909da 0x14c28989bb0caa)) (q (w 0x1e6427b892900a2 0x1514391802b0db2 0x42a3871d0dca 0x16944b3839e802f) (w 0x260c3ff85690e42 0x230c31e8a031322 0x26ec03380170ed2 0x1824381870f0caa))) (q (q (w 0x1b9438e84f71252 0x144c1d285450e46 0x1b643cc802b00a6 0x5e000854700a2) (w 0xd94262806312d1 0x10dc40d872100fa 0xa1c3818655014a 0x1e5c31e870f01c2)) (q (w 0x2c74188840d0eaa 0x14b429587810602 0x1440298513002e 0x1c7437287230056) (w 0x1b6400085470a8a 0x1ac02340018f32 0x23c443d401780c6 0x12ac37284490db2)))) (q (q (q (w 0x151439180010f32 0x2574480402b8d96 0x91c2b286b7105a 0x19c0578695021a) (w 0x10b432a86a30e4a 0xa6438f8621025e 0xd9c22e84cf042e 0x182438187fb06d6)) (q (w 0x24a41a887250872 0x13e427b84ed0a26 0x166c260802b0a4a 0x1b9424c84490db2) (w 0x127c39084ab095a 0x436585450e46 0x2704266402b8f32 0x2cb4289404788ee))) (q (q (w 0x14637288f3042e 0x1f9443485af1475 0x1014206870f0c7a 0xaa423a852f0d46) (w 0x1b9428c851504e2 0x1c843728a3d11e2 0x144310849f0caa 0x151439184ad0956)) (q (w 0x1b643cc80010892 0xfdc28d40518d96 0x133427b81a306a2 0x1442898477008e) (w 0x12b4255802b0dca 0x112436585450e46 0x1c0c36c87990002 0x2d445388a328057))))))))) (q (q (q (q (q (q (q (q (w 0x101455f87b9079e 0x26bc23a86af06a2 0x1b2436388870a2a 0x112402680af11e2) (w 0x127c36986c50956 0x1864134800107fe 0x1b64154869b0576 0x14bc206802b0a8e)) (q (w 0x193451e879904e2 0x28f44cb802b0a8e 0x1b1425584490db2 0x151c3cc800107fe) (w 0x23cc10b40478056 0x8e4214848480a3 0xecc3688603085a 0x1b5c21c84cd08be))) (q (q (w 0x68c0ce80af06a2 0xdf434d84f709da 0x13c43f85150a36 0x23c436486c70c9a) (w 0x275c23b80510c32 0x127c36286d3008e 0xffc2a384ad0956 0x422484990056)) (q (w 0x14ba000c6d90f32 0xae27c851904e2 0x25a2023c38f070d 0x1952028c21f133a) (w 0x14e304872115aa 0x178203ec9dd1201 0x224203fc173048e 0x27b4231409388d2)))) (q (q (q (w 0xe7c3e7889a81bf 0x3f63c982d681ef 0x45637981fd0d69 0x49e24f875f1405) (w 0x4a6247838d00ed 0xb7a097c21f13a1 0x266c10641318606 0x9dc13584e4826b)) (q (w 0x60e1558a8e82eb 0x2a340c182050645 0x5dc021807283b7 0xbd40ed41ed8fe2) (w 0x1dac08741db82d2 0x7f615e8876821f 0x1952102c68302fd 0x86c45342178692))) (q (q (w 0x1a2a10fc1c105ee 0x3fc28d42358572 0x2c7409740ff8a2a 0x278c0f78816825f) (w 0x19f4104423983e6 0x82c0c4820884c7 0x9c604e825e8313 0x9ee03e81e913a9)) (q (w 0xa1e0b284f913ed 0xa2e17e886f0a59 0x1ef214dc9290999 0x19c07b429f856e) (w 0xc940d182c281ef 0x9fc35642a1864e 0xad642880008553 0x215bc43312e1))))) (q (q (q (q (w 0x56411d42bb85ee 0x2254319415b82b6 0x1b2a11dc62d0c76 0x10bc3f9404d809a) (w 0x1c4a166c001144a 0x294a187c15f095a 0xa940ed431194f2 0x70417b89b083b7)) (q (w 0x1bba1abca8d0436 0xcce1978333090a 0xd6e57c81a70f05 0xe8a1b0c1af0f1d) (w 0x1943f5436b80d6 0xdc63aa846686db 0x17f40d38a0f01f5 0xdce458828904aa))) (q (q (w 0x24745468a9500e9 0x1fdc12583730c92 0x9042fd43738512 0x10446a88e507ce) (w 0x26b40f18a9500e2 0x954324891d151a 0x1fdc00f828d0496 0x23520f1c3730512)) (q (w 0x2a543ad80710082 0xa243fb80fb143a 0x95400f81e30bfa 0x2a4416d8208803f) (w 0xa340f1801f0442 0x9fc37a401f8002 0x140c33a80010a86 0xd0c14483e50a32)))) (q (q (q (w 0x4fa038c25302a2 0x283c455823d03be 0x546180827f1642 0x1320efca950651) (w 0x188432a804d823a 0x44417781df009e 0x47636f871e809f 0x1c20efc38d06a9)) (q (w 0x26b40004071817e 0x92c55a84770c92 0x78e12a82890fee 0x78e0f1827f0001) (w 0x1c40e5828d041d 0x13a00fc4c5003e 0x13e14487f70176 0x101408280150151))) (q (q (w 0x8f63fb851b08f2 0x8f4478841d0191 0x57c01f89f709ee 0x237407382e505c6) (w 0x201fc7f7001e 0x8f60d380c9941e 0x1fdc12584b10c92 0x2120c2890a36)) (q (w 0x90425981ef1442 0x1922120c1e307ca 0x90447e84a50f9a 0x13dc28d800f0a62) (w 0x1fdc12583e50a32 0x40a120c28900e2 0xd9438a410383a2 0x1c3a146c65b0e86)))))) (q (q (q (q (q (w 0x150c32a872106ca 0x1ac10b428d851a 0x150c381428d851a 0xb8c06c828d0e12) (w 0x148c081840d009e 0xfc12083e50a32 0xa240f1801f03f2 0x7e03882530496)) (q (w 0x7c16e823d05c9 0x1fdc03883e50a36 0x7e0f180fb0512 0x3ec01fc2fb0001) (w 0x195200fc1e3003e 0x39c02a404f8826 0x15608880a51376 0x1c615984771569))) (q (q (w 0x2ad2073caab0ed9 0x39c14a410388ae 0x95432482b300e2 0xb32038c01f0496) (w 0x2752073c255055e 0x24740f78a9502a2 0x57c125825501ce 0xd5c00a82f702ce)) (q (w 0x5464d680fa81cf 0x39c0a882af1449 0x1a2400f87f281cf 0x1ec432482ab1062) (w 0x546073824b05f6 0x28920e6c1cd0921 0x26a403841e382a2 0x5440f18507055e)))) (q (q (q (w 0x5dc122407181ce 0x24c47040e783b6 0x17040e8809502ba 0x9140c787f505ea) (w 0xabc28389a901ce 0x6841f2887e81cf 0x1ed4149889d01ce 0x39e157807110aa)) (q (w 0x2542ef85430ce9 0x39c17d827f0f72 0x1c41578293113a 0x19d429f85f281cf) (w 0xa4c07387b9012a 0x28920a8c071113a 0x546073815105f6 0x39c39b853f0e39))) (q (q (w 0x2b0c18d82de831f 0xaac15283570622 0xaac152843083a3 0x17bc22d83ee83b7) (w 0x100404d87651096 0xc5422a8a7116a2 0x275429884f3164e 0xab40f487b90a5a)) (q (w 0xaac15283fd0542 0x7440ed82f705be 0x39c0a88071031e 0x13fa038c0e7144a) (w 0xaac4fe409b8022 0x762073c22102ee 0x10c10489fd0ebe 0x54611081770556))))) (q (q (q (q (w 0x63e4e6831b0489 0xaac41b80dd13f9 0xc1c0c7822102ee 0x5de224830b0a4a) (w 0x14b20c7c4ad0fe5 0x63c29881650136 0x5dc0a8409b8616 0x1ef43f9418f924e)) (q (w 0x63c0c18a6b054a 0x289429f80710136 0xca411280b48137 0x2d608c8111055a) (w 0x2d20c7c09b0989 0x1d1a05ac1110f4a 0xe7c3ff82d70906 0x20c4c880db08a2))) (q (q (w 0x197c3a08465074a 0x132426586c10c8e 0x3ec1bc85391186 0x824031816d030a) (w 0xb9c0f281f3104e 0x23b4516885d0652 0x17142d2809b055e 0x15942b385690f22)) (q (w 0x197a0c2c21b00e2 0x14e4360864705d2 0x28b442e882700c6 0x1c415788ed016a) (w 0x2d604d81850436 0x5560418155027d 0x8fc0aa84cb01f5 0xba42b2879110ea)))) (q (q (q (w 0x18f4088865500c6 0xca40f988270e52 0xabc4768a2d10ba 0x1c405a86b70436) (w 0x246a0c2c7f302ab 0xc2c3b484ad0426 0x1a120e8ca25059a 0x6120f1c72106fa)) (q (w 0x2d4372815503a2 0x163c28940b58436 0x55605a82270cd2 0xabc39f81e10489) (w 0x19d40aa80fb0fe6 0xf9405d80bf027e 0x1c438e80b5017a 0x1b4126815c8177))) (q (q (w 0x1e4416b81af0416 0xb9c06d88710aca 0x4ec58683230c7a 0x44432a80bb044a) (w 0x144c15280710d6e 0x2b405a86e501ce 0xcf429e87268177 0x1c8c58382770f56)) (q (w 0x7e41958329064a 0x39c28982a50e3a 0x1f5a05ec0b50dca 0x2b7c137872314c6) (w 0xa9405e80bb0526 0x2d437280e70a26 0x9bc531809a8177 0xa9405d829315be))))))) (q (q (q (q (q (q (w 0x2fe04d80ba817b 0x782073c22701f5 0x2f405f80e707ca 0xf9444f809a817f) (w 0x2ec05f832304ee 0x7b204dc0bd054a 0x5dc1898b0d05da 0x9140c1822102a2)) (q (w 0x63c28382af1352 0x2ec05a81f900e2 0x133c07d409b8136 0x141c4d4824507ca) (w 0x248c19840b5855e 0xa540cd80fb140e 0x914038809b016a 0x2d615785071352))) (q (q (w 0x34c0cd802d145d 0x914511873e805b 0xabc03885071352 0x26cc2f440bb816a) (w 0x47426a81b9097a 0x1c7c39287210ba6 0x26c26286b70e46 0x1ac32040bd80e2)) (q (w 0x2f205fc6bd0e12 0x85c11f80bf0a86 0xec42ed83e5108a 0xcf433e84e90a4a) (w 0xb9c18680bb02fa 0xb419483230222 0x2d413f873f01a6 0x1c404d84c5048a)))) (q (q (q (w 0xb615785071352 0xca205acb090e05 0x2d408882ef0456 0x38c16a85950aa6) (w 0xabc00a870f0caa 0x1c404d84c50d6e 0x103429880fa8177 0x15941bb87c7112a)) (q (w 0x44402980b515fe 0xc9432a81ef0422 0x26c26286b7055e 0xb9c476822b00e2) (w 0xdb205ec70f005a 0x2fe304821905de 0x1c842ed87c50205 0x1ca42b287911002))) (q (q (w 0x7940f980db10e2 0xc8c31e81110616 0x2fc11585590652 0x1c435b8015098a) (w 0x26c0af88810e46 0xa4c056829102da 0xb405e80bb047e 0xba205dc655055e)) (q (w 0x1c0c2ca806b0aa6 0x220411f865510ea 0x4441848b1d0c7a 0xec19483230e52) (w 0x131435b80bb045a 0x57c157809b00e2 0x13bc53940bb805a 0x2c7409f8261045e))))) (q (q (q (q (w 0xec19186ff0612 0x14e40af8015045a 0x1c404d80bb056a 0x15fa05ec02d055e) (w 0x5b4100871511a6 0x27cc3058a2f00ca 0x23b410881ef0456 0x2f407d86bd0616)) (q (w 0x2ec15a81110a86 0xabc038809b098a 0x2f41a4402d805a 0xbba016c0bb005a) (w 0x1fca05dc1110fde 0x20bc31e40bd805a 0xbbc08980bb117a 0x2f401687d50222))) (q (q (w 0x2ee04d80150c42 0x34e11b86e503a1 0xa4439081a113cd 0xb5416b823f0372) (w 0x2344191881505ce 0x8dc06981db0a26 0x15943c880e3017a 0xb43ea870f016a)) (q (w 0x26c26286b70176 0xc3451240bb80e2 0x144c18f8831027e 0xb405d8015017a) (w 0x8b40e840bb8136 0x2f401680bb01a7 0x4440f40bb8dca 0x113449483b109e6)))) (q (q (q (w 0xc3409f823315f2 0xc7c00a8a251062 0x1cdc06981db048a 0x1c405d853f0df6) (w 0x40e05e802d0136 0x40c3a288a5066d 0xc343228717082a 0x76c122883105ce)) (q (w 0x1bec39b86bf01a6 0x2f405d853f144a 0x26c03884c5005a 0x1c5c5af8652805b) (w 0x2ee262853f0d7e 0x2ec35b80530e1d 0x44410882370faa 0x13143738a4b04fe))) (q (q (w 0x47c13a84be80a7 0x197c360862b00d6 0x14fc29c83791212 0x26c00a8071098a) (w 0x221205dc02d054a 0x9d431e80b50222 0x6e44b3806b01ca 0x1c3c39087290e06)) (q (w 0x131405d86b70caa 0xb4152809b00e2 0x26c03880530972 0x232c3f54053805a) (w 0xa4c0b680ad0faa 0x84411b826f0522 0x292c13f8111144e 0xa9426286e7060e)))))) (q (q (q (q (q (w 0x12a05ac09b005a 0x1c442508469086e 0x5840ca83e511e2 0x2ee491816902ca) (w 0x289405d816104f1 0x14c05a802d054a 0xbba029c0710136 0x3a2038c1110c36)) (q (w 0xde205acb5f0902 0x108205dc33704fe 0x14bc1ed84a51542 0x13e4143878d0a5a) (w 0x26c3f980fb060e 0xb6029802d054a 0x19c262821d0c01 0x17aa029c06300d6))) (q (q (w 0xbc438c406789da 0x1f1c16a84090476 0x290456685650f22 0x182429f860c8137) (w 0x7e00f8294817b 0x53c0a9833910b5 0xacc00f829081cb 0x11243c5401f82fa)) (q (w 0x96012800081d3 0x1382016c02d0001 0x30c026410389da 0x2ee05d8000809b) (w 0x4ba089c2390399 0x297c1b8411d8126 0x53e3d88a02825f 0x9ea0a8c2bf0ee5)))) (q (q (q (w 0x254c38741538602 0x44e4e1811282ab 0x20a8c15f02a1 0x5940a940d381a6) (w 0x576234828e82a7 0x59618082fd150d 0xa206bc14301ad 0x594297407580ea)) (q (w 0x12242e8820282cb 0x1ccc008852a82d3 0x8520bbc44b0892 0x320bec2fb0f62) (w 0x3da006c0eb14ba 0x3ae387896701c6 0x24e0498b1d02b9 0x1ca075c0eb0c11))) (q (q (w 0x5fc325415d9252 0x1f1c29c895e82ff 0x2b34016856502aa 0x18820c1ca410832) (w 0x5fa0c2c119103a 0x10640bfc1850306 0x12b429941839566 0x150c3ea865b1112)) (q (w 0x19540088ab10caa 0x21e40c8086831f 0x27e20cac8e70c91 0xf141a84087810e) (w 0x293c02184ab0ee2 0x1324091835906ba 0x11b411187db02f6 0x132c2df84c68087))))) (q (q (q (q (w 0x7361c884a10252 0x1e920bfc17f031d 0x24fc51241d18272 0x2a043f941db9192) (w 0x1f8420f41e18c92 0x7b60bd896d034e 0xf5422f41e183c2 0x2a04255864908da)) (q (w 0xcd41ac83510fe6 0x76c00881e1133e 0x7865128255054e 0x374109c50d07dd) (w 0x85619c83351122 0x1462109c21309c1 0xb1410983df09ba 0x192422e899f043e))) (q (q (w 0x30410a82a700c2 0x148210cc25904aa 0x87c07f421d88d2 0xfa4081821d004e) (w 0x192410a821907c6 0xa9c06081e100c2 0x33a07fc25904aa 0xf7413680cf806e)) (q (w 0x23ec3b883ed07e2 0x22fc00a889108ba 0xa9c030864907f6 0xf7401b80d683c3) (w 0x5454683f104da 0x14dc2ef40378c92 0x78428780370dc2 0x22fc12c84e10206)))) (q (q (q (w 0x184324811d07f6 0xde07f8015054e 0xfc413687e3019d 0xce41f58771043e) (w 0x22fc1fd8649006e 0x5415381db00c2 0x7bc4e8403781fe 0x34444b83010a62)) (q (w 0x87c3f1814313b6 0x3c1f8801b04da 0x192400a81db0022 0x299454087608037) (w 0x6c3b8833f066a 0x3fc15380110c92 0x3fc00a81ed006e 0x25b40d3897a806f))) (q (q (w 0x474136802e819f 0x192400d83f10226 0xa9c00a81cb019e 0x96401b86750e06) (w 0xbe10f80008037 0x21f439040d18dca 0xd641d1835112ce 0x13144cf806b06a6)) (q (w 0x4242b485a501a2 0x19241f887e5030a 0x1c0c37282a703b6 0x188405782590cea) (w 0x195412a86a30036 0xbec42440d1806e 0xfa40888055112e 0x44262899f1656)))))))) (q (q (q (q (q (q (w 0x72c067405583b6 0xa042c4855300aa 0x34403087270546 0x6c31080a9015e) (w 0x195438186a30cea 0x95411f81db006e 0x1564026401b84b2 0x284595863d05de)) (q (w 0xde32a8621015e 0xa74108891d0d95 0x15f413e82010532 0xdc2b385690a9e) (w 0x1a8c310806b015e 0xde32a870f0e06 0x47c11f80ed1655 0xbfc082404d815e))) (q (q (w 0x18e406c805580ae 0x1df405081091196 0x1c0406685890aa6 0x5b400880af009a) (w 0x212026c11f08c6 0x180431880a180ae 0x1a9c1d283ab00ba 0x8440d782b70b3a)) (q (w 0x15f42d282010406 0x1a7c2b285690f8e 0xbfc58840cd8d42 0x260c085863101b2) (w 0x1a7c3508053019a 0x954008811f009a 0xb8a026c46302da 0x15c0f382ef1272)))) (q (q (q (w 0x444085405385fe 0x14c082810701b2 0x260c308405385fe 0x17e2029c0530232) (w 0x1dec30883a50142 0x18941be805d073e 0x80c10881af056e 0x1f1c2be85a50402)) (q (w 0x1ac02985650ad2 0x44026861f0c3a 0x76c05480230006 0x192401b801d04b2) (w 0x118c0b682a70302 0xdec00a84c506ba 0x63c11f82550036 0xc0454285308037))) (q (q (w 0xfa410e845c803b 0xe14008801d09ce 0x5ac00e850508d2 0xfa422e84630342) (w 0x4400d84e709c6 0x3ea00dc2a703b6 0x11743e1802388d2 0x1fca01bc4e707d2)) (q (w 0x38c536404d88d6 0x134069876080a7 0x118c22e81a102d6 0x139c01b833907d2) (w 0xb412d4037854e 0x13600d8037078e 0x2b3202bc21308b9 0x1fca02eca4101fa))))) (q (q (q (q (w 0x117c276864908da 0x232c32082048143 0x24a40528209098a 0xb9c0f281eb142a) (w 0x14c40e683410076 0x57c3f684b108fe 0xd44276823f0142 0x14c201dc01306d2)) (q (w 0x192416384b10616 0x117c1a8803b0356 0xa9c0ed801106d2 0x265404887650026) (w 0x13b401b801b005a 0x209a01dc04d09c2 0x19240c5834102ba 0x28423683d48143))) (q (q (w 0x22ec1a884ab0a62 0x44276803b0fe6 0x4c27082a703b6 0xb44ca800b000a) (w 0xee01b801b009a 0xc24031841902fd 0x12bc3bb40a1904e 0x2960c5845901f6)) (q (w 0x15c052802308bd 0x18445f864906a2 0x1404b803b112e 0x1340168013132a) (w 0x76c153801b006e 0x340e281888037 0x2b34376810a8047 0x39400f8504806f)))) (q (q (q (w 0x200fc25710e6 0x34004803b82a2 0x29740e680770946 0x47c1e8404d81f6) (w 0x168430a817300d6 0x198c33a85b70cde 0xf1c12c84e680af 0x15c0268a2480c3)) (q (w 0x74c0d7801f00c2 0x3400d81db12e2 0x29740e680770946 0x7e07d84c5002a) (w 0x1363ca803b0a09 0x34007803b1449 0x29740e680770946 0x132007c01f01f6))) (q (q (w 0x3c04381db0026 0x73403b84a3001a 0x3e01680fb14ba 0x7e37285390dfd) (w 0x83a01dc04101dd 0x3ea020c8110386 0x3ac35b404d80a2 0x1de32a87030e42)) (q (w 0x13428788470001 0x209c01787950a0a 0x6340c880090042 0x57c016801b03b6) (w 0x232c02084c4814b 0x1d9401d40cd80c6 0x1ef40f282088077 0x3340c180150582)))))) (q (w 0xc8a067c22f045a 0xb0410d820903ca 0x33c07d40d1802a 0x4c052800f0002) (w 0x76c01687950a0a 0x19f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,192),(3,1026919682631073927),(6,129204697268392),(7,1135040712532574388),(8,1990877),(9,133603750527158),(10,1425561),(11,564557182022306435738145906703),(13,133606166773940),(14,1139531664554606765),(15,2064579),(17,71032878224387470448255144),(18,16241279073),(19,8560329705972183711912),(21,1139547609688113333),(22,183),(23,106665178685613),(24,55616823422429918951276689),(25,2031811),(26,846779546229506194),(27,10552375365456609140750),(29,1094498966748487823),(31,16980091067),(32,8633913992245639692430),(33,601711705507443278376089280681),(35,14832722058),(36,914334090999971996),(37,8707921672960638042284),(38,1135034661191655566),(39,16912195614),(40,1085495065290580110),(41,104576031409769848825667615),(42,66497819940297229514997905),(43,569507429804535191909641347114),(46,47150320839994852866514958),(48,133605830910099),(51,76473745663680669208248497),(52,1121528812863496361),(55,1040428282691068039),(56,1085473625216319521),(58,59848248285541806252294279),(59,8633913975198041374752),(62,8929070911222122463402),(63,2353044271366085089298874074783786),(67,1058470169796796585),(68,1121515068766822581),(71,134156727820466),(73,76171514199764861837574320),(74,103366643605651),(77,41874454781676229488442421604081983502),(79,16107651130),(80,5111768929708595383599162805559448),(81,1135006073687965793),(82,9298253512115959996583),(83,1121529364297031849),(85,1080963428250927248),(88,10470162465),(89,134702322532448),(90,1117021362932006955),(91,1094493469995638931),(93,1974350),(94,16644177936),(95,3529515648332832312029105006829590),(99,102258474082319),(100,139100771778736),(102,8633913991145658122255),(103,76171292771257243296702620),(104,1121502421698527385),(106,136355146186849),(110,16376553667),(111,100953829351488370453856270),(115,138551418560687),(116,130304208887976),(120,869298093920854161),(121,8855473083357954695207),(123,24181431311140196295327761),(125,2064624),(126,1292566082363932698),(129,1139547611231699154),(135,1364607731268501518),(138,10552375365456609140758),(139,1085463728604979342),(140,85772108308513),(144,31131869222130632009891854),(145,9298244509318174343337),(146,7084207325725359611937),(147,76473450479740094089068732),(148,129758144512209),(149,32340979549720044529565710),(150,75264524556531677361873069),(151,1085489020795371696),(152,1139513522008703133),(153,1121528811319795872),(154,8412584591307429953678),(155,76473745663674068514472104),(163,72844311567401956903420048),(166,873790146729820294),(167,9335115465721481019580),(168,1121528811387101353),(169,76473708765659781815255213),(170,70728875746898563090047008),(171,9335137998015349399721),(172,873791246241448070),(173,594269858843580798572375916678),(178,9335151504415446753448),(180,32644945066118975328665614),(186,133604757184693),(187,16980418674),(188,1121529912375287977),(190,9334921798841533825192),(191,623995230677287229070391345166),(194,85772107784223),(195,1139547611231625394),(196,8486322025807343861928),(197,819750800968704134),(199,1990686),(200,1035927981128999046),(202,9335079442970366541992),(203,163354646046384696539016463816118745096239),(207,1080962878159519856),(214,139102986313901),(216,106114214731921),(219,11677728792),(221,2170465435547780508135207559380998),(223,69519950035413760782499974),(230,8892389114799929794740),(231,1062978716488294539),(232,869290946961055897),(234,1116994970222583835),(235,1053937981860438154),(236,1053944578930204810),(237,16309305557),(238,75264044855604722401665196),(239,129206643695786),(241,4746321559248047903303009514504206),(253,8597218666330316988586),(254,869297543762387097),(258,70729023338844656528252942),(259,626472924439766858985140256938),(267,1966110),(276,626472924439766858985140256943),(279,9187564032778806075537),(282,1121529913448865973),(301,837769598330101906),(302,1089973376620331187),(303,1089971177462849682),(305,5132066197314535751308738464964778),(312,1089987120515678387),(319,139104932995265),(323,9335174029561348718773),(325,1139540460647653546),(327,623997044324478254521815269548),(331,16926990787607296603275286),(333,72846340947968885301575825),(335,8892199941622327533721),(336,8412584595705812050080),(340,9187564022332639903798),(344,16644522042),(349,12685107373),(353,1026919682966642856),(356,1116998273120780440),(359,14508844018487257410486286),(373,1139543212648112304),(375,10201727009),(377,14508844018487257410486289),(391,9335169526511208628397),(394,14832705692),(395,15704260683),(396,109417084915129649931599914),(409,199027308986435),(411,2031694),(419,138554572750906),(423,1121528813870252205),(429,1139543212648169641),(431,126457260597382),(432,51684530623402246461054990),(433,891425031574052344718489354278),(434,264946977058585738679398121486),(437,12322780866295170981919),(439,16912957498),(444,2064462),(448,1139547607875928122),(451,13691871370),(470,79172421288017),(477,14295900304),(481,869290946692645017),(485,1022423230030520473),(514,9335079443521531822237),(524,16912711773),(536,136351522848936),(538,15705358563),(539,16242229475),(540,16242262243),(541,96768767647783),(554,9334921798841399476370),(573,1080992019110232232),(574,75264635322574957832405161),(586,9335174031210683580598),(589,86445058993828788485480470),(596,1058458625931321514),(601,1080994218401956012),(602,104580938887724695827374139),(603,66498041350774506225090708),(607,10552672619530864033806),(610,1425454),(629,13724936103172250435636),(637,127008761127081),(640,1117027414004367540),(642,1135043461982617780),(649,98967590600800),(654,4746653355894328173782950527434919),(656,16913399905),(676,10551969999160760197152),(677,9335174031210683621558),(678,15089887040847405711394),(679,3449143),(680,1135009369000501275),(681,3514655),(682,3547451),(684,106114483200145),(685,14499591230488700059682),(686,75264635336085756714516649),(693,136905573728409),(694,3547423),(695,16926990787607296603275289),(696,1966170),(698,846779546028261515),(701,16624574910307145563291670),(702,3481903),(704,3547439),(709,3547447),(715,8855491099955487432747),(719,9298212957725321977899),(720,80273610948638),(722,3481935),(723,3514703),(733,106114683740217),(738,3449191),(739,3481959),(746,108203104088588605979025455),(753,1085497268072218825),(757,9335151511563211866289),(760,9003105606937009922230),(762,27808651491856696322809878),(770,9334921798841869369497),(785,9187564022331163779168),(791,1878034033922162714),(800,4746470102682812153075382714884110),(804,1026919683100868776),(816,16643792986),(817,819735405792378934),(818,111834825621627466419028018),(821,132505983885488),(822,8633923006042299809964),(823,80273610948686),(824,10552375305533225426966),(826,80273610948704),(831,76473450479738993235148974),(832,133605831123122),(834,24181431311140196295327758),(840,2031706),(842,16926990841650492131713038),(843,1139544312226742453),(846,68915892971990466314748043),(856,76169447916704787734986908),(884,9298244509318174482601),(886,837755296490446875),(891,76171477315273469722001586),(898,1103484724587069579),(927,9335174016363987919017),(939,2941231),(940,10551947470165694996502),(942,824256599686439062),(943,15839617219),(945,93698687838172068329078806),(947,11142297321521979711530),(954,8892375605098747134086),(957,12322861933837510909966),(960,139104596893867),(962,136904768422041),(963,1139547611231568050),(964,1139543212648317130),(968,3416379),(970,9003105606937009897652),(974,1139531664957218976),(976,16980418780),(977,16926990841650492131688462),(978,869290946961080477),(979,1139516820342284448),(980,7121285487298574753916),(984,16980418748),(987,1139516821147631770),(988,103366643826827),(990,1085473625686343855),(991,18136064262251954405949466),(992,18136064257745605194104854),(993,1139547611231699122),(995,3416411),(996,9298280537558256320614),(997,9298028305192797995054),(998,75264229480686291741327529),(1002,2031646),(1004,73148720008360224932446382),(1006,16644489270),(1007,1053939631262097546),(1011,16644882534),(1013,14508844000472858901004302),(1017,2031856),(1020,9335137998011658223760),(1021,132505715417264),(1022,1121502421899878560),(1023,129206173802669),(1025,3449203),(1026,103366643761203),(1028,73146948904731627220058258),(1029,16624574905800796888285198),(1030,2028404384168011861222355525255174),(1037,1139543212648317098),(1039,1139544862318485724),(1040,3481963),(1041,1139516821147631786),(1043,103915594293390),(1045,11585073225236054728730),(1046,3416427),(1050,1139544860908855483),(1055,9298280542513911234761),(1059,869298094524981421),(1060,74960522106096258303393944),(1061,1094477526070509718),(1062,136905573728361),(1063,869297544030929050),(1067,136905573867689),(1068,136905573990569),(1069,1094498968359362743),(1070,869295894897729693),(1073,1085497268139204777),(1074,1121528813870252208),(1075,869298094524833945),(1078,72846340898429289400500397),(1079,134702725243050),(1089,1121523315976634537),(1091,1121530463808970968),(1092,1139547611231781084),(1093,129758143275051),(1095,972892979441352839),(1097,8633913992795529773222),(1098,12765561280205473407007),(1104,1139540462862344379),(1108,10551803352778528759833),(1110,1085473625619144864),(1111,1085496718383251629),(1113,9335169527061703000269),(1115,1139540462862213293),(1116,1139516820409286813),(1117,132506655146185),(1120,132506990485703),(1121,132506990485680),(1125,9664061455),(1126,1139544311555596466),(1130,1139516821147566234),(1131,1139543212648243401),(1132,1396214294534086678),(1135,70729097265498520244568235),(1139,139102986346675),(1144,1121521666105114818),(1145,9187505488733100589209),(1148,76473302905787504613982402),(1149,1121523865061171353),(1152,8929070911221921120426),(1156,8633945489401927565418),(1157,68915671633582329186009230),(1159,4462655056206179551408873255616652),(1160,16175112400),(1161,10551785325735635533849),(1163,1121529911972421813),(1166,869297544769175725),(1168,128104850071694),(1171,9335169500120178032760),(1172,8892357580805304238225),(1175,1085496716772614289),(1177,7121271971550816567440),(1181,2974031),(1182,623997044324487282064853745838),(1185,851282596369686674),(1186,1085497268072095913),(1189,15772459210),(1191,1139543212648317132),(1192,1139547609419415733),(1200,869298093920878737),(1203,7181434955),(1207,1094478076094881962),(1209,27808651527885493341773846),(1212,1121529913046163637),(1220,1896072624640639014),(1221,1103514961828012178),(1225,708176661185256392867623198746),(1226,8966135548799832473746),(1232,2312449740690628133878933320425490),(1233,1053944573828915243),(1237,11437499272096421175334),(1238,1085473625619234989),(1239,264946977058585753522872246294),(1244,1035927976296177703),(1254,8412526042313250930856),(1257,133055739748507),(1262,102816753819818),(1263,101716571013289),(1267,1139543212648366256),(1268,12322906976431257542726),(1274,869297544769216672),(1277,96768768532615),(1286,1053944579802652841),(1287,1139516821147680944),(1288,1121528814205984944),(1291,1121523315976298665),(1295,133605830836371),(1298,2064632),(1299,1139544862318485692),(1301,9298212923638247186507),(1305,8486475166888049688710),(1308,76171514199766510232502441),(1312,85765866643483),(1314,9187564045974489211056),(1315,13208386729564038815782),(1318,1134986279256858705),(1319,8744810635517526139046),(1322,96768768458791),(1323,14027415690),(1327,16175112368),(1331,1121530463808970936),(1335,13355924648408021327914),(1336,85772310077578),(1338,7121294495596602917008),(1339,995384038738034832),(1342,9335137998014611202235),(1344,1139543211641364653),(1347,124806650757288),(1351,869298094524981417),(1352,1121502422705234089),(1360,1139547609755197624),(1369,2064414),(1371,1121530463204679849),(1372,11437499272096421175318),(1375,1139513522210095258),(1377,1026919682631098536),(1387,13208337187768711438383),(1390,1121529912375124149),(1391,1085473625216540847),(1396,1139547611231649980),(1397,9335137971074227364009),(1404,1139543212648169648),(1412,86441553765684210439553055),(1415,8633923006042031358099),(1418,14206428078128464511811598),(1422,1121528813870096557),(1424,869297544769151130),(1429,10551893420373096783894),(1432,76472970648195005167239307),(1435,70126220951324129169359015),(1436,9335169524304802873450),(1447,8412557569709464420508),(1448,10470252679),(1450,1103507265045233832),(1456,1121528810715816089),(1459,1085494517749383337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c643a3855106c9 0x1dc29c80bb0cbe 0x4c07d812d074a 0x1564177800f019a) (w 0x1e5428280d1019e 0x33605281db005a 0x18ac2a881730add 0xa6429c87410d5a)) (q (w 0x8b41d2832300ee 0x13c17780fb025a 0xc24009801b019a 0x3440678559001e) (w 0x76c01687950a0a 0x14487404f814a 0x8240df803b03ce 0x13c26280410436))) (q (q (w 0x4406885590612 0x2940af800f0036 0x76c01687950a0a 0x2c039403b819e) (w 0x24450f4041800a 0xec000404f8152 0x51402a81408077 0x2411780fa80ab)) (q (w 0x13140828057027e 0x7040f381c70596 0x213c17b8b21035e 0xb400d801100aa) (w 0x13c01d806102be 0xbdc150404f83b6 0x13c0008167109e 0x22b407d404f8076)))) (q (q (q (w 0x1c6202ac03b0002 0x14e418b40579456 0x15e07d80bb00ae 0x372039c0170d09) (w 0xe9409684cd0a1e 0x26b402b8ab300e6 0x3ec05d8a25045a 0x15408881670002)) (q (w 0x3c0ed804f01b2 0x2007c03b014a 0x540e081890436 0x6c0af803b001e) (w 0x14e43a3400f805a 0x3ec0a88a248077 0x14e437f804f8002 0x1ce29c86ac80ab))) (q (q (w 0x15600780550145 0x154372804f0a25 0x54177400f801e 0x6c4088899280ab) (w 0x244a052c0150786 0x15b40528629023e 0x1afc07180530b6a 0x43ea853f0fba)) (q (w 0x16944d089e880a7 0x15a4213840f0822 0x47c0578759135e 0x6c4020820a814b) (w 0x1cd40528629002a 0x14fc3ee82330d7e 0x22c00087d50fce 0x7ec14d80408117))))) (q (q (q (q (w 0x22a052c2230416 0xef44ca800b03b2 0x14e19b84d100a6 0x22e00581d90149) (w 0x14e330805301a9 0xb5c26481af03f5 0x43de82e70a4a 0xef420585b50aaa)) (q (w 0x2834111808b132a 0x43c10140138026 0x26e40dc806b015e 0x4c00a84c50c42) (w 0x1a8c35b80e306fa 0x195438787030e42 0x5dc0ed843100a6 0x3c3ca84ed09a2))) (q (q (w 0x12b445b40138036 0x1e542768013061e 0xb4007801b0022 0x14e1ef873e8027) (w 0x2ba444481f30c91 0x13b43f9408b8f86 0x3c009802d0f2a 0x2960e6894e8027)) (q (w 0x13440bb80130fe6 0x14c04540cd801e 0x4c0668103092a 0x134400781770022) (w 0x22c1ef88588027 0x5dc00884ed0206 0x2029c4d1001e 0x3c0098011106a)))) (q (q (q (w 0x40fe84548117 0x13740098061001e 0x115400040cd8116 0x33e0098061001e) (w 0x8840cd81a500e9 0x1c3c0f1870280eb 0xdf459c40d38caa 0x2ec29f86850e2e)) (q (w 0x34c3ea80d58972 0x13344f383a501a7 0x6a401480630fe6 0x1d4191819d0356) (w 0x442481110276 0xb843dc80d902b2 0x33406783030a62 0x4c030800f0022))) (q (q (w 0xfa41f5833900a6 0x212a014c08b09ba 0x22c26e80290eba 0xeda014c01307d6) (w 0x1334255892906ce 0x5203ac3350992 0x228416d82c913be 0x14c3f9408b8a62)) (q (w 0x5dc0ed8075019b 0x1a5203ac00f09a2 0x1c0c3518621002e 0x36406940cf8532) (w 0xe9449482e31196 0x33405284cd03ae 0xb2426288490222 0x76c00480b913f6)))))) (q (q (q (q (q (w 0x4c42d84d102ee 0x1384007852500a6 0x1e8a004c07507de 0x198c3028017024a) (w 0x30433a85a10cde 0x134400781770012 0x216c273823f00c2 0xfbc05682990026)) (q (w 0x54060400980ea 0xfbc00480030aea 0x6ac045852500ea 0x3c00881a3033a) (w 0x139c0af805300c2 0x4c014885b09c2 0xc064800e8007 0x8cc3f940038026))) (q (q (w 0xc02980098002 0x4c01f800e8007 0x57c3d48a8e802f 0x5c28f80010053) (w 0x1fea01fc013001e 0x10041a284b30446 0x4c0ed8087007e 0x14c4001815f00a6)) (q (w 0x5e008800f002e 0x5420087fb0fe5 0xc02981db002e 0x10c2001c0530012) (w 0x1c0ad40099502 0x2cc400e88230672 0x1922003c2c309ce 0x1e0048007035a)))) (q (q (q (w 0x1924165891d0001 0x74218400984aa 0x1e00a80070012 0x19245618131169d) (w 0x14c40f781888013 0x7418081c104aa 0x14c00180070012 0x3c0bb801300c2)) (q (w 0xe00884d10036 0x1e0548145020d 0x1c8c30483ad01ed 0x2892004c6550e06) (w 0xc00884db02ca 0x2a1c19d802e801f 0x24bc00340138006 0xe3423d83930092))) (q (q (w 0x23c41f983f70952 0x1e16285190a2e 0x132c249803d14ad 0x3ec11684a303ee) (w 0x111419d8433000e 0x59412a8259150e 0x4c00a800f05c6 0x1e008800309b6)) (q (w 0xfcc162822d10d9 0x3ec4438a6708d2 0x4c00a8007086a 0x954543833b001e) (w 0x4400184db02ca 0x3ec5088a24800f 0x7240f482c3086a 0x5945438445000e))))) (q (q (q (q (w 0xaec008800309b6 0xb7a003c003150e 0x2a1c00381c90576 0x1444047400f8006) (w 0xb0c50880fa8027 0x417b82df03d2 0x2a1c003801d088a 0xc00784350022)) (q (w 0x2a1c003801d144a 0x12d2003c0030022 0x1f1c41683190a86 0xd1c05681150aca) (w 0x6bc02883c707de 0x1bc22b845b029a 0x4fc09a820b0d3a 0xc9c03182cb0026))) (q (q (w 0x2840c7817f108e 0xb4222842b0676 0x10d4543821b000e 0x146a007c4190006) (w 0xfec06882c108ae 0xf7c1fa86f68027 0x4e0098a24802f 0xc21a8a87001e)) (q (w 0x154407b860e801f 0x2ec02b8539149a 0xc240788ab301f6 0xc5438007001e) (w 0x6e2198022801f 0x1dc16583a5069d 0x3c40e8885d0012 0x1adc071802d0612)))) (q (q (q (w 0x1c844b386550e1e 0x106400981548013 0x10d400786b70012 0xc543821b0036) (w 0x29ba004c007005a 0x15240dc8565105a 0x1c3c38186b70e42 0x6e45378378801f)) (q (w 0x187405786708027 0x2aca011c6510d3e 0x17642b680231612 0x1b02009c02d0026) (w 0x4c01d40238a72 0x1c62009c00f0046 0x3c00980238a72 0x8c387400f8856))) (q (q (w 0x8e4c485668027 0x1d0435684bf02e6 0x26e40118548805f 0xbc29c871f0d6e) (w 0x128c11684c908ca 0x2acc016806b01f6 0x1314007843306f2 0x2a1c2158009002a)) (q (w 0x152004c0070006 0x8e08885590f4a 0x1b422d80b70299 0x209c0c482090042) (w 0xcec1608015002e 0x79400386b1005a 0x8c058822b064e 0xc54380090222))))))) (q (q (q (q (q (q (w 0x860c2818e802f 0x2a1c0048023002e 0xb0451240098006 0x44401186b10042) (w 0x5e0038003150e 0x159452082e70c5d 0x5fc102813d12c2 0x10640318041006e)) (q (w 0x4d422b804c8043 0x86c00d84350042 0xc11f8a87088a 0x24016800704b6) (w 0x128c07d401b802e 0x1e4416c81af0926 0xdc04d856506ee 0xde2010ca410832))) (q (q (w 0x86010802380d6 0x1a6430b80c70d29 0xd1401c40218042 0x1ffc52b8387010a) (w 0x2c002832303e2 0xa64358813f0456 0x131403c800f0042 0xc543801b002a)) (q (w 0x96c0058005047e 0x5c01680070012 0x124c007401b831e 0x1641058387098a) (w 0x4e419081e703ea 0x40408284b70082 0x5c00d83090ab2 0x96c00580990122)))) (q (q (q (w 0xc54380110012 0xfba003c02d000e 0xb2c0658359018a 0x13cc21a832306a2) (w 0x129c25881ef09b2 0x1e74298852f15d2 0x4401680070616 0xc54384450676)) (q (w 0x2649d839e800f 0x1c000400f890a 0x5e1f98178800f 0x222400b885711f1) (w 0x111419d801109da 0x19b200bc0070006 0x6e41a82fb09b6 0x1ac29f81d501a9))) (q (q (w 0x22e408c4021898a 0x8619b80210222 0x843908967001d 0xcdc262849900d6) (w 0x541d2801b0faa 0x48c4a2804316ce 0x11142158011086a 0x1c0a8823302be)) (q (w 0x3e00080030676 0xd6c175830d024d 0x13c003401b8466 0x24ca010c0030676) (w 0x6c27981ab1252 0x841ad881f13ce 0xc222833b0022 0x3c00080070466))))) (q (q (q (q (w 0x1f5402e82b08037 0x24840d780630043 0x4453e89e70ff2 0x6c4058833b02a2) (w 0xc00780150796 0x6c15e832305ce 0x13c00080070466 0x3e00380030676)) (q (w 0x2ada00bc0170fe6 0x10d43f9847109da 0x40038003002e 0xcec003804f001e) (w 0xc1c00040038006 0x4451284f50a5e 0x61c01540078006 0x3e001801111ce))) (q (q (w 0x13941ef8add0001 0x5e003800309e2 0x2b7c23489b90989 0x159c2a780fb050a) (w 0x419281110eb2 0x15ac28b8621015e 0x9a413586b70d46 0x5c11f8251049e)) (q (w 0x1c3c00384f1001e 0x1f2a003c0030caa 0x1384191842b15ae 0xf7c23287c902ea) (w 0x3c56e82350d5a 0x1c2a185390006 0x1d4c493852e802f 0xae42e580168037)))) (q (q (q (w 0x1c405787590ada 0x1484356862b0d82 0x584008801b001e 0x1c29f85390006) (w 0x13c427a8752802f 0x2acc00b87188057 0x2b741ef83fb122e 0x14fc015801b001e)) (q (w 0xc0b080110a72 0xe0168001000e 0xd2003c8f311f5 0x114023400f812a) (w 0x6e52086ec802f 0x1e4455c85bb1055 0xae2b3854f0aca 0x2192017c2b913e9))) (q (q (w 0x146201aca11072e 0xbd44b740378be2 0xf62f684ea8077 0xfe30580650cb5) (w 0x429f85391211 0x10e29c863c8083 0x121a022c0af0eb1 0xbca023c1490296)) (q (w 0x943924049815e 0x83408b8146804b 0x13e1758126809b 0x230c028c14f0995) (w 0x57c0d0889280a7 0x13e0278af880ab 0x15e0d3819b08c1 0x15544d5843b05a5)))))) (q (q (q (q (q (w 0x189a02cc2470b16 0x14fc2a1862904fe 0x1884030c5390c56 0x10e427d82ca80db) (w 0x1de067865480eb 0x150c4dc80bf0ca9 0x3cc4054079898a 0x131403c803f0d52)) (q (w 0x1aa42a186a280f3 0x1f40558a0e810f 0x22e17d802d1202 0x159c0d7854f0ec5) (w 0x23e0b9810d162a 0x1f5204cc2970fa9 0x150c4d1409b8216 0x131405a827f0b2e))) (q (q (w 0x1c842a180408143 0x1adc29c859e8083 0x6e40fc80010142 0x90c0dd40a18082) (w 0xa040b781710492 0x28c28940a58506 0x9fc099802f0147 0x5f2017c001115a)) (q (w 0xc9419389dd0346 0x22b40178a2505f6 0x19c480402f8002 0x1fcc17d8287064e) (w 0xb4050802f01f6 0x2402017c1af0002 0x1fcc17d82870006 0x2a6000802d01f6)))) (q (q (q (w 0xb7a055c0a1035e 0x6bc34a823f14ea 0x19403d80010142 0x2b6061802f0222) (w 0x283c1198a770329 0x1cdc512882311aa 0x30c03d802f035e 0x28414c89ad0546)) (q (w 0x2d605680010156 0x2de38f85390e81 0x5cc05b886f14cd 0x84411987eb0146) (w 0x9fc09f82f90646 0x2b414c89ad016a 0x2ac0178111035e 0x19403d80010142))) (q (q (w 0x14e4371407b8186 0x2b6000827f0dfa 0xcb4197836b0db9 0x1c6a05ac5690b4a) (w 0x28a05cc7390a72 0x156a01dc03b16c2 0x6da05fc5cd04ca 0x2fc1b140c183f2)) (q (w 0x175421682850332 0x29449e874102e6 0x7e401680250872 0x12e402081b30292) (w 0x2ac13f80b90a0e 0x26b401d80a58002 0x30429c80610582 0x405581af04fe))))) (q (q (q (q (w 0x1f9a01dc5c50a9e 0xa2c21c84c3004e 0x283c119817d0006 0x8fc3d18299135a) (w 0x289417d8823011e 0x159c05a807b0076 0x7e40168065021a 0x2ac0178111035e)) (q (w 0x2f201dc0010142 0xa0414c8a0f046e 0x36408485670a9e 0x208c46a827f047e) (w 0x245a030c1110002 0x24f4051843909b2 0x289401686e914ce 0x182203dc001135a))) (q (q (w 0x29411b80b58a72 0x417a89790646 0x17142a780ab015a 0x28c1198a38814b) (w 0x26b403d8435014a 0x18451281f90002 0xbc05580a10076 0x2014140407b835e)) (q (w 0x153c03d8299063a 0xbc0d780a10002 0x29605a860e80f7 0xde2056c2f50145) (w 0x44403d85671656 0x2ac050803b00c2 0xaa201dc1af005e 0xb435187dd0a72)))) (q (q (q (w 0x5431540618002 0x1ec29c81b680f7 0x3d400a813e80f7 0x283c1198237032a) (w 0x1ec446a8823135a 0x1f205ac00105f6 0x1ec17d80b50006 0x2ac030803b015e)) (q (w 0xb40fc81af005e 0x1f54017c0a10002 0xec13f8ab28077 0xbe01780010156) (w 0xee00082f70159 0x1752030c06d0001 0x1a8a036c7670eae 0x1b2039c02d00e6))) (q (q (w 0xc012407d909a 0x2dc039807d0143 0x28c15c826f14ce 0x8b41198211144a) (w 0x5403040ab8002 0x7e43ea80af015b 0x4016827f0fba 0x9c261852c816b)) (q (w 0x2aa05cc0030872 0x2d60178041016a 0x10c4137802d0171 0x4119822d04fe) (w 0x2d42bd81730fce 0x104055827f0fba 0x8fc01781f9005a 0x2d52055c0010422)))))))) (q (q (q (q (q (q (q (w 0x2ac07d40b58896 0x262c00587de8173 0xb42f582871202 0xa1c12e400b80ce) (w 0xb43f980670016 0x2e05c80ab03f2 0x1461a284ab00a1 0x9740a98b0f04bd)) (q (w 0x9fc0018269005a 0x2c000832303f2 0x196c05780788157 0x1dc18a85430276) (w 0x143c1f7802706be 0x1e040c588a10a22 0x5f4002809501d2 0x97c13887b1040e))) (q (q (w 0x184001843904ba 0x1fcc04382bf0582 0xbc0fc802d0156 0x9a41938111047e) (w 0x1de00580010646 0x2acc03980230d29 0xa6451282c100c2 0x419383230222)) (q (w 0x2e03b800b047e 0x9fc3ea806b0175 0x8c55940778002 0x190203bc0770047) (w 0x1e611f800b05ce 0x61405882bd0061 0x24415880790222 0x250c21887d5012e)))) (q (q (q (w 0xbec186830b04fe 0x2c1358001005a 0x2c7405b403180ee 0xb44095831302e6) (w 0x1e60398a2505ce 0x2dc09080af00f5 0x7e4000803b0dd2 0x1cc005823f005e)) (q (w 0x2dc37480a28123 0x4ac03c81730612 0x1cc559809106de 0x8fc00080770062) (w 0x104005826b05ce 0x10d423e8a868063 0x97404e84ed0206 0x3ec17d830b1286))) (q (q (w 0x9ac000802d0fe6 0x2e005803100ef 0x1faa018c0430c8d 0x10e03082ef015e) (w 0xb449e80030871 0x61408f862280f3 0x40118b150222 0x289403c80b702e6)) (q (w 0x18405781f9005e 0x22a2011cab300e6 0xdbc01880db01fa 0x1cc00082f5060a) (w 0x30c03d403185ce 0x14ba011c1f90046 0x10c41a8830709fa 0x413f84ad0956))))) (q (q (q (q (w 0xc1c21840798f42 0x14a03dc0010616 0x9fc11980918066 0x1ac3ea40978002) (w 0x5cc123812b013b 0x1f9c050802d0fba 0xbec15882e7128a 0x9fc05d8041012e)) (q (w 0x1a4204bc0010046 0x2c60b480ab86fa 0x10405d802f013a 0x1f740b980970932) (w 0x4016802304fe 0x2ac00484888173 0x2ec017809d0013 0xe9404b84990082))) (q (q (w 0x9fc05c87e716ce 0x25e00082330046 0x2ec01783a50011 0x8c000827f0082) (w 0x1f9c0b980b08013 0x1f7402080bb005e 0x8c000827f005a 0x121c21588ba8157)) (q (w 0x8440ff8579105a 0x104017846b099a 0x37a058c0ab0012 0x5a42eb816d0b4e) (w 0x10e4348837d0912 0x10405d802f09a2 0x2ac000802304fe 0x10c411680508157)))) (q (q (q (w 0xcc34088cd06a2 0x146000827f00f6 0x844265801100f1 0x121c2ec858103fe) (w 0x2ac01280510856 0xbc00480b11222 0x25c01980410016 0x26011800104fe)) (q (w 0xdf43bd80b30a59 0x8dc05e80410d22 0x9fc03d822d0862 0x15fc2d381f90002) (w 0x1264017821103fe 0x25c05d809d0012 0x14c011800104fe 0x1ec04e80090932))) (q (q (w 0x8c13f8033012e 0x208a004c0bb0002 0x150c31e401191be 0x150c28940238c86) (w 0x150c01f4051833e 0xfe10b80650c12 0x4115823100a1 0xa64274807c80a7)) (q (w 0xcbc25d819700fe 0x10fc416848b090e 0x1d9c216806d0af2 0x150c39e40658a0e) (w 0x2cdc22f406d8e3e 0x1f600485ea80f3 0xb3a03fc0e10ae1 0x85c01f8061015e)))))) (q (q (q (q (q (w 0x14c192811110ce 0xbc00084f90a1e 0x8c2f582110012 0x2c008809f00fe) (w 0x25e004800103f2 0x1f427c8053007d 0xb642c9857d03fe 0x1940368079012e)) (q (w 0xbc016809f048e 0x19c21c80250422 0x7e400580110012 0x2d4451940118002) (w 0x274c013800f062a 0x74288850f01ea 0xc3db87810872 0x415f802d1046))) (q (q (w 0x38c0158044801f 0x85c2b8801d815e 0x7400040278002 0xc0138024803b) (w 0x416080610222 0x144007809f0012 0xc9c19182bf0572 0x2c0fc80010022)) (q (w 0xb404380410012 0xb4043400f8012 0x157409b40118012 0x1b9201fc7c309da) (w 0x220a032c6f50a86 0x19942ea406787f6 0x184033806d085a 0x171c2a988031152)))) (q (q (q (w 0xb4c2c985950b22 0x9421c8217048e 0x8c0b182bf007e 0xbc020809f00a2) (w 0xc2c17380090016 0x3c18682fb060e 0x243f980110002 0x122004c00901f6)) (q (w 0xddc1b0400b8236 0xd42007c48f0922 0x9fc56e8089107e 0xbe15c80508023) (w 0x13bc19189ad0fb1 0x284426483510a1e 0x28c11684a31186 0x7e447880690022))) (q (q (w 0x413f801f0012 0x8b445740118896 0xae405140498002 0x2aca033c001057e) (w 0x240ef81af0016 0x131c3c2806100e6 0x2acc465804280f3 0x5cc03981f9002a)) (q (w 0x9fc0398469016e 0x8dc05280790002 0x28c13b83230422 0x1284000827f00ce) (w 0xc8a021c0090022 0x4b4287838d0ffe 0xd2c000822d0092 0x10c23b88628093))))) (q (q (q (q (w 0x2400884a10092 0x46000827f003e 0x9fc00880670a2d 0x1ac04740438002) (w 0x2acc03883790076 0x240fc80010096 0x134421b80a300e6 0x10c23b8a67016e)) (q (w 0x413f80670ad6 0x28400484a10022 0x413f801f11e2 0x2aca01dc043088e) (w 0x1cc2b58061015e 0x413f801100ce 0x9fc03385190076 0x10da008c0110002))) (q (q (w 0x132c094803b8006 0x4411684a31422 0xba008c0090002 0x142017c001057e) (w 0x10e4a8851b034e 0x129c252802f11e2 0x19407d80090892 0x10c07d40498022)) (q (w 0x225404f4043805e 0x124c04587c706ee 0xb3c08681af0aca 0x103402988cb05de) (w 0x7e4296853109f2 0x85c057800901f6 0x40168011010e 0x15a029c21100c2)))) (q (q (q (w 0x10c006843707c6 0xc2c18382fb0096 0x3ec000804900a6 0x5400885710012) (w 0x27a006c00303f2 0x6c0c2849b0056 0x2bc07d830d05f6 0xb40088087042e)) (q (w 0x81a00dc0610002 0x444013809f0392 0x6c1918327005e 0xc0308025001a) (w 0x21c00481f9002a 0x4407d8001005a 0x235c00a8400801b 0x14c451383d903f2))) (q (q (w 0x1fcc0ab807b093e 0x3451280010012 0x1f5400580ac8023 0x84401687dd03f2) (w 0x6bc0278237017a 0xf641a8838f0926 0x14c401987b1144e 0x127c000815700f6)) (q (w 0x240068a250fe6 0x7fc445839e8017 0x17a42f285810b4a 0x2742f183a50422) (w 0x1ec4027800b0176 0x240ab807b093e 0x343f98a250002 0xfbc07a8a70802b))))))) (q (q (q (q (q (q (w 0xac43db8705064a 0x13542698247077a 0x13a4298802d0fba 0x945138273016a) (w 0x13c11684310d2e 0x40ab807b0f62 0x127c00588c10022 0x343f98009144a)) (q (w 0x10ac0074011802a 0xe9405d809d0022 0x13c108800b0bc6 0x40ab807b0f62) (w 0x1fcc0048a25093e 0x1024348400b801a 0x15e43db87c701b2 0x8cc3b380b50096))) (q (q (w 0x289c2068211045a 0x7e43d88531009e 0x127c000802d0fba 0x206c0d7800b0fce) (w 0x28943f9878906ee 0x19fa007c009001a 0x7e4000800f05f6 0x3451287f30012)) (q (w 0x242004c00b0076 0x2426287f3044e 0xd9405d400b8002 0x1314113808500c6) (w 0x3602080010012 0x264006808314a9 0x1edc3dc80d900be 0x2bc03782b10072)))) (q (q (q (w 0x1f5409f8025003a 0x1f7420286910006 0x297c0278033005a 0x89c19381110532) (w 0x1843de8adf0956 0x42568431053e 0x10343f98009098a 0x17d4158400d8016)) (q (w 0x3d43ea8abf015e 0x1f74348831506fa 0x1041938111005a 0x2b7c1138a5f009e) (w 0x1314000829f00c2 0x2ec20687f30012 0x2c2568431001a 0x1ef4139852f0fe6))) (q (q (w 0x400584ad0862 0x363f98009098a 0x1314016851d149d 0x27ec447400f8012) (w 0x4113802d0322 0x26a008c009098a 0x15b4008804d00c6 0x4bc21684870bb2)) (q (w 0x9406c89d301ea 0x3c00187b7106a 0x343f38189035e 0x10c456f829f04e6) (w 0x4443de8033005a 0x297c0278041064e 0x242628001044e 0x1fcc00584ad0932))))) (q (q (q (q (w 0x9c43ba83ee8017 0x20243db8005012a 0x1ef4016812f14ee 0xc9c26680830006) (w 0x400484c5044e 0x14bc1dd8500800b 0x242c03a8083000a 0x6ac0ce8003099a)) (q (w 0x2c0b08aeb0052 0x1ef452f8327009e 0xb43f98033044e 0x147c0008009098a) (w 0x2a441438050800b 0x9fc00484c50436 0x27a005c001000a 0x1314268801d0452))) (q (q (w 0xb413f80870012 0x23643c3400d8002 0x25cc2b383bd0a9e 0x1034054809f008a) (w 0x942768ae90f02 0x21c03080af001a 0x9fc548802d00a2 0xc8c16082b90532)) (q (w 0x2c1938111000a 0x15c40008009098a 0x85c000800504fe 0x2e000800504fe) (w 0x14006c27f005d 0x2a44028400f8002 0x1413f8009098a 0x23c44a840118002)))) (q (q (q (w 0x13e429684a500ca 0x4002827f0022 0x16007800b0f62 0x3e4040838f00b5) (w 0x7dc0e784930a62 0x86c0e284a70416 0x131400580050f4e 0x85a002c0010012)) (q (w 0x145c490806300ba 0x27c3f98493035e 0xd34335838f139a 0xc1c186830b05ce) (w 0x149c00484c505f6 0x418e81110a52 0x2a843e6400b800a 0xb9c010400f8a2e))) (q (q (w 0x400282fb061a 0x273400780630222 0x2c4a583070616 0x14a43af8001063a) (w 0x142938009098a 0xe1a008c1af002e 0x13140028529039e 0x273200ac00b0012)) (q (w 0xc1c185894b001e 0x1314294875f0a4e 0x14000831d0012 0x279a005c0150016) (w 0xc2c21887f31242 0x13140008005060e 0x44005800f8012 0x82c00b84928017)))))) (q (q (q (q (q (w 0x1400484c50a52 0xc2c006400b8016 0x40058329000a 0x10c457587f2801b) (w 0x13140058329001a 0xbec183830b0012 0xeda005c001000a 0xc1758af91166)) (q (w 0x2be457583290106 0x273417d800f0fe6 0x1314185800b0f42 0x400283070012) (w 0xfec49088fa801b 0x22a4085806100c6 0x85c0008009098a 0x21c3fe81110aa6))) (q (q (w 0xc34011807f005a 0x9fc00282fb013e 0x152c131400f8002 0x20ac16b8025035e) (w 0x8c03f800f0b2a 0x9fc0ee8087013e 0x2c3d089cd001a 0xc3418582e7005a)) (q (w 0x400282fb060e 0x142005c009098a 0x2c006c2270442 0xc1c1858009098a) (w 0x1312005c001000a 0xc1c1858009001a 0x2032006c001000a 0x6f40da808d04ce)))) (q (q (q (w 0x135c26a843f0032 0x114c24380470666 0x171c4108803148e 0x1efc3e085930b22) (w 0x12640c982e71056 0x104216824702da 0x1324527817b0fce 0x417d87f300aa)) (q (w 0x24262800d0016 0x1912007c00500f6 0x291c285865d01b6 0x4002830d0b8e) (w 0x99c2a6803c8023 0x6d41e684430a12 0xb4c26b84d50292 0x147c00885930bca))) (q (q (w 0x46216800505ce 0x121426b84030d21 0x4402c85d90bd2 0xb9c123842d001e) (w 0x5b424c81930082 0x1324527817b0fce 0x417d87f300aa 0x24262800d0016)) (q (w 0x36050800500f6 0x85c454856b00c1 0x164440184d509d2 0x285c036842d048e) (w 0x16542a980410872 0x58c01f80251056 0x1314173800b00ee 0xbc18680230012))))) (q (q (q (q (w 0xc2c006827f00a2 0x1fc0008005060e 0xc34006827f0046 0x21a005c001000a) (w 0x401687dd04fe 0xbec1c0800b8016 0x2c1588001000a 0x16000800505f6)) (q (w 0x1407d400b944a 0x3e58e8188801b 0xa3a008c0051565 0x7ec0c4815f057e) (w 0x89c0058005005a 0x560008009098a 0xa0c14c80930645 0x2bc08685670a9e))) (q (q (w 0x11a401a800700c2 0x440058111002a 0x18c104816d14be 0x2426282270416) (w 0x1400f80730002 0x4cc0078066800f 0xb40038329064e 0x4113800b000a)) (q (w 0x1407d8009098a 0xc9c0f281dc800f 0x297c003800b0652 0x242628001044e) (w 0xac01b8024801f 0xdbc088802d0212 0x10d4264850f0382 0x71411381e91422)))) (q (q (q (w 0x1ef41608061015e 0x24262800703ca 0x3400780730002 0x4a007c0050016) (w 0x7041b7800f01c6 0x1c0028009098a 0x1a413b80a2801f 0x1403383230a32)) (q (w 0x131400682270016 0x2acc00780010012 0x29143de400d800a 0x131400081e503d2) (w 0x34003800b0012 0x28c0188ab2801f 0x341fd80a700c2 0xc8c00381af0006))) (q (w 0x14000800f00ce 0x39c00280fb0016 0x400484c5000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h64 h95 h107 h111 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u31 31) u55 55),(R Z2275 u112 112),Z3901⟩,⟨Z381,(R (R Z1364 u31 31) u59 59),Z2700,Z4012⟩,⟨Z720,Z1535,Z3015,(R (R Z4104 u103 103) u109 109)⟩,⟨Z953,Z1868,Z3543,Z953⟩⟩,⟨⟨(R u65 Z126 65),Z1213,(R (R Z2377 u109 109) u112 112),(R Z3931 u112 112)⟩,⟨Z472,Z1402,Z2782,(R Z4040 u109 109)⟩,⟨Z785,Z1649,(R u64 Z3188 64),(R Z4136 u112 112)⟩,⟨(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),Z3639,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R u34 (R u18 Z2560 18) 34),Z3956⟩,⟨(R Z559 u79 79),Z1439,Z2897,Z4064⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1731 98),(R u64 (R u63 Z3271 63) 64),Z4157⟩,⟨Z1051,Z2083,Z3774,Z1051⟩⟩,⟨⟨(R Z299 u66 66),Z1286,(R (R Z2645 u119 119) u123 123),Z3982⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R Z4084 u109 109)⟩,⟨(R u82 Z907 82),Z1799,Z3451,(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),(R u107 Z2200 107),Z3835,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1177 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),(R Z3909 u112 112)⟩,⟨Z405,Z1370,(R (R Z2724 u55 55) u61 61),Z4016⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R u64 Z3084 64),(R Z4110 u103 103)⟩,⟨Z963,Z1905,Z3578,Z963⟩⟩,⟨⟨Z139,Z1218,(R Z2457 u47 47),Z3938⟩,⟨(R Z509 u66 66),Z1424,Z2789,Z4046⟩,⟨Z791,(R (R Z1657 u95 95) u128 128),Z3223,(R Z4140 u112 112)⟩,⟨(R u82 Z1010 82),Z2019,Z3688,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u98 (R u82 Z2586 82) 98),(R Z3962 u79 79)⟩,⟨Z604,Z1443,(R (R Z2907 u119 119) u128 128),(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z3317,Z4162⟩,⟨Z1058,(R Z2115 u109 109),Z3791,Z1058⟩⟩,⟨⟨Z310,(R u82 Z1316 82),Z2678,Z3988⟩,⟨(R (R Z666 u79 79) u109 109),Z1501,Z2965,Z4089⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z3464,(R u82 Z914 82)⟩,⟨(R u82 Z1109 82),(R u111 (R u107 Z2207 107) 111),Z3841,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2331,Z3918⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z4027⟩,⟨Z777,Z1546,Z3113,(R Z4126 u109 109)⟩,⟨Z967,(R u98 Z1937 98),Z3593,Z967⟩⟩,⟨⟨Z184,Z1225,Z2513,Z3944⟩,⟨Z524,Z1428,Z2799,Z4052⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),Z4146⟩,⟨Z1025,Z2053,Z3738,Z1025⟩⟩,⟨⟨Z261,Z1268,(R (R Z2616 u55 55) u59 59),(R (R Z3969 u79 79) u103 103)⟩,⟨Z614,Z1447,Z2912,Z4073⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),Z3335,Z4166⟩,⟨Z1069,(R u98 Z2151 98),Z3803,Z1069⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1325 82),Z2682,(R Z3998 u109 109)⟩,⟨Z671,Z1510,Z2995,Z4094⟩,⟨Z934,(R u98 Z1840 98),Z3489,Z934⟩,⟨(R u82 Z1119 82),Z2223,Z3866,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,Z2345,Z3925⟩,⟨(R u65 Z449 65),Z1394,Z2753,Z4034⟩,⟨Z781,(R u64 Z1626 64),(R (R Z3120 u123 123) u128 128),(R Z4132 u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3604,(R u18 Z985 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1229,Z2539,(R Z3949 u103 103)⟩,⟨(R u107 Z547 107),Z1433,Z2859,Z4058⟩,⟨Z815,(R u98 (R u65 Z1694 65) 98),(R u64 (R u63 Z3267 63) 64),Z4151⟩,⟨Z1038,(R (R Z2061 u103 103) u112 112),Z3758,Z1038⟩⟩,⟨⟨Z293,Z1280,Z2630,(R Z3976 u79 79)⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2946,Z4077⟩,⟨(R u82 Z901 82),(R u107 Z1780 107),Z3357,(R u82 Z901 82)⟩,⟨Z1074,(R u98 Z2160 98),Z3809,Z1074⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u82 Z1334 82),Z2693,Z4006⟩,⟨Z712,Z1529,Z3004,Z4099⟩,⟨Z949,Z1854,Z3538,Z949⟩,⟨Z1129,(R u107 Z2258 107),Z3895,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u55 55),Z2294,Z3903⟩,⟨Z388,(R (R Z1366 u31 31) u59 59),Z2719,Z4013⟩,⟨Z721,Z1536,Z3016,(R (R Z4105 u103 103) u112 112)⟩,⟨Z960,Z1872,Z3574,Z960⟩⟩,⟨⟨(R u65 Z127 65),Z1215,(R (R Z2378 u109 109) u112 112),Z3934⟩,⟨Z486,Z1404,Z2783,(R Z4041 u112 112)⟩,⟨Z786,(R (R Z1654 u95 95) u128 128),Z3220,(R Z4137 u112 112)⟩,⟨(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),Z3641,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1239,(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z565,Z1440,Z2898,Z4065⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1732 98),(R u64 (R u63 Z3272 63) 64),Z4158⟩,⟨Z1052,(R Z2088 u43 43),Z3786,Z1052⟩⟩,⟨⟨Z300,Z1288,(R (R Z2646 u119 119) u123 123),Z3984⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R Z4085 u112 112)⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z3460,(R u82 Z909 82)⟩,⟨(R u82 Z1103 82),(R u111 (R u107 Z2201 107) 111),Z3837,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1179 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3914⟩,⟨Z406,Z1375,(R (R Z2726 u55 55) u61 61),Z4019⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,(R u64 Z3089 64),(R Z4112 u103 103)⟩,⟨Z964,(R u34 Z1911 34),Z3579,Z964⟩⟩,⟨⟨(R Z165 u2 2),Z1222,Z2488,Z3939⟩,⟨(R Z510 u66 66),Z1425,Z2793,Z4048⟩,⟨Z792,Z1659,(R (R Z3224 u125 125) u128 128),Z4142⟩,⟨(R u82 Z1011 82),Z2020,Z3697,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1262,(R u98 (R u82 Z2587 82) 98),(R Z3965 u79 79)⟩,⟨Z610,Z1444,(R (R Z2909 u119 119) u128 128),(R Z4070 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z3325,Z4163⟩,⟨Z1063,(R u34 Z2119 34),Z3792,Z1063⟩⟩,⟨⟨Z320,(R u82 Z1319 82),Z2679,Z3991⟩,⟨(R (R Z667 u79 79) u109 109),Z1503,Z2991,Z4090⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),Z3465,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1113 82),(R u111 (R u107 Z2209 107) 111),Z3848,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1188,Z2332,(R Z3919 u79 79)⟩,⟨(R u65 Z441 65),(R (R Z1390 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z4030⟩,⟨Z778,Z1551,Z3117,(R Z4127 u109 109)⟩,⟨Z970,(R u98 Z1938 98),Z3594,Z970⟩⟩,⟨⟨Z185,Z1226,Z2525,Z3945⟩,⟨Z529,Z1429,Z2802,(R Z4053 u103 103)⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),Z4148⟩,⟨Z1027,Z2056,Z3739,Z1027⟩⟩,⟨⟨(R Z272 u2 2),Z1273,(R (R Z2620 u55 55) u59 59),(R (R Z3971 u79 79) u109 109)⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4074⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z3337,Z4167⟩,⟨Z1070,(R u98 Z2154 98),Z3805,Z1070⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u82 Z1329 82),Z2683,(R Z3999 u112 112)⟩,⟨Z694,Z1526,Z2997,Z4095⟩,⟨Z935,(R u98 Z1841 98),Z3495,Z935⟩,⟨(R u82 Z1120 82),(R u107 Z2252 107),Z3868,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1210,Z2374,Z3927⟩,⟨(R u65 Z450 65),Z1397,Z2755,Z4035⟩,⟨Z782,Z1643,(R (R Z3122 u123 123) u128 128),(R Z4133 u112 112)⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3613,(R u82 Z997 82)⟩⟩,⟨⟨Z218,Z1230,Z2541,(R Z3951 u109 109)⟩,⟨(R u107 Z548 107),Z1436,(R u64 Z2870 64),Z4060⟩,⟨Z817,(R u98 (R u65 Z1695 65) 98),(R u64 (R u63 Z3268 63) 64),Z4152⟩,⟨Z1039,(R (R Z2062 u103 103) u112 112),Z3763,Z1039⟩⟩,⟨⟨(R Z295 u66 66),Z1282,Z2636,(R Z3977 u79 79)⟩,⟨Z621,Z1478,Z2947,Z4078⟩,⟨(R u82 Z902 82),(R u107 Z1781 107),Z3366,(R u82 Z902 82)⟩,⟨Z1076,(R u98 Z2161 98),Z3817,Z1076⟩⟩,⟨⟨Z353,Z1341,Z2696,Z4008⟩,⟨Z713,Z1530,Z3007,Z4100⟩,⟨Z950,Z1855,Z3539,Z950⟩,⟨Z1130,(R u107 Z2259 107),Z3896,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1156,(R (R Z2297 u47 47) u61 61),Z3905⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z4014⟩,⟨Z722,Z1538,Z3017,(R Z4107 u103 103)⟩,⟨Z961,(R (R Z1899 u103 103) u109 109),Z3575,Z961⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R (R Z2379 u109 109) u112 112),Z3935⟩,⟨Z497,Z1421,Z2787,Z4043⟩,⟨Z787,(R (R Z1655 u95 95) u128 128),Z3221,(R Z4138 u112 112)⟩,⟨(R u82 Z1008 82),Z2011,Z3684,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨Z597,Z1441,Z2901,Z4066⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1735 98),(R u64 (R u63 Z3273 63) 64),Z4160⟩,⟨Z1053,(R u107 Z2093 107),Z3787,Z1053⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2647,Z3986⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4086 u112 112)⟩,⟨(R u82 Z910 82),(R u34 Z1803 34),Z3462,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),(R u111 (R u107 Z2203 107) 111),Z3839,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1180 u95 95) u119 119),Z2329,Z3916⟩,⟨(R u1 Z421 1),Z1381,Z2733,Z4021⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,Z3111,(R Z4113 u103 103)⟩,⟨Z965,(R u98 Z1932 98),Z3589,Z965⟩⟩,⟨⟨Z172,Z1223,Z2499,(R Z3940 u79 79)⟩,⟨Z512,Z1426,Z2794,Z4049⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),Z4144⟩,⟨(R u82 Z1012 82),Z2021,Z3733,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1264,Z2594,(R Z3966 u79 79)⟩,⟨Z612,Z1445,(R (R Z2910 u119 119) u128 128),Z4071⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z3328,Z4164⟩,⟨Z1064,(R u34 Z2125 34),Z3794,Z1064⟩⟩,⟨⟨Z329,(R u82 Z1322 82),Z2680,Z3992⟩,⟨(R (R Z668 u79 79) u109 109),Z1506,Z2992,Z4092⟩,⟨Z917,(R u98 Z1837 98),Z3467,Z917⟩,⟨(R u82 Z1114 82),(R u111 (R u107 Z2214 107) 111),Z3849,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1190,Z2333,Z3921⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),(R Z2751 u125 125),Z4032⟩,⟨Z779,Z1606,(R (R Z3118 u123 123) u128 128),(R Z4129 u109 109)⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),Z3595,(R u18 Z973 18)⟩⟩,⟨⟨Z187,Z1227,Z2537,Z3946⟩,⟨Z541,Z1430,Z2804,(R Z4055 u109 109)⟩,⟨Z797,(R u98 (R u65 Z1689 65) 98),(R u64 (R u63 Z3265 63) 64),Z4149⟩,⟨Z1032,(R (R Z2058 u103 103) u112 112),Z3741,Z1032⟩⟩,⟨⟨Z275,Z1274,Z2623,(R (R Z3972 u79 79) u112 112)⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4075⟩,⟨(R u18 Z891 18),Z1752,Z3339,(R u18 Z891 18)⟩,⟨Z1071,(R u98 Z2157 98),Z3806,Z1071⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u82 Z1331 82),Z2690,(R Z4000 u112 112)⟩,⟨Z701,Z1527,Z2998,Z4096⟩,⟨Z937,Z1850,Z3496,Z937⟩,⟨(R u82 Z1121 82),(R u107 Z2253 107),Z3875,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1211,Z2375,(R Z3928 u103 103)⟩,⟨(R u65 Z452 65),Z1400,Z2779,Z4037⟩,⟨Z783,Z1644,(R Z3123 u128 128),(R Z4134 u112 112)⟩,⟨(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),Z3620,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1231,(R u34 (R u18 Z2551 18) 34),(R Z3952 u112 112)⟩,⟨(R u107 Z554 107),Z1437,(R u64 Z2874 64),Z4061⟩,⟨Z820,(R u34 (R Z1729 u2 2) 34),(R u64 (R u63 Z3269 63) 64),Z4154⟩,⟨Z1043,Z2064,Z3764,Z1043⟩⟩,⟨⟨(R Z296 u66 66),Z1283,(R (R Z2641 u119 119) u123 123),(R Z3979 u79 79)⟩,⟨Z622,Z1490,Z2948,(R Z4079 u103 103)⟩,⟨(R u82 Z903 82),(R u107 Z1792 107),Z3380,(R u82 Z903 82)⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3829,(R u18 Z1081 18)⟩⟩,⟨⟨Z377,(R Z1362 u31 31),Z2697,Z4009⟩,⟨Z718,Z1533,Z3010,Z4101⟩,⟨Z951,Z1866,Z3540,Z951⟩,⟨(R (R Z1151 u31 31) u55 55),Z2265,(R Z3897 u79 79),(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1176 u95 95),(R (R Z2299 u47 47) u61 61),(R Z3906 u103 103)⟩,⟨Z403,Z1369,(R (R Z2722 u55 55) u61 61),Z4015⟩,⟨Z723,Z1539,Z3071,(R Z4109 u103 103)⟩,⟨Z962,(R (R Z1900 u103 103) u109 109),Z3577,Z962⟩⟩,⟨⟨(R u65 Z130 65),Z1217,(R u64 Z2449 64),Z3936⟩,⟨Z498,Z1423,Z2788,Z4045⟩,⟨Z790,(R (R Z1656 u95 95) u128 128),Z3222,(R Z4139 u112 112)⟩,⟨(R u82 Z1009 82),Z2016,Z3686,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u98 (R u82 Z2583 82) 98),Z3960⟩,⟨Z598,Z1442,(R (R Z2906 u119 119) u128 128),(R Z4067 u103 103)⟩,⟨(R Z829 u112 112),(R u98 Z1736 98),(R u64 (R u63 Z3274 63) 64),Z4161⟩,⟨Z1057,(R u107 Z2106 107),Z3789,Z1057⟩⟩,⟨⟨Z309,(R u18 Z1303 18),Z2673,Z3987⟩,⟨Z652,Z1500,(R (R Z2964 u123 123) u125 125),Z4088⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z3463,(R u82 Z912 82)⟩,⟨(R u82 Z1108 82),(R u107 Z2205 107),Z3840,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1181 u95 95) u119 119),Z2330,Z3917⟩,⟨(R u1 Z426 1),(R Z1388 u95 95),(R (R Z2747 u119 119) u125 125),(R Z4025 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,Z3112,(R (R Z4124 u109 109) u112 112)⟩,⟨Z966,(R u98 Z1936 98),Z3591,Z966⟩⟩,⟨⟨Z177,Z1224,Z2511,Z3942⟩,⟨Z518,Z1427,Z2795,Z4050⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),Z4145⟩,⟨Z1023,Z2031,Z3735,Z1023⟩⟩,⟨⟨Z249,Z1265,Z2610,(R Z3968 u79 79)⟩,⟨Z613,Z1446,(R Z2911 u128 128),Z4072⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z3333,Z4165⟩,⟨Z1065,(R u98 Z2148 98),Z3799,Z1065⟩⟩,⟨⟨Z332,(R u82 Z1323 82),Z2681,(R Z3994 u103 103)⟩,⟨(R (R Z670 u79 79) u109 109),Z1508,Z2994,Z4093⟩,⟨Z922,(R u98 Z1839 98),Z3488,Z922⟩,⟨(R u82 Z1115 82),(R (R u107 Z2220 107) u123 123),Z3861,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1191,Z2339,Z3924⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z4033⟩,⟨Z780,(R u64 Z1625 64),(R (R Z3119 u123 123) u128 128),(R Z4131 u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3596,(R u18 Z983 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1228,Z2538,Z3948⟩,⟨(R u107 Z542 107),Z1432,Z2805,(R Z4056 u112 112)⟩,⟨Z814,(R u98 (R u65 Z1692 65) 98),(R u64 (R u63 Z3266 63) 64),Z4150⟩,⟨Z1037,(R (R Z2059 u103 103) u112 112),Z3756,Z1037⟩⟩,⟨⟨Z287,Z1277,Z2624,(R Z3974 u79 79)⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z3352,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1072,(R u98 Z2158 98),Z3808,Z1072⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u82 Z1332 82),Z2691,Z4003⟩,⟨Z710,Z1528,Z3003,Z4098⟩,⟨Z948,Z1852,Z3525,Z948⟩,⟨Z1126,(R u107 Z2257 107),Z3881,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1212,(R (R Z2376 u109 109) u112 112),(R Z3930 u109 109)⟩,⟨Z460,Z1401,Z2781,(R Z4038 u103 103)⟩,⟨Z784,Z1646,Z3177,(R Z4135 u112 112)⟩,⟨(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),Z3632,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R u34 (R u18 Z2557 18) 34),Z3954⟩,⟨(R u107 Z558 107),Z1438,(R Z2882 u55 55),Z4063⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1730 98),(R u64 (R u63 Z3270 63) 64),Z4156⟩,⟨Z1046,Z2070,Z3765,Z1046⟩⟩,⟨⟨(R Z298 u66 66),Z1285,(R (R Z2642 u119 119) u123 123),(R Z3980 u79 79)⟩,⟨Z625,(R (R Z1495 u95 95) u125 125),Z2958,(R Z4080 u103 103)⟩,⟨(R u82 Z906 82),(R Z1795 u103 103),Z3395,(R u82 Z906 82)⟩,⟨(R u18 Z1082 18),(R u111 (R u107 Z2197 107) 111),Z3830,(R u18 Z1082 18)⟩⟩,⟨⟨Z378,(R (R Z1363 u31 31) u59 59),Z2699,Z4010⟩,⟨Z719,Z1534,Z3013,Z4102⟩,⟨Z952,Z1867,Z3542,Z952⟩,⟨(R (R Z1153 u31 31) u55 55),Z2269,Z3899,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
