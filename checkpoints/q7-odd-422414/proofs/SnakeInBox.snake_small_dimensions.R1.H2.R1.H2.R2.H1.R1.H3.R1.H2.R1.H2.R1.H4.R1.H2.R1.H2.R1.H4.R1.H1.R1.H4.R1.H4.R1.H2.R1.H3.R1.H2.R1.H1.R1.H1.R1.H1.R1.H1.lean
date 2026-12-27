import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 15638012103) (lf 139104127639757)) (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 53331750395921) (lf 1135043461982617780)) (node (lf 14161436819) (lf 11289668611578937106450) (lf 120410617757850) (lf 3408159)) (node (lf 120407060603019) (lf 1116994424628740264) (lf 57731273482279) (lf 3359067))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 129207314784459) (lf 13577380161132188794928)) (node (node (lf 96216999387275) (lf 123159127523406) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 14698569875) (lf 68727329366109)) (node (lf 100615582834835) (lf 4094074931) (lf 123709890977949) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 62129454243881) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 126454307012636) (lf 900812294115631238) (lf 900812294115631238)) (lf 1035923583082487942) (lf 7315529805) (lf 134706483716307)) (node (node (lf 7600842271574581174406) (lf 138553498501216) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360112928808026126) (lf 16443482325) (lf 25636634718)) (node (lf 84628054252200188107210760) (lf 30239992635415) (lf 9298167940976811278492) (lf 3359035)) (node (lf 8117414157133615890572) (lf 1499311) (lf 1117020816129196200) (lf 3178861))) (node (node (node (lf 13624270987) (lf 138549069316126) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 12322848423588720590862) (lf 13724918087124272185396)) (node (lf 1543675923) (lf 97318524493969) (lf 66526426767385) (lf 3482023)) (node (lf 50031738724379) (lf 66524279136309) (lf 1843420) (lf 3342661)) (node (lf 10671546511) (lf 127007486189767) (lf 1062978719843958954) (lf 3539315)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 1663051) (lf 139104396091565)) (node (node (lf 43432789811215) (lf 136351925076026) (lf 43432789811215) (lf 43432789811215)) (lf 129205167022219) (lf 62128917192721) (lf 13872528070710125199448)) (node (lf 99516339658901) (lf 102816485367955) (lf 68725987057755) (lf 3522847)) (node (lf 102815008776331) (lf 33539064422427) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 13355835527) (lf 113259898847256) (lf 13355835527) (lf 13355835527)) (lf 30239724199943) (lf 120410416439435) (lf 132506990739632)) (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 1744981) (lf 14020102025498824769596)) (node (lf 12282175639) (lf 12416622771) (lf 121510733389981) (lf 3522863)) (node (lf 103914386186389) (lf 103916399665309) (lf 13282160193960348811304) (lf 3342691))) (node (node (node (lf 1812062219) (lf 138548935098396) (lf 1812062219) (lf 1812062219)) (lf 3825541159) (lf 15906480331) (lf 134156727894226)) (node (node (lf 82209907429036952849072136) (lf 131957099724906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524477583) (lf 14161600663) (lf 8658034801)) (node (lf 101715094462601) (lf 1396146124410372118) (lf 6510338127) (lf 3506491)) (node (lf 18144022421519) (lf 630857) (lf 59930564976683) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1400875) (lf 113813011087502) (lf 136905641320661)) (node (lf 5570224147) (lf 132503030800529) (lf 50033349713947) (lf 3211529)) (node (lf 50029859659787) (lf 66524279119897) (lf 1843360) (lf 3244363)) (node (lf 18144022470673) (lf 13893165191) (lf 62129722712141) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 1179664) (lf 1543626759) (lf 1543626759)) (lf 1008894837821505680) (lf 50033081278475) (lf 1135037413930401964)) (node (node (lf 43433863536651) (lf 1835104) (lf 43433863536651) (lf 43433863536651)) (lf 1417261) (lf 63228026183699) (lf 136905641238713)) (node (lf 1237015) (lf 133602945163411) (lf 68725987057741) (lf 3260709)) (node (lf 120409073868939) (lf 1414163272302936090) (lf 128108608413863) (lf 3293533))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144907794660253702) (lf 981897982156300426) (lf 1990771)) (node (node (lf 113810124955787) (lf 128657491050586) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 6241853525) (lf 139104127525053)) (node (lf 12282224791) (lf 12685090997) (lf 139103322218701) (lf 3309875)) (node (lf 121506572181645) (lf 139100906021021) (lf 132506789404841) (lf 3178857))) (node (node (node (lf 5033385995) (lf 113260301500446) (lf 5033385995) (lf 5033385995)) (lf 7046832169) (lf 15906480269) (lf 2007157)) (node (node (lf 97317584773263) (lf 136355548954736) (lf 97317584773263) (lf 97317584773263)) (lf 792729753094504590) (lf 1622166) (lf 3187075)) (node (lf 828746454143238280) (lf 12416639143) (lf 6375989279) (lf 3309885)) (node (lf 10551960966121102950414) (lf 1745101) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 128655075131446) (lf 95117487743115) (lf 95117487743115)) (lf 32438747488267) (lf 53331750412365) (lf 134706483601589)) (node (lf 10134659219) (lf 32439284441139) (lf 12765570287405265141786) (lf 3490065)) (node (lf 85231410240267290920763402) (lf 101717107974297) (lf 194620672491619) (lf 3440975)) (node (lf 53328528793617) (lf 1646665) (lf 68727060930637) (lf 3539321)))) (node (node (node (node (lf 4764917767) (lf 126453501706256) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 12175328519691929477130) (lf 62129722695761)) (node (node (lf 43433863667727) (lf 1982578) (lf 43433863667727) (lf 43433863667727)) (lf 4094042157) (lf 16309199059) (lf 136905574121656)) (node (lf 30238650327059) (lf 1089971177462849682) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 8043618172539877081226) (lf 1548349) (lf 127008761233574) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 1277980) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 5436448843) (lf 1666395641519816786)) (node (node (lf 113811198828687) (lf 126458870415456) (lf 113811198828687) (lf 113811198828687)) (lf 25841409253391) (lf 7852433429) (lf 139104060407996)) (node (lf 31338296188951) (lf 16443220149) (lf 139103053652125) (lf 3506487)) (node (lf 8117288054694580748428) (lf 1135011022429913260) (lf 136905372803241) (lf 3391851))) (node (node (node (lf 11476770955) (lf 128653464518686) (lf 11476770955) (lf 11476770955)) (lf 11342766217) (lf 44535523106831) (lf 68727329415253)) (node (lf 792721505079378060) (lf 62125695688721) (lf 66526426865689) (lf 3293443)) (node (lf 32437673631771) (lf 12282290327) (lf 106390194929471084095537232) (lf 3195205)) (node (lf 88521357582479) (lf 56630151012359) (lf 129758144512202) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 1523770) (lf 112710479126669) (lf 112710479126669)) (lf 10994736874783114616842) (lf 62128917192783) (lf 139104664330421)) (node (lf 12013723795) (lf 32439284424723) (lf 120960977617098) (lf 3244315)) (node (lf 120407194837147) (lf 136901614297241) (lf 15705358563) (lf 3162451)) (node (lf 53328528744465) (lf 7047094345) (lf 13429788193594314162220) (lf 3391869))))) (node (node (node (node (node (lf 141838208024582) (lf 3441023) (lf 141838208024582) (lf 141838208024582)) (lf 123705863954577) (lf 13490512009) (lf 139104127639725)) (node (node (lf 25839664226311) (lf 128655343566906) (lf 25839664226311) (lf 25839664226311)) (lf 129204227498123) (lf 62127843418129) (lf 2039929)) (node (lf 7748434236364146507923) (lf 11289920813158069854226) (lf 1810525) (lf 3440927)) (node (lf 120409073885339) (lf 1531963) (lf 57731273252903) (lf 3391835))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 120410282221707) (lf 13577380161131920359472)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 16309182611) (lf 68727329366077)) (node (lf 10268893331) (lf 4094107701) (lf 139103053766869) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 66527500755017) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 128653330300956) (lf 900812294652502150) (lf 900812294652502150)) (lf 1035927981128999046) (lf 5436448781) (lf 134706483716275)) (node (node (lf 44531361898509) (lf 128658296356966) (lf 44531361898509) (lf 44531361898509)) (lf 11879702699) (lf 14832803989) (lf 8658067577)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 9298154428528259072156) (lf 3391803)) (node (lf 1302559) (lf 1499295) (lf 1117024664621220008) (lf 3244397))) (node (node (node (lf 11476885643) (lf 1425454) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 12322848423038629232654) (lf 13724936101522781667380)) (node (lf 1812111379) (lf 132503030849705) (lf 1794139) (lf 3514795)) (node (lf 32437673615379) (lf 31339772715033) (lf 15101296800) (lf 3211591)) (node (lf 720663361889681550) (lf 15503794375) (lf 129207784521898) (lf 3178869)))) (node (node (node (node (lf 9799024774) (lf 85771570872336) (lf 9799024774) (lf 9799024774)) (lf 123705863905425) (lf 50033081294923) (lf 132507057627309)) (node (node (lf 43433863553039) (lf 138550948364346) (lf 43433863553039) (lf 43433863553039)) (lf 837765199746654346) (lf 1728595) (lf 13872528070710125199416)) (node (lf 117108525703317) (lf 133603213615283) (lf 53332555816989) (lf 3178789)) (node (lf 120407194820747) (lf 32439015923739) (lf 1612345848116068390) (lf 3539291))) (node (node (node (lf 11208417415) (lf 119856968712216) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 129206509461643) (lf 16175169712)) (node (node (lf 113810124972175) (lf 138552290541646) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 5973385299) (lf 14020102025498287898684)) (node (lf 10671546515) (lf 12685058227) (lf 139103053766813) (lf 3244337)) (node (lf 121506572230797) (lf 139100906021045) (lf 13282196226605859799080) (lf 3359079))) (node (node (node (lf 2885804043) (lf 100066161770526) (lf 2885804043) (lf 2885804043)) (lf 2751782921) (lf 13758980237) (lf 134156727894194)) (node (node (lf 79724190736521) (lf 133056611369066) (lf 79724190736521) (lf 79724190736521)) (lf 11879702671) (lf 1720518) (lf 8658034785)) (node (lf 6789122479188201341064) (lf 12416639155) (lf 6510338079) (lf 3522875)) (node (lf 17044242358287) (lf 178126521466952) (lf 1630362445917470794) (lf 3375473))) (node (node (node (lf 42333143965709) (lf 119858981978166) (lf 42333143965709) (lf 42333143965709)) (lf 32438747504683) (lf 13893189774) (lf 136905641320629)) (node (lf 3422773267) (lf 797232803100295312) (lf 12765570287955625001034) (lf 3326221)) (node (lf 50031738740763) (lf 66524279021593) (lf 15101296800) (lf 3342667)) (node (lf 53328528793629) (lf 127007486173319) (lf 62129722712109) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 113259361976336) (lf 2617368583) (lf 2617368583)) (lf 1008894837821472912) (lf 58829174300683) (lf 1135039063399170220)) (node (node (lf 25840603750407) (lf 1884262) (lf 25840603750407) (lf 25840603750407)) (lf 3288703019) (lf 1522266157712302098) (lf 16712106216)) (node (lf 17044108140563) (lf 133603213598867) (lf 68725987057693) (lf 3309861)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 127558852821190) (lf 3342685))) (node (node (node (lf 9740205152083657170950) (lf 133051108442136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 10847144912192706764806) (lf 1053955576194228362) (lf 64329148555315)) (node (node (lf 113811198697611) (lf 131956025983066) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 7852466261) (lf 139104597410012)) (node (lf 12282159239) (lf 12416622741) (lf 123709890863261) (lf 3408183)) (node (lf 121508719730837) (lf 139100905971869) (lf 136904835915977) (lf 3309929))) (node (node (node (lf 5033517067) (lf 119857371365406) (lf 5033517067) (lf 5033517067)) (lf 7046897705) (lf 1062970472097464460) (lf 68727597867123)) (node (node (lf 97316510998665) (lf 138555109113976) (lf 97316510998665) (lf 97316510998665)) (lf 1450033) (lf 14094483606) (lf 3195139)) (node (lf 828750302635278472) (lf 12416639127) (lf 1843297) (lf 3350935)) (node (lf 10551960965571011592206) (lf 14228750536) (lf 130307900334251) (lf 3506545))) (node (node (node (lf 112709673787531) (lf 131953610063926) (lf 112709673787531) (lf 112709673787531)) (lf 58827831894059) (lf 62127843434573) (lf 139104933028053)) (node (lf 10403094675) (lf 63225610018867) (lf 121510733439179) (lf 3522833)) (node (lf 85232590957988797898440714) (lf 136901614297269) (lf 194621209362531) (lf 3457359)) (node (lf 18143888220177) (lf 5973286983) (lf 68727060930605) (lf 3187075)))) (node (node (node (node (lf 4765048839) (lf 128652524994576) (lf 4765048839) (lf 4765048839)) (lf 1482921) (lf 120410416455883) (lf 62129722695729)) (node (node (lf 81605370651179753903570950) (lf 2031736) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315267629) (lf 14295916691) (lf 16712007864)) (node (lf 30238650327047) (lf 1089973376486105234) (lf 123709890978005) (lf 3244331)) (node (lf 1286173) (lf 33539064504349) (lf 1908841) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 113260167282716) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427527) (lf 6241755211) (lf 1666395641519816754)) (node (node (lf 6420178585566483398790) (lf 128657893703776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899417126) (lf 14832804051) (lf 1139544861982818492)) (node (lf 48929945346057) (lf 16443154581) (lf 9298167940976811344076) (lf 3522871)) (node (lf 8117414157133615939732) (lf 1532087) (lf 132506789159081) (lf 3441003))) (node (node (node (lf 13624254603) (lf 131951999451166) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 43435743043599) (lf 68727329415221)) (node (lf 792721505079378056) (lf 11215841098488869093392) (lf 66526963769417) (lf 3326211)) (node (lf 50029859676187) (lf 828762948696850582) (lf 106390194929471084095537184) (lf 3227973)) (node (lf 10805829783) (lf 1468216364308684806) (lf 129758144512170) (lf 3424627))) (node (node (node (lf 112711552966797) (lf 113262180548666) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380184383498) (lf 53331750412305) (lf 1135043461982863540)) (node (lf 14161207443) (lf 63225878470707) (lf 990912328639266970) (lf 3490077)) (node (lf 102814874558611) (lf 136901614280857) (lf 16242229475) (lf 3277139)) (node (lf 88521357631633) (lf 5436416009) (lf 139104396091627) (lf 3416479))))) (node (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (lf 88521223381137) (lf 15638012041) (lf 130307900154029)) (node (node (lf 43431850270727) (lf 131953878499386) (lf 43431850270727) (lf 43431850270727)) (lf 129205167055019) (lf 62128917192777) (lf 66528305946681)) (node (lf 86321931657363) (lf 11289920815357093109778) (lf 53332555817045) (lf 3473695)) (node (lf 102815008776339) (lf 33539064487979) (lf 56631493189671) (lf 3440987))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (lf 56628003282983) (lf 129206375243915) (lf 132507057856689)) (node (node (lf 87420906365063) (lf 128656685744206) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 133605361344659) (lf 14020102025498824900700)) (node (lf 10671562903) (lf 7852204085) (lf 121510733455517) (lf 3457327)) (node (lf 121506840682651) (lf 11658900734477227950124) (lf 66527500754985) (lf 3228003))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (lf 1384489) (lf 7315628109) (lf 134706483585203)) (node (node (lf 44533509398543) (lf 133056342933606) (lf 44533509398543) (lf 44533509398543)) (lf 97318524510351) (lf 16443416725) (lf 8658067569)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 9298167940976408625308) (lf 3440955)) (node (lf 18144022454295) (lf 1433759) (lf 1925227) (lf 3309933))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 113813078204559) (lf 13724936103172250435636)) (node (lf 1812127763) (lf 132503030849681) (lf 51133398278171) (lf 3547567)) (node (lf 50029859659795) (lf 66524279136297) (lf 15101296800) (lf 3342663)) (node (lf 1318945) (lf 13490512007) (lf 1941613) (lf 3277173)))) (node (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 725166411895472272) (lf 58829174317131) (lf 1135039063399415980)) (node (node (lf 25840603750411) (lf 1687630) (lf 25840603750411) (lf 25840603750411)) (lf 1053937981860438154) (lf 63228026200147) (lf 13872528070710125068344)) (node (lf 954862087250813074) (lf 133602810945683) (lf 68725718605853) (lf 3195173)) (node (lf 120409073901723) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3178845))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 129207314768011) (lf 16175136944)) (node (node (lf 113811198713999) (lf 123159932829786) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 6241820755) (lf 139104664527069)) (node (lf 12282159251) (lf 12148170901) (lf 139103322218709) (lf 3162419)) (node (lf 121506840682637) (lf 103916399599773) (lf 136905372803303) (lf 3424615))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 7046766631) (lf 15906611405) (lf 134156727763122)) (node (node (lf 97316511015053) (lf 136355146301546) (lf 97316511015053) (lf 97316511015053)) (lf 11745452199) (lf 14094483606) (lf 8657969249)) (node (lf 720660063086346376) (lf 101717107957927) (lf 6376087631) (lf 3178813)) (node (lf 10551960966121102983190) (lf 1679561) (lf 1630362445917470762) (lf 3408241))) (node (node (node (lf 9887797121271134789642) (lf 123157516910646) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 58827026571307) (lf 13893157006) (lf 139104664576213)) (node (lf 5570256915) (lf 1080961229026328744) (lf 12765570287955625000986) (lf 3211535)) (node (lf 50031738707987) (lf 11511025036863824265240) (lf 1859683) (lf 3359055)) (node (lf 18144022437905) (lf 15503777927) (lf 68726792478797) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 119856431841296) (lf 4764852231) (lf 4764852231)) (lf 1008894837687255184) (lf 58829979607051) (lf 1974385)) (node (node (lf 43432789794823) (lf 1917034) (lf 43432789794823) (lf 43432789794823)) (lf 4094009387) (lf 1522279351851835410) (lf 136905574121656)) (node (lf 17044108140551) (lf 837769598330101906) (lf 68725718556701) (lf 3326245)) (node (lf 8043618172539944263826) (lf 12685107371) (lf 127558852821158) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 1053962173263995018) (lf 64329148424243)) (node (node (lf 113810124955783) (lf 136354072559706) (lf 113810124955783) (lf 113810124955783)) (lf 26941189349391) (lf 7852499029) (lf 139104597409980)) (node (lf 6715326495144419672198) (lf 16443187381) (lf 139103322218653) (lf 3424567)) (node (lf 121508719730829) (lf 139100905906333) (lf 136904835915945) (lf 3342697))) (node (node (node (lf 9597722763) (lf 123155906297886) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 1695823) (lf 66528306159701)) (node (lf 720655664502898824) (lf 62125695688749) (lf 66526963769429) (lf 3227907)) (node (lf 828750302635262088) (lf 12282388631) (lf 53332555800657) (lf 3547567)) (node (lf 88521357615255) (lf 1630279) (lf 130307900137643) (lf 3539313))) (node (node (node (lf 112710479093899) (lf 136351656640566) (lf 112710479093899) (lf 112710479093899)) (lf 58827026554891) (lf 53331750412361) (lf 139104933028021)) (node (lf 14161191059) (lf 63225878454323) (lf 121510733439131) (lf 3211543)) (node (lf 87421711769747) (lf 101717107875993) (lf 194621209395299) (lf 3490127)) (node (lf 53328528777241) (lf 7047028807) (lf 13429734148749316948012) (lf 3219847)))) (node (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 129206509478091) (lf 13577380161132188991568)) (node (node (lf 81605370723237347941498886) (lf 2064508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 133605361361107) (lf 136905574121656)) (node (lf 10256632912558071889926) (lf 1482805) (lf 123709890977997) (lf 3309867)) (node (lf 51129237069837) (lf 68723570860085) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 119857237147676) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298439) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 7600842263877932630150) (lf 131956428636256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1360113478899417102) (lf 16443416787) (lf 1139544861982818492)) (node (lf 48932092846103) (lf 1499191) (lf 8265136760400524181660) (lf 3211577)) (node (lf 8117414157133615939724) (lf 1532079) (lf 136904835670185) (lf 3457387))) (node (node (node (lf 10403045515) (lf 133051511095326) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 12322848423588720623686) (lf 68727597867093)) (node (lf 792721505079361672) (lf 97318524526737) (lf 53332287234073) (lf 3350935)) (node (lf 32437539397651) (lf 1515577) (lf 106390194929471084095471648) (lf 3260741)) (node (lf 10805829775) (lf 1468229558448218118) (lf 1062978719843958954) (lf 3473779))) (node (node (node (lf 918828892453707914) (lf 119859250413626) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204361732267) (lf 62127843434513) (lf 1117027414004367540)) (node (lf 12013756563) (lf 63225610002451) (lf 120960977617050) (lf 3522845)) (node (lf 120407060603027) (lf 136901614182553) (lf 16242262243) (lf 3293523)) (node (lf 123705863954589) (lf 7047159881) (lf 132507057873101) (lf 3359103))))) (node (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 127556839325832) (lf 139104396091597)) (node (node (lf 25840603766799) (lf 133053390143546) (lf 25840603766799) (lf 25840603766799)) (lf 129204361715851) (lf 53331750363153) (lf 66527500640313)) (node (lf 117108257235091) (lf 133602945179827) (lf 53332555817037) (lf 3490079)) (node (lf 120407194820755) (lf 33539064487963) (lf 1612345848116297798) (lf 3473755))) (node (node (node (lf 11208351879) (lf 1245208) (lf 11208351879) (lf 11208351879)) (lf 56628540153895) (lf 129207314800843) (lf 16175169768)) (node (node (lf 96216999387271) (lf 131955220676686) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 1089990970819895442) (lf 14020102025498824900668)) (node (lf 10268893319) (lf 7852236853) (lf 139103053766861) (lf 3506479)) (node (lf 86322065875085) (lf 11658900734476825231388) (lf 66528037642281) (lf 3309923))) (node (node (node (lf 1006739467) (lf 136349911810076) (lf 1006739467) (lf 1006739467)) (lf 3288670247) (lf 14832738507) (lf 133605898215603)) (node (node (lf 82209907429036952849072140) (lf 138553901154406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702695) (lf 1098999269653364884) (lf 8658067553)) (node (lf 101715631349911) (lf 1396146674501730326) (lf 6510338139) (lf 3473723)) (node (lf 18144022454287) (lf 102266796621982) (lf 59930565173323) (lf 3342701))) (node (node (node (lf 13624500363) (lf 1490998) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 13893189830) (lf 139104933028083)) (node (lf 3422740499) (lf 132503030833297) (lf 51133398212635) (lf 3383707)) (node (lf 32437673615371) (lf 66524279136281) (lf 15101296800) (lf 3162443)) (node (lf 18144022470681) (lf 15503843527) (lf 68727060930667) (lf 3309941)))) (node (node (node (node (lf 2617319431) (lf 102264245534736) (lf 2617319431) (lf 2617319431)) (lf 1008894837821505688) (lf 58829979639883) (lf 1080994218401956012)) (node (node (lf 43432789794827) (lf 1785946) (lf 43432789794827) (lf 43432789794827)) (lf 1053944578930204810) (lf 63227623530515) (lf 13872528070709319761976)) (node (lf 954862087519248530) (lf 133603213631667) (lf 68725987057749) (lf 3227941)) (node (lf 120409073868947) (lf 1414163272303001626) (lf 128108608643271) (lf 3244381))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 1053962173398221003) (lf 132506990739632)) (node (node (lf 96217938911371) (lf 126458467762266) (lf 96217938911371) (lf 96217938911371)) (lf 15906349229) (lf 7852433491) (lf 139104664395965)) (node (lf 10671546503) (lf 16443154611) (lf 123709890928797) (lf 3277107)) (node (lf 121508719763613) (lf 139100906021037) (lf 132506789404873) (lf 3457383))) (node (node (node (lf 2885902347) (lf 1294366) (lf 2885902347) (lf 2885902347)) (lf 3825606697) (lf 14832738445) (lf 133605831098546)) (node (node (lf 97316511015049) (lf 138554169589866) (lf 97316511015049) (lf 97316511015049)) (lf 11745452175) (lf 1720470) (lf 3162371)) (node (lf 828750302635278484) (lf 101717107957911) (lf 6376087583) (lf 3244349)) (node (lf 10551960966121102983182) (lf 1745097) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 126456051843126) (lf 86321394720907) (lf 86321394720907)) (lf 58827831877675) (lf 113813011087502) (lf 139104664576181)) (node (lf 5570453523) (lf 1466419) (lf 12765570287955624935450) (lf 3244303)) (node (lf 50031738707979) (lf 11511308765289616048152) (lf 63229100089443) (lf 3408207)) (node (lf 53328528793625) (lf 1035941177416278150) (lf 68726792478765) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (lf 160532187676712) (lf 12175328513094859710474) (lf 70926084186217)) (node (node (lf 43433863536647) (lf 1966192) (lf 43433863536647) (lf 43433863536647)) (lf 7315234859) (lf 14698586323) (lf 16712106168)) (node (lf 30238650343447) (lf 1089973376620331187) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 8043618172539944263818) (lf 846779546229620890) (lf 127558852591782) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 102265050841116) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 1679437) (lf 63228563054643)) (node (node (lf 113811198697607) (lf 138553095848026) (lf 113811198697607) (lf 113811198697607)) (lf 26941189316623) (lf 6241820693) (lf 139104597278908)) (node (lf 1253401) (lf 12685058197) (lf 139103053717661) (lf 3473719)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 136905372803273) (lf 3359083))) (node (node (node (lf 10403029131) (lf 126454441230366) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 44535523139599) (lf 66528306159669)) (node (lf 792713258540826760) (lf 62125695688745) (lf 53332287332377) (lf 3260675)) (node (lf 1269787) (lf 100617327796375) (lf 53332555800609) (lf 3178821)) (node (lf 10805829787) (lf 56630151028807) (lf 129207851638955) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861259) (lf 62127843434569) (lf 136905641074869)) (node (lf 10403111059) (lf 63225475784723) (lf 121510733373595) (lf 3522841)) (node (lf 87421711769739) (lf 136901614297257) (lf 133606435250403) (lf 3539279)) (node (lf 53328528777233) (lf 5973352521) (lf 13429788191944845393964) (lf 3375485)))) (node (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (lf 12081004712) (lf 113813212455051) (lf 13577380161132188991536)) (node (node (lf 87420906365067) (lf 119860592590926) (lf 87420906365067) (lf 87420906365067)) (lf 90673421238059478307651596) (lf 16309248211) (lf 2072701)) (node (lf 87421443301523) (lf 3825639475) (lf 139103322218715) (lf 3457325)) (node (lf 51131384569883) (lf 33539064438813) (lf 62129454243913) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 123155772080156) (lf 756688309946753158) (lf 756688309946753158)) (lf 819750800968704134) (lf 6241787981) (lf 1666395090623021106)) (node (node (lf 7600842271574581174410) (lf 136354475212896) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1360113478899384334) (lf 14295916693) (lf 1056863)) (node (lf 84628054252200188107210772) (lf 31339772698647) (lf 9298167940976811344028) (lf 3277113)) (node (lf 8117414155484147122316) (lf 1532063) (lf 1080992019110232232) (lf 3506539))) (node (node (node (lf 11476787339) (lf 136350046027806) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 12322848423588720623630) (lf 68727597867061)) (node (lf 1204243) (lf 132503030849709) (lf 66526963769369) (lf 3449251)) (node (lf 32437539397643) (lf 31339772813337) (lf 106390194929471083827036192) (lf 3293509)) (node (lf 10671579279) (lf 13893181639) (lf 129758144315562) (lf 3506547))) (node (node (node (lf 918828892453732493) (lf 123157785346106) (lf 918828892453732493) (lf 918828892453732493)) (lf 102815948431499) (lf 62128917192781) (lf 1135041812513849524)) (node (lf 14161240211) (lf 63225878437907) (lf 120960977551514) (lf 3359007)) (node (lf 102814874558603) (lf 833265998702641304) (lf 1892455) (lf 3342675)) (node (lf 88521357598865) (lf 5973286921) (lf 132507057873069) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218a46ac49f0995 0x117246bc81105b2 0x132a46cc4790a92 0x1ffc3d548db87aa) (w 0x1bfe3ff86fe91bb 0x237e45c859d117d 0x234445e84df1061 0x23860b581cc9063)) (q (w 0x1fb2471c05f0175 0x15dc2c947ed8fde 0x1c863ff872091cb 0x1e5a473c59d0d11) (w 0x23ae0e888e98dfe 0x23b637387fd0d81 0x1e5c3fec7ff0ff9 0x23c62af88ef8d82))) (q (q (w 0x1c4a3a0c7ff0e81 0xf2c10b875f0f2a 0x23d637087ae91e7 0x1ff43f548f78b1a) (w 0x13e247cc6c10ffb 0x96c2e148fb884e 0x23fe24f84f891fb 0x2a480c02508d9)) (q (w 0xf7c1f483d3083e 0x24163ff87ca9207 0x193a483c45307a5 0x1b9438440fd81fa) (w 0x242e13485da9213 0x17dc3ad87e90f85 0x1e7c378490d8796 0xaea487c7d30de3)))) (q (q (q (w 0x19042ec49118456 0x1c8639087ca9227 0x2022403c8070d81 0x1c2638486c10dca) (w 0x245639287d10e09 0x245e24481f90abd 0x73a48cc12709a1 0x9cc15e491b82d6)) (q (w 0x247e189800a923b 0xc0c38587f30e59 0xe74353472d842e 0x187a490c6c30cbe) (w 0x1eaa491c2d70b4e 0x24540e747ab920a 0x7bc08b81d0920b 0x249e1948314924b))) (q (q (w 0x24a615182a50d69 0x2272495c2071121 0x24b644788910a3e 0x177a497c5fb0c4d) (w 0x1fa43ad49318bf6 0x24ce28b83cb0f1e 0x21e249ac5fb0bb1 0x1e6249bc89d0762)) (q (w 0x1e723ccc7f90ff6 0x1f443b949398f3e 0x1dd249dc8050ee7 0x24f639387758f3e) (w 0x157236fc6df0e69 0x604005473591d2 0x1e0249fc17d11d3 0x25063cb87818ffe))))) (q (q (q (q (w 0x1d0a4a1c6e30e91 0x251e38089458ff6 0x2a4a1c9430f11 0x119a4a4c17502ee) (w 0x200c360494b87ce 0x14c429683d29007 0x253e214888c929b 0x2546293841b09fd)) (q (w 0x1c924a9c51f0ac9 0x240ca49558dc2 0x62c0054195832e 0xe3a0c3c187032f) (w 0x1b8c39c495785de 0x256e383834712b3 0x1f524aec6df0e05 0xd224afc6230dca))) (q (q (w 0x20124acc70712b2 0x1c9636087250fa2 0x1b943944961857e 0x259629383d292c7) (w 0x1c1a4b3c7fb0ff1 0x1fd438646e38dc6 0xf2a383c2170e7a 0x1b7438a49698eae)) (q (w 0x10a427f46dd842e 0x25ae07d84fc8e2b 0x11ba4b6c6670d2d 0x1284267496f8992) (w 0x2234058800a92e3 0xa1614285de92e7 0x176a4bac6670c95 0x1ffc3b649778aee)))) (q (q (q (w 0x1e0a4bcc7970edb 0x1b0c44d497b8ff6 0x25fe4a6856092fb 0x260e34d89818b6e) (w 0x1a4a4c2c3df08d9 0x1b2444d49878cce 0x262e3b987049313 0x1b0c45f498d88c2)) (q (w 0x181c31548bf8d8e 0x2244365889a931f 0x264e09181509323 0xcdc26181b3021d) (w 0x119c03080ba8987 0x10a427c499588da 0x26662ce858a932f 0x7424cdc56f10b1))) (q (q (w 0x6fa4cec2bf122a 0x189a4cfc539076a 0x126c26749a18c16 0x95412d862c9347) (w 0x269e38481d0934b 0x177a4d4c6e10f9d 0x1eda4d5c2a3055e 0xfac23647b78ffe)) (q (w 0xe8c13983908fff 0x26be3f787da935b 0x179431447458e8a 0x26ce132862c9363) (w 0x26d610c821d0701 0x1fda4dbc25d05d5 0x125c1e947b78f6e 0x26ee13284069373)))))) (q (q (q (q (q (w 0x26f6097812b0015 0x1c2c4dfc7f30d9d 0x9d44e0c2170006 0x137c34649c384da) (w 0x271e329885e938b 0xb023ecc7fb0fb1 0x271c43049c984e6 0x1b443678002938f)) (q (w 0x1b464b387cc8d9f 0x1c8a3e6c6530c79 0x13f2391c7430ff6 0xf542664743831a) (w 0x273607b800a9397 0x1762372c6e50e95 0xd9c4e2474b8ada 0x273e115858c938b))) (q (q (w 0x1fda4e8c5030d49 0x1b8439b49d38e82 0x18c03285e28dc3 0x275e213846e93ab) (w 0x276602f80610bc5 0x276e24482d90c45 0x1aca4eec5fb0bb5 0x17ec35949df8ca2)) (q (w 0x2596291896493c3 0x166c20349e389f2 0x18e42f289de93cb 0x279e0c784fc93bf) (w 0x1d1c3dec7d10f79 0x1ae419c86b28e8f 0x1b8637087ae93d3 0x173a3d7c2fb071d)))) (q (q (q (w 0x1d1c1c849eb84e6 0x1fec3dc47478b9e 0x17424f6c7330f73 0x179435c49ef8ade) (w 0x1f6c3f787ba93e3 0x27ce31c85cb0fb7 0x189a4fac6e50719 0x1c8415e49f78b5e)) (q (w 0x27e626086b88e43 0x1d5c3bcc7f30ef1 0x1d9e3f9876693f7 0x226a4fec5e70d55) (w 0xf0c427436786ce 0x28061ef84d093ff 0x133c1e984bb0ac1 0x127c2804a039402))) (q (q (w 0x281e2f38620940b 0x11ba3d6c7ef0f59 0x17423547ef87ce 0x282e1ef83d29413) (w 0x13e2506c51d07a5 0x4b42674a0f8a36 0x284e1d188389423 0x119a50aca011119)) (q (w 0x28664468a1787be 0x25ce44680b512e5 0x226a50dc0f7099d 0x287632886530d26) (w 0x133250fc44709f9 0x11b44464a218936 0x15244a7888e9447 0x9842e0494f8a8e))))) (q (q (q (q (w 0x134a512c6270c56 0x7f42b34a2787d2 0x28ae513800a9453 0x223c26784f30ac1) (w 0x28b62a4854d1122 0x125c250890309a1 0x240e516888d099e 0x280c517c4470ac1)) (q (w 0x240c44785471122 0x25ca481ca2d111a 0x152c447884f0942 0x178c44a4a2d8a8e) (w 0x28ce13988789463 0x19fa51ac4bb07a5 0x28de349869b066a 0x285642785511429))) (q (q (w 0x2c51cc0ff099d 0x11ac014805d1477 0x283251ec4d11206 0x28fe2b08a0d8a36) (w 0x1544427818707ca 0x223c2688a3d111a 0x29061e18866947b 0x1b9c3eb863d05f6)) (q (w 0x1afc1d186a90fee 0x1b9e1df88788d7f 0x22642458a1d0d7e 0x140c4818a05099e) (w 0x134420085211072 0x146c28e83d3142a 0x28f44478553125a 0x240c4478a3d09fe)))) (q (q (q (w 0x1f5e0ee846a8d7f 0x213c23581dd0ad1 0x1afc2a6888d0a9e 0x12ec26741dd9206) (w 0x11ac51685008d7f 0x152c42783e9030e 0x22342a3888f1206 0x77426888910a92)) (q (w 0x253c058896e83bb 0x22342a5884f137a 0x14040ee88910a92 0x213c4de894f0316) (w 0x240e0ee88910a96 0xf7c26584f31431 0x147428d83d308aa 0x15bc44a44f39206))) (q (q (w 0x15a250ac893129f 0x213c4818a1983b6 0x774279888d0aa2 0x213c50c81dc89e7) (w 0x2c01684ca943b 0x77427e8a2d81ee 0x13cc27e4a3d89e6 0x290c03284f89487)) (q (w 0x223251ec4f3147a 0x174427855108d2 0x172a521c0650316 0x76c2b249df93be) (w 0x10a44468551109e 0x13cc4818a4309fe 0x13ce51e81dd0992 0x213c01285511445))))))) (q (q (q (q (q (q (w 0x3ec27989bd0016 0x7760ee8a3d0992 0x162c279c6e1068d 0x22442a78a1c9207) (w 0x7760ee888f0a8e 0xdfa50ec6510d25 0x9942df4a238652 0x218a51ec6930d2e)) (q (w 0x1ef42e74a43878a 0x291e3908620948b 0x1d5a394c95f0e51 0x1d5e1e58003137e) (w 0x257e17882f91381 0x1ae24dfc3390d01 0xf41e94a498732 0x292e363889c807b))) (q (q (w 0x14fe29f83d10a81 0x13f22a0c4890abd 0x1e7c3e94a4d893e 0x293e24f84ce8fa7) (w 0x2946293842109fd 0x119a529c4c10c91 0x147c35b4a55884e 0x29662de869294af)) (q (w 0x99634982650d2d 0x296e09681330015 0x1c0250fca1f0a01 0x1ff43464a5d8ff6) (w 0x297e32987fd8d82 0x2002530c8ef0ab5 0x1b042758a6392f6 0x151c363850914cb)))) (q (q (q (w 0x102c208875694cf 0x29a62bb86488823 0x10ca535c2af0d65 0x29b627e84f900ca) (w 0x29be1a2895d03a1 0x18fa538c44d0c21 0x131a1c5c5d10716 0x19443444a738992)) (q (w 0x179c2e54a758b36 0x8c201804294ef 0x18b253dc26314f3 0x29743c14a7d8b5a) (w 0x5ac27788e10f07 0x103c0ad84ee94bb 0x189c1558a7094ff 0x5640e64a718c5a))) (q (q (w 0xf4c24b84309503 0x36400e80429507 0xf9c269401d81ba 0x2a1e28484ee950b) (w 0x102504c0651411 0x1d4c3b54a8984c6 0x2a2e00184170db6 0x2a3620e86010bb1)) (q (w 0x1e72547c0ab08d9 0x121430e479d8fa6 0x17fc10f47d38b3e 0x2a4e23c861c9523) (w 0x157a54ac06f00d1 0x9541204a9788ea 0x2a6e38488e09533 0x298254ec8010d81))))) (q (q (q (q (w 0x1fec4004a9f8a12 0x1a943fcc6c10ff2 0x1d863b083ca8ff7 0x732400c7f70d4d) (w 0x1e7c4034aa18e12 0x20143604aa38f12 0xa2a552c7d1100b 0x2022553c3150012)) (q (w 0x1b041c98aa98dca 0x2ab61f784ca9557 0x1cea557c42b0015 0xd14404873b8eaa) (w 0xb42674ab18d82 0xa4233402d8996 0xe8c1c74ab388d6 0x2ade39d8348956b))) (q (q (w 0x1a6a556c02d1559 0x23e44734ab986ee 0x2af622685609577 0x1f3a55fc16b1555) (w 0x2a9630e87cf954a 0x178a560c59d0b0d 0x95c34d4ac38812 0x192a562c5b50b2a)) (q (w 0xc1c3254ac78696 0x1d6c1e54ac98cd6 0x11e447785588eb7 0x187436886a49597) (w 0x2b361f585988da3 0x23f62c988fd0b31 0x1aca567c5ad0d25 0x5ac1c94ad18cce)))) (q (q (q (w 0x2b5601a80d495a7 0xf2a56bc16b09dd 0x15b4324475f8ebe 0x193c197868095b3) (w 0x23e43474adb8c92 0x2b7614d890c91f3 0x161c2c6824d0b55 0x117c4bc855c95bf)) (q (w 0xa843154ae18112 0x27ee4fd83ca95c7 0x14023c4c79f0f11 0x2aa43604ae58322) (w 0x2b9e2cd85869553 0x10c2263c10b098d 0x2ba62ed85d900ce 0x13b2554caa9071d))) (q (q (w 0x2a531c6c114c6 0xa8c1454aeb805a 0x2bbe1f384ca95db 0x269a578c5ad0c4d) (w 0x24ec3604af38112 0x2bd604481ce9277 0x73a57bc3d508c1 0x239a4c6c089131a)) (q (w 0x152c49248e78d92 0x2be609189a2924b 0x27124cfc07b133d 0x153c47049c58d96) (w 0x2a1e2a38a8691c3 0x248a48bc6cd122d 0x1b342a049238d92 0x2bee29785608a83)))))) (q (q (q (q (q (w 0x263254fc547153d 0x1b64001498d8aa2 0x1b6e36d80028db3 0xa369c6d30005) (w 0x1b5c00146d58daa 0x1b5e38582168007 0x85a385c70d042d 0x1c4410b470d8e1e)) (q (w 0x85e38982168e1f 0xf2a14fc71f053d 0x1d741e547118eb2 0x1b0640486c08797) (w 0x1bea14fc7d1053d 0x1d5437946fb8f3e 0x1bde3aa86f68de7 0x1e8a37ec7550df9))) (q (q (w 0x1fd436947138fe6 0x1c2e3fa870a8da7 0x1e92388c7f50e21 0x1fa436a471f8fd2) (w 0x1c363f4870c8dab 0xa3aac7e90eb5 0x1f2438740038f92 0xf2e3e483ca8e1f)) (q (w 0x1e423acc7950ef9 0x1e5436c475b8f2a 0x1d763ca875e8db3 0x1c62375c7530dd5) (w 0x1d4c36d47198ea6 0x1d4e24b8a0e8db7 0x2a7a3afc54f14b9 0x1704316477d8d8e)))) (q (q (q (w 0x1e4630882ab0432 0x58455a4795944a 0x1e8e1a789268f3f 0x11aa3d2c0f9099d) (w 0x113431547c9888e 0x1fa63038a248fa3 0x1fce2d185a511e5 0x1cc23fac111099d)) (q (w 0x14742b048098db2 0x297621184fe941f 0x193a529c4bb14a5 0x73a54fc64b097a) (w 0x10d255ac4631316 0x2bf6236846700c2 0x189c31682ab0c21 0x1adc157860e95ff))) (q (q (w 0x2c0e3348ace9603 0x2b62582c50d14fd 0x26a43104ad98916 0x2c261048566960f) (w 0x1932585c05f0519 0x274c1c84b0d8916 0x2c463dc85ca961f 0x13f2589c129099d)) (q (w 0x2c5e0ab8b158916 0x263258cc3ed09a5 0x12442084b1b83d2 0x2c763fc86a88823) (w 0x13b258fc77308c5 0x18d6354879f0c6a 0x184a590c4bd0d6d 0x2c962f18b23854a))))) (q (q (q (q (w 0x4442684b278bb2 0x2cae3ae87b29653 0x17d4596c75d0f89 0x18400545f5853a) (w 0x28b651684ce965f 0x23ca598c1270015 0x87a599c5f30be2 0x2c043594b358662)) (q (w 0x1aca59bc6731603 0x122c2674b398ce6 0x14340b086349677 0x56c28684ec8c6b) (w 0x2cfe19c86b8967b 0x1e125a0c3390cf9 0xa42694785935e 0x1acc5a086b89687))) (q (q (w 0xf5424584ca9683 0x111c2ec4b4589d6 0x27ee4fd8494968f 0x29925a4c40f09d5) (w 0x1b6c3b24a65881e 0x2d3609284ce9697 0x2d3e29b853907a5 0x15b431f4b518d72)) (q (w 0x2d5624584ea96a7 0x131e3368499098d 0x87a3e3c6dd0f8d 0x2d661748b5785ce) (w 0x169c311824f0d15 0x2d6e2f386a4849f 0x134426580fb094d 0x164a5afc3e316bb)))) (q (q (q (w 0x1b6a5b0c3e30b5e 0xf3c5af4b63812a 0x2d962b6863a96bf 0x164a5b3c1db099d) (w 0x4a42684b6987c6 0x2db61f184d096d7 0x12525b7c3cd15d1 0x15dc5b044958ef6)) (q (w 0x2dce200862696e3 0x133a5bac12509a1 0xfb448c4b778932 0x2dee2bb8ada96f3) (w 0x198a5bec5770bb1 0x1922331c68f064a 0x1a225bfc66d0932 0xf8c2cb46638cc6))) (q (q (w 0x2e0e337864a9703 0x10ec22e4b85860e 0xecc10f4b87887e 0x1d543c785189713) (w 0x13f42168a2c8f1f 0x17f421085d8945b 0x13fc25088e89717 0x13420c48e989f2)) (q (w 0x3525c6c46108ba 0x4cc58c4b8f840a 0x2e46250800a9633 0x1874311844515b9) (w 0x10ec2e54b938b3a 0x1b743da4b95888a 0x2e662c784ca972f 0x165a5cdc3e30995)))))))) (q (q (q (q (q (q (q (w 0xf8c2d784cf06b2 0x2d6e3298b5a973b 0x13fa5cfc1811409 0x10042ca4ba1885a) (w 0x244c4f04ba38b32 0x111c5744ba58bf6 0x13425d3c57716fa 0x2dcc2654ba987da)) (q (w 0x1cd639a81cc9757 0x192a5d5c5fb1755 0x1ad25d6c66f0616 0x48c0054baf8c82) (w 0x40a5d9c1271763 0x2ebc5744bb5820a 0x19340ab8956975f 0x10245aa495789fa))) (q (q (w 0x2ede2f8861c96ab 0x16bc57f4bb988e6 0x44459d4bbb879a 0x2efe245863c977b) (w 0x2d025e0c40909fd 0x16bc2bd4bc38c0e 0x2f162fd892f15d2 0x54c0aa80f1021d)) (q (w 0x14a429283d281e3 0x178c2268b22978f 0x194434a4b238bb2 0x1c3438d82789793) (w 0x2f2e0978ba88e37 0x15725e6c12f09a1 0x97434d48ef91de 0x15743cc86aa979f)))) (q (q (q (w 0x8fa3ccc5130746 0x181c3594bd1805e 0x122c20489de97a7 0x164a4efc4fd09fe) (w 0x28da5e8c59517a2 0x2f562d68acf097a 0x2b1434d835117a1 0x17f42ec43518b2a)) (q (w 0x2f662db83d297af 0x178c30280630515 0x16cc2c94bdb8bb2 0x2da62d98b6897bb) (w 0x28da5efc1331751 0x16b45678be18982 0xf3c2db8a3697c7 0x2f9e51a8aac97cb))) (q (q (w 0x1a5a5f4c5fd0c4d 0x26ac59a4beb8cfe 0x1ae25f6c69704ca 0x7425f7c6031356) (w 0x13f209dc0c90276 0x16b41a84bf182fa 0xd74177835a97e7 0x19d41b9869497eb)) (q (w 0x19d41d586b697ef 0x200c4d7863897f3 0x2ff62cd859297f7 0x1a4c5ffc59b0b15) (w 0x300e19c867e9803 0x180c602c3b50d71 0x30263398692980f 0x18a2605c5b51571))))) (q (q (q (q (w 0x2f3e2fd85b9179e 0x87a606c03902a5 0xa841754c0f8cea 0x16fc10d867e9823) (w 0x15b42ed4c13947a 0xecc1da821e982b 0x30661ea8b5c982f 0x193a208c48d0821)) (q (w 0xb9c3174c1b894a 0x307e08b81cc983b 0x3086226844909f1 0x308e335830b0c99) (w 0x14f2612c48b1559 0x199c56886b50762 0x30a630486b4984f 0x25941e9860715a1))) (q (q (w 0x15b42f04c2b893a 0x30b62bb8b688bc3 0x18d21a8c57706a1 0xf9c2c946358746) (w 0x30c620e83d2985f 0x161a619c2a50515 0x134261ac3d50ade 0x28f2480c3e91202)) (q (w 0x30e61e98c378ce6 0x11ba61bc3cf186d 0x12f41e94c3b8146 0x30fe051800a987b) (w 0x1d9c20b4c418152 0x2cdc1e9476792d2 0x259459c83d2966f 0x2404597846c9673)))) (q (q (q (w 0x13fa597c3e71296 0xbcc31d4c43978e 0x3ec2684c458cb6 0x2cbe57783e7165e) (w 0x311e1e783df16b9 0x178c624c05f08d5 0x2f5a626c42b1897 0x24040054bd7883a)) (q (w 0x41e0838102989f 0x1d8a628c6530d51 0xf3c29e47118e22 0x169411385888ec7) (w 0x314e204846a844f 0x198262ac3d50b0d 0x13ba62bc75d0fce 0x13b262cc8070f12))) (q (q (w 0x12cc62b4c5b9676 0x10ac2354c57864e 0x28462518a1098bb 0x317e24c86690c91) (w 0x315e3558c570d49 0x189a630c41d08d5 0x16dc57f4c638892 0x133a633c3d318cb)) (q (w 0x16b41a84c698946 0x31ae12e862c86a3 0x31b631582a70d69 0x1e42637c3df15f9) (w 0xcac18a47918892 0x318e6318afe98e3 0x11ba3c8c7911449 0x17ec3154c738812)))))) (q (q (q (q (q (w 0x28d62238a3498eb 0x1f9a180c72f0601 0x166c57f472f8eba 0x11ac1ea841b0b0e) (w 0x9dc2e84c7788da 0x8f611e8acc98f3 0x2a566c4a517e1 0xf445e14bf19796)) (q (w 0x31ee1be869a9787 0xf845ee4c7d8b6a 0x31fe12a823e97bb 0x188a640c3d10c1d) (w 0x12242a0879d8f3a 0x32160ba81e29907 0x321e1ef84a30995 0x311a644c1230299))) (q (q (w 0x24044ca4c8b8c62 0x250c1c84c8d87be 0x323e1ef84ca9287 0x311c4a64c91893e) (w 0x325628f85609927 0x2ab264bc6750d2d 0x45c5374c998976 0x327635686929937)) (q (w 0xe4264fc5b70c4e 0x1cec1a34ca18dca 0x1b8637085869947 0x2cca652c2ab0d69) (w 0x13b2653c65f0cba 0x3ec0054ca982c2 0xfa42684cab8056 0x1db457b84d0995b)))) (q (q (q (w 0x32be2bb85e295ef 0x1b6a658c3a30d55 0x1b62659c16302ce 0xf4a65ac16502d2) (w 0x158465bc5330a5e 0x32ee22085f89973 0x29e453d82670d35 0x9c1648c7e997b)) (q (w 0x13fc07f84f8804f 0x198e39786628593 0x35406c825f14f1 0x6f407981c08e5f) (w 0x99c202801c81e7 0xaac35c4a7981ba 0x96c1214c7f854e 0x2df42bb8b248487))) (q (q (w 0xc2c335864a964b 0x103620685ce997f 0x18aa56ccad914ed 0x5844d64cc1854e) (w 0x330e504800a935b 0x33160ad854f039d 0x11b2663c0bb08d5 0x13f2054c3e90152)) (q (w 0x2f8434943e992ca 0x286e50d84fc97c3 0x2a609cc13146d 0x1da205bc0b3016e) (w 0x32ac26847698e1a 0xb7c3154cc98996 0x1ca639482be9997 0x1c8650382730e41))))) (q (q (q (q (w 0xc52666c0f90015 0x193c3248ccf865e 0x3f625180fc99a3 0x193a669c5ef0d4d) (w 0xcbc3274cd5893e 0x193a66bc49f0c92 0x336624f8cd7062a 0x164c2cc825b047d)) (q (w 0x33761f384d099b7 0x53a391c7230721 0x128c5da4cdf820a 0x338e2b685d099c3) (w 0x336a05ac0b50ffd 0x113430947ff87c6 0x178c61985d899cb 0x339e1f385989867))) (q (q (w 0x336a674c3e307a5 0x8944e04ceb87ce 0x113429e4ced845a 0x18e2677c6b70d6a) (w 0x1d1431e4cf18ade 0x10242f285de8e8b 0x1c4638883da99e7 0xaea67ac7d90c79)) (q (w 0xbec1a14cf792c6 0x33ee50083d299f3 0x15c267ec40109a1 0xcc41bf4cff8456) (w 0x300a680c69704ca 0xf3463746af8d5e 0x5e429584fe9807 0x2bfc200846c9a07)))) (q (q (q (w 0x148c59083e895ff 0x16b42ca4d05879e 0xbc41ce838c9a0f 0x1b4c38b82329a13) (w 0x34362db86269a17 0x87c30183af0d69 0x1a5c13289270652 0x199c32586490202)) (q (w 0x176c22485e29a1f 0x22c04c880c9a23 0x214404388129a27 0x11e44094d139a26) (w 0x345652586230912 0x269a68bc47d0c45 0x7c44084d198132 0x192268dc891109e))) (q (q (w 0x56441d4d1d893e 0x156a68fc87b10a2 0x17fc2ed4d218a26 0x344462f83d29a47) (w 0xca410f89270502 0x192408082650d2e 0x37468d4d258c96 0x235c68a4d2783ca)) (q (w 0x1c144d488971122 0x34560ee8d2703a2 0x21844298a6710a9 0x32344318d131a2a) (w 0x4440a3856901ba 0xefc1de8cfd06fe 0x349424f84050b36 0x176c20482b10556))))))) (q (q (q (q (q (q (w 0x348c2458d0f0bc6 0xca410f89270502 0x40434982650d2e 0x150a646c64b0c92) (w 0x34562b08569034a 0x2232692c47908bd 0x1b345494d2988f2 0x27d64fa86c09527)) (q (w 0x34ae4468099109d 0x1e5a696c6d90e39 0x1c4c2ba4af795ee 0x34c6207888e9a5f) (w 0x6160c281890015 0x95c194834d0701 0x95e2bb85988313 0x19f21a6c5770b29))) (q (q (w 0xdc0a6438193f2 0x27e63048cca806f 0x9f4699c6030bb5 0xe061c0867a84fb) (w 0x19ee23d8489114d 0x208642384df1041 0x34d645a84df1055 0x117a69bccfd0b81)) (q (w 0x1ea42b94d398eda 0x103c22e4d3b8dba 0x34fe1ea84629a7b 0x10ce2808a1f0865) (w 0x13ac1ea8b1f0f0d 0x350624d83d2963f 0x21ba6a1c6670d69 0x1845024d458ade)))) (q (q (q (w 0x183e226860e9a8f 0x150a586c6511619 0x1ada6a4c3cd079e 0x4d2307c6b50c1e) (w 0x2a6a5c4cf005a 0x13fa6a6c0a70142 0x15a26a7c42d0302 0x3c0194d5183ca)) (q (w 0x11e42ae400f87fe 0x354e2ce861e8067 0x5326aac2e9043d 0x2cfc4f04d578076) (w 0x16b43144b3f8bf6 0x33063048cc09ab3 0x356e33a83ab0d69 0x9926aec9af0c7d))) (q (q (w 0x17ec35a4d5f8ce6 0x358e20784ee9ac3 0x129c5ae800707dd 0x1b142f38aa49acb) (w 0x359e1d986b6954b 0x2b1e2bb8ac71919 0x214a6b4c2730b99 0x16d42ca4d6b8a12)) (q (w 0x35be251800a9adb 0x1ae26b8c42d0015 0x128c3274d738a06 0x35de2d983d29aeb) (w 0x13426bcc0650331 0x109c235435986b2 0x35f6056846a9af7 0x22fc46086cb11a5))))) (q (q (q (q (w 0x292e5258890917f 0x23de2b788f71009 0xc6a62cc16118b1 0xcbe19786450202) (w 0x35fe26584011559 0x333a20bc769082d 0x133c32480f906aa 0x2bfa3b4ca9f0932)) (q (w 0x16e43164aff879a 0x307e0f38c1e999f 0x360626584010d35 0x21a26c1c6010d71) (w 0x177a439c87308f2 0x14842b24d8584d2 0x362608481549b0f 0xf4a6c5c09910d1))) (q (q (w 0x130435746798cf2 0x3e125800e8d5f 0x281a125c54f15ad 0x1b0c6284a078d8a) (w 0x27f636289fc95af 0x2cf253fc54d14fd 0x154457a4b3d8a9e 0x2c162a68b0495eb)) (q (w 0xca48dc54f1235 0x70c69340338d9a 0x2aee3648aba98a3 0x1b4252fc6c314bd) (w 0x1b3456546d18d8a 0x93e364824e9597 0x2fe05f80050181 0x131a060c6cd0fa5)))) (q (q (q (w 0x1b145dc44c78a6e 0x2ee62a48d248fa7 0x2d6a019c5490065 0x15245654b5b8d92) (w 0x29962a68a649597 0x2f123ccc6c70f31 0x1b143904bc5879a 0x2e4e3648b928e43)) (q (w 0x27636a86ef0139 0x1bbe54f86810c95 0x18b25a1c0251685 0x15bc2c44d2585ca) (w 0x18461e686109a4f 0x17026c6c3ef09a1 0x7d441c45c18c22 0x16545d185c283eb))) (q (q (w 0x363e23c84608c23 0x1cf6385873d06d9 0x234e463859d11a5 0x176c2ec80670515) (w 0x205c23e88a09b23 0x36561d18ad69b27 0x184a6cbc1291045 0x23326ccc5db1a22)) (q (w 0x13c2466c8c30b3a 0x103c2e84d9b881e 0x367e25e84ce9b3b 0x10a6d0c0f70325) (w 0x114403e4da3880a 0x369e05680d69b4b 0x30a21b5c36b11e5 0x345a6d4c6090702)))))) (q (q (q (q (q (w 0x243c0644d178b3a 0x36ae25e867e921f 0x304a6d6c65310e9 0x16743454c138982) (w 0x36c624f802c9b5f 0x2c4a6d9c1150db5 0x10b45724b138916 0xe061c086b495cb)) (q (w 0x19f26dac47d140d 0x320630783811902 0x2b5a2e0c5c10c59 0x1aa23fcc6c30ff2) (w 0x1e243fb84ed161a 0xd12586c80711da 0xdfc34b4db785f6 0x29ae53586b69b73))) (q (q (w 0x55c24587450725 0x246a3a2c4ff09f2 0x1a6a6ddc0890e12 0x56441e4dbd8b72) (w 0x37060e7891b1b7f 0x15bc6b487db0c75 0x16b45e847db85f6 0x2f262cd8bc89b87)) (q (w 0xe3c13981591085 0x37043808945071a 0x1d1e13987469b8b 0x371e450840f1159) (w 0xd0a6dfc16b1b7d 0x15bc1158d6913da 0x12bc59549ed85f6 0xfd412885ab087a)))) (q (q (q (w 0x16342e8863f0c76 0x9cc4f682bb0b12 0x1ef447a89550ade 0xd0c39987d90e6e) (w 0x30a24f6c22b05f6 0x8ac4814b2b8d22 0x372636588ee9207 0x209436584df14c1)) (q (w 0x23c26e5c1dd10fe 0x5ac41a4dcd8d96 0x56c41b4dcf82c2 0x374e4bd8a7e9ba3) (w 0x375615e89151235 0x117a4cec22b1339 0x375249ec2bd127a 0x33dc3604dd5810e))) (q (q (w 0x23526ebc22b19ef 0x10a46bf4dd98802 0x19342c780f90016 0x13045298db111aa) (w 0x293c5028dd907a6 0x376e24f84fd143e 0x3776019809911d5 0x201255ac5511569)) (q (w 0x56460f4ddf8d8a 0x378e66684ce9bc3 0x85a699c2811a65 0x4d26f2c249064a) (w 0x24002837b06e6 0x292c33a89909bcf 0x6dc03c853a9bd3 0x235c44b4deb8376))))) (q (q (q (q (w 0x21c411588c29bdb 0xbb26f7c2bf123a 0x179c6b44df184ba 0x35412f82ec9be7) (w 0x8042b442ed81b2 0x250e4a184ee9beb 0x37de15882ab01b1 0x73a6fcc5030379)) (q (w 0x37526fdc16b010e 0x143c3ae4dd584e6 0x2ede23f8bb68ebb 0x1d826fec2911b31) (w 0x178a6ffc5110a1e 0x136c54b4e01885a 0x1d76288875c952f 0x8c2701c7a70ae5))) (q (q (w 0x9ac36e4231802e 0xd941b086dc9c0b 0x6da704c5f31c0f 0x8ac2c44e0b80de) (w 0x383e040846c9c1b 0x2a708c08118a5 0x1ef42e64e1382fe 0x385e284855c9c2b)) (q (w 0xf7270cc4270591 0x10a465543dd8eca 0x38762138ab29c37 0x1b3a70fc42908d5) (w 0x16b434a4e2182ce 0x8d611a8d6c9c47 0x35b62f38e151bbd 0x26c2650cca10d81)))) (q (q (q (w 0x10742ef4e258b36 0x177a714c5fd1c4f 0x13ba715c5fd0842 0x385a716c6ab0b92) (w 0x1b3a70bc6c50912 0x9a41684e2f8236 0x441fb87569c63 0x110c02384b901c2)) (q (w 0x7342ad855d0d52 0x1fdc0d181a1039e 0x1d0437d86e31272 0x564289838f0e92) (w 0x11e363854b0746 0x152c0b585090e69 0x1e0c53f40e18d8e 0x110e2858ca88343))) (q (q (w 0x2efa25cc4af0cc9 0x16dc31646fb8ca2 0x1d2633386b68e83 0x36ba5dfc39f0dad) (w 0x1c2457a4daf8d92 0x38ce28588ee8e13 0x16aa71ac3d517fd 0x38de2c4858d07ea)) (q (w 0xd0a71cc44d07a5 0xd2271dc3650446 0x388271ec2c10396 0x88c36b8e2182c6) (w 0x342471e83a10452 0x1cec4b18aab071a 0x270271ec6c10dca 0x4647174e3f86ca))))))))) (q (q (q (q (q (q (q (q (w 0x39062ba85889c5f 0x27d22acc4db0ab1 0x181c1e949f584e6 0x18ec25c863e9c87) (w 0x39162bb8d0e8973 0x85c2b886570c75 0x23436c4e478f4e 0x19b435b4e498126)) (q (w 0xa8415585de9c97 0x18b43058bd89c9b 0x9cc1c6460b8c56 0xf5c23a845c97b3) (w 0x393e3b587610832 0x1ad2728c07701b1 0x2ce2729c3350662 0x1f1c2fc4e559716))) (q (q (w 0x395e2d7862c8f8f 0x38da5a8c9f716a1 0x148458447b58f6a 0x396e04c891a9cb3) (w 0x27aa60dc3111835 0x1c8c48e49eb881e 0x1df4447472384e6 0xc1272fc89d1cbb)) (q (w 0x23ac2af43059012 0x1b5437c81729013 0xc16075830482e7 0x177a475c059037d) (w 0x191c6464e618c0a 0x16f434d46458c8a 0xa047304e6387a6 0x218c69589a69cc3)))) (q (q (q (w 0x10140204e65909e 0x204c23c881c880b 0x142458e467b8cf6 0x16e4174862c903b) (w 0x362e6c5884a963b 0x7421b3c367104d 0xdec34b4e678132 0x389a735c6751cd3)) (q (w 0x30c42ec4e278c02 0x1f3e3e786229cdb 0x1bd24b0c22b12c1 0x1c1208ec11d0da6) (w 0x22c40846f5960e 0x1e740194b07911a 0x142440a479d88f2 0x35ac4304e6f903e))) (q (q (w 0x39c636787c09ad7 0x3312739c1a11989 0xbbc5544e759212 0x39e62d6869a9cef) (w 0x17d273dc6e31989 0x17d635286a90882 0x13ba728c2e71ca1 0x2a74477897b0872)) (q (w 0x1dc0de4e7d8a0e 0x1400381929cff 0x3a0603c81b88327 0x35e273fc3b51cfd) (w 0x6e2741c45301e6 0x52a742c5250216 0x1c4c7204e878212 0x30361ba8c0c9c83))))) (q (q (q (q (w 0x3a2630183b51a85 0x3a2e0bf817b0015 0x6f2746c06f01a9 0xbec5544e839d06) (w 0x1b5437c81709d1f 0x11d42ac417181da 0x13bc20884ec8ab3 0xdec33586968dab)) (q (w 0x27c64f885ce8df3 0x229e45285e7114d 0x1a561be85b50d29 0x6e2748c5050ec1) (w 0x1b62156c3b9055a 0x2a4a749c16d02de 0x20e25fec3d517fa 0x18047364937926e))) (q (q (w 0x30dc7314e6d87a6 0x3a561d7821e9cc7 0x87a1b7c70706dd 0x39f43b0470786fa) (w 0x24c0e481cb0db6 0x9cc55f4e97811a 0xc3e177830f10f2 0x2b4a55fc1eb1071)) (q (w 0x10542784ad384e6 0x100c0a94e9982d2 0x3a76150821e9d37 0x8ac6934e9f84c2) (w 0x39d673a878a9d43 0x220c42c8dfb1035 0x21446fd88129037 0x3a8e11f86109027)))) (q (q (q (w 0x2182069c0d308a5 0x2c12752c88b1236 0x11ec4c64b059cea 0x21ec04c884c931b) (w 0x3a9e0f58a809ceb 0x291e13485e5148d 0x202e40781591015 0x35a240dc81b1161)) (q (w 0x7bc41348b18ade 0x209472d882283df 0x22a2415c8291056 0x342a414c82909be) (w 0xb6431182bf0b4e 0x3aa626f88889153 0x4ee48486f30275 0x2092755c373192d))) (q (q (w 0x37ec40f4ea99d52 0x264662481f9116 0x20c2756c8491156 0x156c2ae882908f2) (w 0x22c40a48298aa6 0x109c6194831913e 0x346468f8aa09d5f 0x198e25a86629d63)) (q (w 0x23c2759c5fb1b21 0x111c0344eb588f2 0x3a9675288b69d6f 0x20867548ea71041) (w 0x203a038c07101ad 0x734043881502d6 0x204c44f4eb983a2 0x386c4a5481390f6)))))) (q (q (q (q (q (w 0xf9c47e8aef16be 0x11e440448fd8c22 0x1e5c23d8d389013 0x386e14485e29a73) (w 0x23e2652cca50c1d 0x367c33e4ebb8b3a 0x11fc24286629b3f 0x37345308abb0fd6)) (q (w 0x21f2331c59d11da 0x22a275ec83702b6 0x4a460648a9802e 0x276e2ce89da9d7f) (w 0x9025cfc42d173d 0x17cc0604ec1805e 0xdb439f870f0796 0x239c47c865d0cbe))) (q (q (w 0x1f2c2ce8bb70fd6 0x16743e7436d91da 0x22044fa88c28797 0x59c0b188a88e7f) (w 0x12244d381cf057e 0x1b8c0f8808705b2 0x9cc65047cf900e 0x276c3e748a98746)) (q (w 0x23b436087cb12c6 0x239e16c8c828f9f 0x20f654088e11079 0x27ba4efc56f13bd) (w 0x179c3fd49ef84e6 0x8dc13085949907 0x241648282bc9d87 0x2aea6fbcdf70c19)))) (q (q (q (w 0x372c4444ec58ca6 0x368e1338da29113 0x37b26d2c2b11b49 0x153469e4dcb8566) (w 0x110e2a384429a7b 0x3a626f6c54b1d4d 0x1b145db4e998a9e 0x2a5e2a48a96976f)) (q (w 0x385a6a9c6c91aa5 0x1b2c2ac4e178a8e 0x1b2636489da8ab3 0x1cd24edc21d1b51) (w 0x15246ee454b8a96 0x11e0f580468e6b 0x346240ec6c71039 0x15443844d198aa2))) (q (q (w 0x4ee0f6813a8aa3 0x2a5a384cd7b18ed 0x15242ac4a978d96 0x31de2a68d628ab3) (w 0x1e726b1c54f1bf5 0xb9c305479d8d9a 0x151e2a3881c9b53 0x36ea36ac54d0da9)) (q (w 0x1524727454d8a9a 0xc3e2a7830e8a93 0x22ca2a7c47b08bd 0xa9410f481d9aa6) (w 0x275e1ea89d69b77 0x377604381e91989 0x37cc49189211a75 0x11f43904d3b8bce))))) (q (q (q (q (w 0xc0600183008e43 0x231a2e0c5c10c55 0xf545944dfb8cc6 0x177c162846a9c9f) (w 0x337412d88fc9d4f 0x1c8247ecc2f19ce 0x5641c7472185b2 0x2e6c1e94c2f8746)) (q (w 0x36562868d949737 0x20dc40780871989 0x41194ec790fa 0x91c385872d0e2e) (w 0xe4416082990642 0x2554139891d15a6 0x5ac3808705128a 0x22bc40e88b48003))) (q (q (w 0xcc4a08c768467 0x214a382c1610a16 0x2132385cdcf1b7e 0x22c48e47179d8e) (w 0x20760f885408e5b 0x213a45ac12d12e1 0x9641204ec783de 0x2274762889884b3)) (q (w 0x7e60fc88109d8b 0x3b164498ec5112d 0x209a6fdce5d1bf5 0x3b167628e5d89be) (w 0x2a2a3c6530a8d 0x284427e84f900ca 0x29846fd8503093e 0x37ee7628631112e)))) (q (q (q (w 0x15141aa84c10c99 0x3b1c6fd4545899e 0x2fd26fdce5d0786 0x194c31e868b0442) (w 0x227444c859d1332 0x1f6447687eb1126 0x225c40187ad153a 0x134426783d50916)) (q (w 0x30525facdfb0252 0xaec2c4889504d2 0x89416b85e50bce 0x26a44aa88f51246) (w 0x22742ce8ddf06da 0x218c19e81371126 0x310a112c3c11bf6 0x89444b42bb8302))) (q (q (w 0x8b40b686ce844b 0x2edc4cc84ed12d2 0x201c4d488f50f12 0x16746ef80450a12) (w 0x227443c800b111e 0x136c26a88631126 0x13441ea848b1422 0x89409484cf093e)) (q (w 0xf046fd83bb17ea 0x25bc2804225912e 0x20e21b6c0a30852 0x61442781eb1d16) (w 0x248e2f286ba830b 0x25be1ef895107a5 0xdb44468d2b1011 0x239c4088a9b111e))))))) (q (q (q (q (q (q (w 0x209c427859d09be 0xdb6088889310f2 0x220442b8a9b115d 0x218c098836c9013) (w 0x2a6c44f436d8776 0x4a41b648af90f6 0x1b6c2428e9086db 0x137c089855f0ab6)) (q (w 0x1bc73f82ec91cf 0x140c2858839040a 0xae45554bf58ab6 0x1c4474b899901ce) (w 0x209c5fa84d509b6 0x396c040809311ce 0x1b8c3d688111236 0x200c3e78e7d0f2e))) (q (q (w 0x5ac54d88ed100e 0x224c43c884f111e 0x31723e7c04510c6 0x2d3c73f4bf58146) (w 0x305606a82ed0076 0xeec1e1833d0f9d 0x1dd46c747cf844a 0x25bc4038d2b111a)) (q (w 0x133c268849707aa 0x8941b683c30f9e 0x28c60a436d90c6 0x393c23047cf80de) (w 0x34ac44681d308f2 0x7ac0b588390f9e 0x20441e18ec7109e 0x1f2c37187750d92)))) (q (q (q (w 0x21e444788ed100e 0x30560f288631126 0xf2a62ec1f9104d 0x18406c847905a6) (w 0x1bc3e784ff111a 0x213c0f588390a56 0x224c1e18ec71a36 0xdb460a81e50aa6)) (q (w 0x4721b6c3bb044a 0x246c049808d11ce 0x201c73e87970dc6 0x4760b58a9b11da) (w 0x102421389ef1129 0x156c331850309fe 0x2a743dc88ed0f2e 0x209c09489708797))) (q (q (w 0x3ad444647cf89be 0x47444787cf0796 0x1a7c19e83c3109e 0x2c06f887910c6) (w 0x39fc5c481ba81bf 0x47601c803b169e 0x87c03b83b5036d 0x4740a5837106ea)) (q (w 0x4840f58839020a 0xf0c7638d1b109e 0x224c00580df03ca 0xdb41dd82250aa6) (w 0x414102814a81bf 0xdb6082811c8297 0x2fd42348c351129 0x16743318eb5111a))))) (q (q (q (q (w 0x2e4a1bac8030f5a 0x13b42aa861d0b8e 0x136c26a859d09e2 0x22642b78a308797) (w 0x15b41e5888f093e 0x133c1ea848b0b0e 0x137c413812909a2 0x1eb4364881106ea)) (q (w 0x201c40187cb0f12 0x1674431869f11da 0x19402e80631126 0x3dc51c437582ae) (w 0xdd4234c00b0797 0xec5a786ba86eb 0x36406a82ed054e 0x23b43e58d530bca))) (q (q (w 0xb5c16a873c85db 0x2aec192865105da 0x4dc2ce833d11f2 0x23b43e586c91022) (w 0x13b2176c89310c6 0x1e2417685571626 0x7ac41c81e5100e 0x7ac41c8181111e)) (q (w 0x1741e18ec7109e 0xbb61ba815700ae 0x11a2192cabf109d 0x96406b42ed85da) (w 0xbb406f42599532 0x208a06fc897044a 0x89608881291042 0x208c75488e11a69)))) (q (q (q (w 0xe2a176c1110252 0x127c41788330ade 0x13f4204842d0916 0x3aa42958aa109fe) (w 0x44409482251046 0x1f643dc88070dc6 0x2a846cb4375953a 0x126432644698222)) (q (w 0x1aee10281b68aaf 0xc9206fc3c101bd 0xcb40f283c31c16 0x13f2410c31b0656) (w 0x366c44648238a56 0x352419c895111e 0x1343b348e78076 0x6fe19681be93df))) (q (q (w 0x316a196c0e913f5 0x444518c8070f12 0x3a5c48d4abf9542 0x37e06f889a9627) (w 0x2e2625383cf1b19 0x225260ac0671891 0x30d6449889911ee 0x213a624c77d1139)) (q (w 0x4c469ac8791536 0x38444464d8d8222 0x15bc72d891b0ba2 0x21e444a884f04e6) (w 0x201c37183c31b1f 0x365e4318a9d0f72 0x366e08881311011 0x133c1cc8b21094d)))))) (q (q (q (q (q (w 0x215c590c16b0722 0x230c1398d9b0786 0x230e43180091102 0xf0c1398b2110b9) (w 0x36346cb88871196 0x29842818c491186 0x218c36086e50012 0xbb609882ec90bb)) (q (w 0x1b8c443cd8f1131 0x230e54e87b9100e 0x202442b82ff1625 0x230c39f8881118a) (w 0xf443ca86b70732 0x12f425d83c3079e 0x136c17684cf094e 0x1b8c42e84df09aa))) (q (q (w 0x218c06f8009100e 0x2e24267473f8776 0x246268d8d1013 0x1cfe1dd873f0af6) (w 0x1cfa42ec1111a69 0xc3c427473f8782 0x2b4c43048c3912a 0x139c4f848c5919e)) (q (w 0x9cc4fa8aab0732 0xf4a465c2ef0a06 0x103c69f49f18fd2 0x300c43d8e7509a2) (w 0x2b4e441888b13e2 0xba41ad88cb1035 0x182454c821f04ba 0x27c467e86270c5a)))) (q (q (q (w 0x21745698c49170a 0x15e406f877d14c2 0x1ee440387750dc6 0x27fa465c863153a) (w 0x142454cca3102d6 0x2a6c0738e9695a7 0x1b8c46288611d4a 0x231636086e5100e)) (q (w 0x2144589cc0313e1 0x2c865188a6502d6 0x18b440986091aa9 0x27c467e8c0316e6) (w 0x1b8c59085551a7a 0x13441ea88070eea 0x246c04080d48aab 0x27c4037803b040a))) (q (q (w 0x210c417881b10b2 0x2b4c4628b850aaa 0x133c24588790886 0x137c26a84db05da) (w 0x1e241e187691196 0x218c2bc88070dc6 0xf0406f83bb0e7e 0x1b8c1768a988e7f)) (q (w 0x1df426f8509100e 0x22aa409c3bb10f2 0x218472d881f17ea 0x218c40386e30786) (w 0x204c1dd873f10f2 0x278453a892e9027 0x200c53087ed0a06 0x10ac60a85de903f))))) (q (q (q (q (w 0x13445b983ef105f 0x207c37184df05da 0x37c40985fb100e 0x1cfe1e083bb0e7e) (w 0x1b8c1e188871125 0x218c54e87b9100e 0xc446ba48138776 0x1cfc2bc800b110f)) (q (w 0x284400548139026 0x277415189da94eb 0x5ac4304a999d66 0x102453384f11116) (w 0x133c24583c31866 0x201c371878905da 0x312426f857b1532 0xeec39f857b1532))) (q (q (w 0x1cfc53a80df1026 0xf342248a248e7f 0x1cfa409cafd08ce 0x17fc665473f8782) (w 0x1cfe39f888e94eb 0x2b4e4ee82a31d65 0x2252590c3d516e9 0x140c4d787b913be)) (q (w 0x29844018a9d103e 0x2e4240fc8931132 0x2fec2b78895085a 0x140c27e84ff0916) (w 0x27424efc65314c2 0x10b42ec84ff0bca 0x122c5fd856f112a 0x209c0058129099e)))) (q (q (q (w 0x15ec4ef84df0f9e 0x23b43fb889d0ca6 0x14023e7c8931132 0x1cfa4e8c8b51ae2) (w 0x207c39f47cf8f9e 0x2dca40fc0df0f9e 0x125c4b783ef0bca 0x15bc26784d11ad2)) (q (w 0x226444a800b06ea 0x2a743dc889310f2 0x218c06f857b1532 0x207c26f83c3116a) (w 0xdd639f83bb0f9e 0x13f4267852b0449 0xf041ba47cf89be 0x207e39f8a4d06eb))) (q (q (w 0x8942bc852515b5 0x127c26789d10262 0x298440384df0dc6 0x140c39f83750776) (w 0x4c43e74225903e 0x2984371849f099e 0xeec40f8503100e 0x89639f8375044a)) (q (w 0xf62dd803d080d 0xdd626f82ed099d 0x129c1e783d10f29 0x1b8c72f837501fe) (w 0x89406f83bb100e 0x63c0c8800a8f2b 0x22742898838831f 0x207e1e088628f9f)))))))) (q (q (q (q (q (q (q (w 0x227444a88a91071 0x6040ab881f10f2 0x1e540c788b50016 0x2754112418f844a) (w 0x6623cac18f0af6 0x273426780ff0786 0x1e561dd82250f2a 0x2754454c8b50015)) (q (w 0x15ec112818f0f2a 0x1e560888e64831f 0x224c43c88b11131 0x1ee443188b1912a) (w 0x125c5a085e5153a 0x2f0c1e08cc314da 0x273619883b692df 0x298428188b512dd))) (q (q (w 0x63c39f83bb044a 0x1794458496f81be 0x1ee427a84971682 0x218c2348a9d099e) (w 0x25bc26f83c30782 0x1cfc1dd822502ae 0x5f41db4469831e 0x13dc0058b3f0d72)) (q (w 0x2a644ea85d91996 0xeec39f84690bf6 0x89406f857b031e 0x2dfc1e188ca831f) (w 0x63c1dd888f1892 0x231444544698af2 0x100c5c7881a89eb 0x21e44f885551056)))) (q (q (q (w 0x17427a8b851412 0xf0c0ca819900ae 0x126451884d10a12 0x24241ba82ed0916) (w 0x8940ab80df0d82 0x218c0c7888f0af2 0x136c26a84df0776 0x63c11280fd08d2)) (q (w 0x2982176c3c10af2 0x140c26781291cba 0x127c005806509f2 0x63c2bc82ed01fa) (w 0x151427c40fd844a 0x177c2fd85fd093e 0x2c03280630302 0x3f406f82250aa6))) (q (q (w 0x8941e5873f031e 0x154c5ac8d1a81fb 0xdc4410835a831f 0x36412c818f0776) (w 0x2c404806f0146 0xc942a98d1b03ca 0x8961e18ec70252 0x226444785471139)) (q (w 0x346c0f28deb0732 0x53212cc3250aa6 0x9640828129023a 0xc94112810515f2) (w 0x154c1e18ec71a36 0x47607e81e501be 0x4a40058a091011 0x3b1c0948a391d8e))))) (q (q (q (q (w 0x47607e811d0786 0x37e2112c50918b5 0x122c65084ed0732 0x230c44a864f04e6) (w 0x5ac54e897b0af2 0x10245d24259909e 0x122c27684f10a06 0x89444e8259099e)) (q (w 0x21e4447884f02d6 0x9660378a9d12f6 0xbb64f88cfd125d 0x37c005812904b1) (w 0x154c68d8ec703ca 0x96607e83c3064a 0x964188812119c1 0x218c76383250776))) (q (q (w 0x96608e80fd0786 0x2c4c327848b1065 0x24c444785791186 0x223c112889d098e) (w 0x35e4031812901be 0xc9476381570016 0x3f40c28a9d12f6 0x9641e188630796)) (q (w 0xdc40c7411d823a 0x90469b835b0c5a 0x3b1c06f8129181a 0x2c1dd882103ca) (w 0x3f42a983c31a36 0x2b6a0c2c11d116a 0x1404295842d0af2 0x1bc742849f09fa)))) (q (q (q (w 0x154c68d8ec703ca 0x4845da418f864a 0x63c00584a50622 0xf0c1928ec7030a) (w 0xc9449f80fd023a 0x3f607e811d0786 0x204208eca530a75 0x3f2090c83903ee)) (q (w 0xbd467640fd8782 0x63e07e889a830b 0x155a0fbc1331959 0x18423642258cda) (w 0x9663348a3c8483 0xc465008d41099d 0x2ab21bac42309f1 0x12fc0a643cb892e))) (q (q (w 0x87c173807088d3 0x62c52e40718146 0x13d620083ee898f 0x13e21bac37514d9) (w 0x166227bca6d085a 0x15165d483ed0056 0x8fa2a3c1110689 0x101c4d282c70042)) (q (w 0x862d7862d0b2e 0x2532163c3bd10c5 0x304c51e455587be 0x51c4b68d488aaf) (w 0x2bbc51e466d840e 0x1c8239fc4bb0982 0x75427e47218116 0x127453641d5899e)))))) (q (q (q (q (q (w 0x2c40f1449d87a2 0x20ae0958c689043 0x2e82461c1db19f9 0x97c01f418b8316) (w 0x235201fc62d080e 0x288c32548c599d2 0x333a465c69704ca 0x370c2d6859504aa)) (q (w 0x806100856484ab 0x24c658184991559 0x334224eca0d0939 0x1f324b7caad0aee) (w 0x12ec5a649a5962a 0x54c199810e93a3 0x17ec57449df829a 0x28e61b388669463))) (q (q (w 0x31da217c447085d 0x1b0c0b08a4d9546 0x20e444a888d113a 0x77444d8879111e) (w 0x224c4ce886694bb 0x26760ee884f1a56 0x2bbe014802509a1 0x234636186c511a1)) (q (w 0x2a6c4d380891029 0x299442c4b1583ba 0x22ba5c2c85310a2 0x13b2457c1dd162a) (w 0x1e0c58ac1dd02d6 0x22bc5c24b8991c2 0x132c088897d0916 0x32dc2008cfd0b6e)))) (q (q (q (w 0x140c0f2820914e2 0x4442458b88915f 0x218445b84cb171f 0x22bc65b840119fa) (w 0x140c2b48a7103ca 0x224426f88f8915f 0x77451c889b104e 0x218c1728810916f)) (q (w 0x20e442789ad15ea 0x373c4a14ba19b9e 0x213a5d2c1dd081e 0x79e41c882703ce) (w 0x7740b083a31285 0xe244fe4943881e 0x1e243fb85cf18ee 0x377c40388ed0f7a))) (q (q (w 0x2ed60ee85e70d8a 0x32a2601c1dd14c1 0x7f42b44c139546 0x77473b8b0c9893) (w 0x11345298542961b 0x334262dcba70aee 0x2a7424587b919c6 0x33860b08b0c9997)) (q (w 0x225441c82731285 0x218c4468503111e 0x338e624889d078a 0x177c31585b91821) (w 0x2af42238be9144a 0x12ec2b485430406 0xf146a48c5b155a 0x338e6718c4919db))))) (q (q (q (q (w 0x18aa5d2c2731749 0x150c0f28abd1742 0x1b9452e89310ad2 0x225463b878b1212) (w 0x352444683831b9e 0x2274447850319c6 0x87c1b983c69263 0x190415082c30d2e)) (q (w 0x17642ef862b0b72 0x2af42238be9144a 0x316c55684bb0a86 0x338c1c18d491262) (w 0x22be1c188ae9263 0x1a4c12e866b06fd 0x25f46bf8d810e82 0x2245c489a70916))) (q (q (w 0x209c4088867022e 0x7945b88503109e 0x32dc2b48209040e 0x297644781dd0782) (w 0x2c32785d300d1 0x132c016835516e6 0x2c54204848b099e 0x396c380897b0496)) (q (w 0x2fc4478a11109e 0x140c52e8863078e 0x6b410481e50706 0x223444e8cb70ad2) (w 0x338c457852f1a2a 0x14ea0d6c9310a66 0x15721aac3cd079e 0x77423d808b1a72)))) (q (q (q (w 0x24c63358ace915f 0x7741c18ccb14cd 0x224420782730786 0xf14431888f112a) (w 0x22340d68a4b1056 0x25be415896e94bb 0x224c13482d31bad 0x11345d385df0c56)) (q (w 0x25bc25d8a350a76 0xf1443183c310ce 0x6b452583550706 0x25be44e8a5d03ba) (w 0xb0252ec78318ed 0x1c960ee822b0e4a 0x213c44a816b1499 0x25bc281888f111a))) (q (q (w 0x29360ee81ad1496 0x2e9c2bb844d0239 0x2e8664c853a823b 0x2a744bd8c251629) (w 0x6b408e83550a06 0x292c4b7884f03ba 0x6b644781ad149a 0x25be0b581dd157d)) (q (w 0x2e84526c44d1449 0x1f4255fc11d06aa 0x2ae25d0c4471c9a 0x103c5da4ab98b72) (w 0x223444b8895176b 0x223c5f4c503035a 0x332e1d18ce0984b 0x225a670cb151709))))))) (q (q (q (q (q (q (w 0x332c41c4ce3835a 0x34de0d688d10a06 0x25a4697cd2f044d 0x224c65b83f1194e) (w 0x17c432e8ba710ce 0x140c35586a90bca 0x2a744b385c50c62 0x34e60ee88030f5a)) (q (w 0x7745bd8b551649 0x49474d8b74964b 0x1b725aac35d1472 0x12cc3b089691a5e) (w 0x1f4c5aa8ebb0d16 0xfc459288930b3a 0xe741d08867196e 0x171431885031a72))) (q (q (w 0x2a744bd8c25111a 0x1eb447687eb0f96 0x338c0d688d11006 0x34dc0fe85330a5e) (w 0x2b023e9c3c303ba 0x132c56d83d50ada 0x2c9458a88930916 0x14bc29987d3109e)) (q (w 0x30942818ce31a6e 0x200c3d68a9d12f6 0x226c0ee81ad11a2 0x2c962ac8ca68fa7) (w 0x8bc4cc48b99172 0x15641eb8e9310da 0x105c45c8ca7042e 0xf0c556848b09d6)))) (q (q (q (w 0x17c42f9865f02de 0x2c9442a441783ba 0x105e0b5841710a2 0x188c1e282d710c5) (w 0x2234448884f08f2 0x5ac44b84170b4e 0x25ec58686ab0d52 0x201c49c8a9d12ce)) (q (w 0x200c3d688ed0f96 0x1a8c127441783ba 0x156454984d51666 0x22442ce84791596) (w 0xe7444688971126 0x24e43e587eb082e 0x23440ee880711da 0x1f4c1aa811d1136))) (q (q (w 0x30942e281ad0a06 0x35dc349424f911e 0x2a20bc52f0a66 0x32dc08e45a7813e) (w 0x93c5f48c2d18b6 0x4446a88d348cbf 0x213c58a848b099e 0x140c66588391892)) (q (w 0x7741c18a9d12f6 0x28f43208b228d53 0x2ab424584eb0812 0x2fa454e897b0a06) (w 0x93c32f86a906aa 0x1e8a127c1dd035a 0x2fc034465f81f2 0x1aa63628896817f))))) (q (q (q (q (w 0x29e20d6c1ad049e 0x163c324424f889e 0x21b626587d38d26 0x2b520d6c1ad111d) (w 0x6b444e48b995de 0x23461048568835b 0x27aa56acb4910b1 0x11e445949eb8bce)) (q (w 0x103c53b4b0d913e 0x13441f1894c964b 0x210a599c56903b6 0x210e0ee8a651952) (w 0x20ac267813119a1 0x2a744bd88429693 0x122c447884383ba 0x2fa62bc8b4916ab))) (q (q (w 0x22345f48b551735 0x14b429885030706 0x825f4c1ad0a6a 0x16bc1f1859706b2) (w 0x227c5c488508043 0x133c088883c984b 0x210c63b848b10b2 0x1b8c54e897b1b9e)) (q (w 0x223c653c1dd100e 0x15a2671cd51111a 0x2fa46714d2f8416 0x2fa60d685350a06) (w 0x118c2e885850581 0x1dcc3de8273081e 0x1e2c3c3889512c6 0x20e44088ca90116)))) (q (q (q (w 0x16160ee88631126 0x15e42c2848b1691 0xf142b48b330406 0x16161c185350a06) (w 0x35fa4c4c989112d 0x2252599ccfd171e 0x2e3e4318e5b14ba 0x2c48cc3e51231)) (q (w 0xb2c32480690946 0x1fc10686ad0586 0x27e469286270c5a 0x373c2bc8b33171e) (w 0x840f28195109e 0x223c4c485690b0a 0x14d44a68be9111a 0xe0c0d685030a62))) (q (q (w 0x774476407f885e 0x16164c888b68597 0x166c2c28b551699 0x140c4c8844d0c4e) (w 0x28e455888668b0b 0xbbc0888b5583ba 0x12ec11284cf169a 0x26441e185850a7a)) (q (w 0x845a74585911a 0x6b403f8585171f 0x2fa653288948b0b 0x338e4c88503111e) (w 0x223269ac50317d1 0x2d242458ce399c6 0x1fc1c185850af2 0x211446c883e8b0b)))))) (q (q (q (q (q (w 0x31dc265816107aa 0x210c4bd87750916 0x7742078a9d100e 0x2644446888f112a) (w 0x227c221883a9087 0x140c421483b9142 0x34d22c2c58500fe 0x14dc5cd848b1322)) (q (w 0x1fc447888d0a72 0x338a2c2c1ad0b0a 0x15e45a4848b00fe 0x21522c2c3830b0a) (w 0x25ec45d883f14fe 0x7746538a9d064a 0x223c281888d1322 0x2242421c58500fe))) (q (q (w 0x92c42a4a7f864a 0x193a5a4c8bb1b8e 0x329e2678cd101f2 0x329c08883c11cc9) (w 0x15e4670848b099e 0x140c54e897b171e 0x161403f89910706 0x338e0ee81ad1086)) (q (w 0x122c2678129194d 0x2e3c2bc8ce11a6b 0xe0c2818b491d8e 0x1fc4218991035a) (w 0x26446718aa30b0a 0x2e3e44781dd00fe 0x2e6c0948579194d 0x20a4670848b099e)))) (q (q (q (w 0x201c4bd89391692 0x338e0ee8383153a 0x2b560ee8b1515a9 0x14dc29c850319c5) (w 0x2a8c56a4ce3835a 0x26442818b9b0916 0x2a8e0ee85370a72 0x2d246708d351d8d)) (q (w 0x7741c18a9d12f6 0x338c4468aa30af2 0x1fc4c881ad0a06 0x223c5c788430b0a) (w 0x16161728e5680ff 0x1ffa421c1051911 0x2dfc1e283d30786 0x2e9c2bb8bcb089a))) (q (q (w 0x15a4461892e8fff 0x122c46d89989187 0x225c4338ca90456 0x774449889b1072) (w 0x200c3d68a9d12f6 0x218c46183c303ba 0x14c429683c507a6 0x6b403f87ff0a06)) (q (w 0x230c4a64aa39122 0x6b455189911312 0x4445c448c380fe 0x2e6c1f1848b09a2) (w 0x21742674aa3909e 0x2a744bd84ed0916 0x140c0ee8dcf0706 0x16bc599485d9186))))) (q (q (q (q (w 0x2624427892f129a 0x140c461885d1322 0xf4a42ec07f035a 0x15dc2268b7f1546) (w 0x230e0d68503174e 0x6b4551c5351121 0x2dfc29e485d90ba 0x2b565d38577089a)) (q (w 0x211242ec85d111d 0x2234654803313e2 0x2a74403897b1272 0x140c556848b0976) (w 0x27c60ee85531322 0x223a3b1c3cd0ec5 0x1fc56a876313e2 0x27c642e8553035a))) (q (q (w 0x225c413812505d9 0x223444d847909be 0x26442818a6111de 0x7743ff85370aa6) (w 0x6b44f8885d00fe 0x44455b886a85db 0x134411083590f42 0xf8c5d1803305de)) (q (w 0x227c5a788b30c96 0x15dc46185fb0d5a 0xd660d68503174e 0x230e4978b33109d) (w 0x2986428847910b5 0x77447788c312de 0x140c5a7888f1187 0xd640d685531322)))) (q (q (q (w 0x1fc42e89f105da 0x293425d853c85db 0x1d8a1acc94d155a 0x2e9c1ac885d8ad2) (w 0x15a456a43598bf6 0x774609883e92df 0x140c556848b129a 0x1fc0d6896f10ba)) (q (w 0x6b455182ed03ca 0x262429a8358907f 0x20fc447485d9322 0x1fc17681e510ba) (w 0x2b74311483f835a 0x2b2c2ce84d51526 0x2114420855908f2 0x1e24654883b108e))) (q (q (w 0x23b440387970f96 0x10dc44781dd0aa6 0x2ab424584bb0a7a 0x140c1ac896f0ec6) (w 0x79442e85c50d3e 0x154c0d6807f05da 0x55462e4359907e 0x87c12e825f05d2)) (q (w 0x2ebc1d981b3076a 0x17ec1e98bab18ea 0x6ce29b853903ca 0x62410f803b1b11) (w 0x346c76388e504b6 0x166430186ad0c96 0x2e9c2bb87ff07c6 0x162a0c4c55303ca)))))))))) (q (q (q (q (q (w 0x167411588b71642 0x224c44d889710ce 0x1eb42a983c510c6 0x79442e83c31006) (w 0xd640d98b4f0312 0x6b403f82ed107e 0x102c48647ff83ba 0x2a4c311824b0536)) (q (w 0x16743e5878909aa 0x23b440384791596 0x774427889b112e 0x140c3ff888d1126) (w 0x79442e85c50d3e 0x6cc5a7818907e2 0x1fc176883f06b2 0x232a03fc88f035a))) (q (q (w 0x15a4336864b069e 0x25342d98cfd0af2 0x626333869312da 0x1344198812506fd) (w 0x25d4112858f19de 0x1a4c4b683c3124e 0x896415866704ca 0x15e41e189270c95)) (q (w 0x25b4333882b044a 0x93c05f800a844b 0x83c1bf8bdf0782 0x1c1442d40bf889e) (w 0x223c5c4883510b2 0x163c2688111184a 0x2fc1bc892712ea 0xcc41db82a71252)))) (q (q (q (w 0x128c25d853d19de 0x9942d6886d0916 0x1a4c4b68891085e 0x8940ca85030cce) (w 0xe0c0d6807f0312 0x21445d28858817f 0x746898dc510a6 0xedc1078863054e)) (q (w 0x113c1cc83790782 0x33bc17789270652 0x2dfc32584a30a7a 0x140c05f8579155a) (w 0x894333826512da 0x6b403f81890ec6 0x89453f81dd0706 0x6b403f81890706))) (q (q (w 0x192c25187a2803b 0x16cc67e85791afe 0x25b41c1801d169e 0x6b403f86670d26) (w 0x2fe3338ac6803b 0x76c4478b89109d 0x33f42b4811103ca 0x199c3498503129a)) (q (w 0xcc44d583b6841f 0x83c3b18cef146a 0x122c4b686670706 0x1b3444b420f8976) (w 0x224433d88ef044b 0x3174448424f83ba 0x6dc037824f05db 0x2c1d9833302ee))))) (q (q (q (q (w 0x4c409781db06fe 0x2152127c4a316ea 0x230a1acc8ad1712 0x4441ac888f044a) (w 0xdec744821e86b3 0x93c1ac88911d8e 0x2d3c2db840119fa 0x35fc245820f0a6a)) (q (w 0x25b4281801d017e 0x1fc333869304ca 0xac66d401d835a 0x15dc1f18ba309a2) (w 0x2ebc5d583d280ff 0x2b5452640bf8bf6 0x45c73241ad8ec6 0x83e0ee884f10ce))) (q (q (w 0x209a127c97d1139 0x374c54e420f841e 0x223444a8839109e 0x140c1df835983ba) (w 0x684756440b849e 0x22ac42488cf10c2 0x7420588788343 0x1ee43288ad88817)) (q (w 0x103c54e8c8314ca 0x1e8e5268be68e0b 0x224a3ffc01d10f1 0x226c44b88111a2e) (w 0x77447687cb111a 0x83a41ac2031b96 0x361415e420f849e 0x83c1058d131b96)))) (q (w 0x79412786c112c6 0x7742268447050a 0x218c12788350776 0x150c2268447050a) (w 0x32643ff87a30a7e 0x15a46a4840b18b6 0x107c88f0a7e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,220453289410566),(7,1188999232510689289),(14,1094496220117319739),(16,16175128777),(19,100067437764751),(22,1720455),(25,12987016787981905813536),(27,7416311777694326096007),(30,72845602970113498817044625),(31,72846340826363995962343558),(35,4612122900030191558685),(56,72845418394568225165762696),(63,8966176092742357532846),(78,23575750664013640577925126),(84,13892722823),(90,127007485845639),(91,113811198722191),(95,5132051341429416895469587640451260),(96,13577312604388663763017),(105,71334740848004539675189385),(111,614090803521052000414520320094),(112,309514329630138465305336471574),(120,64079857652130375701569672),(121,8117414157133615882380),(126,614087779472288341232139903070),(131,64383048328715367900954771),(142,623995230714383416589069009102),(144,85771571437601),(157,8782516118010110126727959729545230),(165,55616380669045303061651592),(184,25087350714439489479065606),(185,27202970889757340920266758),(194,2332732137901572505995236178280458),(195,120407194820742),(196,76473745663677370069655770),(197,1058466873409265803),(199,74961887142613322904117342),(201,981871590655615111),(202,981886983952629915),(203,986375739971616902),(208,41875428461151158998743225101288071200),(214,344406966321081349235943626171365696577692),(217,42041764588989783318394347987443392545),(223,66497856869826268782346380),(234,990912328638931103),(238,95),(243,86871888822305),(247,83569393541151),(250,85768416796697),(251,13893034119),(252,79171347030041),(256,123709823377561),(263,76171477315278418061410460),(267,222104838832168),(274,16107184225),(275,13208413748962376736809),(280,10847144907794660253719),(281,911198831170329092483483123760),(282,1121523315976298665),(286,1040455772629557383),(288,113813078196363),(289,1049465169229701254),(293,12765561280205473407007),(295,16913465473),(298,9187564043226314096814),(299,1094503917571063974),(300,9187573055373639852232),(306,16712106153),(318,1139539913509036205),(322,1062978718233223343),(335,128452353101016640017219596),(342,5111711970866114490478215791067284),(349,986399382491603083),(355,1531950),(356,120960977551507),(357,3383424),(374,123155504037921),(384,17531416866987303042629638),(386,34456525915544701768908806),(391,601694174053453080856019460127),(392,113813144912019),(402,86871888371745),(406,4206235996809310306327),(407,134704335896755),(422,1094503917638443174),(424,9187573055923731357870),(426,1135030266232520905),(428,70729761217668686677770331),(435,136349642858551),(437,299606879753503323454850826265),(438,626446022704158281875865084041),(439,4427475311459307946008),(442,8634067138824709456011),(448,9335169527061367193780),(453,7505387856700126030729720984199195),(485,1035948325114331336),(494,1837524727892598790),(500,1139531116342476954),(514,1049431081818857606),(518,13355929156954645700650),(520,34759974995184208725999622),(523,9187577554025129418909),(535,1053963823470985419),(537,8634062630277010899082),(545,12765583798204147130397),(564,7859263322892843270280),(586,1801502528748806162),(590,73450877631245545411035336),(604,921139219441970303187357696050),(609,121508719665298),(611,990912328303370379),(633,1616823056242884630),(634,1049465170840576134),(635,8117553796213143863435),(671,1135030266232520860),(672,106389641527148872540094481),(674,15503999111),(675,1396198901371297842),(676,67797402372312750923445173886997069834),(677,316941969902744220258676195350),(678,38688983890906357032017937),(679,100948885029553636389298190),(680,4722722284834474115089),(682,1139534415615615175),(683,76171514204273412019036360),(684,12987052816778924777545),(706,1085494517279613073),(723,716152614832693382),(736,623996742093032377854448730280),(752,1062978718233084003),(762,63140926257732844179407098236942032968),(773,1121528812594921645),(775,9335151511563211866284),(776,9150666051479267508390),(794,63145348290971402350547985950191345693),(802,9187573052623585460403),(815,102266997989527),(817,21270163250965454835942610633312895008),(822,5050921698178590426475167734767767),(828,1139545409590984885),(829,1080977169931051089),(842,1121530463137374361),(852,16107184253),(855,134706416558269),(861,56825306493165181198278796),(863,14832803990),(864,28992077918),(868,111225640025575111036100625),(871,213856219643910),(872,37783212016548400826384464),(873,216055242899462),(874,856689267197407851383156326406),(875,213308745809960),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,1400676665629884486),(881,3514655),(882,3547451),(883,1302586),(885,3350797),(887,9298276039463032750258),(888,3514641),(889,3547409),(890,10589007621191241433136),(891,3547417),(892,136905506594969),(893,1666466566462398514),(894,3547421),(895,3383583),(898,4928942484120514279424219656446031),(899,1121498024121827481),(900,886441239347285044121161228386),(901,981871590654828571),(902,218256548134952),(903,220455571390504),(904,3099404326940413845510),(905,3187043),(906,990912328437547147),(907,5801308944722386652897029327806496),(908,3350823),(909,32038452888361113923944458),(911,3252579),(912,37783101309046414865981457),(913,32340979549718945017839630),(914,4722830383870988599310),(916,316946806048744545341571121166),(918,91277847339953085911261201),(919,7342524800849396482188),(922,279803768724178316658479456278),(925,3547447),(926,2103172047373022330904),(927,9187559534128256377032),(928,136905372541104),(929,990912328639144095),(930,544759813427198308464242081834),(931,32644945066126123295170586),(932,1139547611231649980),(933,129758144315491),(937,123709756711114),(938,218258695880776),(939,3099395317538511470598),(940,3318099),(941,3318109),(942,1824026575072108616),(943,27808651491856696322809878),(944,224306009833544),(945,1008927827197239452),(947,32039633624114613744893962),(948,133605831123130),(950,3383631),(953,3481935),(954,3514703),(956,3187027),(958,563003285842886688),(960,3383643),(961,2842911),(962,3039579),(964,3514715),(967,37480131907821365445066780),(968,76171477306278366437531848),(970,62266099888742816264470560),(972,309517654397566396361548759069),(974,34155991763780352463994912),(975,11585118278274758623261),(977,9150670554528803832008),(978,14094327955),(981,3023207),(982,3449191),(983,11585073225236054728730),(986,1010267275345448851108805279782),(987,3121515),(988,3416427),(990,3481963),(995,37480832969660159670714408),(996,121509928083598),(998,13651153631026661179442),(999,138548934877277),(1000,132505983885488),(1001,9187577560622601748679),(1003,113813010784415),(1004,3416435),(1005,287236849716500806075570118703),(1012,9335169526511208865992),(1014,3449209),(1015,127007486197902),(1017,36573880323514957748928556),(1018,1720343),(1020,4612231017210527318076),(1021,4722929496601989464156),(1022,4722911482202540408888),(1023,1094496220117319866),(1024,15200693646216236204092),(1025,28186771550),(1026,28455207006),(1027,28723642462),(1028,73148498570856949995421830),(1029,6862891436128740794384),(1033,74962293200719308108980422),(1037,47524647472956074956047890093449797664),(1038,106389641527148872540086289),(1039,1499182),(1040,7637672709877644050571),(1041,1139531116342124698),(1044,58491062446391488167112047417361137696),(1045,16308756627),(1047,129758144356491),(1048,8043708236831480209423),(1049,104580717454789894455574554),(1054,708167594684214036332414230550),(1057,720662262310920328),(1078,1121530463943188690),(1081,8855364996965891448886),(1091,133605830877331),(1092,74961665795205130460020768),(1107,8855491110951476633678),(1108,120408805294214),(1111,316941969902739739749866799121),(1112,109416715953224384858914863),(1114,14698340499),(1116,720660062750736519),(1119,138555109933185),(1122,1094501717742616780),(1125,9187577560622265974936),(1126,9150639029324163661929),(1128,15100780689),(1129,9298276032309361516649),(1130,16309248198),(1131,95667176218673),(1132,12322934001327489499206),(1133,1720391),(1134,3383655),(1135,9150621011627119288416),(1136,10551947470165694996502),(1137,6420237140058287759494),(1139,7416311777693990502540),(1140,990912328102027398),(1141,66497856824778177679360139),(1143,4722803383716721328160),(1144,4722803383716452892704),(1145,3099395317540793450536),(1146,3481959),(1147,38689869460746878073749542),(1148,4722911475605470642232),(1149,1058466873409683663),(1150,9150675063626660593871),(1151,133605428519114),(1152,1695879),(1153,31435871654542306642878486),(1154,232747236229669978938445873166),(1155,8707854111270720045196),(1156,3547423),(1157,129758144512043),(1159,111526358554691710335696904),(1160,11142297321521979711530),(1161,9039999100585275711690),(1162,2482463),(1163,106389641527148872540037137),(1164,13490135175),(1165,10551947470165694996494),(1166,11142315338119512449038),(1167,1094477525801844870),(1168,14020088512500382261301),(1169,1139544860908814445),(1170,10551974489564368805902),(1171,837771247731761298),(1172,139104596893867),(1173,88521223381088),(1174,121504357154906),(1175,139104396075240),(1176,1121529914053157045),(1177,29017651170518961222123548),(1178,1139543212648317130),(1179,103912170799132),(1180,3514721),(1181,22482518110),(1182,232756908816962640674497576974),(1183,120407060603014),(1184,2892123),(1185,309517351981630540618521722909),(1186,3416379),(1187,2580767),(1188,87421711769734),(1189,15503843530),(1190,139103322218696),(1191,128650578813027),(1192,1139531116141191322),(1193,139103322202272),(1194,3481903),(1195,777500098112323837167787278395),(1196,1292563332980850710),(1197,1292563883072208918),(1198,2547999),(1199,17833685210871661313736710),(1200,38689426680315922522431502),(1201,3547439),(1202,139103053766856),(1203,3416445),(1204,213310893555784),(1205,990912324880752787),(1206,139104933011640),(1208,14698070163),(1209,87420973473870),(1210,1139547611231699122),(1211,1094504467595583658),(1212,2892111),(1213,3416411),(1215,16980385992),(1216,1139547611097538785),(1217,1139547611097473208),(1218,13893181582),(1219,139104933011688),(1220,16644964481),(1221,2744607),(1222,29319366026487971778347025),(1223,139104395829424),(1224,16644833409),(1225,828746454009012360),(1226,7637843854910089724038),(1227,990912328639307915),(1228,13208413754460270542886),(1229,8633787858466026315806),(1230,569514684466311517818929283094),(1231,9334975834338937225364),(1232,132506722082989),(1233,14295416979),(1234,916142128071627735384957280306),(1235,4722789838828884639758),(1236,3481969),(1237,129206173802669),(1238,94905289007702009469853725),(1239,3449203),(1240,132506721845357),(1241,132503567728809),(1242,136351858475181),(1243,833263249520951440),(1244,120410684883144),(1245,905332389169143944),(1246,10671546506),(1247,1135043461982617789),(1248,1918659564040838266886),(1249,32340684347767820887670790),(1250,13872496542762679066649),(1251,9298275992726473170974),(1252,11142315338119445266446),(1253,14094090311),(1254,851282596570955932),(1255,13208332681418425950255),(1256,121510330359961),(1257,3121467),(1258,129207784136843),(1259,1058466322848006215),(1260,129207784038539),(1261,9335169527061702738093),(1262,1139543212648317098),(1263,64078972100324597892792456),(1264,1139544862318485724),(1265,1139531116342493384),(1266,110514207260777),(1267,990912328639144083),(1268,139104060407989),(1269,896306371543924372040243961903),(1270,2434173912501107104681488659439663),(1271,32039633624114613744893967),(1273,35063092006408789468790858),(1274,38689574254271261716135983),(1275,132506990731465),(1276,139104395583661),(1277,4206235996809310306322),(1278,14020088508102268911676),(1279,1499166),(1280,13893181590),(1281,123708951330966),(1282,133605361270938),(1283,13577366650333239574576),(1284,13892804747),(1285,116562125750471),(1286,123709890977992),(1287,15101288653),(1288,16308953235),(1289,85770296074299),(1290,128658296430691),(1291,13893189833),(1292,15100797079),(1293,120960977617043),(1294,16712007797),(1295,120410617782426),(1296,117111277142163),(1297,833265998635532440),(1298,1117025214578606280),(1299,115462613680263),(1300,123709823377565),(1301,945869731268804746),(1302,1058466873409683659),(1303,15101173963),(1304,76473450479738995181469900),(1305,102261762416683),(1306,121510196502728),(1307,1135044011537268948),(1308,136351656902713),(1309,85222218612870),(1310,1121530463741853896),(1311,15101288648),(1312,1302582),(1313,1302574),(1314,1914089222441615402),(1315,586835264922934209310628372494),(1316,139104060407869),(1317,16913268865),(1319,16309248150),(1320,1139539913039519898),(1321,133605831188693),(1322,129207314800838),(1323,1139544861244612796),(1324,136905573867689),(1325,12282159242),(1326,10588913034053053702170),(1327,4612231017210527285304),(1328,8855364983771751915550),(1329,4722789871818260496410),(1330,4722848418613416312911),(1331,563003285842837578),(1332,1099011915513651410),(1333,139104597278893),(1334,8634067138824709456076),(1335,232749654376493142173167042574),(1336,1135039612953886941),(1337,9003002016999626956948),(1338,132506923163821),(1339,13356005721448725102666),(1340,8596975459854200217740),(1341,109413823348873),(1342,136905372786864),(1343,123155906789409),(1344,86441664356061815668711446),(1345,7785453852792479875210),(1346,127007687565462),(1347,12765709902292852490266),(1348,900821639964467334),(1349,32039412254177976394006534),(1350,1139539913509298381),(1351,113812742332561),(1352,1085497818096238760),(1353,13577312604388730871887),(1354,61057026490673648194666635),(1355,12987052816778052313120),(1356,626472622208528154501192302766),(1357,38689094625413994817773590),(1358,27918336094),(1359,133605831123122),(1360,4722789838828884672534),(1362,4612194984016132948048),(1363,56221766037669437796352171),(1364,4722789854223926706202),(1365,4722789853673566847002),(1366,126457931743432),(1367,1058459725509836934),(1368,4722789852024635015190),(1369,13893189767),(1370,23879015370781403396653070),(1371,1950088878576943126),(1372,136905372393641),(1373,4464634545523806421080),(1374,15906644173),(1375,5111781311830842426152380224192718),(1376,13208413754460270772294),(1377,129207784259659),(1378,136904701657257),(1380,1121529913046130869),(1382,1094495670428213395),(1383,136905574195431),(1384,1139547611231781084),(1385,76473450479738993235148974),(1386,5132051339615880619121600573849756),(1387,14020088512500852293692),(1389,9298276039463033012434),(1391,891425031574052344718489616454),(1392,21269615559050743809829540848082346001),(1393,132506990256299),(1394,1058466323049701515),(1395,1612416766616289350),(1396,8707921672962785788108),(1397,14094057610),(1398,851282595832750218),(1399,1171591),(1400,136905372827879),(1401,38689094571355955815170065),(1402,10551893412126692425745),(1403,13024076907665464877070),(1404,14295441555),(1405,15101239453),(1406,1053962173465329862),(1407,9298244509316563935374),(1408,9335151511563212128460),(1409,1121529914053157077),(1410,309517351944682983435171766286),(1411,113259361722383),(1412,123709823361169),(1413,1053937981860438159),(1414,8855419053355559501905),(1415,1715904447336759322),(1416,1878060425422848074),(1417,626472622171603138407065878735),(1418,12765561280206010277919),(1419,120960976576539),(1420,127007687368839),(1421,24181431293125247895814161),(1422,136905372278929),(1423,492728548786953075409384194062),(1425,9298240006267967611082),(1426,109412398870107956041179215),(1427,9298240006267967471818),(1428,1622039),(1429,76473745654669618575777965),(1430,200666509836360),(1431,1892559),(1432,84122774159498),(1434,103916265373864),(1435,76473745650166570851860680),(1436,9335174027361318961352),(1437,1228883),(1438,12765709898993713274909),(1439,1139543212648267957),(1440,9335169527061367455956),(1441,14094033031),(1442,12765570287955624935495),(1443,1062978719844114637),(1445,179771359182854),(1446,14094164121),(1447,139103053611165),(1448,9335137998565105172637),(1449,1666456664415027250),(1450,9150404799263593086998),(1451,1085466478122434705),(1452,132503232192657),(1453,114852565094406983399596124),(1454,133055538430150),(1455,133056410894537),(1456,132506655146185),(1457,15089792453708613804042),(1458,1666456664482406450),(1459,14094180511),(1460,136904701657289),(1461,13289054361),(1462,15503794326),(1463,8707921672962785788105),(1464,1094507216374653129),(1465,132506990485703),(1466,13288857753),(1467,16309198998),(1468,15503401095),(1469,76171477315286115515269330),(1470,1094504467595583690),(1471,139104530219221),(1472,127558852616358),(1473,1139544311555596466),(1474,579421832443497163427190292510),(1475,12322848430735546228806),(1477,1085496717980950733),(1478,6775141880085588885621298107613254),(1480,120410684342406),(1481,61147003124512628533347499552801423432),(1482,1630361895557636173),(1483,198465338834984),(1484,128108608643282),(1485,127007821807820),(1486,1085494517883805879),(1487,1094503916765421707),(1488,1085496717645291693),(1489,127008761258150),(1492,15503376519),(1493,1139543212648186057),(1494,1139544311555645621),(1496,84122774093958),(1497,10268893322),(1498,37783101309053563839307835),(1499,13577366650333038387277),(1500,12322934001327489499150),(1501,1135039612953878729),(1502,679959),(1503,14314948153214964662301),(1504,120960977158219),(1505,9335169527061703000269),(1506,76473487400253688167121097),(1507,121510733349021),(1508,136901546647657),(1509,15503450247),(1510,13288857735),(1511,1139547611097555113),(1512,8560329705972183711912),(1513,1139544862318362829),(1514,9298280542513911357651),(1515,1085496717980852429),(1516,11585037196439035723823),(1517,71032730754029767500349595),(1518,1121523315976560841),(1519,15503646855),(1520,1135044011537268957),(1521,9298280542513911357661),(1522,1135044011537342665),(1524,8633652737832016035919),(1525,9298280542511964815540),(1526,1121530463406080189),(1527,1139539913106604205),(1528,127004264513674),(1529,1121528813870399662),(1530,129206508986507),(1531,1139547610493149365),(1532,1139547609687875765),(1533,4722888963654916227154),(1534,911193692718559914615343013959),(1535,1612416766616059942),(1536,13208990287230585585702),(1537,576514084792107040),(1538,1139540462862180509),(1539,1139539913106366621),(1540,139104932921557),(1541,136904701305001),(1542,6752269527285920612497),(1543,1139547611365474472),(1544,797232803033186448),(1546,13892935819),(1547,139100905865373),(1548,133055538430023),(1549,1094498968963309715),(1550,1085497268139040913),(1551,86441664338046867269173273),(1552,130306826453197),(1553,1121529911972421813),(1555,5132066197314388150353245138157755),(1556,1139544862318100653),(1557,76473745663681217957617864),(1558,1121529913650503881),(1559,11585118260681968443421),(1560,1058462474557808840),(1561,8670987639222433071242),(1562,73148646198809850488078374),(1563,1139547611030405333),(1564,9335174029561080414408),(1565,932356186828841099),(1566,134704336044232),(1567,932325396946477190),(1568,113809252556943),(1569,986399382491603098),(1570,13651153627726985224245),(1571,133055538389193),(1572,15100797085),(1573,1058470171139195019),(1574,129207784562827),(1575,13892731018),(1576,8264934055531237351455),(1577,13892698187),(1578,1612398074985767010),(1579,63140926257734053179022696360545189960),(1580,38689094629935189449990173),(1581,623995230714383414939600142492),(1583,136905506963669),(1584,129206509478030),(1585,1135039612953886923),(1586,9298280541963685560521),(1587,9298280541963685626060),(1588,16308682899),(1589,132506721919145),(1590,1139544862318493869),(1591,1053962173465329865),(1592,851282596369686674),(1593,113812742193227),(1594,139104396075184),(1595,12765628834750780792858),(1596,13355924648406880313355),(1597,136904768299161),(1598,136904701190297),(1599,139102986313901),(1600,626472622208523650349258932396),(1601,38690238436166247341867100),(1602,5903674262249538740366),(1603,133604555956371),(1605,119860660609139),(1606,9187577560622870315190),(1607,14094557385),(1608,133605361311945),(1609,9335142496116747747535),(1610,16980386011),(1611,139104932528309),(1612,1035949424625959112),(1613,232749654376493142173167067150),(1614,1139547610829095133),(1615,1139547611097440457),(1616,4722789854223926640666),(1617,1950089428668301334),(1618,9335151511563211866289),(1619,1094498968359354550),(1620,104575551798932480008347677),(1621,116009685147786),(1622,13892763783),(1623,1094503917571096746),(1624,114852675792881974466011165),(1625,1842004685268148230),(1626,1824007878944710662),(1627,123709890822301),(1628,15101132957),(1629,13429788193594314203180),(1630,136902553567369),(1631,1121529913046163637),(1632,139104395698349),(1633,113809856544902),(1634,10551947455322220896270),(1635,62569364433376044695765126),(1636,13288923274),(1637,73446966471072129072193565),(1638,98416425255046),(1639,136905372336297),(1640,8966135548799832473746),(1641,114852675792886373519163437),(1642,133605831172274),(1643,133605831172277),(1644,8966135553747634798738),(1645,8523413684433464967302),(1646,15503843478),(1647,6789122481387425939603),(1650,1135039063399309484),(1651,127008761307302),(1652,127007821758663),(1653,8523413689381267292294),(1654,41875611089516668981868842093825482908),(1655,76473561110659443088392348),(1656,13651113095330943262802),(1657,129204025663563),(1658,1878064824006098994),(1659,4722789847626051567654),(1660,11437499272096421175334),(1661,116562125750422),(1662,15638012054),(1663,13060772240176380764199),(1664,1121530460318908568),(1665,1139531115805270173),(1666,1139531116543705242),(1667,1121528813870399654),(1668,11585118260682304167978),(1669,30829600828698431366184966),(1670,136905372827849),(1671,9335174031210683580598),(1672,129207784546474),(1673,927828394320977935),(1674,9298172442926768554139),(1676,4722722293080878473238),(1677,123155906691105),(1678,134156727894235),(1679,7600896314770914394139),(1680,871548477895258300936769241117),(1681,1085496717980573866),(1682,132506721837201),(1683,13208386729564038815782),(1684,113257281757265),(1685,113260301246479),(1686,164378196393990),(1687,15100747921),(1688,119853948723275),(1689,1139539913509134509),(1693,4237642543515028428393852329292736487647207468),(1694,12322906976431257542726),(1697,1139547611231781052),(1698,8486321992267675230262),(1699,1094495116310208651),(1700,1135028616763613340),(1701,945855987910377618),(1702,96217066512527),(1703,1058466873409249419),(1704,1843233),(1705,13577348635934797389872),(1706,1085466478122467473),(1707,7416311777694326096017),(1708,1121528814205984944),(1709,1139547610761617589),(1710,1896078671618916402),(1711,139104932765865),(1712,1139544862318485692),(1713,86441553675605619815735313),(1714,73148498570860252624437448),(1715,1139544860908757149),(1716,13355929156955920621615),(1717,9298140884736309698590),(1718,4612194984015730294826),(1719,133604823875718),(1721,139104060145757),(1723,1121524415823773900),(1724,8043694749126906568850),(1725,129207314800782),(1726,113813010899089),(1727,128108541395150),(1728,136903292166328),(1729,1139539913106628796),(1731,123709756276893),(1733,7600878300365559554063),(1736,8707921672960638042284),(1737,8265069165717538734161),(1738,114852565094406981922807837),(1740,9298240006267967209642),(1742,13355924648408021327914),(1743,1117027414004105366),(1744,8043492070650799120522),(1745,128103306305670),(1746,130302598029450),(1747,7637744776267170939016),(1748,1121528812594897041),(1749,1135041812513841332),(1750,9150404784419448447030),(1751,13872496542763753201720),(1752,16309248135),(1753,15089576277628300705802),(1754,111225787599529898527817745),(1755,11437499272096421175318),(1756,9187577527084074205336),(1757,130304208887976),(1758,136905372401833),(1759,981870484633411611),(1760,708167594684214036332414230542),(1761,75264524642109965081100456),(1764,4464548966684787605536),(1765,131951059410991),(1766,4464548966684519170080),(1767,711654509138894875),(1768,6862891406993494630427),(1769,126034464712438064106168349),(1770,264946673646399610962649014289),(1772,133606300934345),(1773,133606300934298),(1774,10551947463568558104593),(1775,233104854622302),(1776,86441664356074460052430873),(1777,115460734533766),(1778,1819518574713471015),(1779,9187311814154826997899),(1780,134705208270977),(1782,10551974491763392094230),(1783,747786514375139103323181146126),(1784,1080965627274182828),(1785,109412398870107956040917039),(1786,15100797081),(1787,76171182140358783877128334),(1790,9298240006267967193133),(1791,1837537373954220104),(1792,1058470171944239243),(1793,222109000056931),(1794,15089702393262884872232),(1795,1842038771873669164),(1796,123617277286611945135743031),(1798,13208337187768711438383),(1799,13893156879),(1801,842259452384133254),(1802,1914089222441812010),(1803,106390084321065885076029457),(1804,1058466873409659027),(1805,1058470170803527819),(1806,129207314800775),(1807,120410415939723),(1808,1751932692720738310),(1809,1121530463808970936),(1810,132502963200105),(1811,1139539912234213546),(1812,1085496716705767594),(1813,1085496717511073962),(1814,517286689427102108695301729244003095109658),(1815,1751930493697449994),(1816,792729752825872427),(1817,38689205319406831364472861),(1818,1612416773058781222),(1819,891425031574052344718489354278),(1820,130306960687304),(1821,11437526291494759424041),(1822,2596457942689168883803926728884255),(1823,299598718729367594470465421318),(1824,117581244339748101895807014),(1825,1139543212782420168),(1826,9335174031210683621558),(1827,8195009592078595304595239553302568),(1828,1823983689688825871),(1829,1139544311153205436),(1830,129206173704365),(1831,581655),(1832,8892109854235006476430),(1833,139104060121269),(1834,626472924403067052012930293960),(1836,123709756252305),(1837,86441553765684210439553055),(1839,1135026959375073312),(1840,1058458625931436205),(1841,76473745650164370754699433),(1842,62266099888730169598541846),(1843,86441664446142054620454934),(1844,136905573703833),(1845,139104932503705),(1846,9335110971468507898056),(1847,9298140877039728304144),(1848,200662080110598),(1849,264946977058585738679398146062),(1850,7600896314764337471503),(1852,136905372786872),(1853,15827716260403152658446),(1854,38689205319406831163146266),(1855,76472675437228434505547921),(1856,66498483964537087903039633),(1857,39216688545571643131650155491791970444),(1858,66196547657538609962229900),(1859,55617266144289887205113992),(1860,9335174031210683146397),(1861,102814874558598),(1862,5903665248452677296264),(1863,38689869402176441069002778),(1865,1824007880823758854),(1866,1139514622124392616),(1868,12765628834200420605963),(1870,98967926169768),(1871,128105185681579),(1872,108203104088588605979025455),(1873,614090803558139169737283010694),(1875,8707921662516351344815),(1877,139104932520117),(1879,71032730817082911062605962),(1880,34231393810884068181906870472183898134),(1881,76473450479738993033724076),(1882,38689795628729638756933664),(1883,66800715464475091397607563),(1884,5801308944721869864786460504481814),(1886,8043618171433854951451),(1887,824251651280019601),(1888,1035937327380496551),(1889,1040455771018895529),(1891,86871619936289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a205c1dd0e09 0x2254408840f0116 0x21e2382c1dd111a 0x34ac5824835877a) (w 0x223441c8895109e 0x20d443186e70342 0x223c0f2801d0a06 0x24120d0c53f0ad2)) (q (w 0x20e44278d2b02b6 0xb0c431888f03ba 0x177c3e8826905a6 0x11345568a3519da) (w 0x32642b481e50a86 0x14fc6a481a118b6 0x224c39288668a7f 0x244c51e483b9a56))) (q (q (w 0x28d42a1844d0a7e 0x68462d8aad1932 0x22ba0d0cd49041e 0x11ec570420f881e) (w 0x1e963d28d4a8a7f 0x14bc2998bbb07a5 0x1240428170907f 0x1e0422f84eb18ee)) (q (w 0x11ec2ae87970eda 0x14fa042c1dd081e 0x214406417183ba 0xef43ff408590b2) (w 0x225410788108a7f 0x29740e7420f911a 0x122c4e5478183ba 0x13442458b1e901b)))) (q (q (q (w 0x118a420c1dd099e 0x29943b9848b11b6 0x34ac422c40f100a 0x140c43183bf112a) (w 0x20fc43c888d1496 0x7740d0853f003a 0x2fa4446483f911e 0x15e456d848b049e)) (q (w 0x20fc2bc8a530a06 0x14cc6328cb6908f 0x214e2458be89093 0x140c446885b955a) (w 0x211c4248a4b06aa 0x20fe447883f0342 0x227444a840b112d 0x20fc281888d049e))) (q (q (w 0x212623c88c8908f 0x2e6c3208b69196d 0x105e2978533082e 0x22f459287b713f9) (w 0x247a3dbc8c11176 0x166242ec64f005a 0xe5a11dc3ed0476 0x240bd88ad851a)) (q (w 0x22be10f8c7d1a96 0x48c45bce13036d 0x8641bf8147028a 0x190c29d844f115e) (w 0xefc436869b0982 0xb426583bb0b1e 0x14fc43c8c23099e 0x211c00e81a1082e))))) (q (q (q (q (w 0x118420788488c87 0x1342424c1dd08c6 0x1a5c2c7821f1bce 0xefc13f869304ca) (w 0x22be745800b072e 0x24240e7808510a9 0x3543c58d1b1a26 0x140c0ab81a509da)) (q (w 0xdfa042c1dd0336 0xa341328697043a 0x7c4468085072e 0x2f2c5d48aef024e) (w 0xeec43180051496 0x190429d844f115e 0x122c25184bb0c8e 0x105c29f88790c86))) (q (q (w 0x7e00e81a1108e 0x37c413180dd041d 0x1edc5258ec70d36 0x31f443185030ada) (w 0x21e444685b5077e 0x6bc0da8399003a 0x7c1d683a9043e 0x20fc0d0841710f2)) (q (w 0x7e29f8847003a 0x2122042cd6f10b9 0x9fc03480811276 0xf547458085043e) (w 0x292c4488cdb158a 0x21e44468cbf089e 0xeec2a281dd082e 0x7c529853b10f2)))) (q (q (q (w 0x7442384170a7e 0x223c41f842f0342 0x2160f88170803f 0x102a0b8c847111d) (w 0x21ec44185030d8a 0x33f20dac88b110a 0x1a4c177835d0a8e 0x194436f864b0d2e)) (q (w 0x77443487fb1006 0x22ac45386a90776 0x354473341f18af2 0x1e2c42089090222) (w 0x7745c284eb0132 0xa361038568841f 0x83c245864f0f4a 0x218c1df8895081e))) (q (q (w 0x32dc0f88579077a 0x7c0b8801d036a 0x5c628181a1107e 0x5c40f8c6a91139) (w 0x20fc00e81b50776 0x22340f8885a803b 0x7c00e83550a06 0x30ca00ec88f107e)) (q (w 0x111c142401f8ada 0x2b0c2754171889a 0xe5c3d2848b0c8e 0x9a441d41b583ba) (w 0x2a744bd81b5041f 0x93c0d7820703ba 0x1fc2b48d1510c6 0x140c1dd8cb7077e)))))) (q (q (q (q (q (w 0x14bc29f87ff003a 0x2afc0dac1a10a66 0x17842c44285803a 0x20ec2ce822b04d2) (w 0x225c449889b10ce 0x218c45f88030f5a 0x113422381dd077e 0xd543ff8c990a76)) (q (w 0x6d4142801d023a 0x6d63ff83bb0a7e 0x1a6c10485ff136d 0x16dc2b48d0d0e82) (w 0x6941078396850b 0x105c2b481f1035e 0x32dc14283bf10c6 0x68400e87ff077a))) (q (q (w 0x1e943368568835f 0xefc0d78645099e 0x740da87ff196e 0xeec3ff41a18342) (w 0x20ea0d0c1a1035f 0x177c1df82691496 0x5c44318447089a 0x47464c87ff0a76)) (q (w 0x7600e81a106aa 0x130461182651b71 0x130451e411d8976 0x760d7801c82e3) (w 0x44457b41a1911e 0x77423c87350066 0x86010894c836b 0x399a107c1dd1005)))) (q (q (q (w 0x223a142c1dd12b6 0x1c12205c3bf06b2 0x1ce43b98789168a 0x210408883470e6e) (w 0x2044207822b0116 0xd9c0ee88951126 0x225220bcdf50406 0x264217c8391ce6)) (q (w 0x22344478417109e 0x842b481e510c6 0x68428187ff077a 0x2624205402190ce) (w 0x863ff80210a06 0xd62205c2030ad1 0x1ffc1df85031322 0x209a010c88f0042))) (q (q (w 0xefc53f4359969a 0xef403f83d2882f 0x15dc56a8b7f0a62 0x87a227c7ff0342) (w 0xeac1d7892f0b76 0x14b429887a3017e 0x22c394452f8342 0x225c4088dcb08fa)) (q (w 0x213c08b82848a67 0x34bc2058367104e 0x225c115859d0a66 0x22344c488931136) (w 0x1ffc29783bd10c6 0x35444338021089e 0x17dc38f87c2850b 0x26a42c48a930aea))))) (q (q (q (q (w 0x1e5c3cd82d511ba 0x225c2ce80330f3a 0x218c21b81ad0456 0x140c64c83bd0a7a) (w 0x17140d0869f0c62 0x226c449888d0ec6 0x1ffc43384171122 0x861428021089e)) (q (w 0xefc26783bd0f29 0x140c44a8a650916 0x6d20d6c1dd111a 0xefc44b884f1a56) (w 0x14dc29c8503017e 0x14d4448888d0762 0x6b41de88630342 0x14d444789910ffe))) (q (q (w 0x2e6a05fc1a10042 0x211203fc07f10a6 0xb4c62841ad83ba 0x225c23c859d0e52) (w 0x8ac0d688950366 0x34ac037807f1126 0xef442188630016 0x213c76389190076)) (q (w 0x2fc0f283bf1a36 0x226c4338891169e 0x14e4281888f111a 0x14d44c887ff0a6e) (w 0x298a010c1a10042 0x17ec512407f83ba 0x6b63338264817f 0x6ce1d783ab043d)))) (q (q (q (w 0x1ffc08e8cef035a 0x68401081890cce 0x6d674a8cee823b 0x8433387ff1932) (w 0x6d2142c7630342 0xdec142886d0976 0x62408e896d04ca 0x68401086670ffe)) (q (w 0x174c0c98396823b 0x34040ed8d43026a 0x128c32285690cda 0x25343498d7f19fa) (w 0x343c22786670ffe 0x6260d08021023a 0xebc0c9c265043d 0x1d8c64c8cef0756))) (q (q (w 0x113c33387ff0312 0x4760d08021023a 0x24640a28147116d 0x25d4465831319fa) (w 0x25b430785790562 0xec434985b30b6e 0x372c4ce41458cce 0x33f453c81111a36)) (q (w 0xe5c1df81a50356 0xc2c1bd8df110c6 0x180c2e9821f077a 0x25b452c81451a1e) (w 0x1a4c2db85b30a6a 0x309c1d88b4f0cce 0x47429c85370a6a 0x6bc0d087ff0042))))))) (q (q (q (q (q (q (w 0x2ab464c8d648043 0x274c3cf411d8042 0x2d7c65b41459b2a 0x6860ee81cc8313) (w 0x157a0d2c1dd03a1 0x7742ad41ab83ba 0x6d60ee81ce835f 0x245a0e6c1dd03a5)) (q (w 0x77427741cf83ba 0x74e0ee84ec83a3 0x1572142c1dd09d5 0x774278430b83ba) (w 0x113e0ee845e882f 0x117222fc1dd08c1 0x774231445d83ba 0x118e0ee89a688c3))) (q (q (w 0x1502275c1dd14dd 0x77452f44ed83ba 0x13c60ee8a8089df 0x1ff2297c1dd1561) (w 0x774360453383ba 0x15060ee8a9c8a7f 0x20122a2c1dd100d 0x7745c6454783ba)) (q (w 0x15760ee8aaa8ab7 0x18d22afc1dd1541 0x7745c345b583ba 0x17860ee87988ba7) (w 0x31622fbc1dd11e1 0x774654463583ba 0x19160ee8aa48c87 0x2fea323c1dd11ed)))) (q (q (q (w 0x774477466d83ba 0x1b060ee8aba8d53 0x24f2382c1dd183d 0x7743fd471f83ba) (w 0x1cd60ee8dc08e53 0x2aa239cc1dd0ff1 0x7746f0479583ba 0x1e6e0ee8dcc8f33)) (q (w 0x377a3cec1dd1b91 0x7746b647a383ba 0x1ede0ee8e2c8f4b 0x38f23fcc1dd13e9) (w 0x77471947fb83ba 0x1ffe0ee8cf68ffb 0x3992401c1dd12c1 0x77473e480583ba))) (q (q (w 0x20fe0ee8ca0900f 0x20a2420c1dd15e5 0x77409d482983ba 0x21160ee8c9a8277) (w 0x198a423c1dd1d1d 0x77440d466383ba 0x214e0ee89049037 0x153a42dc1dd1905)) (q (w 0x77441e454f83ba 0x21760ee8eb8907b 0x23e2434c1dd1a41 0x774758486d83ba) (w 0x3f60ee80fc9117 0x20ca453c1dd1869 0x77406f483383ba 0x22be0ee8eb481bf))))) (q (q (q (q (w 0x399a45bc1dd1535 0x77440e48bf83ba 0x63e0ee818e903b 0x6820eece7b0a89) (w 0x744088878b1212 0x23062048a2f1406 0x249a461ca0d0239 0x3934315434b8696)) (q (w 0x7b440848cb8bfe 0x189c3348e3883db 0x288c32648dd8d26 0x239633484bb0d2e) (w 0x20e443c83a317b1 0xfa476c89d112a 0x82410385b707be 0x28d4265403f996e))) (q (q (w 0x56c46048ef88ce 0x2ec410648c1909e 0x832478cd7d0166 0x2844094800b0146) (w 0x23c4431822b10ce 0x74c2c5848b099e 0x1c04381897b0f5a 0x794427815b198a)) (q (w 0x25ca478c0811072 0x15a423588f11056 0x2302415c90108aa 0x20ac5178a0303b6) (w 0x23bc1ea88931072 0x352446e859b0b5a 0x15a448081e5007e 0x15842818899003a)))) (q (q (q (w 0xaac10f401d911e 0x19ac3a08d0d04ba 0x28342db86930d36 0x762b08899003a) (w 0x199c34985b71299 0x10d40048d4a807f 0x23846e841db88d6 0x1f442a1482b8342)) (q (w 0x2240d245438ac2 0x2376727845e9183 0x622478c06f0371 0x13743b041898a42) (w 0xcd41bf44d789ae 0x23de1ea845e89bb 0x1c7e20782730e3d 0x69247cc0a308d9))) (q (q (w 0x4b44d1490591ba 0x1a5c2db8c3c921b 0x26422f49138d36 0xd6c1dd832e922f) (w 0x141c185432f8d2e 0x33f42df435b88e2 0x24ee0ac81b48b7f 0x1d5a49ec1130db5)) (q (w 0x1d5a4adc4ad01da 0x2a1225bc4b701c6 0xabc0de49618942 0x25f63398ace92df) (w 0x29f24bcc9790615 0x16fa4cecaf10556 0x133c34d832f04b6 0x4fc07181a084b7)))))) (q (q (q (q (q (w 0xde412d40e38226 0x269e165879684b7 0x14fa4e5c8e7169d 0x27c60e689d39212) (w 0x3a324fac1e50ac9 0x5dc0dc49fd8146 0x86c2e14a2380de 0x28d6139855c8b87)) (q (w 0x20420c6c18d09fd 0x1e1420b4a4d88fa 0x194c44e47858c7e 0xd7c1b187c694b3) (w 0x5ac0ad893686bf 0x24de044844e86c7 0x1a5c52ec3310d6d 0x394c34b4a5f8cea))) (q (q (w 0x29be23e8b1a94c7 0x17e253cc783082d 0xb146084a819ce2 0x109c6bd85e301a2) (w 0x2a7622384309537 0x6d2550c2bf10c5 0x290a551c7771212 0x2ba444a4aa5960e)) (q (w 0x15a425d8b669553 0x3692555ca4b0ac2 0x2ac623580d700b6 0x15845f18c4f1185) (w 0x7c400e863117ca 0x1c455dc24f1496 0x2f842dc890d06e6 0x2f8c46188ef14f6)))) (q (q (q (w 0x133c0a38aab041a 0x130434b85690976 0x18c45f28cb90ac2 0x292c0f8824f003a) (w 0x1f41728da680e3 0x240c10e8de710c6 0x834038886706fe 0x51c1ae8a7b1556)) (q (w 0x130426786970222 0x32e42b483d10976 0x2f842dc859b1126 0x2f8c46188ef07aa) (w 0x93c00e863117ca 0x1c6525856103e2 0xdec4db80b90419 0x2ea03ec0d1043a))) (q (q (w 0xdfc10f8df505be 0x83203ec0d100fa 0x87417580b91326 0x34434b867f0676) (w 0xde41e1820c8173 0x10455d80b900fa 0xf4c517846b01a2 0x32e450680710a86)) (q (w 0x2f8c46189010ad2 0x2f942b08be10b72 0x93c525801d0c62 0x51c5f5407d83e2) (w 0x83417584cf043a 0x2405880b3094e 0x28bc23580d100fa 0x16e403883d30a86))))) (q (q (q (q (w 0x2f8c5068be11186 0x2f942b485611972 0x7c4127801d0c62 0x1f5c108401d9496) (w 0x1c600e8539088e 0x4940a880f5021d 0x133a03ec215169a 0x87c095899f01ea)) (q (w 0x106c68140b982ea 0x3442538b6681a3 0x1f600e807d0172 0x107c00581051325) (w 0x844109807b08a6 0x87c480807100fa 0x3cc66140719bd2 0x27fa03dc539037a))) (q (q (w 0x21e440888951baa 0x223c2538d4b0776 0x740058a0912a2 0x31fa03ecd1b1202) (w 0x2405d846b088e 0x218c48082d300fa 0x1f6a03ec01d05be 0x219c43c89ed06be)) (q (w 0x226441383c3077e 0x185434f8893112a 0x744ee8291086e 0x1ec078807d0af6) (w 0x1c466082a913ba 0x87c16f82a110c6 0x37a448083d30082 0x16e4312857b0ca2)))) (q (q (q (w 0x1a6c73c86970b6e 0x74341898312da 0xf7c5578afc8083 0x25346238c87142e) (w 0x1c6480851f0a62 0x744c8807b8ac2 0x147c01f8c9280fb 0x37a410f40b98ac2)) (q (w 0x34342db86090d26 0x394c10f40d1803a 0x97406883d30c0e 0x1f4020801d0172) (w 0x181c313869118da 0x2e412e80d107a6 0x10603e8041003a 0x18b431585b71c85))) (q (q (w 0x10600e807d0082 0x1ec05cc2251121 0x1ada020c01d0082 0x1a5c0a383531a02) (w 0x19cc39f856919ba 0x744c480b9186e 0x330410f407b879e 0x17ec72986b501e3)) (q (w 0x74339869704ca 0x3c2079c07b00fa 0x99434b810f8662 0x7403d807d0ce6) (w 0x12ec35b41478082 0x54600e807d0ce6 0x219c2b786e11b6d 0x7c644988951132)))))))) (q (q (q (q (q (q (q (w 0x379c73580bb03b5 0xef41df8965043e 0x7c443c86b71852 0x1a4c2cd8265003a) (w 0xd4c088869706ba 0x133c265802d07aa 0x15e45bf814702a2 0x19cc4be869701e6)) (q (w 0xf3c1e8807b00fa 0x31aa020c01d0082 0x43c00e407b8b72 0x1ae44f480f080fb) (w 0x20439140f1803a 0x43e64f896481e7 0x37a40a3c37b0d39 0x264403d807c82a3))) (q (q (w 0x161c30b85ca80fb 0x213c0fe883883e3 0x1a5a108c16102d6 0x87c6f486b700fa) (w 0x2e458e80f10c12 0x7402085611322 0x87c6f48a6280fb 0x2c7400e862b05ce)) (q (w 0x84e4c880410172 0x2c2c6d08397078d 0x133c05680a30156 0x18941b983291562) (w 0x1a5c7358cbd0976 0x87c57e83d30d26 0x181c2fd86b10d5a 0x43c5a782130c12)))) (q (q (q (w 0x2c7403e801d01a2 0x1c44c880410172 0x31da020c01d00fa 0x10444640718f12) (w 0x124417f878480fb 0x9dc1378a8081a3 0x3460b680d08427 0x40410f8377124d)) (q (w 0x744ba86490652 0x9cc44a42159322 0x741cc8ad30722 0x93e43c82b30172) (w 0xd4e43c82110e8d 0xd7e14e82970721 0x158a1bbc5311785 0x14d458442038406))) (q (q (w 0x185e40f88668923 0x24240da87050132 0x18960ad81d30f16 0x1c044bd8c771551) (w 0x122c26781110342 0x1ab469788270c4a 0x79453786931022 0x15a41ea840102b6)) (q (w 0x2d7c5ae88390af6 0x14b429885350042 0x10400e8503129a 0x262427188970172) (w 0x2e2312c0b90ac2 0x89449686b18ac2 0x89600e86250d3e 0x72312c2fb10f1))))) (q (q (q (q (w 0x117a370c0b9192a 0xaf2382c041154a 0x218c46b8269160e 0x1c8e02083c50bbe) (w 0x2254207856f03e1 0x258c3dc87ad0e46 0x1c143bb876f0ee2 0x100423e86930d5a)) (q (w 0x2d74449881107aa 0x845af840b1132 0x10400e894d0a5a 0x89442788970172) (w 0x1ac44c486e1111e 0x8ac651877683e3 0x219c1ae886308ba 0x36041e283d50222))) (q (q (w 0x129c5ae84cf0786 0x204423e89890c62 0x225c112884f0816 0x2e4296894d0812) (w 0x1b8454e8009003a 0x22620f8c1f10082 0x1040f882258042 0x261c5af41f18dc2)) (q (w 0x25340f888930b66 0x7405c86e11312 0x2f205cc0b90ac2 0x28a205ec1e3078a) (w 0xd7427941f18a6a 0x8ac2b78d810b1a 0x15f45f98893155a 0x218c3188041112a)))) (q (q (q (w 0x133c08884cb07aa 0x39e433a837e89e7 0x2eac5e78aad159e 0x219c50c899109e6) (w 0xf145a684cf0262 0x122c05c8041003a 0x1b866bf86928d63 0x8443734705959e)) (q (w 0x2ab2108c9910ad2 0x2eac27946e795e2 0x219c00e83c50dce 0x13ce26781310082) (w 0x2e842ef80090861 0x278449483bf0696 0x15e4194821f0bf6 0x19242dc85ad0c9a))) (q (q (w 0x22644b689870cce 0x15a2373c041003a 0x1ac4373899116ce 0x1ac624580b909c6) (w 0x223c2b4851f03a9 0xeda0eac01d1322 0x744f486b91982 0x181c2fd8a6c8e47)) (q (w 0x1d0c0bc87230e7f 0x1c8e00e804109fa 0x1d0e3918d0d12c9 0x1ac40ea801d111e) (w 0x16dc64e80b90916 0x754447872312ca 0x2e400e848b0d62 0x2e43a1899083ab)))))) (q (q (q (q (q (w 0x25942db8c9d003a 0x264405c801d0e46 0x19442b789f28d63 0x17945b086931126) (w 0x261c2be8899112a 0x742fd84091322 0x1c8c60483d28e47 0x1d0e00e89910c0e)) (q (w 0x63435b89cd0d39 0x26441e989650ce6 0x26423b7c01d1a06 0x1f6c43147718d26) (w 0x21e41e2889310ce 0x87c0c68b611572 0x1dc432886750d5a 0x22642be87430ede))) (q (q (w 0x18242f28991130e 0x742fd88950c0e 0x6342db89b8831b 0x26440ea80b90c0e) (w 0x6120c6c6b1003a 0x16242e880eb00a2 0x23d43de824f071a 0x9cc3f087dd0dca)) (q (w 0xa4443c88630c72 0xe641d783c50ade 0x22643288895043e 0x2f4c5c589e90d72) (w 0x2594615857b1126 0x16dc2dc85ad1672 0x61600e89910b36 0x93e35c82a70c51)))) (q (q (q (w 0x189a314c01d0a4e 0x754358818d030a 0x189c05c41858172 0x1acc3398d64831b) (w 0x10400e8ad10d63 0x6342d685b7030a 0x35923a1c9910172 0x16b43a184bb0042)) (q (w 0x2e4020818d0b6e 0x25b20c6c1851322 0x8564c8801d042a 0x161c20b83d91d25) (w 0x19943d687890fce 0x172c4f987bb0f7e 0x21e410a88990ade 0x19cc25d831d17f2))) (q (q (w 0x87c44985790952 0x16dc2dc85ad07a6 0x2e400e869f0b36 0x225420789910d06) (w 0x15bc50e89f28ccb 0x26444c38899081e 0x33a42c94743803a 0x15f43a1889312fa)) (q (w 0x17ec44a8665130e 0x6342f286090c0e 0x26440ea80b9003a 0x2fca0c6c185111e) (w 0x2bc42fd857d078a 0x6343738631003a 0x1d0e05c81851322 0x26440c684f30dcd))))) (q (q (q (q (w 0x1c12279c0b9030a 0x103c2b789f30ca2 0x13cc2f285fb112a 0x63437387431126) (w 0x744c88185111e 0x6160ea80b90082 0x2e44c08c9d0ac1 0x2e43138185003a)) (q (w 0x7405c81851302 0x16ec1e282ea831b 0x1ad4313862b1982 0x2e42b785cb0bca) (w 0x1ef400e81850816 0x75420782850f0e 0xa145af8892850b 0x140c4a68bc5112a))) (q (q (w 0x61400e80b90082 0xd4a142c88f0c62 0x15a41e28863077e 0x17941cc840f030a) (w 0x278435986b7112a 0x223c00e80b9050a 0x1e241088416850b 0x103c2b786390fbe)) (q (w 0x15fc2bd8a31112a 0x18c41bb81d50082 0x223c00e80b9030a 0x6361428651031a) (w 0x158435689f71299 0x2e40c2818d1126 0x7464a8285003a 0x15840c2418d830a)))) (q (q (q (w 0x75428f802083ab 0x22640c2801d0082 0x2f142174185831a 0x147c4a6892d0042) (w 0x213c020869f0a06 0x15a40f28553030a 0x63600e80b91322 0x213c40880890ac2)) (q (w 0x15a41058207030a 0x2640c641d59322 0x2d742008d2510c6 0x14d44a68021041a) (w 0x213c020851f0a5a 0x2e44c88569030a 0x26442b081d5003a 0x756551844e831b))) (q (q (w 0x1824303848b0cc9 0x18ac63a8d7f0bca 0x10400e8a7d0c5a 0x2044172818d0172) (w 0x223c04c808910c6 0x8360c280b9109e 0x8462b08c9f1299 0x63405c801d041a)) (q (w 0x12f452e8912841b 0x182439f83d3043e 0x18b431585b70b72 0x2044172898f0082) (w 0x213c04c88630112 0x2e40c2818d041a 0x1d044b24285803a 0x218c40882e5050a))))))) (q (q (q (q (q (q (w 0x83442780990112 0x6340c280b9003a 0xa166f48692841b 0x2e21a9c6091a19) (w 0xdde00e818d021e 0x19cc304862907a5 0x745fb8693043e 0x13ce05c818d1572)) (q (w 0xfa420481571569 0x17ec72a43e989f2 0xf4c30380f08b77 0x13cc2d68d7f092e) (w 0x2e455c83770082 0x93a078c01d031a 0x16dc5fb821f0c12 0x63405c8ab901e2))) (q (q (w 0x1182078c377003a 0x134427f83d50812 0x6940da811102ae 0x1f843ee89090ee6) (w 0x745358192849f 0x15bc49a88948327 0x21e41de8bf31126 0x18e431e856d05f6)) (q (w 0x13ce0c680b9003a 0x1adc34b83310325 0x2f3c4a74193803a 0xebc5f9821f1126) (w 0x63405c801d077a 0x2ef431e46298ada 0x279c6a544eb89d6 0x87c31c837d0916)))) (q (q (q (w 0xbec43c83af0c52 0x3c4433835d09d6 0x8340c2884f049e 0x199c44c86750ca2) (w 0x63400e83770326 0x122c678889489d7 0x35fc449857b0b76 0x10434d8e790b6e)) (q (w 0x614427824f0172 0x199c44c8651041a 0x63400e83770326 0x122c39184f28b77) (w 0x1ae4303873f07a6 0x22642dd869109d6 0x64c32886730cce 0x1040788867049e))) (q (q (w 0xddc106818d0172 0x3c60c2884f003a 0x22420c9c6091809 0x16e463d424f9d8e) (w 0x87c6f48d6689d7 0x29fc0c9824f09d6 0x6340c280b901e2 0xddc2b08377003a)) (q (w 0x2b145e7857c81e3 0x11821bbc5b9130e 0x45c20781a51316 0xf544478867112a) (w 0x19cc1be8b5d104e 0x8345e782650d36 0x6144278ab901e2 0x63405c85b9130e))))) (q (q (q (q (w 0x13ac12744f3803a 0x13cc0c681850172 0x13ce27981e50ad2 0x16dc0a88b570c59) (w 0x63405c801d169e 0x93c53f8d1b09e6 0x87a2ddc1851aa2 0x39ac10f46298326)) (q (w 0x29fc12785bb0326 0x61405c801d1aa2 0x2c422ddc4f3031a 0x22642f287010ade) (w 0x1d2435e840f1236 0x2fe41d9889510f2 0x224c10f8de9167e 0x2e400e85ad0326))) (q (q (w 0x16ec279820d031a 0x3c44478185109e 0x18f414286288c7b 0x13cc0c680b9003a) (w 0x17445ca8212850b 0x1ee41ec80d10b96 0x1c043c08ab50ade 0x85439a816b1132)) (q (w 0x22542bc8879081e 0x8746f48b3f17f2 0x83430a801d0d3e 0x223c0c2884f0b76) (w 0x16b4449828501e2 0x2ab2068c18d0172 0x87c3048ad10d62 0x742db85ad01a2)))) (q (q (q (w 0x13cc0c680b90082 0x56c41c404181e2 0x306455a40d1911e 0x740c68041130e) (w 0x834078828501a2 0x8560c2884f0b76 0x10242078bef1129 0x743498673042a)) (q (w 0x104078888f031a 0xd7417d8844842b 0x1a74413886710f2 0x37a40a88bf717f2) (w 0x261c44c8215043e 0x8340c6801d0082 0x61442785bb09e6 0x546349818c8083))) (q (q (w 0x74435a840917d9 0x1c0444a897b0bf6 0x2d3c06881b50f02 0x2e400e81510b6e) (w 0x213c2dd820d031a 0x140c078888f030a 0x1e0444a41518082 0x2d3c1e980d11742)) (q (w 0x213c2dd820d0172 0x140c078888f030a 0x19d410f80410ce6 0x13cc00e818d02a2) (w 0x3c45b98b5c81a3 0x199c02086ad0ce6 0x634068801d02a2 0x63405c82110172)))))) (q (q (q (q (q (w 0x140c2b0401d803a 0x7600e807c8083 0xddc33a899d043d 0x1ec607407d959e) (w 0x189c34d86930c12 0x2e6304821e80f7 0x87a068c07b0b72 0xdfa078c07b0b72)) (q (w 0x19cc34b86bd13a2 0x11ac20f83c307a6 0x247440d41518162 0xe5c37189550e2e) (w 0x1a404085450a8e 0x28240c2c41f12a2 0x114c5a7894d1a36 0x1a5c33983d3083e))) (q (q (w 0xb4c00e83191656 0xb7c43182a905ce 0xa846a1857b13ba 0x3c466081510c56) (w 0x1ec2db85b901a2 0xeec18d8184831b 0x2d3c4a68d1b1412 0x19cc1e9841f08a6)) (q (w 0x6d20c2cd43003a 0x2cac34b420d810e 0xb9c169818d030a 0x277416f88630552) (w 0x18ac1508d430af6 0x3c4660800b02a2 0x1ec2db85b901a2 0x6162238cc682a3)))) (q (q (q (w 0x1ae433983d30786 0x63600485b70d6a 0x37bc440880310c9 0x19cc3e483d28423) (w 0x84404086b50d72 0x16dc00e854712aa 0x5440c6886305a6 0x277416f807b05ce)) (q (w 0xa846608d430af6 0x636068862b01e2 0x19cc1df818507a5 0x240c686b50d72) (w 0xb9c03d85b702a2 0x3c4660862b05be 0x22b2068c90101a2 0x133c1df8de71b42))) (q (q (w 0x17ec67784bb077a 0x356c0878b4f129a 0x87403d85b717f2 0x19d434b83310652) (w 0x20423140f181a2 0x7442781e703b6 0x15043dc88b082a3 0x4440a883c510c6)) (q (w 0x43c5a784bb099e 0xdcc198801d0d6e 0xf4c2f286750d2e 0x3c42fd85b70c0e) (w 0x3c603d80d11cd6 0x394a087c9650d6d 0x34433a869701e2 0x2d3c4a68cee81e3))))) (q (q (q (q (w 0x43c078874911ca 0x39ac34b833106e6 0x16dc2dc80d10cea 0x251c1c8407b80f6) (w 0x1ee03e807a81a3 0x3c641e882b10f9 0x27745d082a30d71 0x26bc107410f8c12)) (q (w 0x1ec44641518c76 0x636281830a830b 0x332a0edc9a90a8d 0x33d42a042158a1a) (w 0xc6e0f48550850b 0x29e053803501b5 0x153a06dca450a8d 0x103c042437f881e))) (q (q (w 0x13ce2d8862c810b 0x6e22a7c07901b9 0x163c34945bb820a 0x1a4c26e869a8c53) (w 0x18f63de854689bb 0x179c36282cb1001 0x40608083188ccb 0x105a34ec4790355)) (q (w 0x19d430746378c6e 0x1dd42a2460f843a 0xc601a80308d5b 0x1d5a06dc40f01b5) (w 0x92c07484ab009a 0x443c488070c86 0x157c2a286e3036a 0x1aa460183f702b2)))) (q (q (q (w 0x1ac656088928c87 0x12c008826f1381 0x1b8c2af81b50722 0x1b9e2a089450a8a) (w 0x11ce23b84730ec1 0x11de250849f0631 0x1c1636385130d51 0x25a238bc6530e51)) (q (w 0x1582240c481090e 0x742a044879186 0x174631e85d08e47 0x18f6459816b1109) (w 0x14fa0f7c1ef1121 0x18243154729956e 0x1d0e17d855c8e7f 0xa3a3b7c6c50a89))) (q (q (w 0xb4460a82a50baa 0x18b431583e70486 0x2a6054846b08da 0x176a121c01d0ffd) (w 0x2a2147c6b90546 0x2a61e082e5015a 0x33723b8c9d31235 0x274c0da47778222)) (q (w 0x122437a81b48f03 0x109c62546f5810e 0x1e1e07b896a8f0b 0x22da3c5c8f709a1) (w 0x8146ab47bb822e 0x31d4130892e8f7f 0x1f5e0bd81b68f93 0x5423edc09908c1))))))))) (q (q (q (q (q (q (q (q (w 0x32dc58441518ade 0x1f7e00e85448fbb 0x1a5c3f0c4bd094d 0x200621285de8fcf) (w 0x23c240dcd6b10a9 0x79453f8d1b02fe 0x19ec6c988bc9057 0x1fbc215857c8cf7)) (q (w 0x1424042442b99ce 0x213c695842e810b 0x40da442f911a 0x11f422f400182d6) (w 0x20f62048a768fdf 0x2262422c3790d35 0x7444a889302a2 0x149e2938bc282a3))) (q (q (w 0x29fa432c8f91329 0x7a440848819046 0x1922456c839109e 0x4dc0f746498cce) (w 0x22c61408d2283df 0x131a363c6c710d1 0x7ec51144c78a3a 0x1a76366869c90d3)) (q (w 0xdd207ec6cb01f9 0x265c27b4375932e 0x1b2e286894289ef 0x326212cc3cf04b1) (w 0x740c748b3879e 0x21960028864831f 0xf242dc6c510b5 0x181c35c403d879e)))) (q (q (q (w 0x23be00e8b5491cb 0x1bd247bc2051395 0x2ac23546f585b2 0x3f634180fc9207) (w 0x1c5a453c01d114d 0x1b3445746c38d86 0x201600e88048e2f 0x96a41dc01d1075)) (q (w 0x74187425b8252 0x1b3636686f4861f 0x1bd635b844d1a85 0x339c1f380051991) (w 0xe8466943e799d6 0x24ec0ac80d0915f 0x17862f385e081a3 0x1f4a32fc65f0c99))) (q (q (w 0x1e0c0da47d38cd2 0x3a7c31341d383a6 0x1e0e68885fd0c56 0x6640ca80570381) (w 0x65615681ba80af 0xab639a8ebd0369 0xc4e25183130c9d 0x662203c407120d)) (q (w 0xc7c182419980ba 0x29fa182c349068e 0x190a39ac1e5037a 0x1e0c51846438a16) (w 0x344c6e58852920f 0x1d241578ad090a7 0x52e091814a921b 0x2234408854d10f1))))) (q (q (q (q (w 0x1536427801d111e 0x269a489c5091155 0x48c0814927803a 0x15e02b81ba8207) (w 0x132a489c913113d 0xb2400545558aaa 0x109c6bd8d4f0052 0x14243e7888f14aa)) (q (w 0x2232014c69f0a06 0x1eb42c6492988ce 0x178a4a1c56d041e 0xdaa4a2c5d91b76) (w 0xda626c84e106d2 0x177a15dc4290575 0x484448436b95da 0x136669488968243))) (q (q (w 0x350a270c0950349 0x25124a3c6031356 0x333a4a7c577158a 0x2b24646496b85c6) (w 0x127c516497d8cd6 0x7fc0a648ff91fe 0x25f44a241ff806a 0x354c3d58ac09303)) (q (w 0x6ac23a8dfe8f57 0x90450b4989835e 0x23941e9424187be 0xb8410f48e5969e) (w 0x111449942dd85ba 0x1f5e08287d685c3 0x1c8a499cb0f0d55 0x1644197498b92ce)))) (q (q (q (w 0x4a41bc84d1099e 0x51617d81448b23 0x14b44a6840116b9 0x147c15382ab1a86) (w 0x374c427499198fe 0x742a08839111a 0x26562bd85da9327 0x140c4ca89931129)) (q (w 0x264e28f888f0a6a 0x264c6fa83c309b9 0x2d744a683e307be 0xaac10c8d431322) (w 0x147c29682a1054e 0x19f435a499198fe 0xa9c63f852d1322 0x31ba296c21d0556))) (q (q (w 0x1ad42aa86410bb6 0xaac4a6852d0042 0x147c29882a1054e 0x103c227452d98fe) (w 0x54c199814c8aab 0x56c6e788368667 0x27da33ecdbf10fa 0x16cc4a648378c12)) (q (w 0x264e139883e9323 0x87a4cac06108a5 0x1ef42e54997835a 0x223c44a840f0a8e) (w 0xf7c618499f803a 0x20446e58db4934f 0x281401049ab912e 0x27363188be49397)))))) (q (q (q (q (q (w 0x274613880910e49 0x110621c84410b95 0x94e12982490b11 0x188a147c603051d) (w 0xffe1fe83ff121e 0x1d244b681ad1669 0x12646f18a9e921f 0x279e29b8e4a93a7)) (q (w 0x7d641381f51121 0x24424f4cd4510e1 0x238441a49ed84e6 0x7bc00e853f1212) (w 0x209c43381170aa6 0x4c024817293e7 0x68407183471b6e 0x242437b873b124a))) (q (q (w 0x194c363868d0fe2 0x137c00e892f113a 0x38e08b855303de 0x45c39d8db71069) (w 0x20441648c4082e7 0x13640e784271af6 0x140c2cd80e3112e 0x1fc40d581af0d1e)) (q (w 0x27cc44781730f42 0x219c44d84df003a 0x209c2a981ef1472 0x5ce00e853e81c7) (w 0x4c04683fb096d 0x6840a0813f068e 0x242437b873b124a 0x6ac0d7843f02e6)))) (q (q (q (w 0x154c0f784df003a 0x38c4318927022e 0x28e4433889b104e 0x128c2bd8bd681c7) (w 0x30540058bb3099e 0x10744a58ab30bbe 0x2be4005413f8bfa 0xf4c02f8bb3195a)) (q (w 0x5ac0e94141827e 0x213c44788791a36 0x122c24b8e1b17ea 0x133c2bd800b12e6) (w 0x22740148b7715f2 0x2042a985df0bf6 0x32b40a0813f07a6 0x28840054029911a))) (q (q (w 0x32b4014806108ca 0xa6446813f07a6 0x213c5fa8d1b08c5 0x48c09281270016) (w 0x154c00e80290222 0x273a014c081111a 0x178c43388630ada 0x32c443c83bb077a)) (q (w 0x1c0438189670f5a 0x133c0ec884f198a 0x140c25d8839111e 0x158465c875303ca) (w 0x17ec1e98569113a 0x742ef85e50bfa 0x11ac040846707aa 0x218a09fc94b1126))))) (q (q (q (q (w 0x20400e82cf0e4a 0x9a44a5889308d6 0x17f45714141827e 0x4b416783110516) (w 0x2c0a088670776 0x2acc235813f182a 0x50665b8a28827f 0x61c6a389bd149d)) (q (w 0x9ea0d5c49f1686 0x14840f341cf8e3a 0x1845d98463049e 0x293c50284fd0222) (w 0x6ac427801d0102 0x3dc52741ab893e 0x2bbc0d5805d0016 0x74e2b4824e8357))) (q (q (w 0x20423181d983ca 0x4ac5d9884f003a 0x7be0888aef0016 0x133a188c6e30fbd) (w 0x2bbc00584a303de 0x224c00e894283df 0x219c0f7822b13b2 0x27c21fdc2c71126)) (q (w 0x21e40b5801d0222 0x158c0f2854c88cb 0x224468d898c896f 0x119426883d5096e) (w 0x20441de887902d6 0x2844468021109e 0x223c04080b3015e 0x38e2057c1ef0356)))) (q (q (q (w 0x1eac44d856102e2 0x225c6e5892907aa 0x179422a8893027e 0x24a209fc0af10c6) (w 0x4fe22a813f07be 0x24a41dd83d507f5 0x225c366816b10f2 0x2bc43181ab111e)) (q (w 0xd3c6a541719022 0xa426786970c9a 0xa61e984990cd2 0x118c4338e2f0901) (w 0x1424014818f0d52 0x285c1e9889d0952 0x346c0b88e290bf6 0x15b42f2813f1122))) (q (q (w 0x11403089d90bbe 0x204405d88e30012 0x223c577801d0102 0x115442780af0356) (w 0xa405181ee8053 0x2be486890e8053 0x4fe2fd8b471461 0x178a0b8c59d1d41)) (q (w 0x10120f7c5d9148e 0x137c3cd43fb84ce 0x43419b81bc880b 0x3152086c00900de) (w 0x372c50344658b36 0x76c3114481912e 0x12de33386f483b7 0x225a1b8c3711d0d))))))) (q (q (q (q (q (q (w 0x1a36448881109da 0x1342099c133144d 0x354453f468f9d82 0x1cc60a80688d8f) (w 0x1ce0518a09083e 0x24744888e491c05 0x1c942b946cd84e6 0x1b5c10b87131c92)) (q (w 0x37cc36682d505ae 0x27c0f146cd84e6 0x132466846f582ee 0x2cbc01046f799b6) (w 0x133c32f86968e03 0xf4c381c4990cd2 0x18ac753828a8ea7 0x38a420e85fd1196))) (q (q (w 0x16e4635869a8f37 0x192c2518c708b73 0x23823d5c6670c92 0x4ac0cb47f1822e) (w 0x127c5278a1f025e 0xc5463881be832f 0x1bd60fd86f4837f 0x132a3a4c7ab0e91)) (q (w 0x197c34c46298c52 0xf4c3e984ca8cbf 0x132c2c78ca68f57 0x1f4c2c783128fa7) (w 0x7a410647d38996 0x83636986e883d3 0x1d82374c7851d5d 0x300c2fb850508ea)))) (q (q (q (w 0x151449c835b09ae 0xb2e00e82ca906b 0x5942af80e9082d 0x113a2a2c5450f12) (w 0x13f4204850312f2 0x63427c48cb8a02 0x75437f84090f2e 0x6364658157036a)) (q (w 0x135a0eac4790e09 0x58441c4705927a 0xe2e204838a9197 0x1d5417b848f0c7d) (w 0x1f1c3e087c30d9e 0xa6c128861b0bf2 0x1ffc1fa804d002a 0x14fc4b18d270582))) (q (q (w 0x15043ec854711ea 0xbde2b785d1087a 0x2264328849f12ad 0x15061d18738891f) (w 0x34f23e0c6530cc9 0x1e1c00546ad8d5a 0x147c38044f789ee 0x26444c347878ac2)) (q (w 0x15bc59247c3815e 0x22446e88c08fff 0x1b141d187948113 0x211c27282848d8b) (w 0x237632982fb0e72 0x25a212bc2571131 0x21a2283c5050a0e 0x12dc44c410d821a))))) (q (q (q (q (w 0x238e03c872e896f 0x243e1e983df151d 0x1fea492cd0f1131 0xbe436647fb84e6) (w 0x258c3de82fb05e2 0x14fe29f85470ff6 0x1b3629485251189 0xa12494ccd51131)) (q (w 0x24f617d8743162e 0x209a4a1c96d1131 0x204c0104957822e 0x147c27e402191aa) (w 0x193e32788989027 0xf9a3c3c7871131 0x127444c43e78566 0x257e4af838c893b))) (q (q (w 0x25b61cd82f5071d 0xe96386874f0749 0x225a3a7cc691131 0x25ce44e88950f82) (w 0x25e60f38d2f1159 0x24c64ce8931043d 0x1e0600e80990f01 0x76a4b5c96b10c5)) (q (w 0x233446441db803a 0x1ac63588896919b 0x19c65bd867114d1 0x1ca24c6c0a11529) (w 0x743a182fb0572 0x1ca64bb88988573 0x1a6a4bbc57712f9 0x127c44c49f397fe)))) (q (q (q (w 0xc1e1838898893f 0x2262186c30d1131 0x19bc44c466b8cd6 0x192e32588988cdf) (w 0x2262326c64d1131 0x18c433f45778aee 0x247e48f88988cff 0x22622bec6310af9)) (q (w 0x18c418c46418c82 0x129e31884a68633 0x22620d7c01d035d 0x7434446678cce) (w 0x1a2e00e868a8d13 0x226224cc4991131 0x128c44c44a5894a 0x188600e86208947))) (q (q (w 0x1a9230ec01d0c39 0x7435546a5803a 0x187e00e861e8d57 0xc2a353c01d0d4d) (w 0x18c418b430b803a 0x19a63348898862f 0x118a311c01d0c45 0x281444c4463803a)) (q (w 0x15ee318857a93ff 0x300a502c631146d 0x742974a07803a 0x28265bd88988a5f) (w 0x2d7250ec6311681 0x2c0c44c4a218c62 0x289e5bf88989447 0x14ca514cb711131)))))) (q (q (q (q (q (w 0x741074533803a 0x151e00e8546841f 0x1572516c01d14c9 0x294c44c455d803a) (w 0x291654f8898946f 0x16d22afc01d0abd 0x317c44c45b5803a 0x292e3188be2948f)) (q (w 0x2262529cc2d1131 0x2df444c435186a2 0x298e3188b5e94bb 0x2262532c01d18ad) (w 0x284444c48d591aa 0x29be3188bc29423 0x226253dcc911131 0x336444c4a81959a))) (q (q (w 0x2a7e66b8898952b 0x17da551cc8d1131 0x32fc44c45f7803a 0x2aa63188be0954b) (w 0x18d2357c6310d5d 0x743234635803a 0x19b600e866c8c8f 0x22624bac9751131)) (q (w 0x36c444c46ef8dde 0x2abe68e88989557 0x152a354c01d0d51 0x18c44ed454b803a) (w 0x2ac66a1889893b7 0x22623b4c7691131 0x18c41c04ab39706 0x2ad63188c808703)))) (q (q (q (w 0x1e5255bccd11131 0x376c44c4795803a 0x293e52788989577 0x226255fcbad1131) (w 0x743db4ac39bb2 0x1fe600e87f88f6f 0x1ff2563ce451131 0x32bc44c47fd803a)) (q (w 0x154600e85509593 0x17d2401c01d1005 0x7468c45f5803a 0x201e00e88069597) (w 0x210241fc01d107d 0x744144841803a 0xc3e18788989053 0x198a423c01d108d))) (q (q (w 0x18c447e4663803a 0x2b363188d9e91fb 0x21b2534ca691131 0x74658486d803a) (w 0x222e00e888a95a3 0x2262453c631114d 0x7406f425984b2 0x221e443889881bf)) (q (w 0x2a6256acc1b1131 0x7445b4a998c62 0x149e3188526916f 0x1c92404c6311011) (w 0x329c44c4725803a 0x2b6e744889895b3 0x1fa462c8c51131 0x7410a407f803a))))) (q (q (q (q (w 0x18c42ab42159132 0x2b763188bd48aaf 0x8421adc01d06b5 0x18c46b24211803a) (w 0x1926324889895c3 0x22624c3c9871131 0x18c46d5403f807e 0x1d0e00e874295c7)) (q (w 0xc6a373c01d0dcd 0x743dd431b803a 0xd361a688988f77 0x17420eec01d03b9) (w 0x7406d45d1803a 0x190e00e864281b7 0x1f9a4f8c01d13e1 0x18c40a847e78c62))) (q (q (w 0xa1600e828482a3 0x1f82215c6310855 0x7445747e18c62 0x24364868898915f) (w 0x2262042c01d0109 0x265c44c4947928e 0x23fe47f8898932f 0x22624e5c9cb1131)) (q (w 0x25f444c494f929e 0x28d600e8a3492fb 0x1dc2499c01d1265 0x6b444c4771803a) (w 0x262600e8988835b 0x2262576cb9f1131 0x741ff43138626 0x26064c0889887ff)))) (q (q (q (w 0x22624e8c01d13a1 0x1d2444c47018e02 0x279e4f388988e93 0x22624c9c01d1325) (w 0x1eac44c41ab8356 0x20d600e88348f57 0x226237bc6f71131 0x2bc44c465f8cbe)) (q (w 0x1c0e3818898815f 0x22624e9c9d31131 0x740f74af396ee 0x406318810083df) (w 0x22620cbc1971131 0xa444c47d38fa6 0x63600e818c8053 0x6222a2c01d0a89))) (q (q (w 0x7417b41898c62 0x18c600e86ac85ef 0x2372356c7c31131 0x1d4c44c47c3803a) (w 0x1fee00e87fa8ea7 0x226229fc01d0a7d 0x7449e46cd8d9a 0x860108898803b)) (q (w 0x226246ec9311131 0x19c444c46f98df2 0x22664bb88988ce3 0x1a6a46bc8d71541) (w 0x96e1bc825b0b22 0x2234498c56f1b39 0x1f7a49ec893111e 0x10ca038c50d00e2)))))))) (q (q (q (q (q (q (q (w 0x1edc1c84433893e 0xe460b0850d0746 0x23aa1d1c5031491 0x181c33c47b780c6) (w 0x385233cc6b90d6e 0x1a9a475c5470ade 0x1b2c41c46338c66 0xa12365c895111a)) (q (w 0x1b9417a8bd9064e 0xbec0a8497782e6 0x3a844334a4990ce 0x18c2550c893112a) (w 0x14ba57bc88d09b2 0xbec51a4afd85f6 0x24e42ac86d49607 0x1a9a2acc7df0f12))) (q (q (w 0x144c2a046d58bca 0x2b5c17086a68a27 0x7f46c342e18ca6 0x25242dd800a83fb) (w 0x2c16082814c9293 0x1932585c2a70771 0x81c2b24b0f85de 0x2c6e28486a89623)) (q (w 0x189a350c6a10d51 0x2b0e4b286091586 0x2b0c58fccc10d71 0x22c4014ac38c12) (w 0x2c8616982df10c6 0x2c7a592c35312c9 0x2c965928b2b8c12 0x2b0c5928cc113b5)))) (q (q (q (w 0x8741d783809587 0x2cce0408802964b 0x33f45b981e108d9 0xb9c5128d1b0c4e) (w 0x1ae431582250e02 0x33046a8860913b6 0xb9c3154b359586 0x307259cc6090242)) (q (w 0x2d3c0c94b418b6e 0x290a5a0c6091682 0x2d0e0de8157146a 0x224a5a2c5b70c5d) (w 0x6145a28b2114c6 0x2ce45a08811169e 0x18246608ab11586 0xaa46ac4b45966a))) (q (q (w 0x194444a8a491686 0xbec5a286bd180e 0x1824558833d10f2 0x2ce45a08d1b077e) (w 0x35440f28b351982 0x356416f8dc28553 0xd4c5a746bd8432 0x27b444943538326)) (q (w 0xd4c1da89da966b 0x2d0604388029673 0x239411283df0041 0x182459c86b913ce) (w 0x861a98ac3076a 0xed430487010d71 0x8659c8ac30042 0x83c3d68e0d1125))))) (q (q (q (q (w 0x15b439486270b36 0xed647a854686a7 0x3a74431835313b9 0x8740108c7505be) (w 0x863048b390432 0x43e087807b1461 0x61422a83bf085d 0x1ae41de850310c6)) (q (w 0x43c4478879075e 0x15ec01082a90c12 0x2c9443c410f9586 0x2922087c10f0c12) (w 0xe644ee86b50ca2 0x5843a1884704d2 0x2b0c304833d111e 0x8441c810f0af6))) (q (q (w 0x19445b286bc821f 0x58630486b513b6 0x1ebc1a9c8cb111d 0xcf417d81610732) (w 0x5cc372810f0042 0x586561820f135e 0x21e2217c60915e1 0x43c2178b2502c2)) (q (w 0x1c04512410f8c12 0x2b0c08787631562 0x182439f82a70d72 0x1e5c18541618042) (w 0x189e01f890c885f 0x1ac17c80831515 0x7444018b2104e2 0x2cd448881a3071e)))) (q (q (q (w 0x20e41a988931022 0x1bf4372897b111e 0x2b0c0b9872312c6 0xb4c28180210552) (w 0x1cfc16f886305ce 0x1ac41b894c80d7 0x1ae3048b1f02c2 0x1a2c2cd852d0c5d)) (q (w 0x194410787ed0347 0x1ac43c83af0d6a 0x7a2035c1610c12 0x2044427815b0622) (w 0x1ac1b38d2f1bea 0x84561888f1072 0x43c31389f910c6 0x584313889b02c2))) (q (q (w 0x68c44d406b821e 0x1ad4328820f0fda 0x182403583991562 0xd941d24161821e) (w 0x21c447889b0ee2 0x34bc6fa8811109e 0x218c0b0832306ce 0x2b0c148869f13f2)) (q (w 0xe640878ab10552 0x14f20b0c60900d6 0x1d8c35a84c10fd2 0x8435c8ac302c2) (w 0x182403583991562 0x1ae45618701021e 0x43c304806b0732 0xd1411883428043)))))) (q (q (q (q (q (w 0x43e01d884280d7 0x93c68d81e5169e 0xb9c03b80dc82c3 0x5860b08a7e8347) (w 0x5320f4c22b1125 0x8c60d8806f1662 0x6dc0938e8b0331 0x87c1d981090666)) (q (w 0x8c462888f705d2 0x93c01d81a30a56 0x5841e98d1b03ca 0x213c53f85370a72) (w 0x8c615c89f082c3 0x28b431f801f1129 0x2a744de84cf0916 0x26bc446888f0a06))) (q (q (w 0x132a148c3c5041e 0x1bc25382a98e5e 0xbec1488009013e 0x21e448783c310ce) (w 0x209c44881f9077e 0x14dc29a81e5049e 0x133a0fcc5390a56 0x102c4084291894e)) (q (w 0x79c41c882703e6 0xafa0f3c1f903ea 0x38bc36b822305ae 0xa6415e41c98392) (w 0x7e61c48323074e 0x9ac2b88de50c75 0x1d440fc838d0ff2 0x8ac11486d90f4e)))) (q (q (q (w 0xd240b381c702c6 0x258c17d82310a5e 0x26bc0b986e50e76 0x33fc31d41c7841e) (w 0x1e9c191832719f2 0x9ac13886d90392 0x71451a88470e86 0x26bc0e3811b0232)) (q (w 0x5cc10789630e76 0x165c44941c585f6 0x166c46b87ef0b06 0x1f7c0ed89630eea) (w 0x218c30a8dcb02e6 0x22020e3c81108fa 0x3e452741c99026 0x2c3a07cca951252))) (q (q (w 0x17f422941db8ca2 0x9c61ea87ee83f3 0x83a15cc32b062d 0x250418542df935e) (w 0xe964bd8722862f 0x226a296c37709b9 0x284c44e453792e6 0x160e2f388ea8a73)) (q (w 0x151a304c29704f5 0xb645a046278ee6 0x1ad661f8d1a8c5f 0x203c42e816b14f1) (w 0x2c21483bb102a 0x21c23146bd8812 0x209a35ec48b0d7a 0x4a423386bd03da))))) (q (q (q (q (w 0x44407d884f03ee 0x118a0f6c8f9103e 0x7b400546bd9c1e 0x6e20f6c0fb03ee) (w 0x23c2032c05b00ca 0x13240f64205840a 0x14e629c887883db 0x213a05bc0fb016d)) (q (w 0x9400540e381c6 0x1bf6264846d01f6 0x29fa380c9550a8d 0x1af2397c1e500ca) (w 0x1af6264884f0222 0x16c39fc8e707a5 0x16e0518c3b083e 0x1ad220fc4c908d9))) (q (q (w 0x1af407d841f004a 0x132405b846c883f 0x4d469780ba816f 0x3ec05b846d004a) (w 0x9620f84c903da 0x2de01284c910c9 0x9405b80b308d9 0x2de50c80258992)) (q (w 0x225c43c85e11139 0x2ee41c8891112a 0x2242098c1310049 0x1f9c4a140b7816e) (w 0x28e4533889d01f6 0x4441a3888f06ba 0x1b7c43381e90916 0x940988a43041e)))) (q (q (q (w 0x102437e8429165e 0x2de0128125016e 0x2dc26481e108dd 0x2de6478025804a) (w 0x89207dc0250995 0x3adc0de4131894e 0x14a4098407580ea 0xe6c5df413587a2)) (q (w 0x57c0ae87f90d9e 0x88c1148b0305f6 0x7a64d985c083c3 0x1b20f6c503015d) (w 0x1b8c06381b5033a 0x1d8437587df0de2 0x12c431085eb0bd2 0x3a036c2d907fe))) (q (q (w 0x32400b80e5041a 0x4ec15f81a5036a 0x1f544b189090de6 0xb64276830b00da) (w 0x130447f400f924e 0x28a45c58aaf07a6 0x444527406d8aee 0x32611c8256818f)) (q (w 0x127c2138a7b13c5 0x6762918b368277 0x83659782250ac1 0x15dc10d830717a1) (w 0x251411b83148453 0x8a62bb834d0452 0x6d211bc5b309b9 0x36ca1ffc08f02d2))))))) (q (q (q (q (q (w 0x5945b1441f8226 0xffc20f81a108c6 0x2244413824f106a 0x13b60b98909109e) (w 0x1742187c30f0c9d 0xc3a291c5c5142a 0x5ac1d288330916 0x138c22a884f1076)) (q (w 0x9cc29185c50af2 0x264a187c3c3081e 0x20e41a986350746 0x89405743a389c6) (w 0x27ac3158896874b 0x36c2f287230f72 0x9cc115824305a6 0x1706449830f10ce))) (q (q (w 0x257c1cc82250d71 0x138c315889705ae 0x1c9404b845513a2 0xa6c2f281730dca) (w 0x8ac12182d301b6 0x2274449830f10ce 0x103c13985230b82 0x227420783a28537)) (q (w 0x11542e282730d96 0xc3c2f280da861f 0x302c10f40db84e6 0x13b2187c6031d56) (w 0xf4c57d825b0786 0x138c30285ff14c6 0xe8e529875284b7 0x223412d86c70f01)))) (q (q (q (w 0x5ac30283a3165e 0x207c1dd8879109e 0x2f1c2d98aa884b7 0x5643c045c19a9e) (w 0x2c2e088390d8e 0x213c12d888f116a 0x22345ef8879061e 0xeec30283a3165e)) (q (w 0x302c10f83c3103e 0x223c6a788a884b7 0x136436885090f9e 0x19442268abd1122) (w 0x1a5c44b86130b36 0x2cbc5ef8e790d36 0x874187889d0bca 0x18fa12dc25b06e6))) (q (q (w 0x165a187c587101a 0x2ea46558a830b5e 0xf4a1b9c02d07da 0x128c00543a39232) (w 0x41e24d81068b2f 0x281a2e0c6bf0a75 0x4b44b045e189be 0x17fe5b683d2825b)) (q (w 0x10942678ba90b2d 0x289c2ff860114ba 0x274c50445978aee 0x18162bb80090946) (w 0x170e18a85c30451 0x170c377821b1d45 0xf346888449050e 0x15dc55b84990bfe))))) (q (q (w 0x170e5d486050016 0x170a2ffcaf30bfd 0x17f400584491c36 0x2ea430285ff0aee) (w 0x344c0f7863c8893 0x35c33d8dcb10a6 0x8a476182670e6a 0x834377821f0772)) (w 0x213c431857713b2 0x3df 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,220453289410566),(7,18777515898474075305395778156616597514),(14,66499000275189672045895722),(15,8670879544034477555811),(16,139104395567159),(18,14161666199),(19,100067437764751),(20,8671005656367842320498),(22,1720455),(24,59847953079089831810809991),(25,12987016787981905813536),(27,7416311777694326096007),(30,8892249488366194991249),(31,9335174030110500823154),(32,1843293),(35,4612122900030191558685),(43,4462669911486872350414054800654482),(45,64080706283422559432220811),(50,8117481711128026448011),(53,767611684168065468537604784168),(54,1085496718316494962),(56,4612167953620597448730),(57,113813211979915),(58,507612241893141447603477659787),(61,139104932995279),(62,139104932995303),(63,50583642456090),(66,37782879903088132489469969),(68,100955857835763100998164497),(78,23575750664013640577925126),(83,6494042131851751071879),(84,1085481322133446801),(87,139104932823154),(90,127007485845639),(91,13893181591),(92,1139543212782157992),(93,623994323983093671377293148192),(94,510079659085119510680716787846),(95,9335169526511544615112),(96,13577312604388663763017),(99,14697775127),(100,8671010155020405497970),(104,18136064199188913963900942),(105,71334740848004539675189385),(109,5755866086190589894703),(111,9150666050926625734753),(112,309514329630138465305336471574),(113,74962071605563656122556513),(120,86446239720617418101612566),(121,43223045924703183296651290),(124,1017933924792713330),(125,13893157015),(126,1035928528602734689),(128,950359589014364275),(129,7748434236364347834515),(131,7859114700806605160595),(134,4462655047742924050855373231497355),(135,7416311779893550669969),(142,1035949424961503432),(144,123155772473377),(150,1040451924338860179),(152,8154442781860782784658),(153,115462613950599),(154,8154411253364453253266),(157,1139539913039536242),(159,76473450479738995382894798),(160,123708481200285),(162,37783396492986988307603485),(163,1121530463204581529),(165,6789108968389117878408),(168,1053968764427460658),(176,9335137991967364071457),(184,886401642377635721902182293551),(185,432),(194,139104932995150),(195,120407194820742),(196,1040455223813054579),(197,1058466873409265803),(198,542281209391555010140188172302),(199,1117019163707097185),(201,1139543211641249949),(202,623988277582909994478114914452),(203,120410281861234),(204,8043618172539877081231),(206,626472924366164547869290889416),(208,1288047087694594070),(209,8892109854235006476424),(210,1288047087694561294),(213,14698012786),(214,139104932405362),(215,1585320401323098144),(217,139100906021032),(218,1288047087694594062),(223,544749839051600474697813344396),(226,2515303551216174137670478114054172),(227,59848248285538505636569102),(228,9335038905074752634913),(230,1288046537603203086),(231,14905446625006609326090),(232,1558296054712582170),(233,87971534667809),(234,4612194978516896579613),(236,10604445729),(237,115456573587507),(238,409845160357371918),(240,34760565182894980355907613),(243,1139532211961094177),(244,623996742093032377855052742828),(246,139104931954781),(247,466929797224551761371222510576434280897737127680447626617343447302830264974983210),(248,139103321710749),(250,123155772538913),(251,13893034119),(252,8892389110400473972876),(254,123709756268701),(255,5866753748655930482823),(256,123709823377561),(257,123709823377553),(258,66496713050082214595928203),(262,127008694288498),(263,420),(264,747786514375157185341655736334),(265,2515296122368783587787465577086982),(266,563012631691485213),(267,222104838832168),(274,121510666289266),(275,13208413748962376736809),(280,34758794277445106609111062),(281,911198831170329092483483123760),(282,1121523315976298665),(283,9187518990734413070488),(285,127008761045127),(286,1040455772629557383),(288,13893181579),(289,26391433527334),(293,12765561280205473407007),(295,123155906756641),(297,1612345298024603689),(298,9187564043226314096814),(299,1058472919313989746),(300,1121528264047370354),(301,1121526615115620535),(306,16712106153),(312,12323321319691535917070),(318,1139539913509036205),(322,63779392602162),(326,15100780697),(327,1139539913509404845),(328,981901277066838131),(333,8485984209099603533871),(335,128452353101016640017219596),(340,7748353170471006617740),(342,86446239720617418101612558),(348,851282596369686643),(349,986402131270672523),(355,1531950),(356,120960977551507),(357,413),(366,98967926202513),(367,371),(368,63140865400600210088290008187105935388),(374,123155504037921),(379,2515303550009019421672902249234470),(384,17531416866987303042629638),(386,6287829244992428595538186706436102),(387,100617462112370),(389,1585320401323032608),(390,99517816004722),(391,916183833466578105988018880562),(392,287),(393,124257364500594),(395,1562802403186180128),(396,819754100241612915),(397,355801414938869777),(402,86871888371745),(406,4206235996809310306327),(407,9187428909396083916950),(409,815239503753166984),(421,102266997989522),(422,1058473471284396146),(424,9187564045425672831090),(425,119857236893723),(426,1135030266232520905),(428,14094163992),(429,12986944727088460570656),(431,1414190210337841178),(433,851248505401106459),(435,136349642858551),(436,4464512927989814886425),(437,71335294236808805858263178),(438,626446022704158281875865084041),(439,4427475311459307946008),(440,55315034689386229911437448),(441,72846303955397148637479047),(442,1053963273782313099),(443,1139547611097522345),(447,100949253977952506867752974),(448,9335169523759611019379),(453,7505387883296789250697935456788507),(456,940939013525403961419945697309),(465,116561924006023),(466,1139547609553813618),(474,359),(485,1035948325114331336),(494,1837524727892598790),(499,1040455772629549103),(500,42041298039091981039655947453574930446),(509,128102769434758),(511,10551947481160811274251),(514,544988886594748441),(515,584377824357759404861687955592),(517,15100797073),(518,13355929156954645700650),(520,34759974995184208725999622),(523,1558295504352788506),(527,1841989291702673418),(533,8523328098445674242163),(535,1855536378965262368),(537,8634062628074497851506),(544,1630361895557537869),(545,12765583798204147130397),(548,623996741945462929414557974642),(551,1504246261309063182),(558,1504246261309063238),(559,1504246261309030414),(560,1504245711217672206),(561,17594266599438),(562,1612416773058781282),(564,7859263322892843270280),(569,1837530776011939919),(571,986404329086156979),(576,111230030490288337657135151),(579,126458938376392),(583,94908794393493469892411451),(584,139103321694353),(586,1801502528748806162),(588,14295916658),(590,70730462468694406227099762),(591,14698569842),(593,14161174642),(594,120410684416114),(595,981901281160478835),(603,1139547608681250930),(604,921139219441970303187357696050),(609,121508719665298),(611,1013430326440222859),(619,1837521980254421017),(620,131955220553809),(622,1121523862779265176),(624,10551893412126692392967),(629,136905372278937),(630,1008893188150878287),(631,563016481593032760),(632,10551803340134145040406),(633,132506654736553),(634,1049465170840576134),(635,8117553796213009211526),(643,1747449987975569480),(649,4612231017210728374301),(657,1035891143395065898),(659,9335169526510470668403),(662,76473745654669071705620632),(663,30790016974870),(665,66528238829624),(667,9298276037814301646908),(668,138550948626493),(671,37783101309035419481268255),(672,4612231017210392829981),(673,76171218979794943164678300),(674,409868250168680467),(675,424),(676,67797402372312750923445173886997069834),(677,29319845686869884500394006),(678,8043708259925788590112),(679,7563957791726800871560),(680,355801964828901393),(682,12322906976431257542670),(683,76171514195260714602004595),(684,299616249703458678612812840966),(685,827043686533867342118183862342),(686,32438948806682),(687,17594266632214),(699,129208120270962),(701,15436898419),(702,15705333875),(705,4612203994514123972650),(706,1085494517279613073),(712,1121524415823536281),(715,1139539913844375666),(723,716152614832693382),(730,940939013525403965817992208413),(732,16712081577),(733,66496823744058005826723980),(735,1080992019109970070),(736,9298167940976811278486),(744,58830449360938),(745,1504253408134668358),(752,544988887400054809),(762,7707625169460437423097580949741640),(763,53332220182560),(767,127007284445298),(770,76171477279255113835266162),(772,10994750418568285085706),(773,1121528812594921645),(775,9335174029561348718773),(776,9150666051479267508390),(779,442414),(782,1657386792527921232),(783,1657386792527921200),(784,1657386792527724592),(785,1657386792259289136),(786,102262299353139),(787,335),(788,1121530463137849554),(791,4169428061659701960721),(792,481935193277063238),(793,114852565067381536404766771),(795,104576326593708772664172570),(800,134705409843314),(801,3579078210303484485661),(802,563012083009781840),(803,517972787932479526),(804,1139547610090717298),(805,134155586650226),(806,134154512908402),(807,124258908258418),(815,75264635327069211141005426),(817,307045703955184262902547415072),(818,563013732679901244),(819,139104933027954),(820,136905641074802),(821,136905640812658),(822,63779392733266),(823,139104664068210),(824,76171477279255118063509618),(828,9335137989766931775669),(829,1080987069696835665),(830,8043618172539943247899),(831,1135041810500321395),(836,1693419988130267224),(837,1693419988130267192),(838,12987588814957059964960),(839,1035923583082487958),(842,1121530463137374361),(846,12987016787981637378080),(848,4612212999513684181024),(850,1711436585663037532),(851,1711436585663037500),(852,53332488618016),(853,1711436585126035516),(854,1139547610426384498),(855,134705007009907),(856,13208949747138566045766),(858,67707483562114764608946209),(861,56825306493165181198278796),(864,544999334170386520),(865,563016481593196636),(866,4612194957624229470234),(867,10604478497),(868,111225640025575111036100625),(870,1040453024655581298),(871,213856219643910),(873,216055242899462),(874,1711498158918238268),(875,213308745809960),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,1121530463070601422),(881,3514655),(882,3547451),(883,2170366398229017461856369264246802),(884,8670987648569691291822),(887,9298276030114096889970),(890,716158662482206859),(891,4685796223563058870448514441199730),(892,136901345615986),(893,1666466566462398514),(895,3383583),(896,303),(897,136903493369970),(898,240187269024894923367306575878),(899,1121498024121827481),(900,886441239347285044121161228386),(901,981871590654828571),(902,218256548134952),(903,220455571390504),(904,3099404326940413845510),(905,3187043),(906,990912328437547147),(907,508960090113040416),(908,3350823),(909,32038452888361113923944458),(911,264946674421302480245042307086),(912,37783101309046414865981457),(913,416),(914,463901001343385614),(916,1062978720179241074),(918,91277847339953085911261201),(919,67707963380129261694312481),(922,67707963312575267686416417),(924,563016481593065532),(925,3547447),(926,2103172047373022330904),(927,64080595431817482507239564),(928,136905372541104),(929,517946396431958042),(930,544759813427198308464242081834),(931,32644945066126123295170586),(932,76473745587108477205397618),(933,129758144315491),(935,10067533938),(937,1121508470824583282),(938,218258695880776),(939,3099395317538511470598),(940,3318099),(941,3318109),(942,1824026575072108616),(943,27808651491856696322809878),(944,224306009833544),(947,32039633624114613744893962),(948,124259109650546),(950,3383631),(951,28723617905),(952,409860003831472142),(953,3481935),(954,3514703),(955,15503843351),(956,3187027),(958,563003285842886688),(960,355810211233259546),(961,1085496717980836020),(962,1058470171944542347),(963,139103724904562),(964,3514715),(965,1504284744283185166),(967,37480131907821365445066780),(968,76171477306278366437531848),(970,32989308665882),(972,10551803352778528759833),(973,8892389103253648261258),(974,544988887400448032),(975,11585118278274758623261),(977,28455182449),(978,563012083009732650),(981,9187518995683692052594),(982,3449191),(986,1010267275345448851108805279782),(987,8117414163180929843339),(988,3416427),(989,3357573164031870754841),(990,3481963),(991,7416298266895443984529),(992,4612231017211802509372),(993,37783396492986988374745143),(995,37480832969660159670714408),(996,139104396075177),(998,13651153631026661179442),(1000,132505983885488),(1001,8597223185323509571698),(1003,56826413324833400894414988),(1004,3416435),(1005,12322780866295170981919),(1006,123708481183889),(1007,428),(1008,1103501769634365555),(1011,9187460449436949430387),(1016,86441553675610017862246425),(1017,36573880323514957748928556),(1018,1720343),(1020,481918149437308975),(1021,37782879731931553494065183),(1022,436899197002973213),(1023,896306371617738378730550288463),(1024,1062978718434410635),(1025,463901001410535438),(1026,927837191353401366),(1027,436899196801646618),(1028,69521278336081311319507059),(1029,6862891436128740794384),(1033,1139534415481421978),(1037,9298167939323516395550),(1038,12987016787981636984849),(1039,1499182),(1040,7637672709877644050571),(1041,1139531116342124698),(1044,871584749913088801011032358944),(1045,67707963308071667656384545),(1047,129758144356491),(1048,8043708236831480209423),(1049,12766200861180406939674),(1053,8486430115495793778730),(1054,13356357008817132494946),(1055,32989308600346),(1056,355801964828868625),(1057,720662262310920328),(1058,136904768413849),(1059,517946946456313882),(1060,827016490425324027076103684110),(1069,563013732679901276),(1076,8117283551094550700171),(1078,66527433523256),(1081,8855364996965891448886),(1091,124257096065138),(1092,74961665795205130460020768),(1093,510087517066062468189822115862),(1100,1121525515335147634),(1107,1053968764359983142),(1108,120408805294214),(1110,86871888756769),(1111,14020088509751536082989),(1112,1085496717980688557),(1113,126458669998286),(1115,409860003831472150),(1116,720660062750736519),(1119,10551893420373096783894),(1120,10551893412126692392977),(1121,1035951624186085576),(1122,1040451924674576498),(1126,9150666053128802877545),(1128,15100780689),(1129,9298276032309361516649),(1130,14698463346),(1132,12322934001327489499206),(1133,1720391),(1134,1121528813869924466),(1135,9150621011627119288416),(1136,10551947470165694996502),(1137,61964790780053343849029774),(1138,9335137985368885264541),(1140,990912328102027398),(1141,517973337956999210),(1142,94909975052706117683920943),(1143,1116992773346967574),(1145,3099395317540793450536),(1146,3481959),(1149,1058466873409683663),(1150,9150666051479267827827),(1151,129207382007922),(1152,1695879),(1153,113813010768017),(1154,100955857835763100998164494),(1155,76473450479738995181469876),(1156,3547423),(1157,129758144512043),(1158,1139547609687761010),(1159,954876934147530897),(1160,11142297321521979711530),(1161,9298140911124588765262),(1162,2482463),(1163,12322785372643577421855),(1164,13490135175),(1165,10551947470165694996494),(1166,11142315338119512449038),(1167,842271545871089778),(1168,14020088512500382261301),(1169,1139544860908814445),(1170,9335174026812032729202),(1171,353),(1172,124259512238194),(1173,88521223381088),(1174,121504357154906),(1175,139104396075240),(1176,109412029908202684592807978),(1177,37782916774041237999403034),(1178,1139543212648317130),(1179,12322785372643845726225),(1180,3514721),(1181,10551803340134145040398),(1182,109416273159295822887477290),(1183,120407060603014),(1185,139104932528242),(1187,9335174026810422042738),(1188,544741980185123670825773383814),(1189,15503843530),(1190,139103322218696),(1191,9187537021626939244658),(1192,1139531116141191322),(1193,139103322202272),(1194,3481903),(1195,83566574952471),(1196,1292563332980850710),(1197,28110587807869520008265734),(1198,2547999),(1201,3547439),(1202,139103053766856),(1203,3416445),(1204,213310893555784),(1205,136905372278830),(1206,11585073224685896048666),(1207,71636972158769917806723212),(1208,14698070163),(1210,1139547610090455154),(1211,4243233067197262110767),(1212,123705662603297),(1213,3416411),(1214,1121525514999603314),(1215,16980385992),(1216,9187537018878160076914),(1217,1139547611097473208),(1218,13893181582),(1219,139104932921458),(1220,123323420671523352985853984),(1221,381),(1222,61057211016662830317445259),(1223,139104395829424),(1224,9335174025712856998109),(1225,481918149437284378),(1226,8707854107418469433483),(1227,1139547607003398258),(1228,13208413754460270542886),(1229,8633787858466026315806),(1230,136905372786861),(1231,1053962166820683855),(1232,132506722082989),(1233,14295416979),(1234,916142128071627735384957280306),(1235,1058462474557808839),(1236,3481969),(1237,111230030490288337657126959),(1238,94905289007702009469853725),(1239,3449203),(1240,132506721845357),(1242,136351858475181),(1243,833263249520951440),(1244,120410684883144),(1245,905332389169143944),(1246,10671546506),(1247,1135043461982617789),(1248,1918659564040838266886),(1249,32340684347767820887670790),(1250,13872496542762679066649),(1251,9298275992726473170974),(1252,11142315338119445266446),(1253,995408780903792754),(1254,1135044011469906035),(1255,13208332681418425950255),(1256,3800385095994014294027),(1258,129207784136843),(1259,1058466322848006215),(1260,129207784038539),(1262,1139543212648317098),(1263,64078972100324597892792456),(1264,1139544862318485724),(1265,1139531116342493384),(1266,110514207260777),(1268,8634112154473641828406),(1269,896306371543924372040243961903),(1270,91277847448039477437923375),(1271,32039633624114613744893967),(1272,17044175241230),(1273,13208990254245236752422),(1274,15101296673),(1275,132506990731465),(1277,4206235996809310306322),(1278,7637672708777528352904),(1279,120410080493682),(1280,13893181590),(1281,123708951330966),(1282,1135044010866016371),(1283,53332488683552),(1285,116562125750471),(1286,123709890977992),(1287,15101288653),(1288,12282126450),(1290,128658296430691),(1291,13893189833),(1293,120960977617043),(1294,9335169523761758765171),(1295,120410617782426),(1296,119860996128883),(1297,1121528813870293106),(1298,1117025214578606280),(1299,139103389261938),(1301,945869731268804746),(1302,481935743771099215),(1303,15101173963),(1304,76473450479738995181469900),(1305,102261762416683),(1306,481917599077490714),(1307,124259646742642),(1308,136351656902713),(1309,85222218612870),(1310,1121530463741853896),(1311,15101288648),(1312,1302582),(1313,1302574),(1314,124259109585010),(1315,136904366006386),(1316,8634112154473709068347),(1317,9298280541963484373107),(1318,79172421165135),(1319,14698070130),(1320,1139539913039519898),(1321,1121525515335311474),(1322,129207314800838),(1323,1139544861244612796),(1324,138546586230899),(1325,12282159242),(1326,1062978720179503218),(1327,139104932823221),(1328,8855364983771751915550),(1329,127008224387187),(1330,7707625170669437038695704552898632),(1332,1099007517198532722),(1333,139104597278893),(1334,8634067138824709456076),(1335,9335169526510537777267),(1336,1135039612953886941),(1337,9003002016999626956948),(1338,132506923163821),(1339,13356005721448725102666),(1342,136905372786864),(1343,123155906789409),(1344,990912325082046578),(1346,127007687565462),(1347,12765709902292852490266),(1348,900821639964467334),(1350,1139539913509298381),(1351,113812742332561),(1352,1085497818096238760),(1353,13577312604388730871887),(1355,12987052816778052313120),(1356,626472622171607639805522198643),(1357,71032730817082910458577057),(1358,995415378242396298),(1359,124259512262770),(1360,108207494967663784778072111),(1361,9187577556224219463794),(1362,1121520564580032626),(1363,56221766037669437796352171),(1364,1135044010866090099),(1365,14697947250),(1366,126457931743432),(1367,134155586986098),(1368,1139547610761625714),(1369,1139534962686836850),(1370,626472622134709627167352127603),(1372,136905372393641),(1373,128107802738802),(1375,1139534963089514610),(1376,13208413754460270772294),(1378,136904701657257),(1379,9335174026812368273522),(1380,1058472919582457970),(1381,355810211233259542),(1382,1117027409843110003),(1383,136905574195431),(1384,14020088505352482938909),(1385,76473450479738993235148974),(1386,1017933924591100018),(1387,14020088512500852293692),(1388,1017928976990388338),(1389,9335174026808475754610),(1390,9298280541963484291187),(1391,891425031574052344718489616454),(1392,69521278363136448215449715),(1393,1135041810433212531),(1394,1058466323049701515),(1395,1612416766616289350),(1396,8707921672962785788108),(1397,14094057610),(1398,1058466319492538482),(1399,1171591),(1400,136905372827879),(1401,14295416946),(1402,10551893412126692425745),(1403,8855364955734205489222),(1404,14295441555),(1406,517946396499173398),(1407,9298244509316563935374),(1408,9335151511563212128460),(1409,4243233054552609906714),(1410,5903665252851260743816),(1411,113259361722383),(1412,123709823361169),(1413,1135011022429913265),(1414,8855419053355559501905),(1416,123709823361177),(1417,626472622171603138407065878735),(1418,12765561280206010277919),(1419,120960976576539),(1420,127007687368839),(1421,563003285842821152),(1422,136905372278929),(1425,9298240006267967611082),(1427,9298240006267967471818),(1428,1622039),(1429,139104395952301),(1430,200666509836360),(1431,1892559),(1433,644071375254192175),(1435,76473745650166570851860680),(1437,1228883),(1438,12765709898993713274909),(1439,1139543212648267957),(1445,179771359182854),(1446,14094164121),(1447,139103053611165),(1448,9335137998565105172637),(1449,1666456664415027250),(1452,132503232192657),(1453,114852565094406983399596124),(1456,132506655146185),(1460,136904701657289),(1461,13289054361),(1462,15503794326),(1463,8707921672962785788105),(1465,132506990485703),(1466,13288857753),(1468,15503401095),(1472,127558852616358),(1477,1085496717980950733),(1480,120410684342406),(1481,61147003124512628533347499552801423432),(1482,1630361895557636173),(1483,198465338834984),(1484,128108608643282),(1486,1085494517883805879),(1489,127008761258150),(1492,15503376519),(1493,1139543212648186057),(1497,10268893322),(1498,37783101309053563839307835),(1499,13577366650333038387277),(1500,12322934001327489499150),(1501,1135039612953878729),(1502,679959),(1504,120960977158219),(1507,121510733349021),(1508,136901546647657),(1509,15503450247),(1510,13288857735),(1512,8560329705972183711912),(1515,1085496717980852429),(1517,71032730754029767500349595),(1518,1121523315976560841),(1527,1139539913106604205),(1528,127004264513674),(1529,1121528813870399662),(1530,129206508986507),(1531,1139547610493149365),(1534,911193692718559914615343013959),(1535,1612416766616059942),(1536,13208990287230585585702),(1542,6752269527285920612497),(1546,13892935819),(1547,139100905865373),(1552,130306826453197),(1559,11585118260681968443421),(1561,8670987639222433071242),(1563,1139547611030405333),(1564,9335174029561080414408),(1569,986399382491603098),(1570,13651153627726985224245),(1572,15100797085),(1574,129207784562827),(1577,13892698187),(1584,129206509478030),(1585,1135039612953886923),(1587,9298280541963685626060),(1593,113812742193227),(1594,139104396075184),(1595,12765628834750780792858),(1596,13355924648406880313355),(1598,136904701190297),(1602,5903674262249538740366),(1605,119860660609139),(1610,16980386011),(1611,139104932528309),(1618,9335151511563211866289),(1622,13892763783),(1625,1842004685268148230),(1626,1824007878944710662),(1627,123709890822301),(1628,15101132957),(1629,13429788193594314203180),(1638,98416425255046),(1645,8523413684433464967302),(1646,15503843478),(1647,6789122481387425939603),(1650,1135039063399309484),(1652,127007821758663),(1657,129204025663563),(1660,11437499272096421175334),(1661,116562125750422),(1662,15638012054),(1665,1139531115805270173),(1666,1139531116543705242),(1667,1121528813870399654),(1668,11585118260682304167978),(1669,30829600828698431366184966),(1672,129207784546474),(1673,927828394320977935),(1677,123155906691105),(1679,7600896314770914394139),(1683,13208386729564038815782),(1685,113260301246479),(1686,164378196393990),(1687,15100747921),(1688,119853948723275),(1689,1139539913509134509),(1693,4237642543515028428393852329292736487647207468),(1694,12322906976431257542726),(1702,96217066512527),(1703,1058466873409249419),(1704,1843233),(1705,13577348635934797389872),(1706,1085466478122467473),(1710,1896078671618916402),(1711,139104932765865),(1712,1139544862318485692),(1713,86441553675605619815735313),(1716,13355929156955920621615),(1721,139104060145757),(1723,1121524415823773900),(1724,8043694749126906568850),(1725,129207314800782),(1727,128108541395150),(1729,1139539913106628796),(1733,7600878300365559554063),(1736,8707921672960638042284),(1740,9298240006267967209642),(1745,128103306305670),(1748,1121528812594897041),(1750,9150404784419448447030),(1751,13872496542763753201720),(1755,11437499272096421175318),(1757,130304208887976),(1758,136905372401833),(1761,75264524642109965081100456),(1765,131951059410991),(1774,10551947463568558104593),(1782,10551974491763392094230),(1785,109412398870107956040917039),(1786,15100797081),(1787,76171182140358783877128334),(1790,9298240006267967193133),(1791,1837537373954220104),(1792,1058470171944239243),(1794,15089702393262884872232),(1795,1842038771873669164),(1796,123617277286611945135743031),(1799,13893156879),(1803,106390084321065885076029457),(1804,1058466873409659027),(1805,1058470170803527819),(1806,129207314800775),(1807,120410415939723),(1808,1751932692720738310),(1809,1121530463808970936),(1810,132502963200105),(1811,1139539912234213546),(1813,1085496717511073962),(1815,1751930493697449994),(1816,792729752825872427),(1818,1612416773058781222),(1819,891425031574052344718489354278),(1821,11437526291494759424041),(1823,299598718729367594470465421318),(1824,117581244339748101895807014),(1827,8195009592078595304595239553302568),(1828,1823983689688825871),(1831,581655),(1832,8892109854235006476430),(1836,123709756252305),(1837,86441553765684210439553055),(1839,1135026959375073312),(1840,1058458625931436205),(1841,76473745650164370754699433),(1844,136905573703833),(1845,139104932503705),(1846,9335110971468507898056),(1847,9298140877039728304144),(1850,7600896314764337471503),(1852,136905372786872),(1855,76472675437228434505547921),(1856,66498483964537087903039633),(1857,39216688545571643131650155491791970444),(1858,66196547657538609962229900),(1859,55617266144289887205113992),(1862,5903665248452677296264),(1868,12765628834200420605963),(1872,108203104088588605979025455),(1875,8707921662516351344815),(1877,139104932520117),(1881,76473450479738993033724076),(1887,824251651280019601),(1891,86871619936289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26416089150559 0xcec39a87b7111a 0x18443258221137e 0x213c0f7821b060e) (w 0x218c2fe84490786 0x297462680591396 0x19c14382830512 0x2ea4302800b00c6)) (q (w 0x17fc688826907a2 0x253a02cc20d0aee 0x15dc2ff842512fa 0x2a9a02cc59700b2) (w 0xc34166823f0432 0x221c3e9864f069a 0x16400584a30626 0x15dc2ff8d111752))) (q (q (w 0x2443674059949e 0x7ec6424067812e 0x161c1f986888123 0x15e407c41ef8b46) (w 0x4fe09f8b3e8453 0x8fe338866f14d1 0x99e17786510c95 0x11d41ff8e2f0a0d)) (q (w 0x1f7c2fb8a070dc6 0x4fe09f89068507 0xab61a2895d0341 0x95a183ccfd1701) (w 0xae5d4802b07da 0x247212bc627122d 0x218c464830d8e02 0xd1609184ce8677)))) (q (q (q (w 0x2d4a224c12b00b1 0x48c3a745878916 0x168e25181028b2f 0x14ba2e1c1570abd) (w 0x2a20edc53303b6 0x70c33e40a9877a 0x7ae0f58642877b 0x3a299c1c31115)) (q (w 0x22544278891010e 0xc4449d400f9022 0x17602e8e1e8623 0x20e22ffc3c30d8d) (w 0x213c188c8790622 0x387c2ff80810162 0x10a450b82ba8bff 0x122444842bb8bfe))) (q (q (w 0xaea007c811001e 0x211c43342bb8776 0x2cc70f45ff90f2 0x11a4544814e8167) (w 0x3c4314605897e 0x1435a400f912e 0x184670f80b10012 0x18442b385211159)) (q (w 0x387c05880a303ca 0x1c5450b8a0c8c23 0x10a423346358852 0x28c022800e88cf) (w 0x18d43088e1f0162 0x27fc059857b0f0a 0xb4c3e8400f8852 0x2c60b989630422))))) (q (q (q (q (w 0x8741538477072d 0x28943e885b905d6 0xf4c226800f0162 0x15ec3c2846707be) (w 0x218c15d84ff165e 0x17c05180810166 0x125c21489ff1c3e 0x10ba007c4290a02)) (q (w 0x17400740b18dfe 0x3c70c800a801f 0x2ce24f84fc80bb 0x349a108c31301f1) (w 0x20bc3cd42bb876a 0x160430f42eb8bfa 0xed616582430f96 0x31e2214c51f167d))) (q (q (w 0x6b42df44138826 0x28cc44a442f930e 0x5561be815488cf 0x364053806f0015) (w 0x35341928ec703ca 0x2c12053c5531a36 0xbdc475411f823e 0x1424058891a864b)) (q (w 0x11de09589708163 0x2b3a308c5810c75 0x1d5a31ace79066a 0x10e4026848d09b6) (w 0x92c22181af0616 0x1b8c3c48939036a 0x2d3c33c41af8a16 0x10ec35444398766)))) (q (q (q (w 0x1f7c3ba8471089e 0x13ce17484f28a17 0x117a089c1130db1 0x21e231ec849161a) (w 0x141a321c88f02d6 0x541f986718d9e 0x594273845d089e 0x1424361444f87fe)) (q (w 0xa0c26a896888bb 0x1f7c37183ff1c5e 0x19f608b8aca8cf3 0x1af609380350665) (w 0xd22053c2e5014d 0x4e617d8cf90272 0xcd619a83290c99 0x27c20a2c1451071))) (q (q (w 0x133a118c2311cea 0x36da35fc9df08d2 0x4441a346cb8fea 0xde09380368da3) (w 0x21fa375c1271959 0x129a186c8bb061a 0x1344011802d08d2 0x78c0908179000e)) (q (w 0x11a60f2812f15de 0xd2e1a58e870629 0x19ec4668d3d0465 0x23946c185e51b96) (w 0x226c377868b0d72 0x8ce1e98121111a 0x22c03f8e6f102d 0x268433d46ef9062)))))) (q (q (q (q (q (w 0x1a4410f86ef08be 0x190411984b706fa 0x1f7c3ba83d30ca2 0x223416587eb0f96) (w 0x7e2119c35d0916 0x117c230867b0812 0x192c35b85790dde 0x5340d381a90466)) (q (w 0xb4245833302a6 0x8c3ef87750696 0x1c0f283d507da 0x894446812102ae) (w 0x134448c8af307a6 0x218c090817908d2 0x78c1df83c3078a 0x7940978aef195a))) (q (q (w 0x8045e588c28353 0x69c06a41f99232 0x78c00381ff0d7e 0x32b40fc81a9006a) (w 0x69e0f2812f15de 0x219c43c8b031129 0x78c0ab83bf0786 0x4bc57783c510c6)) (q (w 0xf940a041a983ca 0x20e20fcc12f09a2 0x209c0fc881103e6 0x10c20f9c1a705da) (w 0x7d40bc84d111c6 0x6a461981f30ad2 0x78c1e283bf195a 0x140f2857b15de)))) (q (q (q (w 0x6a65e581a7025e 0x3520f9c4990059 0xf940f983d300f2 0x15a40fa8bcd0046) (w 0x6a40d381e5014a 0x8c2b482ec8047 0x26ea011c1e5034e 0x1dc1e9821f07ca)) (q (w 0x79445c41a780f2 0x7ce2b48d1a8353 0x74c01181e50352 0x7620d4c02303ca) (w 0x6c401b41d38046 0x69a01bc563196e 0x1af40a9814d0216 0x49c01b8d1b006a))) (q (q (w 0x8c0f281a903a6 0xd42b48a7e806b 0x2252011c02303ca 0xe643e040358bbe) (w 0x353c0c08895037a 0x346c53f81e500de 0x29fc01188e8806f 0x224c2d78b80824f)) (q (w 0x20416980271006 0x29c06a80dd10c6 0x8c005806f03ca 0x346c127803b14fe) (w 0xf544f240a7867a 0x204169845f0c46 0x225c23c80d501ba 0x1f7c3e58775014e))))) (q (q (q (q (w 0x1bc0f288910596 0xec53f80230016 0x29e4468d1b049e 0x177c06f830d10c5) (w 0x68c04080a105a6 0x35406e82a10556 0x54c10f83e306f2 0x4a41b88c0d09a2)) (q (w 0x1bc0f280a710ce 0x346c1278bc70076 0x8c0058127001e 0x1efc5e340a194fe) (w 0x49c0508123020a 0x28668d8a7f049e 0x12840be81c91139 0x42c39f40a794fe))) (q (q (w 0x1bc39780610846 0x29c44e800b0a56 0x29fc127802303ca 0x2c2a053c0a11a36) (w 0x1bc10281bd0212 0x108c742873e81bf 0x93c0f2806f00c2 0x2f1a093cd1b14fe)) (q (w 0xcac0ca410f821e 0x1284081810f0376 0x794093800b020a 0x346c53f824f0046) (w 0x284053893f0d3e 0x27d2050c02314fe 0x2844bc80a10a42 0x11dc011800a8143)))) (q (q (q (w 0x26dc0f440a78142 0x54c33d89d9136a 0xf8c201845f0af6 0x2dd4502877507aa) (w 0x340c6218cfd0fbe 0x2040308497111a 0x293c0f184cf0dea 0xf1400781250786)) (q (w 0x368c06a410f83ca 0x2bf41b3835d0d36 0x1bd4088806f013e 0x15e2093c1e505da) (w 0x2bb42928529118a 0x219c09380b301f2 0x29c08788790786 0x29e0508d510046))) (q (q (w 0x48409285a703c5 0x11dc01180a703ea 0x61c0508d5103ca 0x110a050c0230142) (w 0x1f7c3c488391676 0x21e40508891111e 0x2a053c1f5024a 0xbbc3fc410f9346)) (q (w 0x26f4011810e8243 0xd743f382a8821f 0x79417d8db711de 0x1314326412790ce) (w 0x89424c8869037e 0x21e40b9873b024e 0x27c0378111024a 0x43c00481770dea))))))) (q (q (q (q (q (q (w 0x43e05383c30142 0x28e444d84df03b5 0x10ac44941278e06 0x49c09c82210456) (w 0xf1443181730e76 0x944de882710f2 0xf0c4338111024a 0x49e08780ab1122)) (q (w 0x4e637a80910015 0x8c08780ab024e 0x8c09c410f814e 0x1cc48741278156) (w 0x10a093c127137a 0x10e06a80d904be 0x10a086c1770219 0x43411281e706aa))) (q (q (w 0x4944de809f00de 0x225209cc02303ca 0x122c516863f0e96 0xbec10789af099e) (w 0x140c54e8225089a 0x11820c0c88f111a 0x65604084090c4e 0x18043038af71129)) (q (w 0x65422982af0772 0xcdc07a84d307aa 0x77c0c081bd0372 0x21e4021800b111a) (w 0x219c01181e5111e 0x49c09c86f50786 0x1e41e680a1021e 0x5d42dd4043814e)))) (q (q (q (w 0x8c0f289488303 0x22520cac0790dea 0x220a0d1c2fb0ff2 0x68c43d887d145a) (w 0xae4081848b06d6 0x5d408286bb0732 0x2a74112844d0016 0xf1443181950a06)) (q (w 0xf0c43380230086 0x43c09381390dea 0x10e05380790142 0x30cc107856d1ab9) (w 0xbec0dd83990346 0x218c24584a301ea 0x7940ba83c5099e 0x28421883c310ce))) (q (q (w 0x28414841038dea 0x8c081800a832b 0x4e443c86f5024e 0x29c050810f024e) (w 0xdb442141038086 0x14ec0f3819502ea 0x4e40218103044a 0x29c05081e5024e)) (q (w 0x2082021c891021e 0x2cbc449410382ee 0x49e4318803021f 0x372c31683fb023d) (w 0x78c040812705a6 0xf0c433800b02ea 0x7941e288630206 0x47e17681250046))))) (q (q (q (q (w 0x8c0f281750179 0xbb409280230016 0x170409a8b4c817b 0x202426883e3169e) (w 0x47c11280bd0012 0x47e17681250046 0x1f7c18687750c79 0x181c6e584d107aa)) (q (w 0x218c15783b90c02 0xcdc040888d078a 0x78c02a81b9037a 0x28408f82ed024a) (w 0x79402180bd02ee 0x1540308453014e 0x4940f2817703c6 0x29c08f80bd05da))) (q (q (w 0x372a093c0430142 0x224c40182d30c5a 0xf4c5ba8cfd07c6 0x1540dc810b024e) (w 0xf0c0f188670102 0x2f41e2817710c6 0x47c176812503ca 0x15605080a70086)) (q (w 0x133c1ef860507a5 0x49401181e516ea 0xb4c3158dca817b 0x49c599846a824f) (w 0x112c228894b1126 0x219c05e800b0302 0xf1408188630786 0xbb4092811f00aa)))) (q (q (q (w 0x8c0f280a70086 0x2272021cd510142 0x21e441c889b0a82 0x210c07f836c80ab) (w 0x2f624c84ca814f 0x1cec38d82490691 0xa540b986310646 0xbec118874315fa)) (q (w 0x44409488670bfe 0x28432184a7099e 0x17fa081c043109e 0x2c5424584cf0252) (w 0x47e4278879049e 0x49e24c86690c99 0x7ca05bc0b71401 0x55c3a1413583ca))) (q (q (w 0x2be403c83d28273 0x3054161800b01b2 0x2b453f802303ca 0x1cc0054177826a) (w 0x1da456c83d30946 0x17942ed88950ade 0x5dc16882d30c3e 0x2b04110856d0782)) (q (w 0x2a444b859d1332 0x8c056846d07aa 0x83c3d682cb0f96 0x3544449889b026a) (w 0x32c0dc40a98086 0x1ad4082884301fe 0x105c281840908d6 0x2154245816b162a)))))) (q (q (q (q (q (w 0xf1c09480fd099e 0x29fc09a802303ca 0x10c050888f10f2 0x226c3ef87890152) (w 0x210c00540a99aa2 0x29fc054803b13fa 0x4d401181e51aa2 0x2dc65b40a98086)) (q (w 0x10c05481d88197 0x4d602181d88153 0x337a0bbc45d1121 0x2ba4212800b1766) (w 0xd740bb85e50bb2 0x4d401181e51b5e 0x1fac4478a7f0af6 0x2a444980a10596))) (q (q (w 0x10c6a8889b0ca6 0x225c5b78a248303 0x5dc2f2857b0302 0x223c44d80a9113a) (w 0x185a0bbcd510142 0x24c431d827305f6 0x1f643dc88950ade 0x5dc44d86530e46)) (q (w 0x2a44468893113a 0x5de43c80a1111e 0x18ec32b865511e5 0x2dac43382fb044e) (w 0x17ac56083d507ae 0x83c3d6856f0bd2 0xfbc05384cc8303 0x10941e6800b1766)))) (q (q (q (w 0x8c0f285d915d2 0x172a053cd1b14fe 0x6062b7840f0302 0x29c2f28a931121) (w 0x15ec2ce8181112a 0xb2c3e5889b111e 0x224c39187d90f72 0x354443c8177111a)) (q (w 0x28402180a9026a 0xf3c51240a7912e 0x103c2e585e5143a 0x29bc51888950ade) (w 0x1ee4447857b02c2 0x29c44688930e46 0x10c0508d5102ee 0x39fc06f40a78152))) (q (q (w 0xccc12e8199043e 0x100c0a980dd01aa 0x8940f284d107de 0x165c005806f0142) (w 0x1b1c01180a9026a 0x5860218d1b014e 0xb74040880310c5 0x50c06e80d505a6)) (q (w 0x18720bbc06f0212 0x17f445e88df08ae 0x114c28489f10bca 0x103c44a83d31036) (w 0x122c24c841700fe 0x1f2c3ef8789111e 0x305c556889d0596 0x66406a80390076))))) (q (q (q (q (w 0x6e40e0806502ae 0x444094886702ee 0x224c005806f02c2 0x8c0f28d1b111a) (w 0x28411280430d8e 0x2a409a80a70b2e 0x2a405382250ad6 0x216a032c0a103ca)) (q (w 0x227451e88970ca2 0xec10f8b4f1ca2 0x2fd44fe88950072 0x29fc12781e50146) (w 0x2a051c5031a36 0x89437c80a30b2e 0x7942b4824f0046 0x2a61bd821e814f))) (q (q (w 0x41457c814f1b52 0x19dc73441358246 0x2fd4051807318ce 0x155c58e81350016) (w 0x29fc0118c8b169e 0x7942b4824f1a36 0x2bf44334073814e 0x1a6c088812906ba)) (q (w 0x288442184f51012 0x1cc08e88b30076 0x346c53f8023014e 0x1ce0f28569049e) (w 0xd743f38d7f0d35 0x444094886715fa 0x2b82051c0231012 0x41457c84cf0f7e)))) (q (q (q (w 0x346c53f80a30246 0x3fc74040a3849e 0x41457c84cf07a6 0x2b9c34940a78246) (w 0x133c26887e107aa 0xce460b8b0a823b 0x5240a1869700ae 0x15bc10787ad023a)) (q (w 0x27f406c88950072 0x2c35a806f17ea 0x8c0518c8b014e 0x93c4498d1b14fe) (w 0x7942b4887900e6 0x28e050804300ca 0xaac08580d307a5 0x37c10f81c11af2))) (q (q (w 0x36401c803b1616 0x2c35a806f13fa 0x346c53f824f03ca 0x2c2c0cc80d881a7) (w 0x4760378057040a 0x794094817710cd 0x3540cc80de826b 0xfbc20180df81ba)) (q (w 0x1bc08e813509a2 0x1be42cb800b01a6 0x8c03980a3015e 0x21e468d8a7f0142) (w 0x7942b4824f1126 0x37a032c0650086 0x28b401a407380de 0x6dc198821f0546)))))))) (q (q (q (q (q (q (q (w 0x53c01c848b01fe 0x48c0f28843099e 0x2234050888f020a 0x1e42268447165e) (w 0x140c0328af907a6 0x48c0f287bf014e 0x10c0f281f3020a 0x226a01ac0430d8e)) (q (w 0x1fd40e640a38e72 0x1fc04a86e30916 0x213c44d85590fbe 0x163c2ee40a79122) (w 0x187426584090bca 0x1f2c245889503a2 0x1fc5da82690f12 0x219c3a187df0596))) (q (q (w 0x1364554859b0b22 0x190c0538a4b112e 0x2d3c44e884f1122 0x29fc281822514c6) (w 0x2234050888f10f2 0x10c0328b2f1aa2 0x7040858102814f 0x47c265839907aa)) (q (w 0x1f7c03f87890916 0x2234447887903ca 0xd4005806f008a 0x29c68d8a7f0046) (w 0x10c42780a10c86 0x2cbc6a8889109b2 0xb74431404580ca 0x66408481c501b2)))) (q (q (q (w 0x11439a81c10a12 0x224432185ff0732 0x223c43c81e5109e 0x2c037819b0142) (w 0x346c53f8023006a 0x219c0218d51014e 0xcc460b811c808b 0x129c085814f00ae)) (q (w 0x7940948c0d099e 0x2c68d8a7f0142 0x8c02180351aa2 0x11444b40d3814e) (w 0x6644b7404581a6 0x37e1738e510c56 0x15c0ab8399108d 0x13cc10f40ff8372))) (q (q (w 0x11406f80ff0212 0x2c037887903ca 0x346c53f8023006a 0x28405380431aa2) (w 0x116069886700ca 0x218a05eca730179 0x37dc3a380d385ca 0x2f41e984530bca)) (q (w 0x103c19c8331029e 0xa9c44a8c17043e 0x36456480390076 0x664031839901aa) (w 0x6e4397805702ae 0x284447887903ca 0x1bc0328b2f111a 0x29fc01180350016))))) (q (q (q (q (w 0x29c0218d511a36 0x11e438f4057808a 0xba444a833b061a 0x17c60b88631592) (w 0xb4c16e808100c2 0x50c06e80d500e6 0x284447887903ca 0x1bc0328b2f111a)) (q (w 0x346c01180350016 0x15c0848045014e 0x1160218d5114fe 0xe406e825d02a5) (w 0xabc4ca80d880c7 0x18c60b821f1616 0x11426883e307a6 0x2c037806503ca))) (q (q (w 0x29c68d8023006a 0x29fc02b810b0212 0x3a0a022c0431aa2 0xec10f83d30556) (w 0x66406a80d90072 0x42408580450e6a 0x2c03780a700ae 0x7946a88a7f1a36)) (q (w 0xd402180a10046 0x23fa01ac04303b2 0x18474640438a42 0xd145e3800b0076) (w 0x60c24f80b313fe 0x29fc127802303ca 0x6f201dc0351a36 0x5fc5fa806f044a)))) (q (q (q (w 0x168a022c03503ca 0x2c48f817b020a 0x29fc12780350046 0x346c0f280d480af) (w 0x224c0bb806280cb 0x1940308ac900c7 0xeec433806f03ca 0xe45fa82251056)) (q (w 0x1141d683a9043e 0x29fc68d824f0076 0x11601a80570512 0x200c20383e31125) (w 0x114c169826107a6 0xeec43381e501ba 0x42c040898d10c6 0xea410f80391056))) (q (q (w 0x1ad41128735075a 0xec004802300d2 0x29fc02b806f02fe 0x183468d824f006a) (w 0x1cd41d883ad008a 0x8c03486b5044a 0x1bc0bf803b0012 0x29fc01a8d1b00ae)) (q (w 0x11417480dc808b 0xeb41d4821f0072 0x1a435a82250e6a 0xec127802303ca) (w 0x1bc01a817f0012 0x11668d8a7f00ae 0x19608483a9036d 0x87c034c03901a9)))))) (q (q (q (q (q (w 0x1bc032827f00be 0x29fc02b817f1a36 0x1ce0f28035049e 0x8940858a0b00b5) (w 0xeb40de81b700ea 0x1140308069043e 0x5fc037806500e6 0xd40f2803b00ae)) (q (w 0xee68d8a7f049e 0xeec022c319072d 0x2c0bf827f00af 0x87403b83ad0fae) (w 0x93c01a802303ca 0x16e01d8d1b14fe 0x79401a806500ad 0x186174854e80af))) (q (q (w 0x20042f2898b0d4d 0x1a632987c1112a 0xec03482651135 0x93c01c8061112e) (w 0x29fc68d805b043e 0x22741e8867f03ca 0x42c41540618076 0xec412786af0cfe)) (q (w 0x140c051406994fe 0xe40f2882b02aa 0x18a039cd1b049e 0x42c1e9886707c6) (w 0x18444e8ebf00e6 0x87c02b83990762 0x346c01d800900b6 0x93c53f817f00ca)))) (q (q (q (w 0x2242031c1e5006a 0xdc39c888f0a12 0x1a6201bc8970076 0xdc44d837d0b7a) (w 0x130c1e98063007a 0x18403480730216 0x15c1cc83b1113a 0x87c004803b1a36)) (q (w 0x93c53f817f00ca 0xde02d81e5006a 0xe401b805f01a9 0x7940bf8065043e) (w 0x346c53f824f006a 0xe40a6403780b6 0x48c0828065043e 0x79401b800b02f6))) (q (q (w 0x29fc12780350046 0x41a01bc05b1a36 0xe41e9821f0612 0x5ec09181050f7e) (w 0x1bc03c800b1086 0x29fc68d805b006e 0xd401181e5049e 0x8e01a83bf1aa2)) (q (w 0x7a01ac0670dad 0xf5420b858d0812 0x4bc01684d10916 0x83c3d687df0f12) (w 0x223c115829b112a 0xf0c2bf8867111a 0x32b41e28863077e 0x4bc0f1817902ae))))) (q (q (q (q (w 0x7e00580a503f6 0x7c0978ba91125 0x7e1df88790016 0xde2188a9d1d01) (w 0xf4c03c844d0371 0xe6315862d19fa 0x2234447829b1129 0x3d443c80371866)) (q (w 0x218c3a784cf0af6 0x2ac0ba81fb08ee 0x1e2a01dc12b0122 0x1dd4448888d09b2) (w 0x2ac040803d8fbe 0x209a02bc12b0122 0x177c186889b0bc2 0xcc42268a4b0296))) (q (q (w 0x87c1e98503169e 0xc1c0dc81b70516 0x9c06682e905ce 0x15c01c82d3019e) (w 0x128c24d80f5006e 0x11dc43183c30046 0x2ac040817503f6 0x7c01d812b0122)) (q (w 0x4ac26783bf078a 0x98c26e401f803e 0x9e06a8da30d36 0x8c2818afd1111) (w 0xf0c0928a390222 0xefc520801f0dea 0x21a425f810c806f 0x127c098403983f6)))) (q (q (q (w 0x9401c84bb006e 0x7c37a81250012 0x1bc04f81fb0552 0x9c00f86f5024a) (w 0x27c00283c303f6 0x7c37a812500de 0x7e24f818c800b 0x9e2af8bbd00fd)) (q (w 0x1b5c38e8e3b04f1 0x12c1cf8e2f0db2 0x4643a1884712da 0x37b449d81590236) (w 0x122c142403785f6 0x22dc1ad86788073 0x32ca01dc2cb0f2e 0x140c1ba4057812a))) (q (q (w 0x17e1e788c480b7 0x5942af40618f56 0x4c00a864680c7 0x13c02885d08027) (w 0x261c2d9896480cb 0x38c4484067815e 0x1be2bb813e80d3 0x17da039ca231b51)) (q (w 0x9c40e34075890a 0x1f7c3ba88971022 0x218c6e582bf0442 0x358203bc17312c6) (w 0x18aa03cc66f0766 0x396c446409185ca 0x115c0e84095911e 0x44402c409f8d52))))))) (q (q (q (q (q (q (w 0xf043c088628143 0x2962fd8b508147 0x1b3a053ca970cf1 0x21c44b4840f0a8a) (w 0x2ae3ef86e307fe 0x15a205ec269107d 0xc24a40cd9256 0xa3441c40cf895a)) (q (w 0x3663bb88b681ab 0x2d3c35b84391599 0x392439840dd96c2 0x38bc36b40df8606) (w 0xec26d828281c7 0x3d64688d128077 0x224207fc5351621 0x1fc401d88271a5e))) (q (q (w 0x28c2a6890910ce 0x70c4468173116e 0x40e43c8643111e 0x40c43c80d9111d) (w 0x22da06cc89b0046 0x1444185403b8076 0x135c4c4410388e2 0x41e6968278820b)) (q (w 0x1f7c48487750111 0x2aea084c47b02e6 0xd5c666834d13aa 0x15dc02c802b1252) (w 0x194c2fa410b81b2 0x281c3ce889d09aa 0x13fc54b85030a56 0xb2c0ab87970fee)))) (q (q (q (w 0x70c69587810622 0x436446889b0b8a 0x17ec2ef82c30c55 0xf8c01c84ca823b) (w 0x194c0238839178e 0x219c17d811d113a 0x17ec50e403990f2 0x38ac1d1800a823b)) (q (w 0x1d1441c82691a9e 0x47444e8653008e 0xe416484f9092e 0x219c17d889b01b2) (w 0x218c40f806910f2 0x224406c81c3021a 0x32cc1ee40398c2a 0x1dd454b87db0032))) (q (q (w 0x2b2c16587df0f2e 0x133a086c88d0f02 0x1a45d983731722 0x1084216810d103e) (w 0x15fc0e180390812 0x224444d887901b2 0x95a01cc0d900da 0x1a640f8b6b07aa)) (q (w 0x2ecc2678ba91721 0x219c01b88391a9e 0x1b7c372882700d2 0x5cc26f85030dc6) (w 0x1c5c3ce87df041e 0x226c43c85c501b2 0xe444b889109b2 0x3e40858037911a))))) (q (q (q (q (w 0x2cbc06c80370aee 0x24b429c8ad6806f 0x138c28185210a3e 0x34bc40840398aa6) (w 0x1582036c82700d3 0xb2c3fb810d8072 0xde44d80d9006e 0xdc2bb80f90216)) (q (w 0x17201bc02301b2 0x2d844dc410b978e 0x4762be852714da 0x5e12380171a15) (w 0x47e2228bfd0ba5 0x58c48e80171391 0x28c6958acb02ce 0x15fc0e1833d103e))) (q (q (w 0x5e0b98963111a 0x259441c85131139 0x48e43c8b61178e 0x2a5c3b084d51311) (w 0x934035412b8206 0x1c64703868b19f2 0x194c45787fb0256 0x48c08e406b85f6)) (q (w 0x1ac44e857d01b2 0x83c36f801710ce 0xb2c3cb87eb0fee 0x21e444d8895111a) (w 0x38ba08ec57f006e 0x25a449d84f1011e 0x135408f81238f1e 0x47444b87170066)))) (q (q (q (w 0x2a5c00b886700d6 0x15f406c84e30afe 0x224444a889b10f2 0x1fac3e58797111a) (w 0x1dd437182cb0fee 0xdc10786df0fbe 0x4b4005406b8046 0x3642be823d001e)) (q (w 0x1ae597806a823b 0x259404c88db07d1 0x127c1e08b9d10c6 0x127c52d8a84825b) (w 0x55c059412f801e 0x2a041ba800a8263 0x4d624f8b190d9a 0x50e1e0899310c5))) (q (q (w 0x192a0a4c96514d9 0x17bc32885cd0ada 0x20e20a5c26f115e 0x4b409a853901a2) (w 0x21e413980d900d6 0x34ac4468037112a 0x7a068c81f0386 0x36403580d109b2)) (q (w 0x70c695888d1122 0x1ac0978023103e 0x263c0a4401f81b2 0x3461e382e50b0a) (w 0x15e23180570abd 0x15c08d81190db5 0x13545ca8122825b 0x34444b87170066)))))) (q (q (q (q (q (w 0x104c096812b113a 0x127c084856d1022 0x225443c84e301f2 0x1ee43ef86e310ce) (w 0x223454b81c30e46 0x1ac01182cb0f2e 0x224401b889b01b2 0x14ca00fcb2f003e)) (q (w 0x1b8c0e181a501ea 0x5c44a406b8fbe 0x231200bc03710f2 0x5a068c51b0a3a) (w 0xdc08e40178046 0x36400b812f002e 0x3d64ab88ee802f 0x2bd4413820b1021))) (q (q (w 0x204208ec1590f32 0xa3410489571082 0x28342b3811d1072 0x7c06c8c951776) (w 0x1b8c433888d10f2 0x4be01b80170fbe 0x20e207ac0f510cd 0xb6a09ac11d040e)) (q (w 0x145c310843b126e 0x1c343c984730e56 0x122c36583651c0e 0x1f341ce83a1095a) (w 0x14fc2f38b5b185e 0x4d44a9889d0a6e 0x36427182fb01ea 0x226c43c801f0aa6)))) (q (q (q (w 0x1f2c433888d112a 0x1dd437182cb0fee 0x83c4d786df0fbe 0x5c01b81730dca) (w 0x1b207ac12f112e 0x1b60ac87990636 0x124440881310aa1 0x21e428f806d1072)) (q (w 0x140c247406d90ce 0x20e429c8ad10cca 0x4c644e85e710f2 0x1ea427f85731079) (w 0x31c2af805702ae 0x1b444e81310a42 0x1ee4097889701ea 0x1c8c3fb86e30dca))) (q (q (w 0x223416587df02e6 0x3642bf8879112a 0x2cbc00b801f006e 0x194400e40178046) (w 0x172c2a28212803b 0x22dc3b880110ba2 0x7e2e5824b088a 0x3f202bce3110c5)) (q (w 0x122c1c5406d83ee 0x135426d8b9281b3 0x13545c940f58f96 0x11e438b8033152e) (w 0x135426d85f4825f 0x1fdc2848b1b0efa 0x17bc2e641498596 0x3046ff414d84de))))) (q (q (q (q (w 0x2dcc2368a9c829f 0x2fc35c82c5192a 0x2fe14385fb18ea 0x280a0a9c9571b6d) (w 0x17a430e4155883a 0xb0c63a41618882 0x5c2bd8a9913ba 0x5d66b4881e82cb)) (q (w 0x2e540ba829d0f8d 0x21e44138a390bc2 0x94c39187b91136 0x5c449820f0f5a) (w 0x38c39e41758646 0x14c1c482950abe 0x1eb412985cb11d6 0x1e72071c323041e))) (q (q (w 0xa743e38441088a 0xc8c0ba813701c6 0x1c8c3dc889b10f2 0x224c10787ad04a6) (w 0x2f043214137802e 0x29220bac52302ae 0x21e450386850782 0x55c27f864282ef)) (q (w 0x5ee1e085fe82f3 0x5dc0bfc50302f2 0x35a42e588630812 0x285439187b910f2) (w 0x8b46594181912a 0x218c3b082bb1326 0x11041fb84d50d0e 0x21e43548a0702ee)))) (q (q (q (w 0x285439187b91126 0x5d41af4177912a 0x5420bac879052e 0x5d43e3865705ea) (w 0x6040bb8503172a 0x285444a8253026e 0x224c44d887902ca 0x83c3d68615113a)) (q (w 0x1c8c3dc81730dca 0xb8c10f4137802e 0x190c2148c7502ef 0x9a405f8399107e) (w 0x2a644ee8a75126a 0x2fe43c80170af6 0x157c10b81150225 0x38c0298389052a))) (q (q (w 0x1eb412985cb11d6 0x1ae2071c323041e 0x10f41258113925a 0x179414e87c7088a) (w 0x22741cc832301c6 0x1c8c3dc87df0f12 0x60610787ad04a6 0x60e321851f02f1)) (q (w 0x1e5407382f50dcd 0x364409418d8abe 0x6560ab86430306 0x22541298181031a) (w 0x4dc44880bf142a 0x185444e889310f2 0x1ee410789af0f5a 0x18fa05fc0170e46))))))))) (q (q (q (q (q (q (q (q (w 0xe241c2855f177a 0x26bc449887911d6 0x4de44a8a15041e 0x341441c852b1439) (w 0x21e40ab864302b2 0x32ec26a8b2c8303 0x1aa4503844107ee 0x179414e8d730333)) (q (w 0x227430a8399026e 0x225450a87230f72 0x219c7178db6826f 0xfdc26a89690782) (w 0x1b7c3548a070882 0x21e46b48863041e 0x1c8c3dc85cb00a6 0x10240bf889311d6))) (q (q (w 0x21e46b485cb10c6 0x225450a87230f72 0x564295883880a7 0x21e41af81750c86) (w 0x14642548a1c82eb 0x227443c816b02b2 0xbfc109417f8a06 0x20fc3ca81b50022)) (q (w 0x1f143ad817f0abe 0x5d40cc8b950bf2 0x21e409b80530bca 0x1f7c37186151136) (w 0x1c8c3dc81730dca 0x225400b8a15017e 0x2232029c89d02ca 0x19442358a57133e)))) (q (q (q (w 0xe140da81510102 0x172c47584090712 0x1ee43ef86e31126 0xe6444a8a150e46) (w 0x44e089889c817f 0x10242e4846b1279 0x20408984e3003e 0x2fc2f28181036a)) (q (w 0x1b8c30a88790732 0x1c8c3dc87df0f12 0x59444a8017142a 0x7e0298891113a) (w 0x83c4d7819510f1 0x17fa05fc7230f72 0x224400f80bf0286 0x59450a889500a6))) (q (q (w 0x7e44e801710f2 0x29540408771111d 0x1ac41ea805388da 0x223410787ad1136) (w 0x35ec05686e8817f 0x14143aa40ad8c86 0x1024447872b0496 0xadc2358d7b05b6)) (q (w 0x91c05681b50102 0x14c40883d51332 0x187414c847f0912 0x167443c80c11aa6) (w 0x190c31b855c826f 0x10242138269111e 0x1e2443c85d90bb6 0xad440f41438fbe))))) (q (q (q (q (w 0x2b441f81b50bfe 0x187409b84891022 0x2fc0a185e51aa6 0x15ec448812f111a) (w 0x226c44b859d10f2 0xb2c3e587971126 0x1eb43ef87890dc6 0x171400b801f041e)) (q (w 0x20441048310815b 0x223423e84590ad2 0x225c43c83d500a6 0x219a09bc0ad003e) (w 0x204469783c112ae 0x6d415b80c510c6 0x5963ef86e30abe 0x109c72c8a4d1119))) (q (q (w 0x190c0ac81831072 0x187409b899902ca 0x225c2ce88791aa6 0xb2c3e588931136) (w 0x5c00f820f0f5a 0x287209bc89d015a 0x204c28f86b3097a 0x1d9a0b2c1570c86)) (q (w 0x1234026843d0822 0x253403f824b07e2 0x227408986b90a06 0x17942a987df0f12) (w 0xe64485883e82eb 0x157c0da801102ea 0x2b409b85e502ca 0x227443c857b0b8a)))) (q (q (q (w 0x2b600b87df0dc6 0x14ac41180d902f1 0x55c32181591072 0x1ee410789af10f2) (w 0x19e430b40d98e46 0x70c4468d2b152e 0x207209bc2cb0f2e 0x1b3c283809d09b6)) (q (w 0x1514125827304ee 0x1e2416587970a46 0x4dc22a8c730fbe 0x1ee444a816110f2) (w 0xf5416587cb0e46 0x167450a85890036 0x20410787ad1126 0x13540918866813b))) (q (q (w 0xcc54b88630782 0x70c4468d2b0e2e 0x1944652412390f2 0xe14431815105a2) (w 0x225443c826904e6 0x31cc29141378732 0x5ec43141658102 0x48c0b28273026e)) (q (w 0x5843cb8879013a 0xb2c3e587230f72 0x162411086b107aa 0x1eb444988970b3a) (w 0x6d4040855f041e 0x227450a889501b2 0x15a04ec7df0dc6 0x354c6b488eb05a6)))))) (q (q (q (q (q (w 0xf044ab80aa80af 0x31dc4318d2f095a 0x34ac2a6883307ae 0x1ee40b08789111a) (w 0xb2c3e581c30e46 0x224c2ce85890036 0x1b8c0da820f0f5a 0x225406c855f0fbe)) (q (w 0xf54236888f142a 0x1b8c06c81b50102 0x6e44a8a150fbe 0x19440c682530d15) (w 0x147c08986b30732 0x15c2f2801b09c6 0x6d4040809d1122 0x1ac42c4822101b2))) (q (q (w 0x1ee40568a15112a 0x1f2c3f586e30f5a 0x1f7c10787230b3a 0x227400f88970596) (w 0x5c449889b10f2 0x13f428187388037 0x19b431d848b070e 0x55c10789af0ca6)) (q (w 0x140c1c389a4803f 0x55c32986c30d4e 0x340c7886680af 0x223409586db025a) (w 0x7c02b85e50286 0x21e42bd816702c6 0x1fdc3cb801b1136 0x5c10789af0596)))) (q (q (q (w 0x194c59d866c803f 0xf545b5409d8222 0x381c12488670b16 0x1d746ff8827042e) (w 0x1a2c34484db09be 0x144428783a10fe6 0x21e436186a71242 0xb2c3fb87eb0ca6)) (q (w 0x1b6a055c20f0f5a 0x1574095808f05fe 0x176c0a18269111a 0x4404e80ab0bca) (w 0x223c00f855f036a 0x224c43c857b0292 0x1e5c44d801b0ca6 0x5c3ef86e30596))) (q (q (w 0x190a00fc6150b8a 0xb2c3fb889b021a 0x15345008cb8813b 0x223c2da883911a2) (w 0xb2c3fb88790386 0x4440b986e50f12 0x1b52056c7df0abe 0xb94584862b0a72)) (q (w 0x34ac57a88631022 0x6d434f81c3111a 0x20405680391af6 0x7c448809d036a) (w 0x1fdc44d801b0ca6 0x7e3ef86e30596 0x218c71087811119 0x3f41e0800d03ee))))) (q (q (q (q (w 0x25a43b08e0710ce 0x2edc26a84db0be6 0x16743e588790156 0x1b0416587eb1b5e) (w 0x194c00b8893112e 0x158a04ec89b0036 0x17cc1b488271256 0xe441c80570be2)) (q (w 0x1fdc43c864302b2 0x224410789af0596 0x336066883880af 0x1fdc43c888f0b6a) (w 0x5cc37287890596 0x1a2089c7df1122 0x44c6bd888d15ea 0x6d409e8081104e))) (q (q (w 0x27444880570abe 0x7c44b86c11b5e 0x226c00d86531126 0x1f7c37182cb0fd6) (w 0x256c39c401f802e 0x157a02bc167070e 0x17b400680570fea 0x21e444980ab01fa)) (q (w 0x12b417040578916 0x5ac0ac83870e72 0xf046b1886280d3 0xe4441c88d11022) (w 0x27644a8879111e 0x6d40e18d2b103d 0x1e2434f809d0e12 0x20444881730dca)))) (q (q (q (w 0x292402b8069036a 0x1eb43f581ef112a 0x28543368893041e 0x1fdc329801f02a2) (w 0x21e444d801b0596 0x15e00b87df0dc6 0x14dc6d785e701c5 0x285444a8057112e)) (q (w 0x1c8c3f587b9003e 0x5c44988790596 0x226c00d86530d3e 0x11e422780328037) (w 0x15e29580b2803f 0x278435c864115a5 0x26141e940698bf6 0x15e45138b12813b))) (q (q (w 0x38e2008a248157 0x44e1ef8af307a5 0x2ac091c4d105d6 0x17ec071892e826f) (w 0x3184579809c81c7 0x17ec5d58a24813b 0x50e063855e827b 0x3c24f81330015)) (q (w 0x244431413395aa 0xcc28188fe8123 0x4ac00686da82c3 0x554235400d81fa) (w 0x11aa0aac08101fb 0x9a0b2caff0f22 0x44409b416b8a12 0x44e08984d0826f))))))) (q (q (q (q (q (q (w 0x127c09e41758222 0x5ee1e080f882f3 0x185a0bfc0811af5 0xee44687810076) (w 0x190c01d8137116d 0x6c43c889b111e 0x34ac048403b802e 0x1dc407180530a9a)) (q (w 0x21e40e1889d0bf6 0x27a029c88f002e 0x22343b887df0f12 0x197426d832c8123) (w 0x5243be880700fe 0x1d7a04fc509116e 0x21e2071c50918a6 0x1714321888f013e))) (q (q (w 0x4d44ab409f8c2a 0x1b8c1e088670ad2 0x1e0445b87df10c6 0x190c4478879111a) (w 0x102402081d0826f 0x1f7c040878908d6 0x190c44788790ee2 0x14c04f8891026e)) (q (w 0x141a020c01b1136 0x136c2ba80270e26 0x6c0978663017e 0x223c449889b10f2) (w 0x1e5c44b85c50c86 0x5c02082cb0f96 0x13544f740279122 0x1df4543803309b6)))) (q (q (q (w 0x224440380270a12 0x225c2e286431136 0x1e5c43c888f0ee2 0x1043ef87890596) (w 0x4d41128562804f 0x218c1e0886712ae 0x1dc40e1888d1a56 0x1b8c43c888f116e)) (q (w 0x3f400d80270fbe 0x1dc40888081004e 0x9e4478879116e 0x23c54b80e90ce1) (w 0x4444688330122 0x1e5c44788b70ee2 0x1063ef87890596 0x136c26a832d00fd))) (q (q (w 0x22dc44e8e5f0a12 0x38ba029c88f100e 0x25a4433848b1d32 0x136c26a806d15b2) (w 0x1a7c01d88970cc6 0x6c403804100a6 0x15e432188931136 0x21e444788b7112a)) (q (w 0x5c01387df0f12 0x23c07480ce8077 0x190c446883318ee 0x22dc3b88011112a) (w 0x1f7c3c48879111e 0x14e05581648083 0x1b60888a0112fd 0x354c06288d11021))))) (q (q (q (q (w 0xe442f386451072 0x225c2ce806d113a 0xec448804100a6 0x1f2c3fb87890dca) (w 0xb2c3ef81730102 0x9c44a88b70ee2 0x226c43c801b111e 0x5da013c0171126)) (q (w 0x208c29580690326 0x219a01dc07918ea 0x2274095800d025a 0x58c41c803b001b) (w 0x21e40ab815902ce 0x226c0a182cb0f2e 0x2244013801b002e 0x249c0b0403b911a))) (q (q (w 0x3d43ce4041911a 0x9a029c2cb0e2e 0xec44b801b0082 0x6ac6bd403b9122) (w 0x9c00d803b0083 0x56402188388077 0x6c021c14310f2 0x3201dc03b004e)) (q (w 0x59c0b1883900ae 0x1e5c43c815702b2 0x5ec431400d8596 0x9c44d800d0f02) (w 0x5c01d85790036 0x15e09980f8801b 0x6c013800d111a 0x3601d80170af2)))) (q (q (q (w 0x56427e85211071 0x127c07c80a302ae 0x224402b888d10f2 0x9c01d8579001a) (w 0x1aaa006c0170036 0x2e4a00dc1d119e6 0x2092013c3c9087e 0x3201dc80f1a5e)) (q (w 0x2b14548400d8046 0x22642bb878315d2 0x1a62d6898680af 0x51a036c5b911b9) (w 0x107c27040798cd6 0x1d4a04fc1671966 0x18ac31685fd0b6e 0x2fe19784ce8147))) (q (q (w 0x1db43d089091209 0xb9405140cf8f2e 0xe940b588aa8147 0x292c56e84fc81eb) (w 0x2b3c57184ce81fb 0x4ce1ae8e78825f 0x2bc209acb2309fd 0x2e743a981379842)) (q (w 0xf3402f4143893e 0x3acc1508c7480bf 0x199c370414793ba 0x4440974177893e) (w 0x122c314412f8c6a 0x15b431d863f0ca2 0x2c0461086b282f7 0x18ec31f86510916)))))) (q (q (q (q (q (w 0xb426084f68303 0xb624b8629099e 0xb60168d771409 0x17c24f81370f55) (w 0x152c02d800a826f 0x231450f815701ee 0x4442c7865f0cd2 0x15dc24f8a4f11aa)) (q (w 0x283c030405b9556 0x25945e04061893e 0x3de1ea83e30fb6 0x133c268849719d1) (w 0x63611c821e8307 0xc520c7c6d90ea1 0x64e32489750946 0x3a419385a11381))) (q (q (w 0xe3c31f863b061e 0x1b9410789af0f5a 0x124a0cac11102e6 0x66631f863b095e) (w 0x6520cdc47f14c9 0x1d0c2b7829504ee 0x157c08d884705f6 0xe9c0d78198832b)) (q (w 0x1d343f1877b0972 0x18ec7178003064e 0x1d0c2b7829504ee 0x83c4d7884705f6) (w 0x157c08d81190fbe 0x118c00a89988007 0x83c3d6811b045e 0x11fc01386a88347)))) (q (q (q (w 0x12c14a8106804f 0x4442387430232 0x3d607a889e820f 0x6d203ac4db00e9) (w 0x1b8c073832101be 0x1f7c51a89930abe 0x69e1fa83da81bf 0x46c08c8b4b07b5)) (q (w 0xbf417989c28353 0x1b7c23183490126 0x24c18241af841e 0x73a024c0490456) (w 0x200c02782930db2 0x46408d81cb0e4a 0xb2c3e580268363 0x6d40288bb8804f))) (q (q (w 0x142c20c4051811e 0x1e5c0e5801f1772 0x1b8c3ba80510596 0x3ec67d401f8fbe) (w 0x692047c3d307be 0x242439d81a10092 0x347c460880a8093 0x1f7c37181c30abe)) (q (w 0x26c36986ec81f7 0xbdc4e7409b8022 0x173c32889228343 0x140c27284e7050a) (w 0x1c920d2c7230f72 0x31613989ed018a 0xa7a0a4c6530291 0x34ec48e83a10186))))) (q (q (q (q (w 0x6de2cd85948187 0xbd44bb84e90725 0x4e20dcc1730dca 0x11dc5f8413984d2) (w 0x298440d86a88377 0x1ea470386ca837b 0x18ec1d0848b0ae2 0x15fc32987c30f9a)) (q (w 0x26bc0b9873b05f6 0x12841a241bf841e 0x7162508a1a8383 0x18fc328848b0dc1) (w 0x215c17d899b0c76 0x71e10789af109a 0x27220d0c1a11ad1 0xe6c1cf815d006a))) (q (q (w 0xbec3fc8b0303c2 0x25a201ac17312c6 0x1d433184d5004e 0x29b42818828804f) (w 0x127c5278197024a 0x15b446d89ce82bb 0x1eb40cbc0f9093e 0x7b435441c9841e)) (q (w 0x10244fb89e2839b 0x15e46b485d10bca 0x9cc07c849f0ada 0x38920e7c7230f72) (w 0x27b475088eb05a6 0x184434541d384e6 0x76e17d865319f2 0x28fc2b085b714e1)))) (q (q (q (w 0x78e15983c683bf 0x218a0f3c2cd10c5 0xb0c43141e9859e 0x7ce159835083db) (w 0x2f6a0fac2b317a1 0xacc66d41f98566 0x7fe1598dc283f7 0x2012100c2b31b21)) (q (w 0x3a9c43142058566 0x8261598a98840f 0x51a105c2b30dd1 0xacc12a41478566) (w 0x8be11a88628427 0x218a118c23b10c5 0xacc37b423384fa 0x8e6159868e846b))) (q (q (w 0xdaa03bc2b300ed 0xacc5f9423b8566 0x28e0518862847b 0x91e105858711f5) (w 0x4861d081210295 0x15520a5c31718ed 0x14a045c47d0116 0x3442740538046)) (q (w 0x15ec1058a428493 0x8ac1ea89988497 0x12244088a43151e 0x16742ed85e50c3a) (w 0x1c9404d8348849b 0x5b4521822b0d92 0x934134874302de 0x83c3e5873b0f5a)))))))) (q (q (q (q (q (w 0x223c17d82cb02e6 0x21e44498891112e 0x11542bd8249001a 0x26e44d82490496) (w 0x225c26c80531119 0x1a7c2e288931122 0x290a029c89b0136 0x9242bd80530412)) (q (w 0x26e521824880a7 0x83c01387ad1c81 0x1a7c2e280278b3a 0x225c521822b0046) (w 0x14c449889b1122 0x166c49740538492 0x83c3d6816d8b12 0x224c11581470ada))) (q (q (w 0x2a3a029c0530136 0x1b242c5881107aa 0x26a447a8a430456 0x225c44e87a30b3a) (w 0x14c12488931122 0x58470481da82df 0x1cec4d78dff0c3a 0x1e744d487970fd6)) (q (w 0xb2c0b9820f00ea 0x167458d87a3111e 0x225c26c889d111a 0x14c43c88931122) (w 0x5be44d802302de 0x76c1a382eb02e9 0x5cc39d82cb0fd6 0x21e444e820f135e)))) (q (q (q (w 0x82c44741758456 0x5262e2857b0292 0x5d451c81250245 0x9245218149067a) (w 0x2244449816f0c2a 0x3812091c053113a 0x442c587250b4a 0x39c17886db07b2)) (q (w 0x5cc39d8343068e 0x2744115820f0f5a 0x25c17c86da8293 0x9ac1d08725071a) (w 0x26c4e881491c0e 0x5cc3cb86e50256 0x2274091888d0596 0x14c43c88931122))) (q (q (w 0xd0a029c89b0046 0x1fac6d78cf904ce 0x15b40b9873b0596 0x1eb42ce822b0b12) (w 0x37d451c4097841e 0x224c44b80970247 0x8ac0b64149867a 0x5240a3856d1126)) (q (w 0x14c10787ad10f2 0x6a0b6c09b0492 0x223c1a9850d017a 0x1f7c3c482cb0fee) (w 0x2dd451c401b9072 0x8ac4cc83d5012e 0x14e4527801a812f 0x76c1a381111892))))) (q (w 0x5cc39d82cb0fd6 0x224c43c820f135e 0x224c1158123113a 0x26c1248053067a) (w 0x5382da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,20605366676720917797968311814289874970),(2,123155973906577),(6,16644522015),(7,14698537099),(9,517972787932028935),(11,136354945515551),(13,8670951585132552093755),(14,74054824005140013426073642),(15,54832947000885600459542467397189591063),(16,139104395567159),(17,33),(18,14161666199),(19,2515318406800869495211766445293600),(20,8671005656367842320498),(21,129208119517298),(22,76171514154726668554043507),(24,59847953079089831810809991),(25,12987016787981905813536),(26,284758550716163460821070184477),(27,1117021915707818015),(28,114856254893638867550675059),(29,1013412174632255504),(30,1080987069696884750),(31,9335174030110500823154),(32,129207314800754),(33,71032693923583213938409503),(34,465521978768795551508016021619),(35,4612122900030191558685),(36,8782565639842110285384908540207126),(40,827030388608137522873677111307),(41,9150643532928690102327),(42,9298276008122253205596),(43,75264524660127114785833074),(44,129208119640178),(45,41376907167514923466887731426946711583),(46,1058466873409659014),(47,127008291496050),(48,1121523315909550194),(49,409845160357314579),(50,58830448975883),(51,1139547610426335346),(52,1139547611097522290),(53,68009678249576630774390806),(54,136905372786802),(55,76473450479741743960539250),(56,4612167953620597448730),(57,9187564043222757023858),(58,544997683828957216),(59,1080943080708104206),(60,1121523862712033394),(61,139104932995279),(62,139104932995303),(63,50583642456090),(66,37782879903088132489469969),(68,100955857835763100998164497),(69,100949475383917387656323089),(71,14228775116),(72,510060616031313097582314774554),(74,86446239810636085341716511),(75,59487983299614924492539635663253200943),(77,16644522030),(78,1058459721953034354),(79,1012721393246394804471865761817),(80,129208119345175),(81,75264524660102370874507310),(82,9335137998015349358749),(83,58488486226286213858576681870402248727),(84,1121498023584923801),(85,626472622171603138407065837682),(86,557138910998341929592068235290),(87,139104932823154),(88,309514329630138465305336471566),(89,120960977158258),(90,127007485845639),(91,1695945),(92,1139543212782157992),(93,623994323983093671377293148192),(95,1121497474567291030),(96,13577312604388663763017),(97,1432403508107330042181900375915180327583513747116402656373032150712337),(98,747748126294438480562763456529),(99,14697775127),(100,8671010155020405497970),(101,123709890879645),(102,123705326567452),(103,13023761647441990115342),(104,1040455223813562482),(105,132503030603822),(106,15100747804),(108,76471420797393502849982491),(109,5755866086190589894703),(110,5132063720829662211335346545934451),(111,282282669899700414925699801114),(112,309514329630138465305336471574),(113,4198810400709563766922617561538582),(120,86446239720617418101612566),(121,43223045924703183296651290),(122,5050859795430280366056976819675162),(123,6774951275103082976967594053328927),(124,1017933924792713330),(125,62266542601589531305304086),(126,76171514199764863850594419),(127,139103321694361),(128,950359589014364275),(129,12987070831176561827872),(130,1010265462141119302712112185369),(131,2332739565541955787718727924113423),(132,436892596711972881),(133,8670956116774759932038),(134,14020538926344424071283),(135,1695846),(137,113813144911986),(142,5801326268324235253167705597141021),(143,7464753747913861870062463093432397),(144,940943842255763620476385353773),(147,136903493304434),(149,123323420671536547729367072),(150,123615579906902095955222538),(151,9298280541963483504663),(152,7708093151902713127293815178010731),(153,136905372786745),(154,76171182131347190535766170),(155,1121528813870342258),(156,770200756149510199),(157,1139539913039536242),(158,9335169526511544615122),(159,9335137998015014060238),(160,123708481200285),(161,75264524642106117058912370),(162,47152719195987748139262007),(163,9335137998015013797935),(164,5030631862446007626484081907654703),(165,264948488252807814700314394650),(166,13356005718149585920045),(167,1010270297844469834767580012637),(168,1053968764427460658),(169,93697359348278565242593311),(170,1058469621382955023),(174,58491062446399953120064370555801575456),(176,871580820128997449764218462240),(178,76171477306278366437564558),(181,4612122917621169643546),(184,886401642377635721902182293551),(185,432),(187,9335174024062784094322),(188,76473708761182573487153266),(189,13651712137861111111730),(191,129207314800655),(192,7505118023555179703296150748282930),(193,127008291520662),(194,139104932995150),(195,120407194820742),(196,1040455223813054579),(197,1058466873409265803),(198,1040430481513177223),(199,174273801043974),(201,76473745587089785239273586),(202,2332756911211386564409192423350298),(203,886431263679964691006298185775),(204,111838108831314865574789138),(205,517249969341432040698140380590894528208968),(206,626472924366164547869290889416),(208,4036922185888840249218562394648995687376961574),(209,36574175471404191230189575),(210,5131915129939209256279175743225883),(211,1468231208118312966),(212,23576710133417695275835402),(213,14698012786),(214,139104932405362),(215,19109822793423367188100046196108943382),(216,262474420308425731350280232983),(217,139100906021032),(218,1288047087694594062),(219,127008760971369),(220,284758551158957378383563317290),(221,127008291152010),(222,5111761499046967536030421218492446),(223,571966081546338682240187719735),(224,14698094739),(226,14765744275),(227,5050899416768487017687464068702238),(228,66195551632414178525241391),(230,9335173960282921369632),(231,42041724006834578470345452400509673519),(232,1558296054712582170),(233,7261850426733050246319304941690927),(234,4612194978516896579613),(236,10604445729),(238,409845160357371918),(239,9298280541963685732571),(240,34760565182894980355907613),(241,102266796490799),(243,11476983854),(244,11476787246),(245,436899195593678877),(246,11879669806),(247,113652235457531251960594505),(248,139103321710749),(249,9187564045425672339503),(250,8560329705972183662639),(251,13893034119),(252,71032730754029767500193839),(253,8523413684433464639535),(254,123709756268701),(255,75264524642109965081051183),(256,8707921672960638025775),(257,123709823377553),(258,927828387811295254),(259,8707921662516351344686),(261,8670987648569691291695),(262,127008694288498),(263,420),(264,1017933924523991154),(265,9187564043226314096687),(266,563012631691485213),(267,222104838832168),(274,121510666289266),(275,13208413748962376736809),(276,8634112174819372351602),(279,1121523315976249390),(280,127008760717358),(281,1139539913509019694),(282,4685796223563058766862973427138607),(283,9187518990734413070488),(284,1035920284480356399),(285,71335294236808805857968175),(286,1121528813870399535),(287,9150643533480057020530),(288,13893181579),(289,26391433527334),(291,7505073451668582870645960121663535),(292,16644522142),(297,1612345298024603689),(299,360331405596942367),(300,1121528264047370354),(301,1121526615115620535),(322,63779392602162),(326,15100780697),(327,1139539913509404845),(333,8485984209099603533871),(342,16926990841650492131721238),(355,1531950),(356,120960977551507),(357,413),(367,371),(373,1085496716705767610),(384,17531416866987303042629638),(387,127007083249814),(389,1585320401323032608),(393,124257364500594),(402,307043890308155370335036063782),(410,115461137539186),(422,1058473471284396146),(425,119857236893723),(428,14094163992),(433,851248505401106459),(439,4427475311459307946008),(442,1053963273782313099),(443,1139547611097522345),(447,100949253977952506867752974),(448,9335169523759611019379),(456,940939013525403961419945697309),(466,1139547609553813618),(474,34156139364758386114945066),(478,981886983817388059),(485,1035948325114331336),(499,1040455772629549103),(511,10551947481160811274251),(514,544988886594748441),(517,15100797073),(518,13355929156954645700650),(535,9335174029561079971954),(537,8634062628074497851506),(548,1058472916696588402),(561,17594266599438),(562,1612416773058781282),(563,128655343083563),(569,1837530776011939919),(571,14698143891),(576,111230030490288337657135151),(579,126458938376392),(584,139103321694353),(588,14295916658),(590,70730462468694406227099762),(591,14698569842),(594,120410684416114),(603,1139547608681250930),(611,1013430326440222859),(620,131955220553809),(622,1121523862779265176),(629,136905372278937),(630,1008893188150878287),(631,563016481593032760),(645,436892599731879950),(649,4612231017210728374301),(659,9335169526510470668403),(662,76473745654669071705620632),(663,30790016974870),(668,138550948626493),(671,37783101309035419481268255),(673,76171218979794943164678300),(674,409868250168680467),(675,424),(676,67797402372312750923445173886997069834),(678,8043708259925788590112),(683,76171514195260714602004595),(685,827043686533867342118183862342),(687,17594266632214),(699,129208120270962),(701,15436898419),(702,15705333875),(705,4612203994514123972650),(715,10268860530),(730,940939013525403965817992208413),(732,16712081577),(735,1080992019109970070),(737,85214298890262),(744,58830449360938),(763,53332220182560),(767,837769593967050778),(772,10994750418568285085706),(773,1121528812594921645),(775,9335174029561348718773),(783,1657386792527921200),(784,1657386792527724592),(786,102262299353139),(788,1121530463137849554),(791,4169428061659701960721),(792,481935193277063238),(793,114852565067381536404766771),(801,119859249930267),(803,517972787932479526),(804,1139547610090717298),(807,124258908258418),(817,307045703955184262902547415072),(819,139104933027954),(820,136905641074802),(830,2914833287466285522969),(837,1693419988130267192),(838,12987588814957059964960),(842,1121530463137374361),(846,12987016787981637378080),(848,4612212999513684181024),(850,1711436585663037532),(851,1711436585663037500),(852,53332488618016),(853,1711436585126035516),(854,1139547610426384498),(864,544999334170386520),(866,4612194957624229470234),(869,11437927144847548284983),(872,1396198901371297830),(875,213308745809960),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,1121530463070601422),(881,3514655),(882,3547451),(885,13892788359),(892,136901345615986),(893,1666466566462398514),(897,136903493369970),(898,240187269024894923367306575878),(899,1121498024121827481),(901,981871590654828571),(903,220455571390504),(904,3099404326940413845510),(907,508960090113040416),(912,37783101309046414865981457),(913,416),(914,463901001343385614),(916,1062978720179241074),(918,91277847339953085911261201),(924,563016481593065532),(925,3547447),(928,136905372541104),(929,517946396431958042),(932,76473745587108477205397618),(937,1121508470824583282),(939,3099395317538511470598),(940,3318099),(942,1824026575072108616),(944,224306009833544),(951,28723617905),(952,409860003831472142),(953,3481935),(954,3514703),(956,3187027),(960,355810211233259546),(963,139103724904562),(964,3514715),(967,37480131907821365445066780),(975,11585118278274758623261),(978,563012083009732650),(981,9187518995683692052594),(982,3449191),(986,1010267275345448851108805279782),(988,3416427),(989,3357573164031870754841),(990,3481963),(996,139104396075177),(998,13651153631026661179442),(1000,132505983885488),(1004,3416435),(1005,12322780866295170981919),(1006,123708481183889),(1007,428),(1018,1720343),(1020,481918149437308975),(1022,436899197002973213),(1023,896306371617738378730550288463),(1024,1062978718434410635),(1025,463901001410535438),(1039,1499182),(1047,129758144356491),(1053,8486430115495793778730),(1058,136904768413849),(1059,517946946456313882),(1069,563013732679901276),(1078,66527433523256),(1081,8855364996965891448886),(1107,1053968764359983142),(1108,120408805294214),(1111,14020088509751536082989),(1112,1085496717980688557),(1115,409860003831472150),(1119,10551893420373096783894),(1128,15100780689),(1129,9298276032309361516649),(1132,12322934001327489499206),(1136,10551947470165694996502),(1141,517973337956999210),(1142,94909975052706117683920943),(1145,3099395317540793450536),(1146,3481959),(1150,9150666051479267827827),(1152,1695879),(1153,113813010768017),(1156,3547423),(1158,1139547609687761010),(1160,11142297321521979711530),(1161,9298140911124588765262),(1166,11142315338119512449038),(1167,842271545871089778),(1170,9335174026812032729202),(1172,124259512238194),(1174,121504357154906),(1175,139104396075240),(1177,37782916774041237999403034),(1180,3514721),(1181,10551803340134145040398),(1185,139104932528242),(1187,9335174026810422042738),(1190,139103322218696),(1192,1139531116141191322),(1194,3481903),(1195,83566574952471),(1196,1292563332980850710),(1197,28110587807869520008265734),(1201,3547439),(1202,139103053766856),(1203,3416445),(1204,213310893555784),(1205,136905372278830),(1210,1139547610090455154),(1213,3416411),(1215,16980385992),(1216,9187537018878160076914),(1217,1139547611097473208),(1219,139104932921458),(1220,123323420671523352985853984),(1224,9335174025712856998109),(1225,481918149437284378),(1227,1139547607003398258),(1228,13208413754460270542886),(1229,8633787858466026315806),(1230,136905372786861),(1231,1053962166820683855),(1235,1058462474557808839),(1237,111230030490288337657126959),(1238,94905289007702009469853725),(1239,3449203),(1240,132506721845357),(1246,10671546506),(1248,1918659564040838266886),(1249,32340684347767820887670790),(1250,13872496542762679066649),(1251,9298275992726473170974),(1254,1135044011469906035),(1255,13208332681418425950255),(1258,129207784136843),(1259,1058466322848006215),(1262,1139543212648317098),(1264,1139544862318485724),(1265,1139531116342493384),(1268,8634112154473641828406),(1269,896306371543924372040243961903),(1270,91277847448039477437923375),(1273,13208990254245236752422),(1277,4206235996809310306322),(1283,53332488683552),(1285,116562125750471),(1286,123709890977992),(1288,12282126450),(1290,128658296430691),(1295,120410617782426),(1298,1117025214578606280),(1301,945869731268804746),(1302,481935743771099215),(1303,15101173963),(1306,481917599077490714),(1307,124259646742642),(1308,136351656902713),(1309,85222218612870),(1310,1121530463741853896),(1311,15101288648),(1313,1302574),(1314,124259109585010),(1315,136904366006386),(1316,8634112154473709068347),(1317,9298280541963484373107),(1319,14698070130),(1320,1139539913039519898),(1321,1121525515335311474),(1323,1139544861244612796),(1324,138546586230899),(1327,139104932823221),(1329,127008224387187),(1330,7707625170669437038695704552898632),(1332,1099007517198532722),(1333,139104597278893),(1339,13356005721448725102666),(1342,136905372786864),(1350,1139539913509298381),(1351,113812742332561),(1353,13577312604388730871887),(1355,12987052816778052313120),(1357,71032730817082910458577057),(1359,124259512262770),(1360,108207494967663784778072111),(1361,9187577556224219463794),(1362,1121520564580032626),(1364,1135044010866090099),(1365,14697947250),(1367,134155586986098),(1368,1139547610761625714),(1369,1139534962686836850),(1370,626472622134709627167352127603),(1372,136905372393641),(1375,1139534963089514610),(1376,13208413754460270772294),(1378,136904701657257),(1379,9335174026812368273522),(1381,355810211233259542),(1389,9335174026808475754610),(1391,891425031574052344718489616454),(1393,1135041810433212531),(1394,1058466323049701515),(1397,14094057610),(1400,136905372827879),(1404,14295441555),(1409,4243233054552609906714),(1411,113259361722383),(1416,123709823361177),(1419,120960976576539),(1421,563003285842821152),(1422,136905372278929),(1425,9298240006267967611082),(1427,9298240006267967471818),(1428,1622039),(1429,139104395952301),(1431,1892559),(1435,76473745650166570851860680),(1437,1228883),(1438,12765709898993713274909),(1439,1139543212648267957),(1447,139103053611165),(1452,132503232192657),(1460,136904701657289),(1462,15503794326),(1468,15503401095),(1477,1085496717980950733),(1480,120410684342406),(1483,198465338834984),(1484,128108608643282),(1489,127008761258150),(1493,1139543212648186057),(1497,10268893322),(1501,1135039612953878729),(1508,136901546647657),(1509,15503450247),(1515,1085496717980852429),(1518,1121523315976560841),(1527,1139539913106604205),(1530,129206508986507),(1531,1139547610493149365),(1535,1612416766616059942),(1536,13208990287230585585702),(1546,13892935819),(1552,130306826453197),(1559,11585118260681968443421),(1563,1139547611030405333),(1564,9335174029561080414408),(1570,13651153627726985224245),(1572,15100797085),(1574,129207784562827),(1584,129206509478030),(1585,1135039612953886923),(1587,9298280541963685626060),(1594,139104396075184),(1595,12765628834750780792858),(1598,136904701190297),(1605,119860660609139),(1610,16980386011),(1611,139104932528309),(1622,13892763783),(1625,1842004685268148230),(1626,1824007878944710662),(1628,15101132957),(1646,15503843478),(1650,1135039063399309484),(1660,11437499272096421175334),(1662,15638012054),(1667,1121528813870399654),(1668,11585118260682304167978),(1673,927828394320977935),(1685,113260301246479),(1686,164378196393990),(1687,15100747921),(1688,119853948723275),(1689,1139539913509134509),(1703,1058466873409249419),(1705,13577348635934797389872),(1706,1085466478122467473),(1711,139104932765865),(1712,1139544862318485692),(1716,13355929156955920621615),(1725,129207314800782),(1727,128108541395150),(1729,1139539913106628796),(1733,7600878300365559554063),(1740,9298240006267967209642),(1745,128103306305670),(1748,1121528812594897041),(1750,9150404784419448447030),(1751,13872496542763753201720),(1755,11437499272096421175318),(1757,130304208887976),(1758,136905372401833),(1765,131951059410991),(1774,10551947463568558104593),(1785,109412398870107956040917039),(1786,15100797081),(1790,9298240006267967193133),(1791,1837537373954220104),(1792,1058470171944239243),(1795,1842038771873669164),(1799,13893156879),(1803,106390084321065885076029457),(1805,1058470170803527819),(1806,129207314800775),(1808,1751932692720738310),(1809,1121530463808970936),(1811,1139539912234213546),(1815,1751930493697449994),(1818,1612416773058781222),(1819,891425031574052344718489354278),(1821,11437526291494759424041),(1823,299598718729367594470465421318),(1827,8195009592078595304595239553302568),(1828,1823983689688825871),(1831,581655),(1839,1135026959375073312),(1840,1058458625931436205),(1841,76473745650164370754699433),(1845,139104932503705),(1846,9335110971468507898056),(1852,136905372786872),(1872,108203104088588605979025455),(1877,139104932520117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a05ec14910f1 0x30dc047405380a6 0x10ba091c57b151a 0x10444788e10222) (w 0x5cc48488790246 0x41c0da412380a6 0x36dc096876b003e 0x13640e6871700a2)) (q (w 0x21e42e28123111a 0x1cec48488971122 0x14c3ef877502e6 0x325c731821e803f) (w 0x250a083c233151a 0x41e02981070af6 0x1a6c34b86fb1afd 0x13640e682fb0247))) (q (q (w 0x21e400f835d020e 0x1c8c3ec8891109e 0x178a00fc02300a6 0x322c2138d7b03d2) (w 0x15ec5468c3707a6 0x5dc112410780a6 0x290c00f4149815e 0x5b66458c38803f)) (q (w 0x15ec105816f951a 0x166c4c3417580a6 0x5de449822b0b12 0x24942b6820f0f5a) (w 0x14c00f833d02ea 0xd0c1ae8122839b 0x21e444982fb0456 0x83c4d781730e76)))) (q (q (q (w 0x7c0e6814903b7 0x39c696401f80a6 0x12c008829504f6 0x244467c8343068e) (w 0x1c1a008c22b1006 0x213c1ae81531cd6 0x15ec1198a430246 0x3254078404b85f6)) (q (w 0xec407811711a2 0x22623e80888077 0x221443d884d0076 0x28f467e86928077) (w 0x133c24582850ca2 0x48c1ae8db70222 0x7c521803b05f6 0x1dd40b9873b1212))) (q (q (w 0x14c10789af0fbe 0x87a01dc023020e 0x122c2048335128e 0x21e4385807f03a2) (w 0x147c3ef8789111e 0x2bc0d685030a6a 0x14c01d8a431286 0x5d40ed401f803e)) (q (w 0x5da01dc053003e 0x1eb401d89250ada 0x14c19e801f041e 0x162c5e48284803f) (w 0x134426783d50916 0x5cc39d83490222 0x28f201dc20f0f5a 0x194403fc4d107be))))) (q (q (q (q (w 0x444267848b050a 0x14c0b9873b1b6e 0x1a8454940f185f6 0x1604078888d09b2) (w 0x133c24582850c7e 0xbec67c8db70222 0x5cc39d82cb0f96 0x225c449820f135e)) (q (w 0x223a083c01f113a 0x118c45b80811af6 0x54c19f803a82a7 0x213c449805305f6) (w 0x4b42a4417586ba 0xcc0288b1b0a1e 0x5de44684d90206 0x2274427810702ea))) (q (q (w 0x17144498891112e 0x24241658797003e 0x21e43ef877502e6 0x3874591805c820f) (w 0x290c083405d884e 0x5d41158cf8820f 0x21e40b9873b1126 0xee1ae803a839b)) (q (w 0x224c0e8c22b19f2 0x21e40b9873b05f6 0x8c029810703b7 0x21e40ba80f0820f) (w 0x2344044881081e3 0x3c40bac88d0113 0x41c4278c2f1072 0x1dd4371887905f6)))) (q (q (q (w 0x7c44e88970ede 0x8c078c1730dca 0x312441c41e99486 0x2274104c88f0f3e) (w 0x33e41ae81230416 0xbec07888930456 0x41c2bd801f10f2 0x26bc0b986e50e76)) (q (w 0x8c02981e9041e 0x223c321816a81e3 0x213c4488041020f 0x1e5c484877502ee) (w 0x213c16581730fbe 0x224c4488897113a 0x106078801f0b8a 0x21e2091c1bd10a9))) (q (q (w 0x3c402140418082 0x209a021c84f0082 0x223c3dd8215019a 0x7c066c553113a) (w 0x10c43c804101e2 0x10e5218041909e 0x224c0d589d7139d 0x1eb4078820b0ada)) (q (w 0x22320bbc043041e 0x2244078889702c2 0x5860bb82cb0f2e 0x29941ea86190b15) (w 0x2044242847f151e 0x8ac70b8b1b0a12 0x225c44e8e5f111e 0xb2c3fb87971126)))))) (q (q (q (q (q (w 0x223a0bbc20f0f5a 0x6ae44e84d91636 0x10c448816102ee 0x3c4029801f0d06) (w 0x65c44940438082 0x290c10787ad067a 0x2272078c0f10082 0x3c462485390036)) (q (w 0x7c020804310f2 0x42c083401b8046 0x273444e80471072 0x54c0888cad00f6) (w 0xbec029801b109e 0x744521401f90f2 0x224c44882fb003e 0x14c0b9873b10f2))) (q (q (w 0x106381808e803f 0x6c00f804385d6 0x81c315401f80a6 0x7a078c5fd083a) (w 0x2a6c3a0401f8046 0x42e2b4896b147e 0x21e417d87f50559 0x130425d869706ba)) (q (w 0x213c65c83d3077a 0x7942b08185139a 0x42c22a80f10ad2 0x14c00d801f0af6) (w 0x14c07880411486 0x3c60e680418036 0x14e443c8353108d 0x1ec10580f11892)))) (q (q (q (w 0x7c01180410af6 0x6c02180530036 0xf2c1e9401f80a6 0x7b463a4041939a) (w 0x7c029804113ba 0x10600d857b1716 0x190c44e85090121 0x21e4448884f111e)) (q (w 0x6c2bd8041027e 0x1065218023003e 0x213c08480a31021 0x290c00f8891111a) (w 0x8c029801b0082 0x10e0ed80528083 0xcf40e440918082 0x426002881081e3))) (q (q (w 0x85423d810b9072 0x2274078888f1636 0x224c448888d0292 0x2440f1801f10f2) (w 0x8c19e804100a6 0x12c4e684868083 0x1cec43c80410036 0x7c10789af02e6)) (q (w 0x3ea021c04300a6 0x28c1128521018e 0x3c4112404b8ac2 0x12c42740918ac2) (w 0x6c020801f1486 0x224a00dc0530086 0x7c021801b0122 0x213a00dc0230082))))) (q (q (q (q (w 0x2cbc00d401f9486 0x6c01b884e8083 0x49401e40439486 0x2cbc26f8b07104e) (w 0x12e44880050d1a 0x20458383ed0061 0x91c0c5803d0016 0x83c4d7847712ca)) (q (w 0x2cbc26c4031860e 0xf641c888f0ffa 0x91c41384d90809 0x88418389650062) (w 0xbec2978cf90222 0x83c4d781730e76 0xf441c8513113a 0x224416587970096))) (q (q (w 0x4e42ef40318036 0x60c3008a510842 0xf40188a39024a 0x12c41c8513113a) (w 0x226c44882cb0f2e 0xdc021884f067a 0x6ea018c8790036 0x6fc44780538316)) (q (w 0x17140c481f1113a 0xdc42788791136 0x298a048c0310036 0x28e44d897f021a) (w 0x1b142818b17111d 0x227402a81450f9a 0x226c01882fb0146 0x83c4d782cb0fee)))) (q (q (q (w 0x20e400d8879112e 0x17fa018c0230122 0x2d3c4b2839906a6 0x19445d589e11ac2) (w 0x15b431f863b0916 0x83c4d78879028e 0x2714245835880ab 0x15444e86530f9a)) (q (w 0xb2c3f582fb067a 0x10c10789af10f2 0xdc427889b0062 0x14a048c8910036) (w 0x22740df888f0072 0x6c2e2833d00aa 0x21e416587f705f6 0x213c44d80310086))) (q (q (w 0xc6048801b006e 0xac02c84490469 0x213c02180398aee 0xc419e801b006e) (w 0xde597888c8063 0x6c01882df02f5 0x18a2021c87905f6 0x19cc53580538976)) (q (w 0xf4a02aca6307a6 0x297c10f40919abe 0xcc2818ac5051e 0x225c1658797006e) (w 0x242051c0310036 0x10c051409194c6 0x16b449740439122 0x6c01880430147))))))) (q (q (q (q (q (q (w 0x264434940438046 0x2b1410f867514be 0xa3c4c881f481e3 0x3c607882190466) (w 0x8da07dcc950085 0x87c52f894d1cd6 0xc407d8090821b 0x7c42a640918036)) (q (w 0xedc3ee80fb165e 0xf3410d85311b06 0xc4021810d0122 0x246011833d0036) (w 0xc4021805501e1 0x24407d833d0036 0x14c45178bee80ab 0x10e021809100aa))) (q (q (w 0x225c44888d91119 0x1dd41ea804300ba 0x79c20485990fbe 0x366430982010bb2) (w 0x2a02ac01b0086 0x292c07e81c513aa 0x16b46838593005e 0x6c021803100aa)) (q (w 0x7e4118800a805f 0x4d459182c913aa 0x6c0178b8b0842 0x122c280402f8086) (w 0xbec3a1863f02ae 0x1a6202ac20f135e 0xd74328848b1732 0xbec6db863b0c7e)))) (q (q (q (w 0x26bc0b9873b0ada 0x175c02a4091841e 0xba078c56d04d2 0x6c0188043005a) (w 0x177c0788878805b 0x3c60168421005e 0x83c4d786250c7d 0x15b40788c210916)) (q (w 0x2242016c02d005e 0x3c6021802f8356 0x18fc24587f50121 0x83c4d782fb0ada) (w 0x10401680f08123 0x41c44e402d8046 0x39e463e80a881f7 0x87c1bd84dc8153))) (q (q (w 0xcf42d685b91cf2 0xb601680310036 0x1dac3b083f30ab5 0x2424028812c81fb) (w 0x4363ef877502e6 0x3f408681bb109d 0x1dd428185111a9e 0x1f7c35488390962)) (q (w 0x223426c81d50e2e 0x1714448889d112e 0x10c00d887909c6 0x267402080f10082) (w 0x8c016801b0062 0x3c60448838805b 0x24243728775185e 0x213c17d81730fbe))))) (q (q (q (q (w 0x21e444e8897111a 0x3f6020802d0086 0x2445e58e010015 0x14e41c6826908ee) (w 0x10c016801b03fa 0x5cc372887905f6 0x5cc37282090062 0x10c43c889d05f6)) (q (w 0x1582048c0fd005a 0x6c2d680431552 0x8c01680910062 0x10e07c888e805b) (w 0x224444e84d901c2 0x213c050804110f2 0x15dc19e8031158e 0x290c020c01b005a))) (q (q (w 0x6c01680410072 0x1841064039867a 0xb400d80310072 0xc4016806d0046) (w 0xf3c0ce401b8036 0x92400d81c6805b 0xb450584ca8063 0xf3420d89e2805b)) (q (w 0x5f4280402d805a 0x11c53b88390812 0x227400f8895142a 0xb400588971122) (w 0x240443c82fb1722 0x92400d87230f72 0x364001402d801e 0x224c4488895142a)))) (q (q (q (w 0xc4001c69f0036 0x53c019403190f2 0x213c44a85e7021a 0x224444e8897111a) (w 0xb2c3e587971126 0x6c01688790062 0x190c0ca8894805b 0xb400d8893112e)) (q (w 0x290c011884f10f2 0x147c50a8180805b 0xb400d820f135e 0x170a018c87905f6) (w 0xa3429084fb12ae 0x18fc20488390916 0x225450a8a77185e 0x1b9444e8897003e))) (q (q (w 0x1ee410789af02e6 0xbec016801b0e46 0x28f2016c03110f2 0x3431d86511916) (w 0x83c4d7884f142a 0xbec0168a430036 0xf5c479403190f2 0x226c56082270cae)) (q (w 0x17a424584af0dc2 0x267c31f86510bd6 0x223444a8a151492 0x1eb419e8893112e) (w 0x6c10789af05f6 0x8c0188879005a 0x27b430d8d68805b 0x225c44a8a151542)))))) (q (q (q (q (q (w 0x258c43c833d1126 0x1ee410787ad02e6 0xb6016801b0e46 0x5e0168017003d) (w 0x17242e38055111d 0x2a4c46c86310812 0xb2c3e583fd07e6 0xc644b87df0eea)) (q (w 0xc43b0810d003d 0x1a7401984b1023e 0x2244597888d09b2 0x1dd416587cb0f2e) (w 0x20e201cc8970fbe 0x159400f8089023a 0x5cc4848b69129a 0x2cbc44687df0eea))) (q (q (w 0x15f400b88970072 0x6c44a8879005a 0xff46ff40178046 0x1a740198051025a) (w 0x2244597888d1526 0x242416587cb0f2e 0x225c3ef877502e6 0xe459781748073)) (q (w 0x213c2f38c2f1072 0xb444e8897112a 0x5cc3728909002e 0x21e417d87df0eea) (w 0x5e0118a430036 0x2cda01cc33d03c6 0x1032020c96512a2 0x6940cf878f0bd2)))) (q (q (q (w 0x1a7401980310962 0x2244597888d09b2 0x1ee41658797005a 0x9cc44b869f0e46) (w 0x22543fc83991606 0x5c43c82fb0036 0xd40f888388063 0x226c47e8e3b111a)) (q (w 0x22540b9873b0afa 0x1041a9403385f6 0x1060ab8bdd1892 0x7628f801d14ad) (w 0xd4c04584911021 0x104446801d111e 0x1fe41cc80310066 0x225c44a82731606))) (q (q (w 0x1f7c3ba802d0afa 0xbec01c801b002e 0x1224240401d90f2 0x224400288971022) (w 0x23b401c82cb0f96 0x227417d81730dca 0x6c43c8895003a 0x1b944768c49002e)) (q (w 0xe400d801702e6 0x8c00e887905f6 0x64c195860e802f 0x5c00d833d12ea) (w 0x743568578803b 0x281c2598660805b 0x25c44d403190b6 0x83c3d6833d1126))))) (q (q (q (q (w 0x3404d884f10f2 0x3c4de4033912e 0x12c01e815d149e 0x24e41248033002e) (w 0x224400d809b0fbe 0xb6439640339136 0xce01180328073 0x5c0338b2f0749)) (q (w 0x6c00ec01d0af2 0x41a020c033007b 0x5c19e804781f2 0x1042bc8891113a) (w 0x3e2025c01f0036 0x52a028c33d00b6 0x14444786430a12 0x213c597888d09b2))) (q (q (w 0xcc00b804b1486 0x10444e801b112a 0xc2025c0231122 0x85c387875d0fca) (w 0x30468482d705aa 0x1e943e586e5076a 0x5c44982cb02e6 0x179c44880330d06)) (q (w 0x9cc44b8041113a 0x6c44a88790096 0x144058888e8063 0x70c59784d91a56) (w 0x2274448804b0062 0x5c43c80410066 0x1c8408480ba8067 0x213c597888d09b2)))) (q (q (q (w 0x225c43c80310066 0x10444e801b112a 0xc6011804b1122 0x5c00d802d0135) (w 0xe44447402d8062 0x21e400b88390262 0x1fdc44e8895112e 0x1e240b986e50596)) (q (w 0xa34019c01b0fbe 0x1582020c031005a 0xcc3dd888f0a42 0x7c413803110f2) (w 0x922016c02d0082 0x14fc44e4033807a 0xcc44b8895109e 0xce00d802d10f2))) (q (q (w 0x234410180db1259 0x2cbc44680391022 0x225c44a889b017a 0xcc016855310f2) (w 0x258c018801b0d3e 0x354c061403982e6 0x9cc6e588110902 0x27ac021403d8bce)) (q (w 0x102401e8903111a 0x37cc2f3856d0b9e 0xcc00b889b113a 0x258c3fb87cb0a8e) (w 0x225c39187b902e6 0xe4165889504e6 0xb443c833d0036 0x1d5a00bc01b003a)))))))) (q (q (q (q (q (q (q (w 0xfe4241808302be 0xbe428a891d0c3e 0x120440889930d56 0x14e447688391b96) (w 0xcc0188c491206 0x258c16587f70f96 0x173c20481730dca 0x22742f3887904e6)) (q (w 0x1ee444b8895002e 0x7600d802d0e46 0x74446840b1355 0xcc0188895113a) (w 0x6c01682cb0f96 0x43a00bc023002e 0x1eb40b9896303a6 0x26c43c8017041e))) (q (q (w 0x37200ec01b112a 0x74c449402d824a 0x223401a8839005a 0x258c006884f003a) (w 0x38ec2be820f0f5a 0xe6444d81730e76 0x21e400b82fb0ff2 0x7600d88950136)) (q (w 0x8ac43681b71125 0x209c67c84df0442 0xcf42be801d1472 0x5cc39d889b10f2) (w 0x223200ec01b0136 0x223c44a829b0156 0x2234583837e805b 0x223c408802d165e)))) (q (q (q (w 0x21e419e81cf000a 0x1f7c3ba800d109e 0x5c04d801b112a 0x2232002c891003a) (w 0x223c0168b2f01b6 0x21e400b833d039e 0x7400d88950136 0x129427e401d9122)) (q (w 0x2d400781870016 0x16002801c8063 0x33e462481e11071 0xb200ec1730e76) (w 0x37d451c801d039e 0x213c04d8005067a 0x21e400d8895001a 0x28e400e8787002e))) (q (q (w 0x213c04d80051bea 0x6c19e8879112a 0xcf41144005801a 0x64c1948c96805b) (w 0x2e5c2d5403392ea 0xe61bb81fe806b 0xe601c857d00d1 0xcc43c8003003d)) (q (w 0x1400d833d0af2 0x33e41ae8e228007 0x165410f82210cea 0x16b4010857d045e) (w 0x1cec00d800300d2 0x1400b887902e6 0x9cc11581a08007 0x1eb444a8893142a))))) (q (q (q (q (w 0x7e10787230f72 0xc43c869f0036 0x6c19e85790066 0xcf40018039000a) (w 0xe00280170036 0x6c50a8b3b0c7d 0x44417d820f135e 0x21e40b9873b1b6e)) (q (w 0xc4c180168067 0xce002803306ba 0x15e4019803f0e91 0x1400b801b067a) (w 0x2a429640038006 0x8419e80030b5a 0xe0118005002e 0xbec44d8a5902a1))) (q (q (w 0x1600d800310f2 0x1d642af81630925 0xdbc10b81170f76 0x18fc24586cb04a6) (w 0x213c32c865b029a 0x5444498a15113a 0x1eb40b9873b112a 0xbec34187230f72)) (q (w 0x21e4521820f135e 0x16002801b0006 0x7c3fc86a31ad1 0x1ee444a8151142a) (w 0x1443c82fb0e46 0x318a002c0230036 0x11b423583d517fe 0x2274023884e803f)))) (q (q (q (w 0x142bc833d1122 0x332019c01b0006 0x6c00b887903be 0x213c002800d0006) (w 0x6c002802c8073 0xb601c8032800b 0x31408540339486 0x144478b1b135a)) (q (w 0x21e40b986e512c6 0x6c44a802d0066 0x2244001889d1126 0x14e41a989928073) (w 0x225401c8c49000a 0xcc43c801b0006 0xda002c023005a 0x38ec45786dd0256))) (q (q (w 0x1e5c00282fb0ca6 0x342439d82cb0fee 0x21e40b986e504e6 0x12016c003113a) (w 0x88c3684033965e 0x48436e8e07149e 0x1c8c3dc873b0fee 0x5cc37282731a12)) (q (w 0xde16587970256 0x28b44fd80ed18ed 0x223c72f850909aa 0x22340818a97006e) (w 0xb2c3cb802d0066 0x227443c87df0f12 0xa34476402d8006 0xcf400e82fb1472)))))) (q (q (q (q (q (w 0x213c43c801b0006 0x2834018401d801a 0x50429c899306a6 0xc0028bbb10f2) (w 0x10ca018c0170036 0xf4c2b384c703ae 0x36a019c49d141a 0x2234019888f1892)) (q (w 0x22445dd801d0062 0x21e4427889b005a 0x5cc372800d000a 0x6c0018017112a) (w 0x33e2001c0230136 0x15f468382210266 0x1532006c1730e76 0x29f4521813701a6))) (q (q (w 0xc43c800d165e 0x8c00d8017000a 0x35a42f28af0801b 0x1ee400682130ada) (w 0xcf443c88950e46 0xc002801b002e 0x207c002c8670007 0x5e012842e801b)) (q (w 0x66a00dc0fb1121 0x322c4bf401d8182 0x141e18248805b 0xce630816c8063) (w 0x6a01bc1e30019 0x82c018884f02de 0x265a01cc00d0af6 0xf6057853d15b6)))) (q (q (q (w 0x180425b8c150475 0x1c0c01e8e27083a 0xf60068eab0276 0xfe0fb800f1151) (w 0xe4018803d006d 0x38c088809c807b 0x224444e888f0052 0xf401b803f109e)) (q (w 0xe6597803910f2 0x342bd820b005a 0x20444688838807b 0x1b94043897b0b6a) (w 0x5cc3b887230fee 0x213c44e888f0596 0x82c01e8879001a 0xf601c800d0af6))) (q (q (w 0x2c3a9844d105d 0xf450880b70ac2 0xc401c803703ee 0x22a201cc023165e) (w 0xf6007803703ee 0xbfc1d38093031d 0x7ac3b884150bd6 0x23ac4c98a350372)) (q (w 0x2854321888f0ba2 0x213c44a84671122 0xe443c88971126 0x10634f803d001a) (w 0x10401e801b109d 0x225432180de8083 0xfc006800310f2 0x213c0208039006e))))) (q (q (q (q (w 0xf4016403f965e 0x155c2b04041807e 0xfc01e80311916 0x1fa020cb2f0082) (w 0x199c2bc8649004a 0x14e44994043965e 0x179c2b085030196 0x2254233889d0c86)) (q (w 0x10c0068879112e 0xc401c803f0082 0xe6011884f007a 0xc401c807b1139) (w 0xc403d8038807f 0x10401e801a8083 0x2844120800a8037 0xc401b81f70ea6))) (q (q (w 0x133a01ec03905d6 0x1a5c0938499069e 0x11aa021cc670cd2 0x6c427404798c6) (w 0x28fc0c289cc8037 0xef4056404b88aa 0xfc01689cd1972 0xc401c801b0096)) (q (w 0xb4c0798894805b 0x1f4429c83bd08d6 0x10c05b8cb9145e 0xf40ef88790ac2) (w 0xc400680370082 0x213c01680390036 0xf0c002401b8046 0x11b200dc01b005b)))) (q (q (q (w 0x393c12b403187aa 0x22344278205006f 0x3444884d90036 0x223201cc02d0036) (w 0x6c0068d1300ee 0x20e201cc03911a2 0x21e44278d2b1276 0x1f7c37180390036)) (q (w 0x2544274039801a 0x1f7c371801b10f2 0xf0c01c403d801a 0x444a4039800a) (w 0x21e44278d2b111e 0xe2000c01b0006 0x8e405f40398046 0x219c1bc81291b7a))) (q (q (w 0x92400680390006 0x1062db8aa8807f 0x12d40a38a150c71 0x146423a895b113a) (w 0x17dc50389890af6 0x1f643828a4f0f1a 0x5643218e211966 0x24e4088811502ce)) (q (w 0x1e0427687230a16 0x21e401c87df040a 0x6c6958891111a 0xfe006803f104e) (w 0x1584243851f0081 0xf424f80390036 0x9240358111099e 0x213c01f801b001a))))))) (q (q (q (q (q (q (w 0xfe0518038807b 0xe401f857d0479 0xfe124803d001a 0xc433825b15e1) (w 0x40c08240418072 0x1b8c49c81b5013e 0x341c11082c10e4e 0x209c020857d08ce)) (q (w 0x34ac01f889d108a 0xc44688671122 0x3443c80390b5a 0xfe00d8249007a) (w 0xe400d80570001 0x3443381430afe 0x92401c8003007e 0x2e45784001807a))) (q (q (w 0xe2d68bf71572 0x140018a4b0ac1 0x92401e80390002 0xe401e824900da) (w 0x60168023109e 0x354c44d40038706 0xb1c0004005912e 0x6e1d58000801b)) (q (w 0x2016c2810001 0x247c00040398512 0xfe0c88000807b 0x9ea020c3970001) (w 0xeec00040438006 0x1461df80008097 0x202ac3950001 0x2a940004057875e)))) (q (q (q (w 0x186572800080b7 0x2033cabf0001 0x386c00040699cc2 0x1b60d9800080d7) (w 0x203bcd330001 0xc4c000407f9162 0x22600183008107 0x2045c0030c11)) (q (w 0xc0d84001808a 0xe0018048808b 0x39c07489e90c7d 0x84457540498232) (w 0x28dc1ba4091893e 0x2abc24f80910d02 0x36b431c4091953e 0x21da04ac9e910ee))) (q (q (w 0x25e439886b1636 0x38bc0d487b115bd 0x11c232846c8137 0x1c444e409d8ade) (w 0x2254446888f1072 0xfe01f800a80e3 0x20e4038815b111d 0x2144484071909e)) (q (w 0x2274408888f111a 0x234c7504085912a 0x27e43b88c7119e 0x219c41d817f0e49) (w 0xe02050c00d1126 0x2041ea846f0baa 0x20ec11587251332 0x9a4449889b10ce))))) (q (q (q (q (w 0x3402a854711ea 0xa9455a40a3912e 0x28e05180550702 0x342bd805d1075) (w 0x6a403189c08153 0x1b046d783f306c2 0x68c046899905aa 0x1c9411589110ca6)) (q (w 0x226c433889d111e 0x255416587eb1126 0x115444b854711ea 0x8c031c84f1076) (w 0xb410f82450152 0x224a054c269001a 0x225444b809f0b06 0x34054854711ea))) (q (q (w 0x6d204fc0a304d2 0xc42c540a3808a 0x1c942ce822b0102 0x23d4449889b10ce) (w 0x2a641d88970a8e 0x12051c0a308c5 0x28c15a85db0bca 0x213c2e2889310ce)) (q (w 0xb2c3e587df0dc6 0x342bd80a9000b 0x5c444a409f813e 0x23d4449889b10ce) (w 0x3404f88970a8e 0x35ec019409f8046 0x171405180811a56 0x213c3ef86e3013e)))) (q (q (q (w 0xce00688671126 0xf541928b29035d 0x225455088a70b42 0x224c433822b0066) (w 0x151c47a869f109e 0xd0a019c897001a 0x85c179803b8076 0x1b7c12182d705aa)) (q (w 0x10a056c22b041e 0x1c7405682691bfa 0x2c9c20485451c92 0x23402e8c61111e) (w 0x224c05180811a56 0x1f7c37185c50af6 0x2b6427886700bb 0x1ffc179877f0331))) (q (q (w 0x46c0d489c30db6 0x168413a81af0092 0x8ac2c186470b3e 0x227444a8aa1142a) (w 0x2be2a388f51126 0x1c8c3ec87b910ce 0xcc44b80ad109e 0xce011809f001a)) (q (w 0x27742fd80550701 0x54202ac0330af6 0x46c4e182f30cae 0x191c19281af0092) (w 0x2254550822b0b4a 0x213c449889b10ce 0x83c4d7854711ea 0x3434f8055013f)))))) (q (q (q (q (q (w 0x4fc13480a080ab 0x1ec2056c07b13ba 0x6bc13a8e371c5e 0x273c10f8325048a) (w 0x225450a822b0042 0x1854427889310ce 0x2c62a388f50d3e 0x2c205ac4eb1059)) (q (w 0x3402a8683015a 0x28a02ac0330af6 0x18b2051c7df0dc6 0x13441ea858b0b36) (w 0x8ac2a388f50222 0x2be45fa800a815b 0x28e440886eb011e 0x2b41748810811f))) (q (q (w 0x21c5eb808f068e 0x1b7c11585c50146 0x87c695800d041e 0x28c2bd803300fe) (w 0x213c449800d0b8a 0xd841a1408f90ce 0x89c10b40ad85e6 0x9d4136856f0db2)) (q (w 0x1c9405180490236 0x26bc2a388f508c6 0x83c36f822b015a 0x9d436d87b48163) (w 0x1c94024811b04a2 0x83c4d784631006 0x151c47a822b0b12 0x1de465a84928093)))) (q (q (q (w 0xff42d487b10f66 0x13bc34582850956 0x1fac111833f0682 0x2de08d86530596) (w 0x270c1b282510d15 0x2dc05682bf0582 0x34ac01888a68173 0x226c11580b10102)) (q (w 0x2702058c00d1126 0x174400985ef009a 0x18b2009c72511d6 0x270c00a880305a6) (w 0x2b42cd82fd0026 0x3a8411389cf0c76 0x2164430899b0456 0x2c442b89c710be))) (q (q (w 0x26bc36f854711ea 0x256a00ac00d041e 0xc8439c86a7088a 0x191a026c0ef0112) (w 0x194026822d0032 0x1f7c3718463036a 0x83c4d7863b0fee 0x1fac2a388f503de)) (q (w 0x5946c540198596 0x36b443880190102 0x25443b89e910ea 0x26bc00a886f1096) (w 0xcc006808f041e 0x8ac01d401980aa 0xee006820f0dbe 0x8ac4e781a70b11))))) (q (q (q (q (w 0x2b8c1ea8c00809b 0x8ac08884cf09a2 0x23d44f94065801a 0x383c69540898a8e) (w 0x1714051808907aa 0x23d4032834706ba 0x8ac10786df0a8e 0x45c05a408f801a)) (q (w 0x2c7440c409588c6 0x87c04a80ad810e 0x1fc02a800d011e 0x213c2bd80330032) (w 0x28c2b78048811f 0xd7401880888093 0x151c47a8065068e 0x204115820f0dbe))) (q (q (w 0x270c0094031801a 0xd24075831f04a6 0xfd404d855f068e 0x22ac2b78ea10c8e) (w 0x2640468031114a 0x185411580490126 0x1b7c2a388f50d06 0x2a82009c00d041e)) (q (w 0x133c57186930b36 0x151c47a84630222 0x70421a4031801a 0x35c00380091b46) (w 0xabc6dd82b10002 0x11ac023862b07a2 0x206410f82e71b52 0x26404380ad1146)))) (q (q (q (w 0x3400980310102 0x94413680348003 0x7a003c8030e4a 0x20442b854711ea) (w 0x116c4d885ca8013 0x24689885116b2 0x166c1fa8c45000e 0x266c1158ea1139e)) (q (w 0x442b885910c2 0x83c47a87bd135e 0x1854006808f0a8e 0xcc00c868300aa) (w 0x2a2000c02310ce 0x12003c00d056a 0x15ec003824304d2 0x342e280a30456))) (q (q (w 0x4442df40059126 0x325c1ae8693068e 0x1b7c11586750436 0x14449800d041e) (w 0x8746cc40058002 0x90c16b8896800f 0x28403140098446 0x40038269001a)) (q (w 0x17444b40138af6 0x1c13480090026 0x34000857b000a 0x6a2002c867109e) (w 0x183c04f400787ea 0x2ba004c69f0036 0x151c10789af0f7a 0x219c4278009112e))))))))) (q (q (q (q (q (q (q (w 0x16000800d000a 0xaf2004c22b0485 0x10a009c54712aa 0x227200cc04f1a5a) (w 0xe643b2804d0c66 0xbbc17e80410db6 0x9a42ed85e50076 0xb2c3fb857b0012)) (q (w 0x264049854711ea 0x342e280a3011a 0x18b471a8e0e803f 0xb4c018c00d1a56) (w 0x23d41158005003e 0x171444980a30a8e 0x151471f401f801a 0x1a9c44782950022))) (q (q (w 0x226c69586531af6 0x151c4aa82cb0fee 0x24c040820f0dbe 0x171444e80a3011a) (w 0x1794204800d0012 0x2413485db0bc6 0x8ac0184011801a 0x44169854711ea)) (q (w 0x418e8005003e 0x171444980a30af6 0x22000c84f001a 0x277463a826905a6) (w 0x15ec00688930002 0x2252000c867000a 0x1240408d2b013a 0x213c2a388f50c2a)))) (q (q (q (w 0x400280150d06 0x612004c00d1126 0x1a0c42780490132 0x1a7c04f8615001a) (w 0x400288930012 0x60118867001a 0x4444ea8cad1475 0x28c69581570abe)) (q (w 0x4449800d0b8a 0x16433884f0af6 0x225475080070c8d 0x224c115854711ea) (w 0x157c3c081b5011a 0x340b9890902ae 0x219c0028001109e 0x1604c888c8003))) (q (q (w 0x1e0068001165e 0x40410f80570081 0x1f6a004c4cf18fa 0x341ea80f71a62) (w 0x1f7c3ba888d09a2 0x24240da81570222 0x225466e846302e6 0x400384630222)) (q (w 0x2b2c4464007909e 0x5629381828023 0x1e0441c83630149 0x54447888d03ba) (w 0x1a7c00680110222 0x34ac003884f0002 0x1c2fd8af1001a 0x29440c140118002))))) (q (q (q (q (w 0x391c17986d6802b 0x11ca00fc2d705aa 0xd04310863f091a 0x7c00982bf0116) (w 0x1b6c3d3871d0ae2 0x223c1ff8cb51c5e 0x46c4d78157002a 0x258c48481110232)) (q (w 0x118c10787810f96 0x15fc00682cb02e6 0x225c446884f0b8a 0x4003889b0022) (w 0x46006884f000a 0x31f4004802d043d 0x4440ab88271cd6 0x3423187810cfa))) (q (q (w 0x213c0008007111a 0x1e0068d2b0022 0x219c0038b2f0001 0x339401c8800800f) (w 0x1084034800b09fe 0x55c5bc81830382 0x44408b8781104e 0x260068463111a)) (q (w 0x223c01781dd01e1 0x24243ba888d112e 0x1c00481730fbe 0x118a004c84f0002) (w 0xa4c00c4011825e 0x2dc4b182bf0582 0x8140b980e50236 0x226c44e888d0f02)))) (q (q (q (w 0x18542e2857f001a 0x400380090022 0x213c0068005109e 0x224451f888e8013) (w 0x95c3ed8479081e 0x225444b84d107aa 0x2db400687df0eea 0x400484630222)) (q (w 0x460068d2b111a 0x226c44a86530171 0x258c16587eb0e76 0x227408d811902e6) (w 0x6d410986150afe 0x1f7c3718463001a 0x400880050afa 0x213c004800d000e))) (q (q (w 0x64338001165e 0x1623c80371595 0x2003c01b0c1d 0x602880230096) (w 0x2cfc59587c9043d 0x260008179044a 0x45c008c00302e5 0x219c4ab82048027)) (q (w 0x12c4278023001a 0x344059401580a2 0x269c23640198002 0x6340fd401b88d6) (w 0x1dc73683e11746 0x342bb8ab3148a 0x32200fc0010096 0x1dc01e821f07d6)))))) (q (q (q (q (q (w 0x15dc00f8067189a 0x9467e401f8002 0x17ec512892f027a 0x52012c01f00f6) (w 0x4c4494015965e 0x34427882710ce 0x76400a80010096 0x56022816a8027)) (q (w 0x2c6a009c0510025 0x472f8509003a 0x223c16587f70f96 0x7644e88950bce) (w 0x5cc56580031145 0x29a001c00d0002 0x4048402d8a16 0x4008800c805f))) (q (q (w 0x127c50f87aa8023 0x2ac2018c00100be 0x6b44cb806d0c06 0xce00980010df2) (w 0x127c0e080610015 0xd600080131556 0xf4c00584251301 0x294c015808318fa)) (q (w 0x19a400085770026 0xde00085771546 0x228c001804501e9 0x225c000800d000a) (w 0x17140918891012e 0xe0198037006a 0x96400080290035 0xe01b80030002)))) (q (q (q (w 0x213c44680050019 0x34448889707ce 0x9a002c0010aee 0x444985c50456) (w 0x224444d869f001a 0xe001800510ce 0x223c44e80150021 0x3443388911126)) (q (w 0x225c001884f002b 0x12c01a85c5000a 0x400f806e8007 0x140198008800b) (w 0xc01280350006 0x40f9800c800b 0x224c69580a28013 0x2400a401b90ce))) (q (q (w 0x171401a80050006 0x244c3524009909e 0x259c3ed88a11156 0xd2439b87330ee6) (w 0x17942d8834d0442 0x1024328821f05de 0x29a411f864f0e52 0xf54264803900d6)) (q (w 0x20c08881fb0016 0x1fc00680590056 0xc01a80010aee 0xf9c4338009000a) (w 0xe000800d0aee 0x1401a85c50029 0xe025884f0006 0x44051811102a9))))) (q (q (q (q (w 0x3443388930036 0x401a820d0b8a 0x165c00940038006 0xc42740058002) (w 0xc2001c0230096 0x4c55581c1007e 0x31c00840098002 0x2600488930002)) (q (w 0x1e453e80731aa9 0x2e00980010b5a 0x28da004c00910cd 0x261c2d983d300a6) (w 0x243402b8ab1089a 0x1c3338695043e 0xc2a003c0010026 0x1364695888d019e))) (q (q (w 0x2274284800d165e 0x1c0048891111e 0x2cbc04240078006 0x24003807d0016) (w 0x5c1d240078006 0x224a005c0010c92 0x2c4488897003a 0x2400386830af2)) (q (w 0x844cb400b8006 0x182a00ac00100b6 0x440e5880305a6 0x2274449821f02d6) (w 0x13ac0068891111e 0x2c00a8a470026 0xc2bc800100b6 0x213c4338009000e)))) (q (q (q (w 0x2cbc3fa8204800f 0x260068001093e 0x34ac446802d0409 0x2cbc005c2cb0f2e) (w 0x226c0068009111e 0x223a004c0071122 0x56448889b0016 0x219a00bce5f1121)) (q (w 0x256445f40098012 0xbbc000800d018e 0x3c5d98a2a8037 0x224c115801b111a) (w 0x424f8013001a 0x15e400080831252 0x3e43380090006 0x1d44cc84d50e21))) (q (q (w 0x44c44b84370cc6 0x1eb4088811b0156 0x2c107801108aa 0x226c449888f0456) (w 0xc00680011122 0x1a7c00780070012 0x38bc4b4400b90ce 0x44c0b5843702d2)) (q (w 0x4426a84db0222 0x224c4478017002a 0x4448889b113a 0x2c0038009001a) (w 0x12c4278867001e 0x3fc00940078046 0x20e46ee888e8013 0x1f7c3718c951022))))))) (q (q (q (w 0x240098d2f001a 0x4a004c84f000e 0x62005c0071a5e 0x4c5bc8005007e) (w 0x2c440384005800e 0x4c0008b2f044a 0x140048003000e 0x293c1468542800b)) (q (w 0xafc088889705a6 0x18bc523808712aa 0x20442a3822b0022 0x15e400488671126) (w 0x1c001800d000a 0x600580010026 0xc2bc8009005d 0x352000c0050002))) (q (w 0x444267848b167a 0x224c44e888f0022 0x25ec000801310ce 0x1c00480050e46) (w 0x1440258023109e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h104 h107 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,(R u98 Z1828 98),Z2787⟩,⟨⟨Z300,Z4059,Z300,Z300⟩,Z1058,Z2026,(R Z3017 u114 114)⟩,⟨(R u65 Z452 65),(R Z1256 u17 17),(R (R Z2328 u111 111) u125 125),Z3462⟩,⟨Z653,(R Z1442 u96 96),Z2598,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,Z1886,(R Z2883 u55 55)⟩,⟨⟨Z329,Z4105,Z329,Z329⟩,(R u82 Z1103 82),(R u107 Z2103 107),Z3194⟩,⟨Z541,(R u18 Z1293 18),Z2359,Z3536⟩,⟨Z694,Z1509,Z2654,Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3955,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z966 u81 81),(R u34 Z1917 34),Z2946⟩,⟨⟨Z351,Z4140,Z351,Z351⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z590,Z1355,Z2379,Z3589⟩,⟨Z723,(R u127 (R u95 Z1597 95) 127),(R Z2697 u114 114),Z3810⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3980,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),(R Z1983 u55 55),(R Z2989 u50 50)⟩,⟨(R u1 Z408 1),Z1214,Z2243,Z3335⟩,⟨Z628,Z1398,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3641⟩,⟨(R u95 Z767 95),Z1778,(R Z2751 u125 125),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,Z1852,Z2794⟩,⟨⟨Z309,Z4063,Z309,Z309⟩,Z1069,Z2031,(R Z3092 u59 59)⟩,⟨Z497,Z1267,Z2332,Z3467⟩,⟨Z658,Z1455,(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,Z1893,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,(R u82 Z1114 82),Z2117,(R Z3200 u61 61)⟩,⟨(R u107 Z548 107),(R u82 Z1316 82),Z2364,Z3543⟩,⟨Z703,Z1532,(R Z2670 u50 50),Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3960,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z378,Z4158,Z378,Z378⟩,Z1161,(R u107 Z2211 107),(R u63 Z3269 63)⟩,⟨Z599,(R (R Z1367 u31 31) u59 59),(R u63 Z2390 63),Z3595⟩,⟨Z729,(R u34 Z1719 34),Z2710,Z3823⟩⟩,⟨⟨⟨Z244,Z4038,Z244,Z244⟩,Z1023,(R (R Z2006 u104 104) u111 111),Z2994⟩,⟨(R u1 Z421 1),Z1227,Z2294,Z3352⟩,⟨Z633,Z1410,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3665⟩,⟨Z779,(R u107 Z1790 107),Z2756,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3903 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z827 u96 96),Z1867,(R Z2804 u114 114)⟩,⟨⟨Z316,(R (R Z4070 u32 32) u96 96),Z316,Z316⟩,Z1076,Z2083,Z3112⟩,⟨Z512,Z1277,Z2343,Z3493⟩,⟨Z664,(R (R Z1471 u31 31) u61 61),Z2630,Z3747⟩⟩,⟨⟨⟨Z139,Z3936,Z139,Z139⟩,(R Z940 u17 17),(R Z1900 u97 97),Z2912⟩,⟨⟨Z341,Z4128,Z341,Z341⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3223⟩,⟨(R u107 Z557 107),(R u82 Z1325 82),Z2369,Z3560⟩,⟨Z715,Z1536,Z2680,Z3793⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3969,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z2965⟩,⟨⟨Z387,Z4163,Z387,Z387⟩,(R Z1178 u119 119),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3318⟩,⟨(R Z615 u108 108),(R u95 Z1372 95),(R u63 Z2402 63),Z3603⟩,⟨(R Z749 u31 31),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z276,Z4045,Z276,Z276⟩,Z1037,Z2013,Z3001⟩,⟨(R u65 Z434 65),Z1236,(R Z2302 u61 61),Z3397⟩,⟨Z639,Z1423,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3683⟩,⟨Z786,Z1799,Z2767,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3912,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),(R Z1877 u33 33),Z2871⟩,⟨⟨Z320,(R (R Z4076 u32 32) u96 96),Z320,Z320⟩,(R u18 Z1087 18),(R u107 Z2093 107),(R (R Z3121 u108 108) u123 123)⟩,⟨Z524,(R Z1285 u81 81),Z2354,Z3506⟩,⟨Z670,Z1500,(R (R Z2646 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨Z184,(R (R Z3946 u32 32) u96 96),Z184,Z184⟩,Z953,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z346,Z4135,Z346,Z346⟩,Z1141,(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z571,(R u82 Z1332 82),Z2375,Z3578⟩,⟨Z719,(R Z1548 u96 96),Z2691,Z3803⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3976,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z999 82),Z1965,Z2971⟩,⟨(R Z403 u104 104),Z1192,Z2239,Z3325⟩,⟨Z621,(R u95 Z1384 95),Z2456,Z3633⟩,⟨Z755,Z1765,(R (R Z2747 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨Z288,(R (R Z4050 u32 32) u96 96),Z288,Z288⟩,(R Z1046 u17 17),Z2019,Z3010⟩,⟨(R u65 Z446 65),Z1247,(R (R Z2323 u111 111) u125 125),Z3445⟩,⟨Z648,Z1430,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3697⟩,⟨Z795,(R u34 Z1811 34),(R Z2779 u50 50),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3883,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z812,(R u98 Z1829 98),Z2788⟩,⟨⟨Z306,Z4060,Z306,Z306⟩,Z1059,Z2027,Z3071⟩,⟨Z455,(R Z1259 u17 17),Z2329,Z3463⟩,⟨Z654,Z1447,Z2604,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1887,(R Z2884 u55 55)⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,(R u82 Z1107 82),(R u107 Z2106 107),Z3195⟩,⟨(R u107 Z542 107),(R u18 Z1299 18),Z2361,Z3538⟩,⟨Z695,Z1510,Z2655,Z3765⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3956,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z967 u81 81),(R u34 Z1918 34),Z2947⟩,⟨⟨Z357,Z4153,Z357,Z357⟩,(R u95 Z1157 95),(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),Z2380,Z3591⟩,⟨Z724,(R u127 (R u95 Z1598 95) 127),(R Z2699 u114 114),Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4019 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),(R Z1984 u55 55),(R Z2990 u50 50)⟩,⟨(R u1 Z411 1),Z1215,Z2276,Z3337⟩,⟨Z630,Z1402,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3644⟩,⟨(R Z772 u111 111),(R u107 Z1780 107),(R (R Z2752 u119 119) u125 125),Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3896,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z821,Z1854,Z2795⟩,⟨⟨Z310,Z4064,Z310,Z310⟩,(R Z1070 u81 81),Z2064,(R Z3093 u59 59)⟩,⟨Z498,Z1268,Z2333,Z3488⟩,⟨Z659,Z1464,(R (R Z2619 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,Z935,Z1894,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z335,Z4113,Z335,Z335⟩,(R u82 Z1115 82),(R u34 Z2119 34),(R Z3201 u61 61)⟩,⟨(R u107 Z551 107),(R u82 Z1319 82),Z2365,Z3547⟩,⟨Z706,Z1533,(R Z2673 u50 50),Z3784⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3964,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z973 18),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z380,Z4159,Z380,Z380⟩,(R u95 Z1163 95),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),(R u63 Z3270 63)⟩,⟨Z612,(R u95 Z1368 95),(R u63 Z2392 63),Z3596⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2721 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,Z1025,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2995⟩,⟨(R u1 Z423 1),(R Z1229 u96 96),(R Z2297 u61 61),Z3380⟩,⟨Z634,Z1414,(R (R (R Z2487 u104 104) u108 108) u128 128),Z3670⟩,⟨Z781,Z1791,Z2757,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3906,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z828 u96 96),Z1868,(R Z2805 u114 114)⟩,⟨⟨Z317,(R (R Z4073 u32 32) u96 96),Z317,Z317⟩,(R u18 Z1077 18),(R (R Z2086 u33 33) u43 43),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z513,Z1280,Z2345,Z3495⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3749⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3937,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z941 u17 17),(R Z1901 u97 97),Z2921⟩,⟨⟨Z342,Z4129,Z342,Z342⟩,Z1129,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u107 Z558 107),(R u82 Z1328 82),Z2370,Z3574⟩,⟨Z716,Z1545,Z2681,Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3971,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z985 18),(R Z1955 u104 104),Z2966⟩,⟨⟨Z391,Z4167,Z391,Z391⟩,Z1182,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3319⟩,⟨(R Z616 u108 108),(R u95 Z1373 95),Z2435,Z3613⟩,⟨(R Z750 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2733,Z3831⟩⟩,⟨⟨⟨Z277,Z4046,Z277,Z277⟩,Z1038,Z2014,Z3003⟩,⟨(R u65 Z437 65),Z1239,Z2307,Z3399⟩,⟨Z643,Z1424,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3684⟩,⟨Z788,(R u34 Z1801 34),Z2768,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3913,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z907 82),Z1880,Z2872⟩,⟨⟨Z322,(R (R Z4077 u32 32) u96 96),Z322,Z322⟩,(R u18 Z1089 18),(R u107 Z2094 107),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z529,(R Z1286 u81 81),Z2356,Z3521⟩,⟨Z671,Z1506,Z2647,Z3761⟩⟩,⟨⟨⟨Z185,Z3949,Z185,Z185⟩,Z962,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z347,Z4136,Z347,Z347⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),(R Z3228 u125 125)⟩,⟨Z574,(R u82 Z1334 82),Z2376,Z3579⟩,⟨Z720,(R u127 (R u95 Z1592 95) 127),Z2692,Z3805⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3977,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),Z1971,Z2972⟩,⟨(R Z404 u104 104),(R Z1203 u32 32),Z2240,Z3327⟩,⟨Z622,(R Z1391 u123 123),Z2458,Z3635⟩,⟨(R u95 Z756 95),(R (R Z1768 u33 33) u43 43),(R (R Z2748 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,(R Z1048 u17 17),Z2020,(R Z3013 u114 114)⟩,⟨(R u65 Z447 65),Z1248,(R Z2324 u111 111),Z3456⟩,⟨Z650,Z1436,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3703⟩,⟨Z805,(R u34 Z1812 34),Z2781,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,Z814,(R u98 Z1841 98),Z2789⟩,⟨⟨Z307,Z4061,Z307,Z307⟩,Z1064,Z2028,Z3087⟩,⟨Z486,(R Z1260 u17 17),Z2330,Z3464⟩,⟨Z656,Z1452,Z2610,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,Z1888,Z2898⟩,⟨⟨Z331,Z4109,Z331,Z331⟩,(R u82 Z1109 82),Z2109,(R Z3198 u61 61)⟩,⟨(R u107 Z545 107),(R u18 Z1303 18),Z2362,Z3540⟩,⟨Z701,(R Z1522 u32 32),Z2656,Z3769⟩⟩,⟨⟨⟨Z194,Z3957,Z194,Z194⟩,Z970,(R u34 Z1922 34),Z2948⟩,⟨⟨Z363,Z4155,Z363,Z363⟩,Z1158,(R u98 Z2163 98),(R u63 Z3266 63)⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),Z2381,Z3593⟩,⟨Z725,(R u127 (R u95 Z1599 95) 127),Z2700,Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),Z1997,(R Z2991 u50 50)⟩,⟨(R u1 Z417 1),Z1218,Z2283,Z3339⟩,⟨Z631,Z1403,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3651⟩,⟨Z777,(R u107 Z1781 107),Z2753,Z3847⟩⟩⟩,⟨⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R Z824 u96 96),Z1855,(R Z2801 u114 114)⟩,⟨⟨Z314,(R (R Z4067 u32 32) u96 96),Z314,Z314⟩,(R Z1072 u81 81),Z2070,(R Z3094 u59 59)⟩,⟨(R Z509 u66 66),Z1271,Z2339,Z3489⟩,⟨Z660,(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,Z1898,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z336,Z4124,Z336,Z336⟩,(R u82 Z1119 82),(R u34 Z2122 34),Z3220⟩,⟨(R u107 Z554 107),(R u82 Z1322 82),Z2367,Z3553⟩,⟨Z712,Z1534,Z2678,Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z974 18),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z382,Z4160,Z382,Z382⟩,(R u95 Z1166 95),(R (R (R u107 Z2218 107) u108 108) u111 111),(R u63 Z3272 63)⟩,⟨(R Z613 u108 108),Z1369,(R u63 Z2396 63),Z3598⟩,⟨(R Z747 u31 31),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4041,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1027,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2997⟩,⟨(R u1 Z424 1),(R Z1230 u96 96),(R Z2299 u61 61),Z3384⟩,⟨Z637,(R Z1415 u32 32),Z2488,Z3680⟩,⟨Z782,(R u107 Z1792 107),Z2761,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z829 u96 96),Z1872,Z2859⟩,⟨⟨Z318,(R (R Z4074 u32 32) u96 96),Z318,Z318⟩,(R u18 Z1081 18),(R (R Z2088 u33 33) u43 43),(R (R Z3119 u123 123) u128 128)⟩,⟨Z517,(R Z1282 u81 81),Z2348,Z3496⟩,⟨Z667,(R u95 Z1475 95),(R (R Z2642 u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,Z950,(R Z1903 u97 97),Z2922⟩,⟨⟨Z344,Z4131,Z344,Z344⟩,Z1132,(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z559,(R u82 Z1329 82),Z2371,Z3575⟩,⟨Z717,Z1546,Z2682,Z3800⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3972,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),Z1958,Z2968⟩,⟨(R Z401 u104 104),Z1186,Z2235,Z3321⟩,⟨(R Z617 u108 108),(R u95 Z1379 95),Z2446,Z3620⟩,⟨Z751,Z1746,Z2736,Z3832⟩⟩,⟨⟨⟨Z282,Z4048,Z282,Z282⟩,Z1039,Z2016,Z3004⟩,⟨(R u65 Z441 65),Z1242,Z2309,Z3424⟩,⟨Z645,Z1428,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨Z790,(R u34 Z1802 34),(R Z2776 u50 50),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),Z1881,(R Z2880 u55 55)⟩,⟨⟨Z323,(R (R Z4078 u32 32) u96 96),Z323,Z323⟩,(R u18 Z1094 18),Z2096,(R (R Z3123 u108 108) u128 128)⟩,⟨(R Z536 u43 43),Z1288,Z2357,Z3524⟩,⟨Z680,Z1507,Z2652,Z3762⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,Z963,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z349,Z4137,Z349,Z349⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨Z575,Z1341,Z2377,Z3582⟩,⟨Z721,(R u127 (R u95 Z1594 95) 127),Z2693,Z3806⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3978,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),(R Z1979 u55 55),Z2977⟩,⟨(R Z405 u104 104),Z1211,Z2241,Z3328⟩,⟨Z624,Z1394,Z2459,Z3637⟩,⟨(R u95 Z758 95),(R (R Z1770 u33 33) u43 43),(R Z2749 u119 119),Z3839⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4055,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1053,Z2021,(R Z3015 u114 114)⟩,⟨(R u65 Z449 65),Z1251,(R (R Z2325 u111 111) u125 125),Z3458⟩,⟨Z651,Z1440,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3704⟩,⟨Z807,(R u34 Z1813 34),Z2782,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R (R Z1850 u104 104) u108 108),Z2793⟩,⟨⟨Z308,Z4062,Z308,Z308⟩,Z1065,Z2029,Z3091⟩,⟨Z489,Z1265,Z2331,Z3465⟩,⟨Z657,Z1453,(R (R Z2615 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3925 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z926,Z1892,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z332,Z4110,Z332,Z332⟩,(R u82 Z1113 82),(R Z2115 u97 97),(R Z3199 u61 61)⟩,⟨(R u107 Z547 107),(R u18 Z1306 18),Z2363,Z3542⟩,⟨Z702,(R Z1526 u32 32),Z2665,Z3773⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3959,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z971 18),(R u98 Z1936 98),Z2958⟩,⟨⟨Z377,Z4157,Z377,Z377⟩,(R u95 Z1160 95),(R Z2166 u108 108),(R u63 Z3267 63)⟩,⟨Z597,(R (R Z1366 u31 31) u59 59),(R u63 Z2385 63),Z3594⟩,⟨Z726,(R (R u95 Z1600 95) u96 96),Z2706,Z3817⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4035 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2992⟩,⟨(R u1 Z420 1),Z1224,Z2285,Z3341⟩,⟨Z632,Z1404,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3661⟩,⟨Z778,(R u107 Z1789 107),Z2755,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z826 u96 96),Z1866,(R Z2802 u114 114)⟩,⟨⟨Z315,(R (R Z4069 u32 32) u96 96),Z315,Z315⟩,(R Z1074 u81 81),Z2074,(R Z3096 u59 59)⟩,⟨(R Z510 u66 66),Z1274,Z2341,Z3491⟩,⟨Z663,(R (R Z1470 u31 31) u61 61),Z2623,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,Z937,(R Z1899 u97 97),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z340,Z4127,Z340,Z340⟩,(R u82 Z1120 82),(R u34 Z2125 34),Z3222⟩,⟨(R u107 Z556 107),(R u82 Z1323 82),Z2368,Z3559⟩,⟨Z713,Z1535,Z2679,Z3789⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3966 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z981 18),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z385,Z4161,Z385,Z385⟩,(R u95 Z1169 95),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3317⟩,⟨(R Z614 u108 108),Z1370,(R u63 Z2398 63),Z3601⟩,⟨(R Z748 u31 31),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z275,Z4044,Z275,Z275⟩,Z1032,(R (R Z2010 u111 111) u119 119),Z2998⟩,⟨(R u1 Z426 1),Z1235,(R Z2300 u61 61),Z3385⟩,⟨Z638,(R Z1420 u32 32),Z2499,Z3682⟩,⟨Z784,(R Z1795 u97 97),Z2762,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3909,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),Z2870⟩,⟨⟨Z319,(R (R Z4075 u32 32) u96 96),Z319,Z319⟩,(R u18 Z1083 18),(R u107 Z2091 107),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z518,(R Z1283 u81 81),Z2351,Z3500⟩,⟨Z668,(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z3758⟩⟩,⟨⟨⟨Z176,Z3945,Z176,Z176⟩,Z952,Z1905,Z2932⟩,⟨⟨Z345,Z4132,Z345,Z345⟩,Z1135,(R u34 Z2135 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z565,(R u82 Z1331 82),Z2374,Z3577⟩,⟨Z718,(R Z1547 u96 96),Z2690,Z3801⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3975,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),Z1962,Z2969⟩,⟨(R Z402 u104 104),Z1189,Z2236,Z3323⟩,⟨Z618,Z1381,Z2448,Z3632⟩,⟨(R u95 Z753 95),Z1752,Z2745,Z3833⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,Z1043,Z2017,Z3007⟩,⟨(R u65 Z443 65),Z1245,Z2311,Z3439⟩,⟨Z646,Z1429,Z2525,Z3688⟩,⟨Z792,(R u34 Z1810 34),(R Z2778 u50 50),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,(R Z2881 u55 55)⟩,⟨⟨Z328,Z4104,Z328,Z328⟩,Z1100,(R u107 Z2102 107),Z3177⟩,⟨Z539,(R u18 Z1290 18),Z2358,Z3531⟩,⟨Z681,Z1508,Z2653,Z3763⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3952,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z964 u81 81),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z350,Z4139,Z350,Z350⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),(R u63 Z3235 63)⟩,⟨Z588,Z1349,Z2378,Z3585⟩,⟨Z722,(R u127 (R u95 Z1595 95) 127),(R Z2696 u114 114),Z3808⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3979,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),(R Z1982 u55 55),Z2978⟩,⟨Z406,Z1212,Z2242,Z3333⟩,⟨Z626,Z1397,Z2460,Z3639⟩,⟨(R u95 Z764 95),(R u107 Z1777 107),(R (R Z2750 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4056,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1057,Z2025,(R Z3016 u114 114)⟩,⟨(R u65 Z450 65),Z1254,(R (R Z2326 u111 111) u125 125),Z3460⟩,⟨Z652,(R Z1441 u96 96),Z2594,Z3706⟩,⟨Z808,(R u34 Z1814 34),Z2783,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
