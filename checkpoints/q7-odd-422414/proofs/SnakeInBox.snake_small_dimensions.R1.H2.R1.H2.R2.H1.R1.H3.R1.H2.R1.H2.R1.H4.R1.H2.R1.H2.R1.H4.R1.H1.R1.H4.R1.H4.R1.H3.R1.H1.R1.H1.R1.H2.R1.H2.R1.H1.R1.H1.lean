import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1745097) (lf 9664315408) (lf 9518817198302440800262)) (node (lf 7969822186296669536392) (lf 1810643) (lf 12482723875) (lf 7969822186296669536392)) (node (lf 102816082649227) (lf 1135037413930598604) (lf 15369502784) (lf 102816082649227)) (node (lf 136902151184537) (lf 8255332459) (lf 131957099724906) (lf 136902151184537))) (node (node (lf 13356032135) (lf 15772246155) (lf 13087473688) (lf 13356032135)) (node (lf 121506840682651) (lf 14832738461) (lf 16241279011) (lf 121506840682651)) (node (lf 96768768655502) (lf 4722875450107657584688) (lf 15704342595) (lf 96768768655502)) (node (lf 103366643761306) (lf 1056887) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 43432789794827) (lf 62128917192721) (lf 10469531676) (lf 43432789794827)) (node (lf 53328528793617) (lf 1908965) (lf 102266795671606) (lf 53328528793617)) (node (lf 1466419) (lf 133605831098546) (lf 16241279054) (lf 1466419)) (node (lf 138551150198940) (lf 8657969249) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 1237015) (lf 65426915254343) (lf 12482723870) (lf 1237015)) (node (lf 1859747) (lf 136904835915977) (lf 12482887738) (lf 1859747)) (node (lf 101717107957911) (lf 7986896951) (lf 16643981408) (lf 101717107957911)) (node (lf 106115557105825) (lf 3293533) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1597575) (lf 1026937276964864194) (lf 128652524994576) (lf 1597575)) (node (lf 17044376608779) (lf 1728667) (lf 1335363) (lf 17044376608779)) (node (lf 837765199679471754) (lf 7584211023) (lf 133053792796736) (lf 837765199679471754)) (node (lf 67624059232299) (lf 68727732019293) (lf 133057014022256) (lf 67624059232299))) (node (node (lf 11476770955) (lf 15906480269) (lf 15369175064) (lf 11476770955)) (node (lf 8117414155484147122316) (lf 1135028616360984732) (lf 16912769148) (lf 8117414155484147122316)) (node (lf 35737416622121) (lf 132506990739632) (lf 16241942642) (lf 35737416622121)) (node (lf 35738222026797) (lf 1007679) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 96216999387271) (lf 1728595) (lf 10469769244) (lf 96216999387271)) (node (lf 53328528777233) (lf 61029808136231) (lf 12214517814) (lf 53328528777233)) (node (lf 133603213631667) (lf 136905641320661) (lf 1876054) (lf 133603213631667)) (node (lf 4362592303) (lf 3326211) (lf 4362592303) (lf 4362592303))) (node (node (lf 47830836371475) (lf 531473140380483606) (lf 639006) (lf 47830836371475)) (node (lf 30239724199943) (lf 1925227) (lf 15369453626) (lf 30239724199943)) (node (lf 100617260679318) (lf 2039929) (lf 15705350250) (lf 100617260679318)) (node (lf 106115221553312) (lf 3219847) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1335443) (lf 109964519030918) (lf 138548129792016) (lf 1335443)) (node (lf 10404224881745549475850) (lf 68725987057749) (lf 1335382) (lf 10404224881745549475850)) (node (lf 61026184060943) (lf 7449960495) (lf 1597518) (lf 61026184060943)) (node (lf 4501284810151336230938) (lf 139104664527037) (lf 138554706460786) (lf 4501284810151336230938))) (node (node (lf 13624500363) (lf 495439944778039310) (lf 138548666662936) (lf 13624500363)) (node (lf 1318945) (lf 576514084523606048) (lf 11677491246) (lf 1318945)) (node (lf 62126769446929) (lf 67627817787475) (lf 16913031292) (lf 62126769446929)) (node (lf 35738221912093) (lf 576527830432464958) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 10403111059) (lf 6241820755) (lf 128653330300956) (lf 10403111059)) (node (lf 88521223381137) (lf 127558852821158) (lf 128655075131446) (lf 88521223381137)) (node (lf 1089973376418857106) (lf 1135041812513980628) (lf 16241279062) (lf 1089973376418857106)) (node (lf 4228309039) (lf 3309861) (lf 4228309039) (lf 4228309039))) (node (node (lf 100615582834823) (lf 66526963769431) (lf 15435874334) (lf 100615582834823)) (node (lf 127005875298439) (lf 129758144512170) (lf 133053390143546) (lf 127005875298439)) (node (lf 66524279136281) (lf 136905641238745) (lf 16644874360) (lf 66524279136281)) (node (lf 680003) (lf 9663963152) (lf 680003) (lf 680003)))) (node (node (node (lf 11208302727) (lf 15638077641) (lf 100065759117336) (lf 11208302727)) (node (lf 12550643867) (lf 68725987057693) (lf 15704342563) (lf 12550643867)) (node (lf 4058562945234340462606) (lf 62129856913489) (lf 1597536) (lf 4058562945234340462606)) (node (lf 103916399648923) (lf 139104597409980) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 25840603766799) (lf 53331750412361) (lf 95667980976156) (lf 25840603766799)) (node (lf 53328528793629) (lf 8929260084949279064226) (lf 15369355310) (lf 53328528793629)) (node (lf 132504104607889) (lf 133605898215603) (lf 1876046) (lf 132504104607889)) (node (lf 139100906021021) (lf 8658067521) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161436819) (lf 16443449557) (lf 138548935098396) (lf 14161436819)) (node (lf 417827) (lf 66528037642343) (lf 138550679928886) (lf 417827)) (node (lf 4353710855362368126998) (lf 8121147479) (lf 15435874400) (lf 4353710855362368126998)) (node (lf 4722659250934311747616) (lf 3350935) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 119307817394327) (lf 66526963769369) (lf 16643981342) (lf 119307817394327)) (node (lf 3825541159) (lf 139104396091627) (lf 13087801408) (lf 3825541159)) (node (lf 94300641405253634983526424) (lf 136904768684216) (lf 131956831289446) (lf 94300641405253634983526424)) (node (lf 1859779) (lf 102264245534736) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1138823) (lf 1876169) (lf 9664462864) (lf 1138823)) (node (lf 7969822190145161576584) (lf 1810635) (lf 12483584058) (lf 7969822190145161576584)) (node (lf 129205167055019) (lf 1135039063399366860) (lf 126456722931776) (lf 129205167055019)) (node (lf 136351858475160) (lf 8255332411) (lf 133056611369066) (lf 136351858475160))) (node (node (lf 84122371432583) (lf 15906480331) (lf 10201186328) (lf 84122371432583)) (node (lf 121508719763613) (lf 16980353181) (lf 16241680498) (lf 121508719763613)) (node (lf 96218677297294) (lf 132507057856721) (lf 15705071722) (lf 96218677297294)) (node (lf 102816283967642) (lf 1056831) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 25840603750407) (lf 132505178579089) (lf 13087506460) (lf 25840603750407)) (node (lf 53330676293663) (lf 1941733) (lf 105565330604086) (lf 53330676293663)) (node (lf 63225878470707) (lf 2007157) (lf 16643981390) (lf 63225878470707)) (node (lf 138551351550108) (lf 8657838145) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 30238650343447) (lf 48934106488855) (lf 12885426206) (lf 30238650343447)) (node (lf 10773348927599370633250) (lf 136905372803273) (lf 12482953274) (lf 10773348927599370633250)) (node (lf 101167352135846) (lf 7986798679) (lf 16912449632) (lf 101167352135846)) (node (lf 106115490054320) (lf 3318163) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1204363) (lf 1630279) (lf 131951059927056) (lf 1204363)) (node (lf 32437673631771) (lf 1663131) (lf 1597603) (lf 32437673631771)) (node (lf 1053937981793255562) (lf 7584210991) (lf 136352327729216) (lf 1053937981793255562)) (node (lf 67624059232283) (lf 68727731888189) (lf 136355548954736) (lf 67624059232283))) (node (node (lf 10403045515) (lf 61028331806735) (lf 128653061865496) (lf 10403045515)) (node (lf 279240771163602966) (lf 576514084792107088) (lf 100067235512366) (lf 279240771163602966)) (node (lf 35737416622097) (lf 132506990543024) (lf 16643981379) (lf 35737416622097)) (node (lf 35738222026781) (lf 974959) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 79174434898054) (lf 12470512450370236071954) (lf 10469810204) (lf 79174434898054)) (node (lf 53330676293661) (lf 4353927054535982596134) (lf 12214599734) (lf 53330676293661)) (node (lf 133602945163411) (lf 139104664576213) (lf 15435874390) (lf 133602945163411)) (node (lf 4362592287) (lf 3350935) (lf 4362592287) (lf 4362592287))) (node (node (lf 47830836371463) (lf 531473140380385302) (lf 704542) (lf 47830836371463)) (node (lf 56628540203047) (lf 4501501009324950700074) (lf 126456320278586) (lf 56628540203047)) (node (lf 1515577) (lf 4722911483303528562776) (lf 16107044965) (lf 1515577)) (node (lf 1597507) (lf 83572547584016) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1597587) (lf 14027399367) (lf 85772107743256) (lf 1597587)) (node (lf 10537361555) (lf 53332555767837) (lf 1335392) (lf 10537361555)) (node (lf 4058562945784431853606) (lf 7449927759) (lf 704579) (lf 4058562945784431853606)) (node (lf 4501284810151336165402) (lf 139104664395965) (lf 138555109113976) (lf 4501284810151336165402))) (node (node (lf 112710479126669) (lf 495439394686681102) (lf 10469228572) (lf 112710479126669)) (node (lf 18144022470681) (lf 63229100089443) (lf 13087653934) (lf 18144022470681)) (node (lf 106114751783057) (lf 67627817787443) (lf 704590) (lf 106114751783057)) (node (lf 68723839311901) (lf 8658067577) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013723795) (lf 7852433491) (lf 131951865233436) (lf 12013723795)) (node (lf 106113677893785) (lf 127558852591782) (lf 131953610063926) (lf 106113677893785)) (node (lf 4094074931) (lf 1135043461982748884) (lf 16643981398) (lf 4094074931)) (node (lf 4228309023) (lf 3326245) (lf 4228309023) (lf 4228309023))) (node (node (lf 83573018345606) (lf 53332287348761) (lf 15704342558) (lf 83573018345606)) (node (lf 819750800901554310) (lf 129207784521898) (lf 136351925076026) (lf 819750800901554310)) (node (lf 66524816023605) (lf 136905574121688) (lf 16912449637) (lf 66524816023605)) (node (lf 1630403) (lf 10939924496) (lf 1630403) (lf 1630403)))) (node (node (node (lf 10134610055) (lf 15638143177) (lf 102264782405656) (lf 10134610055)) (node (lf 12550627475) (lf 12839492372788570325020) (lf 15704809578) (lf 12550627475)) (node (lf 97318524510375) (lf 62129856716849) (lf 1876163) (lf 97318524510375)) (node (lf 102816351084699) (lf 139104597278908) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 43432789811215) (lf 62128917192783) (lf 100066027552796) (lf 43432789811215)) (node (lf 18144022437905) (lf 8929278099347788546210) (lf 131953073193006) (lf 18144022437905)) (node (lf 105564995960976) (lf 134156727894226) (lf 15435874382) (lf 105564995960976)) (node (lf 139101174472861) (lf 8658034801) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 86321931657363) (lf 14564368533) (lf 1335326) (lf 86321931657363)) (node (lf 1368227) (lf 108807456308923179341512744) (lf 105565599039546) (lf 1368227)) (node (lf 4353710855362368028694) (lf 8121147447) (lf 15704342624) (lf 4353710855362368028694)) (node (lf 4722659250934311682080) (lf 3293509) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 101715631349909) (lf 136903762026649) (lf 16912449566) (lf 101715631349909)) (node (lf 7046897705) (lf 132507057873101) (lf 12885540928) (lf 7046897705)) (node (lf 106115288719513) (lf 8389615731) (lf 133056342933606) (lf 106115288719513)) (node (lf 11953940565911115726914) (lf 105562780467216) (lf 11953940565911115726914) (lf 11953940565911115726914))))) (node (node (node (node (lf 1204359) (lf 1876173) (lf 15369109520) (lf 1204359)) (node (lf 7969822190145161560200) (lf 1810587) (lf 12886237248) (lf 7969822190145161560200)) (node (lf 129204361715851) (lf 7584211051) (lf 128655746220096) (lf 129204361715851)) (node (lf 136352328261784) (lf 8255266875) (lf 136355146301546) (lf 136352328261784))) (node (node (lf 109960827576454) (lf 15906513101) (lf 10201251864) (lf 109960827576454)) (node (lf 8117414157133615939732) (lf 139103053717661) (lf 16644333688) (lf 8117414157133615939732)) (node (lf 1450033) (lf 132507057856689) (lf 16107044931) (lf 1450033)) (node (lf 1548349) (lf 1007735) (lf 1548349) (lf 1548349))) (node (node (lf 43433863667727) (lf 132505178546321) (lf 10469621788) (lf 43433863667727)) (node (lf 35736342732825) (lf 2007269) (lf 12214362166) (lf 35736342732825)) (node (lf 92487031319405306755432466) (lf 68727597867123) (lf 16912449614) (lf 92487031319405306755432466)) (node (lf 4362592315) (lf 3227907) (lf 4362592315) (lf 4362592315))) (node (node (lf 47830836387863) (lf 65426915254295) (lf 548894) (lf 47830836387863)) (node (lf 1867938) (lf 1080992019110461640) (lf 12483035194) (lf 1867938)) (node (lf 101167352135830) (lf 7986798647) (lf 15436914790) (lf 101167352135830)) (node (lf 106115490054304) (lf 3211625) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1335435) (lf 56630687948871) (lf 133050571571216) (lf 1335435)) (node (lf 32437673615379) (lf 120960373571738) (lf 639011) (lf 32437673615379)) (node (lf 1433647) (lf 7449960551) (lf 138551351017536) (lf 1433647)) (node (lf 67623924883483) (lf 4722929499901061201980) (lf 138554572243056) (lf 67623924883483))) (node (node (lf 11476787339) (lf 61028197523471) (lf 131951596797976) (lf 11476787339)) (node (lf 279240771163602958) (lf 576514084792107040) (lf 102266258800686) (lf 279240771163602958)) (node (lf 62126769446959) (lf 132506722107568) (lf 16644595832) (lf 62126769446959)) (node (lf 68723839311931) (lf 974911) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 3422773267) (lf 16309199059) (lf 15369207836) (lf 3422773267)) (node (lf 53328528744465) (lf 4353927054535982366758) (lf 15369420854) (lf 53328528744465)) (node (lf 837769598262853778) (lf 139104933028053) (lf 15704342614) (lf 837769598262853778)) (node (lf 4228341807) (lf 3244315) (lf 4228341807) (lf 4228341807))) (node (node (lf 47832447049751) (lf 531472590289027094) (lf 786462) (lf 47832447049751)) (node (lf 100617059360903) (lf 130307900137643) (lf 128655343566906) (lf 100617059360903)) (node (lf 35737953558553) (lf 4722911483303528431672) (lf 16108003440) (lf 35737953558553)) (node (lf 581699) (lf 85771570872336) (lf 581699) (lf 581699)))) (node (node (node (lf 873787397950750854) (lf 14564270279) (lf 10200793112) (lf 873787397950750854)) (node (lf 102814874558603) (lf 68725987057741) (lf 1876003) (lf 102814874558603)) (node (lf 4058562945784431853582) (lf 7449927727) (lf 1597526) (lf 4058562945784431853582)) (node (lf 4501284809600976371738) (lf 139104127525053) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 112159850864778) (lf 1712209) (lf 10469269532) (lf 112159850864778)) (node (lf 18144022470673) (lf 133606435250403) (lf 11677646894) (lf 18144022470673)) (node (lf 132504104607919) (lf 4501537042520553046066) (lf 786510) (lf 132504104607919)) (node (lf 106115557187741) (lf 8658067569) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 14161207443) (lf 7852499029) (lf 133051376877596) (lf 14161207443)) (node (lf 106113677861009) (lf 127008761233574) (lf 133053121708086) (lf 106113677861009)) (node (lf 1499191) (lf 8121147507) (lf 16912449622) (lf 1499191)) (node (lf 4228243487) (lf 3309875) (lf 4228243487) (lf 4228243487))) (node (node (lf 1253401) (lf 66526426882073) (lf 16107044894) (lf 1253401)) (node (lf 1035923583015338118) (lf 1941613) (lf 138550948364346) (lf 1035923583015338118)) (node (lf 66524816023593) (lf 136905574121656) (lf 16913309820) (lf 66524816023593)) (node (lf 1663171) (lf 95667175669776) (lf 1663171) (lf 1663171)))) (node (node (node (lf 11208351879) (lf 1663051) (lf 105563317338136) (lf 11208351879)) (node (lf 12550627467) (lf 16980353237) (lf 16107044899) (lf 12550627467)) (node (lf 96768768688294) (lf 70926084186161) (lf 15435874371) (lf 96768768688294)) (node (lf 103366643826858) (lf 139104060407996) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43433863553039) (lf 53331750412305) (lf 102265050841116) (lf 43433863553039)) (node (lf 35736342749209) (lf 860261) (lf 136351119769646) (lf 35736342749209)) (node (lf 131953275027600) (lf 134156727894194) (lf 15704342606) (lf 131953275027600)) (node (lf 105565801365660) (lf 8658034785) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 117108525703317) (lf 16443482325) (lf 11677319198) (lf 117108525703317)) (node (lf 1400995) (lf 136905372803303) (lf 12482797626) (lf 1400995)) (node (lf 4353710854812276670486) (lf 7986896999) (lf 16107044960) (lf 4353710854812276670486)) (node (lf 4722659250934043246624) (lf 3342661) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 6789122479188201341064) (lf 136903761928345) (lf 11678277678) (lf 6789122479188201341064)) (node (lf 1400875) (lf 139104127639757) (lf 12885606464) (lf 1400875)) (node (lf 136902151184567) (lf 8389615723) (lf 136354877866086) (lf 136902151184567)) (node (lf 1679555) (lf 9664225296) (lf 1679555) (lf 1679555))))) (node (node (node (node (lf 1335431) (lf 1876181) (lf 126453501706256) (lf 1335431)) (node (lf 1269787) (lf 1728715) (lf 1597475) (lf 1269787)) (node (lf 129205167022219) (lf 7584211047) (lf 131954281152576) (lf 129205167022219)) (node (lf 1531963) (lf 68727732084797) (lf 138554169589866) (lf 1531963))) (node (node (lf 1812062219) (lf 14027432077) (lf 10201333784) (lf 1812062219)) (node (lf 8117414157133615939724) (lf 139103053652125) (lf 16912449571) (lf 8117414157133615939724)) (node (lf 35737416622125) (lf 132506990739664) (lf 16107724912) (lf 35737416622125)) (node (lf 35738222026805) (lf 1007727) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 96216999387275) (lf 114912656949392) (lf 10469687324) (lf 96216999387275)) (node (lf 53328528777241) (lf 1892455) (lf 12214452278) (lf 53328528777241)) (node (lf 102816619585683) (lf 139104933028083) (lf 786518) (lf 102816619585683)) (node (lf 4362592311) (lf 3293443) (lf 4362592311) (lf 4362592311))) (node (node (lf 47832447000599) (lf 531473140380483654) (lf 1597470) (lf 47832447000599)) (node (lf 1368103) (lf 1117024664621449416) (lf 12483076154) (lf 1368103)) (node (lf 101167352037526) (lf 7986667575) (lf 15704342629) (lf 101167352037526)) (node (lf 106115489988768) (lf 3252619) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 1597579) (lf 127007083520135) (lf 136349106503696) (lf 1597579)) (node (lf 32437673615371) (lf 1810525) (lf 1335374) (lf 32437673615371)) (node (lf 26941189316623) (lf 7449960527) (lf 639043) (lf 26941189316623)) (node (lf 4501284810151336230954) (lf 4722929499900524331068) (lf 136355683172466) (lf 4501284810151336230954))) (node (node (lf 11476885643) (lf 495439944778072134) (lf 136349643374616) (lf 11476885643)) (node (lf 279240771163570190) (lf 576514084792041504) (lf 105564793733166) (lf 279240771163570190)) (node (lf 62125695688721) (lf 1990771) (lf 16912449603) (lf 62125695688721)) (node (lf 35738221977629) (lf 909375) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 12013707411) (lf 16309182611) (lf 126454307012636) (lf 12013707411)) (node (lf 53330676293657) (lf 127558852821190) (lf 126456051843126) (lf 53330676293657)) (node (lf 1089971177395601554) (lf 1117027414004498644) (lf 16107044950) (lf 1089971177395601554)) (node (lf 4228341791) (lf 3195173) (lf 4228341791) (lf 4228341791))) (node (node (lf 100615582834835) (lf 1777753) (lf 1875998) (lf 100615582834835)) (node (lf 127005875364007) (lf 129758144512202) (lf 131953878499386) (lf 127005875364007)) (node (lf 66524816023607) (lf 4722911483302723125304) (lf 16242221170) (lf 66524816023607)) (node (lf 614467) (lf 9663922192) (lf 614467) (lf 614467)))) (node (node (node (lf 4764852231) (lf 15638012103) (lf 10939990040) (lf 4764852231)) (node (lf 10537361547) (lf 53332555702301) (lf 15436374118) (lf 10537361547)) (node (lf 4058562945784431820814) (lf 7449731119) (lf 786499) (lf 4058562945784431820814)) (node (lf 103916399648939) (lf 139104597410012) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1171471) (lf 53331750412365) (lf 10940022812) (lf 1171471)) (node (lf 35736342749213) (lf 8634112179769926238370) (lf 11677728814) (lf 35736342749213)) (node (lf 132503030849681) (lf 134706483585203) (lf 827470) (lf 132503030849681)) (node (lf 139101174472891) (lf 8658067553) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013756563) (lf 16443416787) (lf 136349911810076) (lf 12013756563)) (node (lf 105563922071696) (lf 1908841) (lf 136351656640566) (lf 105563922071696)) (node (lf 4353710855362368127014) (lf 8121147495) (lf 1876064) (lf 4353710855362368127014)) (node (lf 1581121) (lf 3211577) (lf 1581121) (lf 1581121))) (node (node (lf 101715631349911) (lf 66526963769417) (lf 16241279006) (lf 101715631349911)) (node (lf 1035927981061849222) (lf 68727060930667) (lf 12885450816) (lf 1035927981061849222)) (node (lf 66524816023577) (lf 136905573990584) (lf 128658296356966) (lf 66524816023577)) (node (lf 1728707) (lf 100065222246416) (lf 1728707) (lf 1728707)))) (node (node (node (lf 11208417415) (lf 15772262603) (lf 10201096216) (lf 11208417415)) (node (lf 51131384569883) (lf 16980353229) (lf 16107462768) (lf 51131384569883)) (node (lf 96768768688270) (lf 4722875450107926020144) (lf 15436636262) (lf 96768768688270)) (node (lf 103366643826842) (lf 1056891) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 25840603750411) (lf 62127843434513) (lf 105563585773596) (lf 25840603750411)) (node (lf 53328528793625) (lf 1876195) (lf 138550143057966) (lf 53328528793625)) (node (lf 131954281685136) (lf 134156727763122) (lf 16107044942) (lf 131954281685136)) (node (lf 138551351550138) (lf 8658034753) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 116558702747794) (lf 16443416725) (lf 12214255646) (lf 116558702747794)) (node (lf 1466531) (lf 132506789404873) (lf 13087752250) (lf 1466531)) (node (lf 101717107957927) (lf 7986896983) (lf 16241279072) (lf 101717107957927)) (node (lf 106115557171377) (lf 3342675) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 7969822190145161576596) (lf 119311240331416) (lf 12215148598) (lf 7969822190145161576596)) (node (lf 58827831894059) (lf 139104396091597) (lf 12885688384) (lf 58827831894059)) (node (lf 136901614297241) (lf 8389615675) (lf 138553901154406) (lf 136901614297241)) (node (lf 1745091) (lf 13087408144) (lf 1745091) (lf 1745091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c60978131095d 0x4c41fa812d07f5 0x8ec184822e8263 0xc1c184853a8b2b) (w 0x166615a82ce8b2f 0x2ba2cdc0c30561 0xc1c1d8459d8396 0x71c0b781568b3f)) (q (w 0x7d40fc82ee8b43 0x169608181228b47 0x169e03880ed02cd 0x16a612080cd0561) (w 0x118a0e6c1cd095d 0x152a2d5c4c303a6 0x154a2d6c35706b2 0x16b62d6857d06c6))) (q (q (w 0x16be1ac836709ad 0x16bc2a9835b0991 0xd5c1ad84ce8b63 0x135c1b2857c8b67) (w 0x3fc08a45b38b66 0x7240e284ac8b6b 0x16de13882b0895b 0x74c05f8063015d)) (q (w 0x16ee17c83268b73 0xb742dec0ef05a1 0x17060e581da8b7f 0x522e1c1c503b5) (w 0x158a2e2c093012e 0x120c2e245c78772 0x522e2c09909be 0x522e4c4a90a62)))) (q (q (q (w 0x52242c4f9090a 0x52249c4930a32 0xe5a241c4df0906 0x136226fc2c3058a) (w 0xa7c10445cb86ce 0x132413884d68b9b 0xfa41e745cf8996 0x15821ebc0e307ae)) (q (w 0x3922e8c54706b2 0x39223fc4cd08fe 0x6dc254c5750952 0x17561bd838c8ba7) (w 0x12462a4849101c9 0x175e06e80df0339 0x176616182c50731 0x12a42ebc5d701ca))) (q (q (w 0x11ac1ac84788bb7 0x11d418484688bbb 0x38c1e583d28bbf 0xf4e0e3845e8797) (w 0x3922f0c34706ed 0x178e06d8377058a 0x179615f82c50679 0x179e0cf802f0339)) (q (w 0x78a2f4c1030239 0xd1c19e45eb826a 0x15fc16e858c8bdb 0x12fc09a858c8bdf) (w 0x17c61a38372897f 0x17ce1db83b30ac1 0x17d623683bd08f1 0x17de1dd83c10ac1))))) (q (q (q (q (w 0x17e627f83bd0a15 0x17e41e183bf0ac1 0x132c1de84d68bf3 0x17f6057846e8bf7) (w 0x17fe2b883590a91 0x11a2300c0ef0245 0x1162301c4710626 0xec2302c1ad0356)) (q (w 0x6ac278460786f6 0xc5c27d460988aa 0x72422e460b895e 0x754257460d88c6) (w 0x5e2306c60d0396 0x12cc00a417987ae 0xc4c2a543d788fa 0x123c00a44b38a66))) (q (q (w 0xef42be448f8a22 0xb1419d460f8ab2 0x75408b4611857e 0x3d606d80f48c27) (w 0x18561b1835d0aa1 0x13ac238808b089d 0x15741de858a8c2f 0xb141ba45f78bee)) (q (w 0x51c0b246198582 0x9c425e461b80de 0xd141b644b5896a 0x18760d981d8897b) (w 0x64230fc27506d9 0x9e41b641918286 0xc0616183008c43 0x11e208cc0ff0231)))) (q (q (q (w 0x1882311c47b068a 0xbdc1c7462582e2 0x189e0b8815a871f 0x762314c12503b5) (w 0x39c0ad462b834a 0x18be09281dc8c5b 0x18c60b6816f085d 0xae2319c17106d9)) (q (w 0x77215cc0e1057e 0xbe4178463582de 0x55e0a181568c6f 0x118a31cc2f9072d) (w 0xa742e6463b82de 0x18f607581168b9b 0x151231fc06302b1 0x18ac0cf4641868a))) (q (q (w 0x12ec095840a8c87 0x1916086812d0977 0x44a25dc1310975 0x5c4285411381fe) (w 0xbde17b831e8c8f 0x105e21084170029 0x5a20c1c18303c9 0xb6419044218292)) (q (w 0x19260a481a28643 0x70a325c347072d 0xafc15b464d8726 0xedc1e1850c856f) (w 0x194612082b08c9f 0xab2329c1ab0b85 0xfda32ac39f04e6 0x189232bc4ab0072)))))) (q (q (q (q (q (w 0x194055462586b6 0x196e0a483408cb3 0x196232ec3550761 0xee430e465f8116) (w 0xd3e19b834e8c3b 0xcb2330c3bf03b1 0x34c0f2466385ba 0x199e01d80ac8ccb)) (q (w 0x19a60e7808b0155 0x19ae16c827906dd 0xbba336c3170761 0x52419e42fd85fa) (w 0x19c611082f28cdf 0x2ba339c06704d5 0x11f407246758076 0x1b4055447d8972))) (q (q (w 0x41c324467783a6 0x19ee11c82b08cf3 0x9aa33ec23d0561 0xa64156467f841a) (w 0x1a0e18983b08d03 0x7ea342c1b50cc9 0xdfc1d843dd87ba 0x19960dd86648d0f)) (q (w 0xb42255c1d30955 0x74c31f46898042 0x1a2e11a82ae8c7f 0x18ca346c0b10559) (w 0x8ec18f468f84ea 0x59400f80f48d23 0x194135469382c6 0x1a5e10682668d2b)))) (q (q (q (w 0xb3c16880210421 0x1a6e16e83728d33 0xde234ec5cd0c95 0xf6c0fd469f85ca) (w 0xf6e106859483f7 0x117214ec29d072d 0x21c0d1445d8956 0x59400f81628957)) (q (w 0xae60fc82b88d43 0xada027c04f00bd 0x37c0a8405f81c2 0x3ce06d80f282a3) (w 0xaea15bc2c506a1 0x7cc10842bb81c2 0x53e06f814e8423 0x42a084c0dd0211))) (q (q (w 0x36c07b410b81ba 0x53606f814c81ef 0xb9a1a8c2c506a5 0xb0c18142e78582) (w 0xd4e0eb84ba8607 0xb6a1a7c2c5069d 0xf0c2cd42bd857a 0x51606c814485b7)) (q (w 0x11fa125c1f10495 0xef431244bb82f6 0x16a61e085a88b37 0x19422edc5d30bb5) (w 0x74c0ac46258782 0x197e0e7865e8ca3 0x181a351c3c30559 0xef433546a58772))))) (q (q (q (q (w 0x19ce13986728cd7 0x2003c00701c9 0xf2400043c7878e 0x61e280008793) (w 0x38a1e2c3cf01c5 0xfa41e240e387a2 0x61f38000878b 0xf1a1e7c3e307c1)) (q (w 0xf8c0fd43c787c6 0xf261ec83c883f7 0x5206dc0db0029 0x37400a40e181c2) (w 0x37e06f801481bb 0x521e8c4890029 0x125c00a43d988b6 0xf8e251801487c3))) (q (q (w 0x521f3c49f0029 0x129400a43e9886e 0x116e24d8014886f 0x39200ac3f30029) (w 0x44072400d801a 0x39624580e48023 0xaea02fc1f900bd 0x95c1a742bb857e)) (q (w 0x3860fc80e0869f 0x3920f5c1eb07a1 0x119c1ec40e58a36 0xf6628f83e087a3) (w 0xf9a1f0c52907c5 0x110c1f443e38a4e 0xfa6296843687cf 0x521f9c52308b5)))) (q (q (q (w 0xd6c2d0401587fe 0x10de0db85d687ff 0x199a221c0b30cbd 0xd5c335445b8182) (w 0x122e1b386728913 0xec224bc21f05dd 0x1c06f449b861a 0xbc085449f801a)) (q (w 0x128e0d685c2805f 0xd021eac3c707a9 0x194212bc33d04ae 0xc3c1d844a580da) (w 0x149e1ac83b08a3f 0x762180c301064d 0x1a41e4452982ee 0x1a6a2d0c0af00d6))) (q (q (w 0x3c40b343498692 0x1946317832a8baf 0x196232fc35b0761 0x2f432c466b8166) (w 0xb74314832c8ce7 0x1a9e03680ae8d37 0x1982354c37d0761 0xd841d846ab834a)) (q (w 0x9d403282688d5b 0x1ac618483b08d5f 0x12f2359c01d01b5 0xe041d844bd86aa) (w 0x1ade1c183b08d6b 0x2ba35cc13d03d1 0x18405546bb80ca 0x1afe0a0819e8d7b))))))) (q (q (q (q (q (q (w 0x1a8a360c12503cd 0x3ec15e46c38196 0xa94153820881f7 0xa9e16f82ce854b) (w 0x84e10b8213064d 0x86619582190651 0x3ee1b580fb06d9 0x76215ec2fb092d)) (q (w 0x83c16a42fb8186 0x85c168420f81e2 0x8ec158421785aa 0x1b160b581d8892f) (w 0x68a363c099033d 0x2540d046c9829e 0xbe017819e8d97 0x58a366c061015d))) (q (q (w 0x4e40f446cf8292 0x1a2e345869a8da3 0x3ca34dc23b055d 0xbfc1cb40218042) (w 0xb4401082ce8da7 0x5460a881688043 0x2b236ac26f06ed 0x9bc16d46d7810e)) (q (w 0xb3c10a86988db3 0x9f413d8208842b 0x1b6e0c081e884f7 0xbf236ec18106f1) (w 0x15c0a7421f843e 0xd020a7c19d0342 0x6b4345424f849e 0x175e03885d685fb)))) (q (q (q (w 0x3d228fc37d0a3d 0xd3410446df85ba 0xde40bf8020869b 0x126e1c0849a8dc3) (w 0x22605680890b41 0x6722d0c3450ba9 0xb7437045d5836e 0x1b8e12c82b68dc3)) (q (w 0x15406d46e586ea 0xa643514055803e 0x1b9e0bb84d68d47 0xbda374c1030345) (w 0x9cc15842f7860a 0x1bb61bf84c08dd7 0x47a1c7c37d071d 0x4b40ed46ef8c52))) (q (q (w 0x49c09480e28de3 0x1bd633e84c68de7 0x47237bc0990341 0xc4c26346f9826a) (w 0x4dc08f46fb899e 0x1bfe09584a28dfb 0xec2380c1370241 0x1c160e587038786)) (q (w 0x15e0d080570339 0xdec27281490abd 0x324219470786fe 0xbae07f82ea8e13) (w 0xb52385c0e7022d 0x14c06f462d8c5a 0x1c360a6834080a7 0x48a387c0ef02cd))))) (q (q (q (q (w 0xbca388c0dd01b6 0x4b42e147138212 0x1c5e09783f88e2b 0x63a38cc6190ae1) (w 0xdc41cb471b81fe 0xe5e0d9866086e3 0x189a38ec2dd05a1 0xacc19a462780ce)) (q (w 0xbc411182f28e3f 0xf402283ee8447 0x11a401c84008e43 0x74422f47218e42) (w 0x114057472383aa 0x125e1e084968e4b 0x1c9e036836704d1 0x1384234808b0889))) (q (q (w 0x11d404584528e53 0xb0c24f472b89de 0x1640fb828705de 0x11b2396c33d0676) (w 0x11d4238846907b6 0xc0c178472f88d6 0x11423142238446 0x1c1f0430389f6)) (q (w 0x1cce2b7800d0e63 0x13a400680070905 0x37406d811c8e6b 0x1cde072800d000e) (w 0x1a39cc46f0019 0x1ce41e8473b88de 0x11fc0e987398e76 0x1cec23780108e77)))) (q (q (q (w 0x1aca39dc47f03a6 0xae08f811d0056 0x1cd2359c17b0e75 0x1c8c22e47358022) (w 0x1c8e07280dc88bb 0x1cda015c0570055 0xac0d040578022 0x16ac0e583d28057)) (q (w 0x11bc008873887a7 0x3400884848b57 0x5a239bc501000e 0xd4239cc0ed00e2) (w 0x1cda12bc33d04ae 0x1acc1a8c5ab0396 0x1cf611e82ae8d67 0x8420e6c1cd09b5))) (q (q (w 0x83427e473f842e 0x8f42db47418a06 0x8f4120853e8e87 0x73625681cc8e8b) (w 0x1502256c2790b51 0xe8c1b645a98c82 0xd1c1cc43a3875a 0x1d1e08182f28c83)) (q (w 0x1d2628681c709b1 0x1d2e1fb81c707f5 0x4823a6c1c30341 0x58c029801b003e) (w 0x17341ce474f82ce 0xddc10d82e48ea3 0x80434f42e586ea 0x96617282b704b2)))))) (q (q (q (q (q (w 0x78a172c1b90ded 0xef42db469f836e 0x1d4e1e181dc8def 0xe623aac2dd0651) (w 0x914104475785f2 0x158c1de85928eb3 0x171c27f45f38be6 0x5f40b145c78c9e)) (q (w 0x12d625a84b68c9f 0x1c6225bc17d06f1 0x109a3adc55704e2 0x15823aec27104ea) (w 0x1d763ae842f04e6 0x1d7e2a382790849 0x154a166c20d0599 0x4723aec75d0ebe))) (q (q (w 0xdca016c121005a 0x81e10382c104fe 0xec213fc203058a 0xf0418f82ab0712) (w 0x10ea155c30b0476 0xc441d843898116 0x16d618885b48ebf 0x15215dc1f90575)) (q (w 0xd2c14e405583ee 0x128e1dc84a2853b 0x127a3b0c3b505ed 0xecc2d0449f8022) (w 0x1a6e1e0869a8b43 0x2aa175c38505d5 0xecc25e47638752 0x1a561398694897b)))) (q (q (q (w 0x1a3a351c0cb0d45 0xecc32e468f86ce 0x1ac61e086b08cbb 0x14a21c6c3b90719) (w 0x72408a4529877a 0x1d960e286868393 0xac21c7c3c1071d 0xefc3284767877a)) (q (w 0x18b61ad862c8ca3 0x127a0e2c1c505f9 0x74c35342fd81ca 0xbae18882ea893f) (w 0x19721dcc3b90dfd 0xd64357465d86f6 0x14a606785288d4f 0x71224dc35d0935))) (q (q (w 0xf0c34541c58786 0x1abe1af86b48d17 0x54237fc4e90e69 0x1a24108415181da) (w 0x91a108c599056a 0x15c23e4225844a 0x1a2619682c10b33 0x1cd62a2823d0821)) (q (w 0x1da61f6823d0889 0x1dae01b80e70241 0x9aa165c2d70595 0xb0c19443ad875a) (w 0x8342bf476d8582 0x39406d476f8a8a 0xb641664771801a 0xb4410b82e6859b))))) (q (q (q (q (w 0xbbc0188108842f 0x8fc29a410985e2 0x73c2d5423f8806 0x340088710839f) (w 0x1c4607282e7800e 0x1c006801107d1 0xb523bac5710ee7 0x9e41d1473f8e7e)) (q (w 0x4d43b680568747 0x1de600984828eef 0x11f225bc6e5096d 0x1ddc3bdc5ab03aa) (w 0x1dfe0ea85aa8efb 0x15d23c0c27108d9 0x1e0e2b8856f068a 0xfa42e483450e65))) (q (q (w 0x1e0c003800d0022 0x3400880e08f07 0x36a3c2c2bf000e 0xa6434d47878022) (w 0x1e2e04e81a28f13 0x1e3630d85a707a1 0x48a3c7c2fd0345 0x5240ce40498092)) (q (w 0x1b3c00f81648f23 0xbf40b247938292 0xf423cbc01f0f2b 0x2023ccc009001e) (w 0x52415b408180e2 0x1e6e0768122856f 0x68a3cec6810865 0x4bc1f7405180a2)))) (q (q (q (w 0x1e7e17e8162825f 0x58a25ec2750979 0xbf40cf47a181de 0x1e9618b84688f47) (w 0xab23d3c20d08d1 0xdec19a47a984e2 0x340088416866b 0x105e21480070852)) (q (w 0x44006800707e5 0x1c06e47ab8ad2 0x1e1412b47ad8022 0x34003848e8f5f) (w 0x91a3d8c5390022 0xca6194832d05fe 0x78c1cc832506e9 0x1ed615982ea8f67))) (q (q (w 0x823dbc16308fd 0x1c7c1ec47b985ba 0x5541b081430f72 0x39406d87850f6e) (w 0x1eac0ce84830702 0x1c39980dd0c6e 0xbf40728011001a 0xd0c16283470f0a)) (q (w 0x1c6a2f5c5eb0f66 0x1c6e0a18383039e 0x1c6c37cc6f908f9 0x1bfc0d286370f56) (w 0x17b439980dd036e 0x1c06d878505fa 0xda438c8011001a 0x36c3db85eb01ca)))))))) (q (q (q (q (q (q (q (w 0x3417e8011000e 0x17ae07283690e32 0x64238dc34706e9 0x90c10441918706) (w 0x1bfc17586888e3f 0xc8c19282f5036e 0xf8416e83d90566 0x17b40068011000e)) (q (w 0x1eac3c282c305fa 0xbac23e432385f2 0xc8c0ce86ff00ae 0xc9416e83d90566) (w 0x1eac07280dd05ea 0x4400383e105f2 0xb0c17e85ed001a 0x36c37c42eb8f0a))) (q (q (w 0x394006800701ba 0x1bfa191c2c30022 0x841ec87b50baa 0x3741758323021a) (w 0x1c3d585ed07c2 0x39400682fd0022 0xb0c17a82f90f0a 0x55a175c5eb02fa)) (q (w 0x55e0e8836501d6 0x17b439985d50dfe 0x5ac06f80dd07b2 0x3943c2817d08fe) (w 0x55c39941d18bd6 0x61c191c14d0bda 0x1e140be847f02d6 0x6dc1cc46f98bd6)))) (q (q (q (w 0x159437c84e90733 0xbac0e88007058a 0xe6419186fe83a3 0x74400682c50aca) (w 0x5f423f82eb02d6 0x81a0e8c5eb0f0a 0x4416281810406 0x4343dc85eb03a2)) (q (w 0x7462f5878502fa 0x744103c77708f9 0xe0c1c084ec83a3 0xc8e1b2857a85d7) (w 0x18e03680630849 0x10960a1836102b1 0x3400880070925 0xf9c06480148bd7))) (q (q (w 0x3260068011000e 0x106c230806509c5 0x106403284c88df3 0x2fc201406380c6) (w 0x3400a40bb8176 0x17ae2ab85ea8f67 0x34008800707b1 0x4439947b78aca)) (q (w 0x135c075857c8f77 0x1efe02282328f7b 0x189a3e0c06d02b5 0x2dc0ec47c381d6) (w 0x1f1e18b85348f8b 0x184e18b80450c25 0x151a3e4c06d0e49 0x16aa3e5c46d00da))))) (q (q (q (q (w 0xd9c2a847cd8396 0xb041b947cf86c2 0x4c42834373858a 0xc4429e41318c8a) (w 0x4cc0f34645862e 0x1f4e0a4833e8fa3 0x1f5610683130461 0xf723ebc10305c9)) (q (w 0x19ea148c2950522 0xc141d8427784ee 0x19ee0778216852b 0x1fa14ac37d0529) (w 0xf24148407f80e2 0x1f66354854c8523 0xdd21c7c299071d 0xdfc382437585ba))) (q (q (w 0x9ec1a482088fb7 0xd263318243048a 0xab23eec3c303b5 0x8642e646d58daa) (w 0x7600e80f68fbf 0x64207bc18b0761 0xd1c1cd4191839e 0xc7e184831e8fc3)) (q (w 0x128a3f1c3830aa1 0x1d842a647e5825a 0x1d7e0e7875e8fcf 0x86438fc29d0e3d) (w 0xf1a3f4c2f90656 0x532021c043007e 0xbe4195405980b2 0xf1e031846a829b)))) (q (q (q (w 0x1cfa381c37f0e05 0x73c38147eb856a 0xf0c0d687148e07 0x90e12187588e2b) (w 0x5923a7c02d0e9d 0x18541d847598d7a 0x1fbe1aa85508fdb 0x1c6c3f0821b0549)) (q (w 0x6942e0421b8bc2 0xb8413e8378854b 0x52c12742e182fe 0x1fc601e81c8849f) (w 0x1fce22a834508b1 0xdf418781c70761 0x142c2c9854309ae 0x5bc0ec47f58b0a))) (q (q (w 0x143426c87490fef 0x9c439e85428e93 0xd7c2c747f9855a 0xf540a247fb86b2) (w 0xf5601d849e828b 0x5bc321814107fd 0x13ea1ffc12101ce 0x1bd41ff87fd8cfa)) (q (w 0x40c2d787f507a6 0x2c41ffc099023e 0x9c43ad87728feb 0x1dce06b85c70fea) (w 0x8f4263849f08d1 0x1fd601b85c70562 0x135c3ffc49f08f1 0x9c43ff85ce9003)))))) (q (q (q (q (q (w 0x2c43b980370fea 0x200e09586348fff 0x2016401849f08c5 0x118a403c5c70de9) (w 0x201640280391006 0x201e1e985c7100e 0x201c23c80391001 0x202601c849e900f)) (q (w 0x201c13885cf08f2 0x1ffe05887ff08fa 0xf4c37a86350ff9 0xec2a146f5824a) (w 0x1bd423c88010ffb 0x11e43fe849e8deb 0x1ffc37a82710b9e 0x1d3a3ffc5c70162))) (q (q (w 0x1e3a3a7c00901da 0x1b2a04ac101012a 0x8f43d846cb8202 0xa94365478f8562) (w 0x1b2e3668166854b 0x1e3a405c23d0ecd 0x2541f4478f8b8e 0xe2c2e0480d8e9e)) (q (w 0xabc11882610762 0xe42a1823d062e 0x1d6c406847d0256 0x1d6e3e6827108f2) (w 0x186c2d382a507d1 0x11e43ad813b024a 0x1e3c138850b0b26 0x2c406b87ff0c36)))) (q (q (q (w 0x1dac3e0475b8b8e 0x1aac0cf476b893e 0x56404381410d57 0x5bc1f7806d0cee) (w 0xfec05883f70e96 0x25400a474b86b2 0x1eca04ac4050e9e 0x1c8420286cb0f2e)) (q (w 0x2561f7809507ea 0x186c2d382a50029 0x1f3404a813b024a 0xfec05883ef01ae) (w 0x1d6c207874b0c36 0x1fd41ff40958b8e 0x1bd4403847d054b 0x39c3e043f58b8e))) (q (q (w 0x18ba1ffc16b0242 0xffc25a462f82d6 0x127c01b862f0072 0xfd413885cf08f2) (w 0xe62d786b30b8e 0x201437a82a5095d 0xe428584c304e2 0x1acc2e380b101ae)) (q (w 0x1d2c2074039812a 0x1aaa01cc039054b 0x1e0c1b643f582be 0x2640b583f50842) (w 0xfd606b85c70162 0x1c00680db02d1 0x5a617e80e50022 0x1dd41ac827107e9))))) (q (q (q (q (w 0xe403b86b30e6e 0x1a8c21d4039812a 0xfd6138816f012b 0x114a1cbc3970875) (w 0x1a8c2d28451052a 0x1f0401b813701ce 0x9c41cb849f0ed6 0x171c1fa86810866)) (q (w 0xa5613883d30b5e 0x1d220e1c1c3033d 0x2ac043819f034a 0x5bc03681590282) (w 0x171c14a84d908f6 0x161214ac3d30b5e 0x47c08185430a3e 0x16bc314849f006e))) (q (q (w 0x11e42c981b309ae 0xf4c068829508ae 0xe5e05885c70072 0x142c21f82710d01) (w 0x9c404a43f58a1a 0x41e68090812b 0x10d4074803f009a 0x56405780ab0882)) (q (w 0x5bc03686810f82 0x1e74000c271012a 0x1142ce403f84e2 0x136423d806d0a8a) (w 0x2461e98187007e 0x127c04ac0450a85 0x11f404884d708f2 0x2c42d783f5072e)))) (q (q (q (w 0x3a601c80d10b8e 0xe5e08082fd0f15 0x186c351844d07ce 0xe5c2e443cd8b4e) (w 0x186c13883cd0aea 0x11c37743978b4e 0x115c1f481b30202 0x171c2d383970b26)) (q (w 0x5921cbc7cd0c36 0x181c22a43cd8d9a 0x11418b83cd0292 0x10cc23e85c7088a) (w 0x1a8c1ac87cd072e 0xc4435743ff84e2 0x12d6083874c895f 0xf7228fc5c70559))) (q (q (w 0x151402282770112 0x171c28f8293052e 0x9c43e6839708fa 0x116425385730a5e) (w 0x1aa2044c3ff08f6 0x36c33c85850622 0x14b423e86cf0f26 0xc5435243118b26)) (q (w 0x1c40b380f10afa 0x12d4257858487ff 0xc442c783ff07d2 0xe5c23e861b0b8e) (w 0x34404485930f9a 0x2541e643118162 0x11f418887fb0292 0x22423c87cd072e))))))) (q (q (q (q (q (q (w 0x1d6204ac0b101a2 0x1af2188c0870292 0x21c23c87cd0162 0xbcc24d8584872f) (w 0x3c4145857d0572 0x66c04e858f07d2 0xc441cb816502ce 0x1f340448479012a)) (q (w 0x186c06885c70162 0x171c05880e907ea 0x3a601c80d1012b 0x10ec21c862f0ed5) (w 0x10cc1ac8187007e 0xc460b582710d02 0x70c0a487f306d9 0x8e414843978d02))) (q (q (w 0xab415884450082 0x2ac056806b00d2 0x10cc1888397010e 0x1a04220844b086a) (w 0xd64359816b0b8e 0x1062e383f504e2 0x56404381410385 0xd640b5806d0156)) (q (w 0x1ac0b484d880d7 0x1acc020857508f6 0x164c30e84568083 0x1ae03b80410a16) (w 0x344074816b0d66 0xe62f580b10072 0x76c09281110b31 0x18641d8847f093e)))) (q (q (q (w 0xfdc11e84c681d3 0x7b40f8826c8223 0x43c090847c8473 0x43e092803701ce) (w 0x13606c804d0289 0x11f432b812b0391 0x3f41fb84d10206 0x11f408187aa81b3)) (q (w 0xdf406c849f0e42 0x67c0d280e9074e 0xbf206cc7cd0346 0x4ac2e040e98c32) (w 0x36607480d881fb 0x40c204803b0a79 0xaba090c72108fa 0x3620a2c49f0222))) (q (q (w 0x171c01c80b101a2 0x9bc08882b081b3 0x16ac04c80d88393 0xbf4102803481b3) (w 0x18ac0d080a90052 0x1f3405880990c86 0x171c06c816b00f6 0x994057402981a2)) (q (w 0x131c01d80358562 0x1ee1b383f70222 0xa4054c36708be 0x1f3406885c70162) (w 0x366404847c8053 0x1512088c26f0e4d 0x1044058826d87aa 0xa426c847b01a2))))) (q (q (q (q (w 0x15ec2eb83e08053 0x3a2148c36306be 0x21c3ac831182fe 0xe5e0bf87cd0162) (w 0x594038800d0e45 0x18641cb83110346 0xa401c817f0c36 0xd7c26a40298b56)) (q (w 0x19dc23f439786ce 0x10ea1ffc0b1010e 0xffc2d544358c3a 0x10e608083e687ff) (w 0x70a220c72508f9 0xbf40e1444b81d2 0x12608180488937 0xe401483ff0895))) (q (q (w 0xcdc19c872c8897 0xce61b384a4866f 0x70c21a84af8282 0x2c40e5844b02d6) (w 0x14fa1ffc3ff0052 0xc54185853b0d16 0x177c3458602886b 0x71c21981b30762)) (q (w 0x71e05885c706ce 0x16aa21ac3170869 0xa6421943ff87fe 0x147e022849e8897) (w 0x9621ffc3ff0951 0x96630c80ef0dfa 0xa44296c66d08f9 0x11141f387930b4e)))) (q (q (q (w 0x10d423e45998c36 0x66c14882590762 0xdc0b281670292 0x186c05580ad00c2) (w 0x6cc14c808702fe 0x1f340bf809d0b32 0xc5c14883b08337 0x1e341e8847d0f26)) (q (w 0x1f340cd8469013a 0x186c2e380b101ae 0x169c21c419b82fe 0x5240e142918c36) (w 0x15ec34585888873 0x37c01180808b33 0xddc15b81ff04be 0x14b2011c17f0c36))) (q (q (w 0x111422a829106be 0x171c0d281b30342 0xc3c25a84508103 0x48a0d0c44507ce) (w 0x966023810104b2 0xc4c03c870f07b1 0x169c12c848f0046 0x186c058843508fa)) (q (w 0x1a6c2cc402382fe 0xec41b1835f0a82 0x11f2011c0b10046 0x186c18b81a10b4e) (w 0x11541af83b1088a 0x20406b80230532 0x70c21c817f0b8e 0x1cc2011c7cd0336)))))) (q (q (q (q (q (w 0x5fc30d86190292 0x1c405583d08103 0x274040816500c2 0x5fc30d80b1010e) (w 0x126c011837b0752 0x1722011c17f0c32 0x186c30c809d000e 0x186424d802302fe)) (q (w 0xe401483ff02fe 0x131a011c5eb0e6e 0x1c841d88317093e 0x3a2014c47d00f6) (w 0x9b420840398302 0x173c156408189b2 0xab4138840e8337 0xc1429f41a18ff2))) (q (q (w 0x1da42db4259861e 0x1cd42db425f88ae 0x68412f82990b26 0x34c136c0b104bf) (w 0xa4601c85f301aa 0x21c0cf81e100ad 0xda438c80b10cee 0xb7426941e18302)) (q (w 0xec41898309099e 0x7840e484c70dba 0xa403d80d50162 0xa614880d50162) (w 0x15a0e4c8090821 0x13640e4847d097e 0x2c401483b70782 0x6041b4871901aa)))) (q (q (q (w 0x17cc13640298b56 0xa606a80d30052 0x1d14200823b0815 0x78638c82fc8393) (w 0x1a220a2c7210289 0xabc11a81c9026a 0x19dc09084aa8523 0xa4423e4121893e)) (q (w 0x10ea0a2c39f028a 0x2041be82990242 0x34c0588039028a 0x11a201cc02901aa) (w 0x11ec22583ef0e7a 0x35406980b10072 0x9b201cc029073e 0x34c0148039073e))) (q (q (w 0x3a2014c73b01aa 0x1c43b8403982f6 0x186c01c816502c6 0x8c014817b0c32) (w 0xc5c18a853a8103 0x1a6418985648243 0x80c160851b0a72 0x17cc12f4145857e)) (q (w 0x34c058808104db 0x8e2f5802301aa 0x150a040c7a90a15 0xdc3b986f504e2) (w 0x171c011828f0e7a 0x5bc40042918162 0x16bc0588291094a 0x2c439e84fb01b2))))) (q (q (q (q (w 0x66c2e38023051e 0x5042e3828f0162 0x56206cc0e90046 0x13642c9806d02de) (w 0xa920cdc5af0a1a 0x1dd206cc0e901b2 0x36406883f5052a 0xa4605885c701d2)) (q (w 0x11f401f87250a85 0xfd40c3806d0522 0x66c2d780d901a2 0x171c0a083d301d2) (w 0xa5423e403f8162 0xfd41e981870002 0x135a000c5af0b8e 0x3a40cd8001007e))) (q (q (w 0x50405880d901a2 0x67a01fc5ab07a6 0x1a32050c0a30142 0x171c1bb826f051e) (w 0x284142819f0c9a 0x1c12051c023007e 0x11f40818585061e 0x163c036837b0e4a)) (q (w 0xf4c00084d70a86 0x62d785c707ea 0x164c14a809108f9 0x28c1fa85af0002) (w 0x68c06b85c70162 0xa140cf864d067e 0x8c01f80a10502 0x71c311838c8003)))) (q (q (q (w 0x11ec231845f06f6 0x193419f800108ee 0xa04142819f034a 0x8c147803f0142) (w 0xfe1be84d88003 0x40b584af08fd 0x28414281c28003 0x16ac01180010123)) (q (w 0x28612e82b68003 0xa3c058817f0da9 0x8c00080a10b8e 0x171c14781a08003) (w 0x4058802301a2 0x28404a80d68143 0x5ac03540958002 0x405080b1012a))) (q (q (w 0x1ac3e6808080d7 0x8c14780b10002 0x601180910b8e 0x354058803904d9) (w 0x8e000802901a6 0x58c03c85e304d9 0xa40bd802302ca 0x2c400080d301aa)) (q (w 0x127c26540018bd6 0xd9c1b184ce8047 0x1ae24b84d28073 0x20618b830b0a7d) (w 0x24631886e70831 0x25631886470839 0x19e03180670829 0x11f4050c6450761))))))))) (q (q (q (q (q (q (q (q (w 0x36603287248147 0x66e072800d0f59 0x18f20d0c7850bd9 0x200c1f741c7862a) (w 0x9c4312426d88f2 0x18d408780ae8523 0xa56308856e821f 0xa9619d81f904f5)) (q (w 0xade29e83810a81 0x1eea017c02f0339 0x1f2423f433f8ade 0xbc21fac7b1071b) (w 0xfd21ffc7850336 0x130a1fac47d0162 0x4b4348440b893e 0xfd61fa85aa8833))) (q (q (w 0x191418582f90a7d 0x7241574439862e 0x129609587f08937 0x1cda255c2350299) (w 0x42a25fc5eb0786 0xd3c146803105da 0x2641cd819f073a 0xc617282a30372)) (q (w 0x1b40b7810f02b5 0x16bc23484c70a86 0x56e11a82da821f 0xba03cc0790f29) (w 0xbf41e642e585fa 0x36c0b142ed808a 0xe6e003800d069f 0x186c30c82fd01ca)))) (q (q (q (w 0x1e8a28dc3f502fe 0xe041f9452d8bb2 0xf8c1f083b105f2 0xfa420c865b06b2) (w 0x1e54038848f01c2 0x2741ce82f50872 0x176430d82850512 0x41c15b83b0850b)) (q (w 0x14b2083c7fb091e 0x123a142c47d050a 0x1a8403083d10e4a 0x66604e819902ca) (w 0xf3215bc3170f61 0xfa62d583cd808a 0xfce05881490f62 0xbc41d883810ad1))) (q (q (w 0x5a43c287330586 0x10660cb861b0ff6 0x16ac17e80450bf9 0x1666138867e8adf) (w 0x1ec420c80610add 0xfa4083456f8162 0xfcc2b786a10346 0x2c41428199056e)) (q (w 0x1cdc30d800108fa 0x41e1fa851b0bf2 0x17aa0ccc0610e49 0x17640b44107820e) (w 0x6940ec873687d3 0x41c0b5807707d2 0x2c41fa851b0bf2 0x68a03bc60d0002))))) (q (q (q (q (w 0xfa617e81078336 0x124207ec1a501f9 0x27c056407780ee 0xa5c14983dc87e7) (w 0xa5e18883cc8527 0x1302188c04507e5 0x1c8424f43dd893e 0xfdc1dc84d887e7)) (q (w 0x124439083dd07e6 0x11ec1b387648773 0xee423087a508be 0xfd624880b10b8e) (w 0xe721eec72107b9 0xc5c21c840101fa 0x69437884d281fb 0x13541a387e10c72))) (q (q (w 0xec41c2838309a2 0xa8c07e807b07e6 0x1ec1f984ca80f7 0x1ec1e1802280f7) (w 0x2c406b872107ba 0x7342d583f50922 0x10d2011c07708fa 0xc5c2a284450532)) (q (w 0xfd6343854480f7 0x1304270851f08c1 0x1c943348444886b 0x2b228dc5ab00da) (w 0x10ec022851f8116 0x146c263845f0adf 0x34423e80b1086a 0x1dc24881cd0046)))) (q (q (q (w 0x116c0c684a48047 0x132c26383f70762 0x35c15180fd07e6 0x17e405883b907ba) (w 0x9b207ec4910b5e 0x11f407e845f0162 0x8c2fc8077039a 0x11840d587f681fb)) (q (w 0x636219847908be 0x17e40368725021d 0x131c2b784c0821f 0x3440c68491021e) (w 0x2c401185f901fa 0x8e03b81cd08fa 0x13ec01e840b08c5 0x12441fd847d0162))) (q (q (w 0x22c33b403d8046 0xf4068843f08c6 0x2c401184c309b6 0x1bfa011c0770922) (w 0x3e40bc403d80ee 0x77408b81af0362 0xbf434940f983b6 0x18641bc82dd01fb)) (q (w 0xd1c1ba410f82fe 0x6361af86b682f3 0x14ec16e807906f1 0x186418b83150102) (w 0x18942f7426d82fe 0x2bc1d8836304ca 0x199c36c818b06f2 0x6b42a284110e6a)))))) (q (q (q (q (q (w 0x1c840bf80b10b86 0x198c11287548773 0x1a1c1b1840705c2 0x4941a9812b0822) (w 0x18142e142258772 0xd8c0e2853a8773 0xfd4222853f0532 0x1cac05641c58a8a)) (q (w 0x9940ad866287bb 0xf7405680af0c2e 0x11409283b106c6 0xfce1dc812d038a) (w 0xdfc1fac51f08b1 0x4b40e2804507e6 0x89406881c58772 0x89623e826d0162))) (q (q (w 0x2bc1d8826505b5 0xee611e86670316 0x6943f08541081a 0x102e39085c3031a) (w 0x102c1a98079021d 0x186405880d70546 0x89423e826d02fe 0x7342488023007a)) (q (w 0xa7c152407980ee 0x1f842f083470502 0x170c0c681a50c12 0x1502152c17f0c32) (w 0xd8c1af853b0692 0x9f434e43498a22 0x150429e85e105f2 0xd241d88383070a)))) (q (q (q (w 0x186402285110a7e 0x2b21a4c12d024a 0x5e422a440b8e52 0xd7c056808b0c2e) (w 0x5fc1ee83b106c6 0x103605883dc82f3 0x1b7c13e80090d39 0x59c2f0871b05f2)) (q (w 0x22c030845508a2 0xe1420680ad015e 0x4b41a481790706 0x89403c80d1054a) (w 0x73423e80b104da 0x5fc30c80770922 0x189201ec03d0046 0x16aa03cc5e104de))) (q (q (w 0x147c224403d807a 0x4ac201822581a2 0x2c40d685c304db 0x69410d855e881b) (w 0x35c09585c3031a 0x146430c80b10806 0x1142068563044a 0x11f40588535062e)) (q (w 0x8c0bf8491039a 0x11b403b803d09ca 0x8f416d403d807a 0xa4c156421b87f2) (w 0x6c40ba82258796 0x6be0ed81dd035e 0x6c613883110559 0x6c40ec81730449))))) (q (q (q (q (w 0x10f40d781270252 0x9c413b821b01a2 0x120426e84e709c2 0x6be24880b109e6) (w 0x150a0d8c2b708f9 0x2b210dc40f0772 0x8961ac80f781ee 0x2c42e187210436)) (q (w 0x53411a87668437 0x149c1c284090623 0xd6413887030822 0x4940958353081e) (w 0x6bc24880b10436 0x1dc23e81cd007a 0x11407b421b8362 0x6ac22b844506b2))) (q (q (w 0x62c056435383b6 0x15043f4853c8773 0xdfc1c183850a8a 0x144429f83590762) (w 0x49402285430a72 0x129628f8456881b 0x137629f814d0a79 0x56c229814d08a1)) (q (w 0xe141fa80ad0116 0x1294138852706fe 0xd4c092812d081a 0x6bc0d8821b01a2) (w 0x12440e6847d0162 0x4520a6c03d00ee 0x11418b83b10312 0x11413680b103b6)))) (q (q (q (w 0x5342e884e50a6a 0x1dc0e6847d0162 0x1d0c1f74115807a 0x45423480b108f2) (w 0x10ca0a6c491007a 0x2c40a680d10ca6 0x53603b811508c2 0x56e17c82450e3d)) (q (w 0xe1423b87e908e5 0x1c0c23d83b10706 0x119c2ee846f08ea 0x494096812b07de) (w 0x11a418b8461029a 0xf403b81cd08fa 0xf608a846d022a 0xf601e83c30bd5))) (q (q (w 0xd1c15186390a0d 0xe14286850500f2 0x63428483b106fe 0xfec06b823d006a) (w 0x10fa03cc4ff0162 0x1e4068c0d10a3e 0x5fc27d860b0606 0x12440e6847d0162)) (q (w 0x1dc01e84db0046 0x456138880a80f3 0xc0c08a80d107f5 0x2c403c850b09f6) (w 0x13fc24881cd08fa 0x118c03b803d09b6 0xbe41ff4079807a 0xca417f8370822b))))))) (q (q (q (q (q (q (w 0x494087827d04f6 0xa8c08a85050b6a 0x13e428081cd01ae 0xf0428385c709b6) (w 0x8c03c85f909fe 0x1dc23e803d0606 0x11f4058830301a2 0xf403b84db039a)) (q (w 0x59a011c03d08c6 0xbf40d0403d8e16 0x1e6061867680ef 0x1702068c2dd06f1) (w 0xb3a06bc0c30786 0x1512087c1f903e6 0x1ee222807b0366 0x5362a680890b09))) (q (q (w 0x20c03e825b009d 0x27404d848e809f 0x30c0e5838c80fb 0x20e3d8847d0922) (w 0x72c23e817f052d 0x1ea42c741898186 0x35c1d8837b0716 0xc5c06183c30396)) (q (w 0x1db42b6418d8ff6 0x634092812d05fa 0x30c0e583cd0292 0x1974399418d8952) (w 0x12a423e83170eea 0xc40cf8149028e 0x1dd20d7c1cb0132 0x5ac0d781a50cc2)))) (q (q (q (w 0x30c0e5847d031a 0x20c0c484910062 0x443d941898f62 0x30c36b418d800e) (w 0x6be0e5847d008a 0x1a840b38019009d 0x30c176401980e2 0x18643d881cb08fa)) (q (w 0xa32027c08302fe 0x7fc0fa81fd0552 0xf0c12f41cd83ee 0x1aa42c941f38186) (w 0x12d40f98089029a 0xf340a480df0ff6 0xf0c011861b0032 0x72c23e83170186))) (q (q (w 0x20c02781af039a 0xbea044c7b10312 0x10422b85930366 0x2240b581c302c2) (w 0x6bc0e580c30786 0x1ec40c48083009e 0xa140cc84188083 0x30c1e183cd0292)) (q (w 0x2260e5847d062e 0x2240b5862b0a59 0xf0c02781af0082 0x20c3d881cb0186) (w 0x13e09580f88083 0x131a020c0410921 0x1ee41ec40898cee 0x1c0088785001a))))) (q (q (q (q (w 0x8241718378829b 0x6fc053418984f6 0x1740128084814f 0x186413d81890402) (w 0x9402e807e804b 0x5fc30c827b0312 0x1fe09d832a804b 0x5fc30c82e101f9)) (q (w 0x17412e80a4810b 0x6fc1bb80850412 0x1760bf861904f6 0x9ec1bb80850699) (w 0x36a042c17f0c32 0xbf41cd40fd800e 0x440bf86190277 0x6661e1849a8313))) (q (q (w 0x8d41f181250cc5 0xd438a80d707b2 0x172434381ad06c6 0x2400780130906) (w 0x11418b80c30786 0x13d20d6c1cb08fa 0xec40cc838b0772 0x724098803501ae)) (q (w 0xc5c06183c3004a 0x6b40e5847d008a 0x24c06f834e804b 0x16c09d4093812e) (w 0x4c406b81a5014a 0x29c114822700fe 0x24c23e80250542 0x5fc0d68619000e)))) (q (q (q (w 0xcc15080a6804b 0x1c049802500ba 0x960bf8619035a 0xce0bf86190311) (w 0x7dc0fa86d70519 0x11401282a30066 0x11f401180830f62 0x10424880c30396)) (q (w 0x30c3948088804b 0x146c28f843a8067 0x11f40198045086a 0x10424880c30396) (w 0x147c1f64033804a 0x15141bf83f280b7 0xf0c0e584e100f6 0xdfc254405d8186))) (q (q (w 0xc5c0e286fe80f7 0xf0c0e5847d00ba 0xc5c205405d8186 0x10f203fc0c30396) (w 0x120427383f9009e 0x55406183c30396 0xe72027c72100fe 0x21414f82ff037a)) (q (w 0xa94095805a8107 0x1d4390807f009e 0x30c1e181cb08fa 0x3c3bc404f86d2) (w 0x3e409684ef0106 0x139c270843d008a 0x30c1e180750902 0x11f415b815506d2)))))) (q (q (q (q (q (w 0x72c1ee405b8396 0x148a03fc12d0186 0x7e400781f50e26 0x5e41c2807f0106) (w 0x16c152812d0692 0x6402e804f056e 0x8c012803302fe 0x30c1e181cb08fa)) (q (w 0x149a00cc0410922 0x1d8a011c3c30396 0xdaa012c18b0186 0xcb40fd82d704aa) (w 0xab416d8235046e 0x9dc13881730de6 0x76409280c30786 0x30c0e583b88067))) (q (q (w 0x1a401283b0809f 0x143c1e181cb0086 0x13c1d84025891a 0x1d4c0ba80e3004a) (w 0xf0c0e581a9034e 0x14dc24683590186 0x72c23e83c303b6 0x72c07b40258186)) (q (w 0x1140ed80c30786 0xf0c0e5847d004a 0x1f6a012c3590186 0x56c26e404386b2) (w 0xe0c1c285410a7a 0x100402185450046 0x49428885390a7e 0x892021c12b025a)))) (q (q (q (w 0x11406183c30396 0x14bc019858c809f 0xf0c0e584a70ae6 0xce09683590186) (w 0x954133820d01f5 0x8dc149829b04a2 0xf3c1f282db055a 0x5cc37983c50796)) (q (w 0x49c096827106b2 0x30c1e182770252 0x30c1e181cb03b2 0x12743f484a080b7) (w 0x125424383f10932 0x148425582b080bb 0xc442b340698a4a 0x174034805b0ad6))) (q (q (w 0xe0c1c2837f0066 0x4ac021804f0046 0x9c40128125025a 0x640d886ff0eea) (w 0xf0c23e80410922 0x37200cc5eb0186 0x8e0ce85e70d42 0x1b82012c23b05ed)) (q (w 0x642d54033842a 0x2400983e08033 0x1fec3f785528013 0x17c07880e08083) (w 0x131c0b785428087 0x16e2e58554809f 0xe42a583650991 0x1c00883e68073))))) (q (q (q (q (w 0x32c3ee405d801a 0x152c1af857a80d3 0x441f1407f8c2a 0xcf2041c00d000e) (w 0x44a042c33b00b2 0xca044c535062e 0x6439b403385ba 0x24e14483e88033)) (q (w 0x140a04bc0b9093d 0x68a052c4fb0cfe 0x2e421f40a78516 0x38e05c851e81af) (w 0x3c61b0835d099d 0x3c6078832309a9 0xe143d540f78146 0xe142c140f98dfe))) (q (q (w 0x28207dc2eb09e2 0x176417e411381e2 0x6dc0178127836e 0x6408980fb005f) (w 0x1b40ae411388fa 0x50c24884750253 0xf0426980eb09de 0x7243ea854e8257)) (q (w 0x6dc0f280d50e42 0x14fc2c485790256 0x4ae1e080f103a2 0x50c248812908f1) (w 0x4a61de85fb09e6 0x4e408bc721022d 0x4a4098c69f024a 0x4ac2fb87bd0b1e)))) (q (q (q (w 0x11f43228019077a 0x1ed2094c11301e2 0x132c0758089063a 0x572044c1d10aba) (w 0x35408b412b8f96 0x6dc34f81e5024a 0x132c075808909ca 0x3ac0a1812a8113)) (q (w 0x4c427241178996 0x3ac04485f7022e 0x156c265855f0ab2 0x191400c81130252) (w 0xec2044c0f108fa 0x44e078864501f6 0x45e2c7815709e5 0x183c08b83bd0bd5))) (q (q (w 0x60421b81130bf6 0x11f400c808902d6 0x44e37286dc8113 0x45e1bd83810b0d) (w 0x4a62c186a90b21 0x4a4044811701ed 0x224078847d0c8a 0xacc165811281ef)) (q (w 0x16442c380eb81d6 0x19141db84d90afe 0x44e2f9818101e2 0x132c2af80eb0ab1) (w 0x17cc0c081130ab6 0x64078808901ee 0x28a044c47d0c8a 0xe5c24840a381f6)))))))) (q (q (q (q (q (q (q (w 0xd8426440eb8146 0x10dc00c40f1872e 0xd8430340eb81d6 0x3de32284d10b0e) (w 0x840a782c10335 0x3ac35a80f68227 0x44a075c47d0c8a 0x3c407540f7836a)) (q (w 0x13543e780a281d7 0x11404b40a381d6 0x135423e855108ee 0x28c15d80f708aa) (w 0x22400c80eb0a82 0x157c1c086ac812f 0x191404b855b0996 0x7442c2409788fa))) (q (q (w 0x652051c5870b02 0x3fc0a186650e56 0x6040e884d309de 0x39c003873e81d7) (w 0x124403680f182ba 0x135c27985710286 0xe7c23e80eb0bea 0xef41db80a30742)) (q (w 0xaec04480970782 0xcc2c640a38032 0xedc1e085310be6 0x16240e8858e81d7) (w 0xf041de80eb0146 0x25c04482bb0032 0xe843e580f08147 0x3c62af81430aae)))) (q (q (q (w 0x17cc1da80330ab9 0x3c427240338ac6 0x22415d80a30996 0x10dc07540a3812e) (w 0xaec04480a3012e 0x10dc01940eb8032 0x25c05180eb0a32 0xce00c82bb0112)) (q (w 0x38a044c3470109 0x14f42398451008a 0x127c230409789da 0x28e04b83850982) (w 0x38e27083850a79 0x3ae25d835b0ee9 0xd1c23e85b10141 0x3ca050c033010a))) (q (q (w 0x282078c217000e 0xe142c240a18f0a 0x6042f040f389e6 0x3de137827101e6) (w 0x44e239838508c1 0x45e05c80c107d9 0x1dd2050c0f90141 0x2242fb412983a2)) (q (w 0x2841de87850252 0x6421b80330032 0x28609784748113 0x11fc0a68721038d) (w 0x1b6c09c812508fa 0x1bfa094c1810c32 0x16cc07c87ab0ebe 0xb0417e82568257))))) (q (q (q (q (w 0x11f409587850042 0x6401981290112 0x4ae16282fc8253 0x4be3c28257010a) (w 0x532098c37f09d9 0x49423e847f038e 0x1c8406981c103c6 0x60430c847d01aa)) (q (w 0x53600c81290112 0x3540a6825f0921 0x6409480b101a6 0x22c33341298112) (w 0x53e1db84a8829b 0xf8a094c0890252 0x44003800d004a 0x18643d887ab0952))) (q (q (w 0x4a40c086db024a 0x13d20abc0190112 0x16320adc38506fa 0x13420aec3c1076e) (w 0xca0b9c4c1070a 0x4a40ae8157025e 0x1c84051412f8112 0x2a40ae86450762)) (q (w 0x34c06a815d0922 0x64094812f0162 0xc02051c08908fa 0x80c10282c1048e) (w 0x79c17281390153 0x1cf400a4129836a 0x1c00687b10532 0x4e402e80c90022)))) (q (q (q (w 0x60430c84a90db6 0x1eba00ac0190252 0x4be3b6812985fa 0x1e1412b80a905f9) (w 0x52097c12f0272 0x6409784a9076e 0x4be3ec8554802b 0x424841578b62)) (q (w 0x224019801502eb 0x942b640158146 0x3ac35487aa804b 0x1b6c0f381e90ba6) (w 0xa240d1417982ba 0x1e140cd82fd0682 0x4a20c4c1810c32 0x1ec43d584a9004a))) (q (q (w 0x19140bc812502ba 0x22405180150312 0x9600c847d0066 0xce239837d08f5) (w 0x153c223838f0a99 0x6040f181a500b6 0x55c322815d025e 0x153a0abc64502ba)) (q (w 0x55c092805b0fce 0x35400081c9025e 0x540ae802501a6 0x191400c80890146) (w 0x124200ac5eb08fa 0x22c226402586b2 0x59403785ab0276 0x3940c9818f0282)))))) (q (q (q (q (q (w 0x3e43d586ff01fe 0x5ec0f281a50cca 0x1144045845a80b7 0x13b429e84730812) (w 0x394008813a80df 0x540bd876d0113 0x16d427940a38032 0x17fc04440ff877a)) (q (w 0x4bc07c83b0825f 0x1bc051812501fe 0x5ec332864503a2 0x5402d80d50e42) (w 0x222037c01908fa 0x4bc1d840a38c32 0xac207fc01902f6 0x3ec1c284e301ee))) (q (q (w 0x2c404b864501fe 0x35403781c90146 0x5ec332847d00b6 0x11d2051c0150032) (w 0x28c1e0872b015a 0x2c406a806f0e42 0x540bd866500b6 0x1b4202dc47d0032)) (q (w 0xd41d8406f81aa 0x45c38483ee806b 0x1bc05480888147 0x6400a80a982f6) (w 0x8ec3b040f780b6 0x1ec43d584a90ada 0x3540f481250112 0x16c00c801502f6)))) (q (q (q (w 0x1d8423a40fb81ee 0x34c35c40ff88f6 0x1c5c277412f82f6 0x1b340b380e70232) (w 0xf2050c7210142 0x72405080ff0d9a 0x28c04b86450e42 0x6400a817b025e)) (q (w 0x11f402d80f701f6 0x5401780a880b7 0x1e8a017c05b0032 0x17640388053013a) (w 0x5ec30d81b70046 0x1914291803d0047 0x354390869f024a 0x25e0bd81b703ca))) (q (q (w 0xf8c1c083c10069 0x14543cc865b0012 0x8c0fc81f7001e 0x2c430d864500e2) (w 0x79406a87210392 0xf404b817b036e 0x79409280d50e42 0x11f432281b70d3e)) (q (w 0x16c00c801502f6 0xe3c2b64009805e 0x22425487ab089a 0x1a1406a81e5034a) (w 0x1e24299400f82f6 0x42a78555088e 0x1a1400780a303d2 0x3c09e402382f6))))) (q (q (q (q (w 0x16c01780090046 0x1dec2f58019002a 0x3401083d88013 0xc940e380070022) (w 0x11fc3c281090586 0x1c84092845d08fa 0x240f4847d00de 0x2d40a6400f8032)) (q (w 0x22c0c883e0802b 0x174008800d010a 0x4241618391000e 0x11fc3c286ff0b56) (w 0x640f28665034a 0x8e1c184768043 0x66a010c0210011 0x424111802f8586))) (q (q (w 0x2e434d40358f0a 0xd4004403d8532 0x422007c021001e 0x1302010c2f90f0a) (w 0x16ac24f80ad0712 0x35439080d30162 0x64248845d08fa 0x3ac1d8400f801e)) (q (w 0x1ec37f40358302 0x6042f9803500b7 0x2422e800f0042 0xd623e82b70032) (w 0x11b422480150805 0x124200ac53509ca 0xf641f1821d07b6 0x4400680f105e6)))) (q (q (q (w 0x424161819b000e 0xd43d887850bd6 0x64004800f0302 0xbcc1458106801f) (w 0x1db43c2819b05fa 0x34c0f340358272 0x5d40f4405d836a 0x32424f406f886e)) (q (w 0x12ec2d585eb0922 0x1db4390805d00de 0x127c248405d806a 0x11fc2f5806f822e) (w 0xd439086850b56 0x6423e8009001e 0xbf4060840480f7 0x264248819f093e))) (q (q (w 0x12ec2f585ab00de 0x174390807b03be 0x6423e8009006a 0xf42264035801e) (w 0x12a4111819b0ada 0x16ac3d887850bd6 0x35409e403d836e 0x1a1401e81e503c6)) (q (w 0xd400780190012 0xf60da803c80bb 0x12442b682710555 0x1e142f582230336) (w 0x176c07587750f62 0x1b02037c181086e 0x17ac248806f0052 0x2402e803d086e))))))) (q (q (q (q (q (q (w 0x3c00c845d08fa 0x2d4224400f806a 0x42416180888053 0x24007817b0f0a) (w 0x65c34940358032 0xb04161869905e2 0x2243c280e50406 0xf5c30983d0807b)) (q (w 0x67c2f380e700fa 0x202ec1630d42 0x17417e84910bb2 0xf40f281e3024a) (w 0x5ec00480350c36 0x1072000c019001e 0x1052004c0c3017e 0x105a007c0c3019e))) (q (q (w 0x2e42094019817e 0x31c2194035817e 0x20a01ac035082a 0x36420b403d8ada) (w 0x15e202ec7b10922 0x402e406f841a 0x400c877f021a 0x63200cc5ab021a)) (q (w 0x1ca432c405d880a 0xa64229407b8846 0x33420a40838b1a 0x2fc1f540978182) (w 0x1eea04bc09707de 0x122429d40a18252 0x2a621185430a7e 0xec2056c15b0261)))) (q (q (q (w 0xbf42f640b58efe 0x56c0568586818f 0x13ac1c28576815b 0x39400387868193) (w 0xd5c35840cd801a 0x4406d864e81a7 0x3ae1bd84a881ab 0xa643b440f1867e)) (q (w 0x9cc2a740f78e6a 0x9cc27140fb885a 0xa642d040ff8836 0x19e0aa8066820f) (w 0x32084c1b90dfd 0xd6430f4117858a 0x4a61ad86268233 0xdba097c3bd06d9))) (q (q (w 0x5f425b413186ae 0x4f615a833a8277 0x3620a6c1cf0849 0x754392415583aa) (w 0x96012877482af 0x13820adc7a708e1 0x106a0aec4eb041a 0xcea0bac42b070a)) (q (w 0x3406a417983ee 0xda407281e1000e 0x144a06ac17d0c32 0x36c39f41898472) (w 0x394003800d0022 0x138c13884e4800f 0x15e4189853e801b 0xc4c29a40e58b2e))))) (q (q (q (q (w 0xc4c2a2418b8ab2 0x63e01d86ba831b 0x28c201802908d9 0x28e05984488053) (w 0x6461a282b30669 0x15fa0c9c30f0a75 0x9c42f5418d831a 0x11a20cac4910eea)) (q (w 0x8c230407b80f6 0x1bfc1c1833e8047 0x67e1c184ea8333 0x69e27283830abd) (w 0x162c2a782710ab9 0x6b61c184f28353 0x1f8c00641af8b1e 0x6be0d381af04e2))) (q (q (w 0x6ce27283850ab5 0x46e0b1811b0339 0x3c23141bf85fa 0x33c20d400f8012) (w 0x5dc24440cf89b6 0x70e080878a8383 0x118a0e2c4970a75 0x41433840d781ae)) (q (w 0x40c0a381a2820b 0xac418d81dc838f 0x7561c184e0839b 0x10ca0e6c1cd0761) (w 0x35e06b80cb0186 0x76e27d80c308d1 0x79628180c308e1 0x37a0f3c0470df9)))) (q (q (q (w 0x40c0d182f303ea 0xe543ef40df838e 0x71e3a084fa8347 0x5720c9c1930aed) (w 0x14f20aec76f06fe 0x64e0c9830d0626 0x14020f4c0c30e6d 0x48a0f9c46f0186)) (q (w 0xb0c19341fb8336 0x19c1e341fd8582 0x7dc009870c80cf 0x53427041ff83f2) (w 0x25604a84c28403 0x8561dd83b30b19 0x85e12c83090b01 0x162a10dc03b07d9))) (q (q (w 0x1042112c3b3076a 0x2ec23642278076 0x14d204bc097084e 0x30c28240bb83b6) (w 0x2cc23141db8ab6 0x104a059c43f083a 0x5c43164229817a 0x8e60a0863e846f)) (q (w 0x85e12c82170a79 0x8a210ac2150b25 0x2dc2364229816e 0x2de06b84ff0892) (w 0x35e29a830f0ab5 0x862122c6c50e1d 0xef43ba421985f2 0x1f4404b42518bd6)))))) (q (q (q (q (q (w 0x31421942558162 0x2ce0598229082a 0xaa062c2250429 0x7740ec8125034a) (w 0x2a605485348057 0x85627d859d08d1 0x163a112c5a90a85 0x135a114c35b06c2)) (q (w 0x8a611484d506aa 0x5e212bc01b0f35 0x19c22f417983f2 0xce4234406380c6) (w 0x47a033c533098e 0x66a00ec11d003a 0xdc2ce411f8bb2 0x96e11d82da84b3))) (q (q (w 0x976306850103f5 0x97e1e9850102d1 0x1e7a028c14700a1 0x140402880730d66) (w 0x6c1e981cf09b6 0x3720a3c25f04ba 0x6c0a381010022 0x13e4280825d04be)) (q (w 0x4630681cf09b6 0xf4c280806102d1 0x3bc0e384fd075a 0x51e1e9860d0022) (w 0x186c1bb81170909 0x9c420e850b0d66 0x73c26d826f04e6 0x4407684fd09fe)))) (q (q (q (w 0x460a383d30c1a 0x36a08bc1490f15 0x9cc24b41478136 0x97e07782d484bb) (w 0x82c10682d30ab1 0x256048809484db 0x1a6213bc5a30a45 0x12fc1d8410f821e)) (q (w 0xbe42d1875084fb 0xa360e786b6850b 0x13ea015c1030055 0x2f410a4293809e) (w 0x13ec211803700ca 0x11a40be817f0c02 0x12fc1a883b0842b 0x6fe0df81e2852f))) (q (q (w 0x88a0c7c18f0825 0xd0c097429b8206 0xa860818636853f 0xa961ba86e301a1) (w 0x9f2154c16f0cc1 0x5f4062427d83ae 0x11c09f40c5897e 0xb6080802d0246)) (q (w 0x13ba004c00909fd 0x5b431f4123892e 0xe7c199868e827f 0x3a60b080e88557) (w 0x22039c00100e5 0x109c2368009817a 0xd7c19f400f801e 0x15720b0c3b1017b))))) (q (q (q (w 0x7cc2ab40fb81f6 0x72411f855c83e7 0x59c15280f48393 0x1edc18b87ec81eb) (w 0xb0429c82d101e2 0xbf41a884bf057e 0x3d40af817d08fa 0x3d60a4800301d2)) (q (w 0x80c102824703f9 0x3d408081e705fa 0x4ec0af802c81eb 0x5240b482c10c32) (w 0x18542b2402d81d2 0xc2c16083b105a2 0xbf4078847d06a2 0x5f40628785007a))) (q (q (w 0x316074814902ce 0x3140af86190f29 0xb607a802d01d2 0x31630c817f04fd) (w 0xc8207ac0190bd5 0x19ec1208565060e 0xafc2b8855700ba 0x11f40df8133007a)) (w 0x49409385f301ea 0xf583c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(3,15504015586),(4,864774693553692697),(6,102262702284858),(7,12886147105),(8,12885426239),(10,837755302262341694),(12,794671),(14,1035927981665935530),(16,1139543212647989422),(17,133053390217246),(18,2031735),(20,10470162465),(21,4766846634117124281080467765526560),(22,9298280512273448853643),(23,1941675),(24,1139547057717362845),(25,138554169581598),(26,85772108308513),(28,15436529783),(30,1966192),(31,1135007169910759478),(32,16644980855),(33,8634098644228005576842),(36,8670811983992216232071),(38,282270278373146871828672757766),(39,1116992768381034553),(40,842273747041968275),(41,873796744135131270),(42,116009685147786),(43,15302262959),(44,116010960470195),(45,16912957563),(46,1179664),(47,15705358563),(49,12215058455),(51,100060793077810),(52,3578961118364319481885),(53,72542264228618128427761696),(55,8855473044873370263623),(57,95667646251142),(59,139104933011684),(60,3579060199205053390874),(61,56220806680826231355064352),(62,102814740168782),(63,16242229367),(64,16107036719),(65,9298239962829606887517),(66,1099011914909302966),(68,15302328503),(72,1116992773347090489),(73,15302549691),(74,1116998272919207993),(75,10201727009),(80,138555109965938),(81,702614320642777113),(82,69520318709038622393761814),(83,111612981035178),(84,9150666050924544901176),(86,138554170097787),(89,105563586494497),(90,576527830432464943),(91,12886179873),(93,12885540897),(94,16241320023),(98,16711983287),(99,1139547611231715554),(100,1053968769125146726),(102,1867943),(103,7084387477404552478753),(104,1121528813870317752),(105,36876702119275416791932990),(106,16711688375),(107,15704383584),(108,26297051441430848226975769),(109,873790146729820294),(110,873792345753075846),(111,581900129672843494267743715462),(112,124804368777350),(113,128655343706190),(114,16108011631),(116,136901480046743),(117,16912441459),(120,16913416315),(121,1117021362931589240),(122,614090802156015486098967290035),(123,9297861653862831333457),(124,15704998011),(125,131951596798041),(126,1026927378876743818),(127,837753100084912186),(130,129207784300683),(131,4612231017210728382493),(132,139100905775162),(133,128654538793098),(135,127558852821192),(136,977328953398583327),(137,128655343706142),(138,139104396075236),(139,1094477526070542475),(140,4722911482202070384665),(141,56826413432934087280435375),(143,16980082859),(144,15435948079),(145,72542411802570718104207392),(147,139101174456499),(148,4464503913093844484121),(149,2007219),(151,4464643554371925901368),(152,4722911475606074622008),(158,1099011915513651410),(159,4353724365611158724633),(162,1876079),(163,7158178965549248233606),(166,517946396499173398),(167,16912490593),(168,73146875099735434166681735),(170,3210089279036695240729),(171,355810211233259542),(173,126449676247070),(174,9298194943326745714759),(176,8928800659505318387774),(180,15302320278),(185,1053944579600900150),(186,1053944577587634200),(188,16376553667),(193,9150454358654328242328),(196,7919394838),(197,15435948128),(198,138553901154415),(199,3164432258238654783161942357016593),(200,37783396506510984550866994),(201,15705358447),(202,2031705),(204,16241868923),(205,1867947),(207,1035930177131929702),(208,139104933011634),(209,76473450448211047400054960),(211,133053390217312),(212,136355548889177),(214,1116994970424639603),(215,1117025760978100313),(216,1425519),(217,128655343706208),(224,4464621029226963279897),(225,102816284008587),(226,8486011236745889906720),(227,126456722677824),(228,16107307089),(230,21270122678718304475071195484671901728),(231,516155),(232,139104932995265),(234,102262836715598),(237,1053947873034772511),(240,12349497464),(242,1035933474257379361),(244,105559626096671),(245,80273610948675),(249,15369502753),(253,125356070977678),(255,133603750527158),(256,6862706752261812838422),(259,16174817326),(263,1040455772226904199),(264,1094503917638443208),(265,132506990485703),(266,616563961856321683957622693966),(267,16108044399),(268,1139543212648112304),(269,5756032712776511356943),(271,139103993348301),(273,1135039063265132714),(274,1135043461780512846),(275,9297807599670978142223),(276,136355683680375),(283,571996609764109536384212213782),(284,6604465833934066016281),(289,8892357580805304238225),(290,4685689757393953524971057977983008),(293,1522279351851835410),(295,133605830877331),(296,2031745),(298,869298093920813089),(299,824254950485975175),(300,644050482989621270),(301,4169401058206027358239),(302,4169401057656271274009),(303,1040455772025577647),(310,8560036900521772703815),(315,15839289450),(317,9187505488733100589209),(318,549504033107746878),(319,16711983256),(322,9335137998015148130492),(326,576525631207882811),(328,4464621025927757037585),(329,1116998272918601785),(330,15369650290),(331,105561304514670),(333,9298240006267967332527),(334,139104530301141),(335,9039449596550288441400),(336,9335137998015013806255),(339,1085494518957547718),(340,4464404833902378016800),(341,37178933583177474428526617),(348,16242229475),(349,16242262243),(350,132506923581645),(358,299617156988200271334299263014),(370,1053967669748261038),(371,125357346119822),(382,1867955),(399,4722875449006535335984),(411,133606435086515),(412,391843957598208031),(415,1982578),(424,1572927),(441,16711983320),(460,1139544861982597307),(465,4464634536725028732953),(484,15089733908562725388294),(488,80273610948638),(490,3210089283434741751825),(492,1035908187906162790),(499,702641815480746012),(500,15302353050),(523,1245208),(528,1094477526070509718),(539,16980123835),(540,139104126623791),(544,6419822756108494430230),(545,391845605254864921),(549,702630267856855070),(574,1425454),(575,1490998),(578,864771402066083904),(581,436896997308817433),(584,86),(585,80273610948704),(587,508960090113040416),(591,391843406298734606),(593,562985691509030944),(596,2064508),(598,544997683828563985),(599,806192165813674015),(601,15435948118),(606,4612231017210057261081),(607,1572993),(623,16980418780),(655,2287661995112265916430),(660,4464548950739855573017),(714,508960089509019718),(716,36574359938868021761269782),(717,544999333096251417),(719,4722915986902954598462),(722,1058448728514674830),(723,828762948495417479),(725,30),(726,16644882551),(727,136351656632407),(732,436879402505281550),(733,1139543212648366288),(734,1044962122311065775),(735,9187564043226314105007),(738,86322065752122),(740,1134987379708313724),(742,1139536064882999490),(743,136351656386614),(744,16643973216),(746,1139516821147631786),(748,16980418748),(754,16309330098),(756,1058448728581857446),(757,96),(760,1139547611231748312),(761,16913465473),(769,15435948062),(781,842274297670213779),(784,38690090871222505516236825),(790,571996609764109536384279568406),(793,38690090871222504912248857),(796,1139544862318485724),(797,864757652734271518),(799,4353683833214512390169),(800,1139547611231781052),(801,463043377573878745003681316896),(804,1094477526070542490),(805,1139547611231781084),(808,596758433233301061579059953696),(810,4538335941879778246681),(812,3210012709596625584153),(813,1094498968359362743),(815,4722915988552020377655),(816,4464404833902378024992),(821,3210012709046735552537),(823,1099011914909311159),(825,3210026236888182112281),(826,2914864804417272725521),(827,391843406298734618),(829,9150666051479267631279),(830,4722803380417313636369),(833,4722915986902283313214),(842,4353868498392762802201),(843,4353895520541424107599),(849,563003285641371677),(851,544983389170819097),(856,4501537040870077489214),(863,103366643630131),(865,436899747295928349),(867,103366643826845),(868,8929066404872709161106),(871,1094477526137757862),(873,1139544862318362829),(884,1058448728716075162),(885,4722803379867624931353),(886,837769594638655542),(891,544988887064903712),(892,102264782405655),(893,126456051916854),(895,1523770),(896,1085463728604979342),(899,824257146489102432),(903,1040432681274695830),(904,15302254734),(908,15369437304),(910,1121528813870399654),(913,94018043199622),(915,396364601467789343),(918,134156727967970),(919,131956830978078),(923,1572928),(924,824256600088977543),(925,1491007),(931,1058470170803527855),(939,1139544862318485692),(942,16644243545),(948,702640713217220636),(950,16175112368),(954,2031736),(955,16174817455),(958,16174817343),(960,66526426882078),(961,138555110080629),(962,227),(968,1094478076094898346),(969,1094477526137757831),(970,125356675096726),(976,1040432681274720431),(977,125356943564954),(981,1917034),(984,78),(987,1884262),(991,4058639521273291857951),(993,299617156619161784526542594073),(994,38688024583653881836462109),(995,7449870383),(1000,869298093920878737),(1001,1099011913835569335),(1002,463918595744325646),(1003,1139539910891790493),(1010,4612194960923368480800),(1013,1094503917570801798),(1022,1116958680366063631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4ee2f5801908f9 0x3d60f180f5026a 0x1eaa0afc7770275 0x88c1aa85650322) (w 0xcfc3c281e10cf6 0x5240a082fd0952 0xd5418580b48323 0x157c2b1855d0e0e)) (q (w 0x64423e80190ac2 0x52407a819702be 0xbc205ac1270be6 0x6462b480f58206) (w 0x1e0c20b83550c41 0x5ec19f85eb0eea 0x5242f980b502d6 0x5f40f040b5824e))) (q (q (w 0x113205ac0b506d2 0xcfc0d281b5020e 0xe642ba82bf0cde 0x41e2b882c50586) (w 0x12e4083811b03c5 0x2d404485570032 0x4d43b6410781aa 0x15b41d1859e8237)) (q (w 0xd542de85650236 0xcfc3c180f108fa 0x19bc1cc83bd0032 0xb0c2b885570852) (w 0x35415f82c50582 0x66083817b02d6 0x15c0cd81df0339 0x2d408380190276)))) (q (q (q (w 0x9541de82ac8033 0xa3c044817b0eba 0xcea05ac5d9073a 0xe4c3c280f18502) (w 0x15c0ef8088820f 0x41c0cc86b0824f 0x15b437f81cf004a 0x14e409384df0236)) (q (w 0x9600c80b5024e 0xf402e84ad082d 0x22409a813302f6 0x1dd401282c300ae) (w 0x2261308230804b 0x16c3db80d30f61 0x35401287750cf6 0x6437f81cf0f0a))) (q (q (w 0x17ac0868207007a 0x131c1a880198276 0xfb2012c5ab03a6 0x3a40b340b58886) (w 0x764055846281a7 0x3a62f2819a81ab 0x196a083c1490c92 0x37606e80e103ee)) (q (w 0x1eaa086c1b705c9 0x49e19f811b8702 0x142069c0d302c5 0x17c07080ef0216) (w 0x15609380550cb6 0x154080800b00e5 0x49c3c981650d9e 0x1b3c0b28055022e))))) (q (q (q (q (w 0x121202ac1270f26 0xf441f381b70f8a 0xe7c2e2809d0b92 0x1ce0d281870752) (w 0x5ac0db80b301a9 0x19ac21840b3834a 0x2cc01984590aaa 0x1eac1be83a9073e)) (q (w 0x1cc038809900aa 0x1e443248051010e 0x5ac3d5837d024e 0x49c074806100aa) (w 0x156138812e80a3 0xcf40fb82c501f9 0x27404d80430cb6 0x49c0288421020e))) (q (q (w 0x136c1c285048087 0x1941d2826880a3 0x30c1c284e480e7 0x1022028c05103b6) (w 0x3e204ec3f9070a 0xe1422840438086 0x6ec3e840b3887a 0x5d4059809d0002)) (q (w 0x14405f80b90182 0x2b405881b30226 0x2b60dc86c680a3 0xa405b87d10219) (w 0x2dc0db85d90162 0x1eaa028c051015a 0x144056c4a906fa 0x2ce3be835080a3)))) (q (q (q (w 0x19ca004c0750011 0xc5c3df40758396 0x3060e7851e8173 0x73206ac3630d05) (w 0x73c12240e98786 0x4061df83b081fb 0x1342012c02500f5 0x1e141a0403f807e)) (q (w 0x18ca085c12700f7 0x164a086c3a5073e 0x175208bc58506fa 0x2b407c81b7023e) (w 0x1ce13a8072823f 0x4ee05681a1024d 0x3e409d85710125 0x117a03dc12700f6))) (q (q (w 0xa04085413b8c76 0x9a413884fe82c7 0x190a0b3c06d074a 0xea41cf8677010e) (w 0x3e408f805102ce 0x59e085824900f6 0x125c269829f0da5 0xda42e784cb074a)) (q (w 0x10c0b384cd0412 0x7dc03d80ad00a2 0x58c093810b049a 0x24e04980f882c7) (w 0x58e0b182030216 0x59e23a849708d9 0x82416f8785059d 0x7dc121865105fe)))))) (q (q (q (q (q (w 0x5d433e83ee82eb 0x82c0ad816708da 0xe941d4839f04ce 0x118c237824d0492) (w 0x2b402881630f02 0x49c085807b023e 0x42c2668092815b 0x10c03d80ad02de)) (q (w 0x13fc13887268127 0x2b409d80930986 0x47c021810b0492 0x47c27d409380f6) (w 0x9c429a40ad8126 0x1982085c09300f6 0x5c013804d02a6 0x1e4135849f0672))) (q (q (w 0x49c19783a50752 0x1ec07c818700a2 0x143c027853500da 0x1ec1b48043098e) (w 0x11a408580ad0126 0x11ea013c4910126 0xdfc2724043844e 0xd8c235404d8ac6)) (q (w 0x33c272404f88e2 0xd4051842680a3 0x14005804a80f3 0x1ee24b858a8017) (w 0xd44049c0190e75 0x150c189857c8147 0xbbc01782f2815b 0x1be037853e805f)))) (q (q (q (w 0x33e260838309a9 0x6f2085c6ed09b1 0x9fc2ec87190302 0x5e41b482a30b9a) (w 0x80c03b411f868e 0x4ee15181bc824f 0x66402d8127023d 0x49e15a802e823f)) (q (w 0x54e1fc837f0821 0x66402d84df00ed 0xf54260411f823e 0x60a0adc4e107f2) (w 0x19a0b1c0190376 0x2f424840678526 0x7e40fa82f2817b 0x5d601581678206))) (q (q (w 0x18fa03bc37300ed 0x141c18c83b10666 0xd1416b850d0b76 0x4425f859b06de) (w 0x12fc158823504f2 0x142c20e800904f2 0x99a004c0950986 0x140a8401184e2)) (q (w 0x546105848a800b 0x1c72002c0710009 0x8e2038c0cd0f0a 0x14c374417b82e2) (w 0x7c00d85a480a7 0x7e0d186388037 0x5920bec2190509 0x98c118416582fe))))) (q (q (q (q (w 0x1cda0c0c4970476 0xbf43d041838032 0xb641dd8130832f 0x6763fe840e8263) (w 0x17aa0b5c16b0671 0x53e25f81d1029e 0x17aa0d0c341067d 0x9440a7803d0782)) (q (w 0x216042833e829f 0x31a0d1c14f0761 0x31e1a380f109be 0x924088816b06ed) (w 0x124401981410676 0x47c0a480c7007e 0xbf40134033804e 0xce3c28033058a))) (q (q (w 0x16aa01fc0bf0b55 0x8b413540c783d2 0xebc0328273015e 0xc4c3db41118756) (w 0x6de0a7828c82d7 0x197a0dcc225025d 0xad419f41bb829e 0x6fe19782ba837b)) (q (w 0xac20e5c14f03b9 0xd1c19f41cd829e 0x7461a5833e839f 0xdba0e9c14f06d9) (w 0x53c15741db829e 0x5260a4833e83bb 0x7620a5c14b067d 0xcbc15c41d9829e)))) (q (q (q (w 0x78632d833e83bf 0xcfa0f1c64b067d 0x1cb419f41e7853a 0x7de108833e83d3) (w 0xcfa0fcc66f067d 0x53c08c41fd8c82 0x8463e9833e8233 0x1fa020c32f0081)) (q (w 0x4f419f407f865e 0x69e19781a6827b 0x66210cc24f067d 0xcbc0114199865e) (w 0x6be19781ae8047 0x8a207ec14f01f9 0x7fc19f4223865e 0x89619b833e83ff))) (q (q (w 0xcfa113c649067d 0x17c419f417982f2 0x8b60a786ea8453 0xc7a06ac14f01a9) (w 0x53c0154239829e 0xcbc0a781608057 0x3c6078833e82c3 0xcfa06ec0dd067d)) (q (w 0xcbc3644107820e 0x9062f2833e847f 0x5d205ec32f0179 0x49c19f414f829e) (w 0x33e19780ce824f 0xcfa002c32f0009 0x1fac19f407780ee 0xce019833e82eb))))))) (q (q (q (q (q (q (w 0x68a0dcc32f0371 0x125c2704245861e 0x732126c4ef09ca 0x42c0d1424f847a) (w 0x6d60da87a28217 0x8b2109c213054d 0xd42364235846a 0x79c1098208806b)) (q (w 0x84e0de82bd05f2 0x43e10182c1021d 0x43a0dcc1b90a85 0x3fc126410f857e) (w 0x8f411640ff89ca 0x14602880fe849b 0x1e0878785000d 0x11f207fc3090a71))) (q (q (w 0xc3418a856901ea 0x43e0d182c3057e 0x11ba07fc0ff0ad9 0x8ec3db87d5008a) (w 0x14e40fb849108fa 0xafc075805b01ea 0x155c16182c10406 0x1a422640458ada)) (q (w 0x1cdc2ec81a50212 0x11f4096855706a2 0xb0c15f818701ea 0x116022856d0e6e) (w 0x14e40fb86970f6d 0xa5424881950492 0x80c022811f0332 0x1132022c3a50582)))) (q (q (q (w 0x424137828f0d86 0xb040fe822903c6 0x46c2ab87370586 0x15a41be8575070a) (w 0x32c154405b808a 0xd440d28109089a 0xdf42ba83850aae 0x1cdc2b884cd0ad2)) (q (w 0x46c02d80f903f2 0x176415f8045058a 0x1142b4837d0aea 0xbc1418638808b) (w 0xb1415f80eb0236 0xafc07884de80b7 0x1a6162804500b6 0xdf42b48287005d))) (q (q (w 0x16c14a80690952 0x1102022c2bf008a 0x14e4123806d026e 0xc9c3b681f30b56) (w 0xb0c16082050406 0x7e4266849106a2 0xa5a02dc2bf058a 0x1140d14069808a)) (q (w 0x32e2b8835106aa 0x32c078c3170a71 0x32e02d80c508fa 0x32c2de810f0f6d) (w 0xafc062857106aa 0x16c02283510582 0x11f407881a2818b 0x91a022c04506a2))))) (q (q (q (q (w 0xc9c3b68045026e 0x16c06284cd06c2 0xb0c16082050406 0x16e078847c808b) (w 0x16612080590529 0x12a439b81f30945 0x114274876d024a 0x176409d84de818b)) (q (w 0x1522062c0c50197 0x11406240f186be 0x11407f8068808b 0x1edc1b1854880d3) (w 0xd9c2a440c580d2 0x3142de80ff899a 0x31603482c1057e 0x31423e81f30fc9))) (q (q (w 0x1cdc27480cb0952 0x7e2022c0450ada 0x11416282bf01e2 0x162022c06901fe) (w 0x6421b84e9036e 0x162034c145008a 0x133421b806906c2 0x15a2034c0450032)) (q (w 0xdf41208295044a 0x1a603484a901d6 0xafc02d83050321 0x1a40d1405b8586) (w 0x11202dc56d00b6 0x6407f40698126 0x1a402d4093808a 0xc240db405b8126)))) (q (q (q (w 0x16c27480590a72 0x11400c856d0126 0x1db409c824680b3 0xb041028203064e) (w 0x11602280590586 0x16623080bf0835 0x82202bc04500ad 0x11413d405b808a)) (q (w 0x24e02282fc80d3 0x5a2062c0450f29 0x1141f440cb808a 0x3c6022811481d7) (w 0x28207fc0450335 0x1140fd40a1808a 0x43e02282e68213 0x1c4208ac0450485))) (q (q (w 0x114066412d808a 0x4e6022817c819b 0x7a038c04500e1 0x1140cb401f808a) (w 0x51602281b48277 0x622022c0450425 0x914287416980da 0x2e605c84b082fb)) (q (w 0x4e20b4c36702d1 0x72c1548125034a 0x5a4289413982de 0x7b4008416988ca) (w 0x1654287401183e2 0x149428b81ef03da 0x3fc3c282f282df 0x406c841e8323)))))) (q (q (q (q (q (w 0x16fa06cc50f0962 0x52c0f54195837a 0x107c0bf81650b4e 0x99c0c4827300c2) (w 0x64428e822106c6 0x3640f881ed032a 0x131400c84f70186 0x5bc059851702d2)) (q (w 0x5f206cc51308ca 0xcc290816f0166 0x1c28e40b381b2 0x2ce28980b306c6) (w 0x145c28983590021 0x364059852a81b3 0x12c418585248167 0x107c0bf870f01a2))) (q (q (w 0x18413782730a56 0x144c0c482670022 0x5a426281f103da 0xd740c440118756) (w 0x1312068c0b30a3a 0x34403081690196 0x3661af851281a3 0x4606880110a2d)) (q (w 0xdc292870107f9 0x2cc06c81a28297 0x5a4262801906a2 0x8f40a540118022) (w 0x7b411782330b2a 0xe9c28b80ef03de 0x131400880d10a1e 0x119428780b902d2)))) (q (q (q (w 0x37a008c1ef03da 0x3b40828167028e 0x6b416684908167 0x39c059811f03aa) (w 0xb1c0ef83a5074e 0x6bc12d80228173 0xe0c00c84db034e 0x37a068c1d5023e)) (q (w 0x32a03ec10500fa 0x8ca00dc07d0036 0x8e411d8547041a 0x87401b81250036) (w 0x1d1c2d2811d05ea 0x2e4068810301ea 0x6e16381df074e 0x14ca01bc0370259))) (q (q (w 0xf203ac42300ea 0x6e0cf811b0036 0x1f623d80bf0ac5 0x68a05cc0a301a9) (w 0x3560c980d18146 0x7a4143812b0341 0x5206cc1bd024e 0xa4429f40158146)) (q (w 0x11e206fc4010a86 0x60405740e78dee 0x9c40d4819d0612 0xa40e480e7039a) (w 0x124406f80a30922 0x3f206fc0150052 0x39e0c180610356 0x5413880290399))))) (q (q (q (q (w 0xfda076c4910eea 0x101c33b80ab01ce 0x22e051808b0626 0x68c0a980f10139) (w 0x8f41fc83ef0116 0x1dd41ac80ed0ed2 0x5400080290922 0x22e3d880a301be)) (q (w 0x68c04ec3090079 0x2ae051807706be 0x10c14c821b0895 0x68c13082310087) (w 0x9bc05580830612 0xa40e481cd03ba 0x2240e640838146 0x632044c0a30346))) (q (q (w 0x1c422740ab80e2 0x1f5404480ab0532 0x1eda021c04301ee 0x1ec4045831300e2) (w 0x5e436980688113 0x68c1af81cf00ee 0xa414780430112 0x22c08f87b10106)) (q (w 0x10e0518491002a 0x10c0ee823d00b9 0x563d880150052 0x10e051818f0865) (w 0xec33a80c10df1 0x93420a403b8146 0x94021803b08da 0x9600a80290922)))) (q (q (q (w 0xfac1fc80b507dd 0x562488015004a 0x127a012c16b01a1 0x28c0ac4029806e) (w 0xee0998506806f 0x444021c0a302c1 0x1574061854f085a 0x1a6014847c80bb)) (q (w 0x7342dc822b0085 0x2fc283801909a6 0x14fc216805d01f6 0x1762ae854f08ea) (w 0x1f0a03bc22b0399 0x28c05740838146 0x22e05181d88113 0x1982055c0a30cb1))) (q (q (w 0x28c32840af8146 0x4600883c8816b 0x18b2060c0a30a51 0x28c09440df8146) (w 0x3b6051867481cf 0x402074c0a301d1 0x28c11b40f58146 0x3ee051827c81ef)) (q (w 0x53a015c0a30055 0x28c0dd40fd8146 0x42e051810a8203 0xda051c0a30271) (w 0x1e401a411d8282 0x1561ac8054806b 0x44203cc3570b31 0xd5c0414125817e)))))))) (q (q (q (q (q (q (q (w 0x2611180088107 0x342093c36301a1 0x1fc068404f809e 0x4ce1be80d08253) (w 0x34209cc02301a1 0xb40e14147823e 0x169c069861b01b6 0x72016c00102fe)) (q (w 0x36e14d8103026e 0x118201dc1370075 0x342061c4db0186 0xe4068414b86f6) (w 0x10bc05f8478829f 0x51604c8144817f 0x15620a9c02701a1 0x30c272415983ca))) (q (q (w 0x58601f87c68187 0x1ba208ec11d004d 0x26435f41658126 0x1a8c27084450672) (w 0x19429a816d029a 0x47c02140998a66 0x105c1398490829b 0x55c03441698bd6)) (q (w 0x5b602080d082af 0x1cc0b7c331025d 0x5e60bb81a70046 0x5dc0b4816f04d1) (w 0x5f60aa847c82df 0x5bc28c846d0056 0x1112015c1770236 0x1d40188655013e)))) (q (q (q (w 0xac07e853508d2 0x5dc0bc802b8116 0x1040b481830eea 0xc61bd84a90236) (w 0x18400c81850189 0xc6248816d0062 0x8c15581710671 0x242314023819e)) (q (w 0x10dc04a802b09fe 0xdec25487750046 0x124403180430236 0x1582004c0410062) (w 0x1640d34023817e 0xdec1c1807d086e 0x6423f80230202 0x11e2004c009001e))) (q (q (w 0x97a011c543024a 0x11f40df81930416 0x2d421c82f904d6 0x104011823502ee) (w 0xac25e84a88057 0x16aa015c02302ee 0x3a402e802b00ca 0x8c1d3804102ee)) (q (w 0xae00481690922 0x9ac0ed82d704d9 0x5dc18b847d01de 0x158429a818b00ca) (w 0x12440c1802b08da 0xae004804102d2 0xc623c81110a85 0x1244018817108fd))))) (q (q (q (q (w 0x131a02cc0090056 0x18c24881250402 0x18602c80090056 0x6fc0a880f70325) (w 0x69404c40758146 0x131c03a84a9015e 0xe9c074812500ba 0xac248803100c6)) (q (w 0x1640b480410012 0x13ec21b81b880eb 0x5a403080750222 0x16424880090082) (w 0xc5c03440418b56 0x10423684cb0a6a 0x26004802b0922 0x26004803f0bd5))) (q (q (w 0xe00180cd02e9 0x4641a182490421 0x1a52015c1770d4e 0x1662be8041841a) (w 0x92409e834303a5 0x1860bb835900e6 0x5a40c185ab01a2 0xa8c31c407586b2)) (q (w 0x45409780150686 0xbe413b81e7016a 0x1bc135401585d2 0x2a203ec06506b2) (w 0x5403a807d04ba 0x1dd4248835902ee 0x11c2045c1690012 0x5404584750382)))) (q (q (q (w 0x1d41ac816902ee 0x5600487750922 0x5423180650149 0x1d41ac801902d2) (w 0x5600487750922 0x5dc060838700a9 0x2e2045c35901a2 0x136c27d850306fe)) (q (w 0x1d400a84a90116 0x12443ba80190012 0x1cdc01585aa802b 0x1dd400c8009002a) (w 0x61409d40158922 0x32203ac17d0032 0x38c032807500f2 0x3d401381490226))) (q (q (w 0x124400a873706b2 0x5600c80090eea 0x152011c0230aa5 0x441ef824b04a6) (w 0x234353826b002e 0x13840558089011e 0x194092802b091a 0x16ac01181770922)) (q (w 0x5a400a83ab0306 0x83c02d40118012 0x86410f81d10926 0x14640de8003027a) (w 0x5613585468007 0x6cc10680030ab1 0x1340398249002a 0x11b4032802b01a2)))))) (q (q (q (q (q (w 0x151c00481690a6a 0x4427f85610ba2 0x11405040038032 0x14d40c583090aba) (w 0x4428c800301ae 0xe00c800f0012 0x460de815101ed 0x37a00ac1350041)) (q (w 0xb240734017837a 0x7fc022806a8043 0x2402084cf098e 0x16bc08584c708be) (w 0x8e0b480030922 0x16bc011817301a1 0x162a011c0030922 0xdfc11d84a901e2))) (q (q (w 0x13cc2a180fb045a 0x974098853a8057 0x28c068806100fa 0x16ac0b4808b0952) (w 0x16bc00480910056 0xae01180030922 0x12a42a1804500f5 0x11e402c80d106fe)) (q (w 0x122a020c4f30a86 0x5400f4045838e 0x1bc24540158eae 0x7c16c81c4803f) (w 0x4340ed8343002a 0x5c40688011008a 0x440ae848a802b 0xac02080d1002a)))) (q (q (q (w 0x18c24885af02d2 0x8c001800903fe 0x7e07980d0802b 0x9a015c11d01a1) (w 0x5c40688113095e 0x16bc0118015003e 0x3aa00ac0030922 0x124400fc0ab010e)) (q (w 0x8e001801508be 0x124400480110ee9 0x46011800300c6 0x124403481550921) (w 0x1a4041853a8083 0x124400887750082 0xda008c5ab0046 0x9c21b8141012a))) (q (q (w 0x12442d780d1022e 0x3440bd8026806f 0x18c24885af006e 0x4401180150006) (w 0x11e40b8802a802b 0x16bc0118011002a 0x4600180630922 0x16ac2488125098d)) (q (w 0x5c010853a802b 0x37a00bc1710416 0x82c00b81930f0a 0x5408881710916) (w 0x2400885ab0062 0x2600180630922 0x132c23681570a69 0xc24880630012))))) (q (q (q (q (w 0x15a008c03f0013 0x584184847d0076 0x58c0a2804d01a2 0x3c01a809703ae) (w 0x124405885af0a6a 0xe00180090022 0x105a004c0770111 0x2f40a380038006)) (q (w 0x560a584a88023 0x46248801f0021 0x12441b180070f6d 0xcc053802e802f) (w 0x3443c2809301fe 0x51c008801f8006 0x422008c003002e 0x4fc27d401784b2))) (q (q (w 0x11fc02883090286 0x861d583a700ba 0x5e0c180ef002d 0xc00b80710041) (w 0x5e24880650022 0x5c23e80710101 0x34a00bc0110006 0x131a010c0ef042a)) (q (w 0x40c29980210052 0x1c402e82170612 0x4400b83a70006 0x1ec200bc0110362) (w 0x86259818b024a 0x1d1a00bc011002e 0x85a011c1650516 0x4400180d900e2)))) (q (q (q (w 0x16ac0088021002e 0x10dc0a6400f801e 0xd7c00a84910006 0x11fa008c00f0922) (w 0x3c00c849106ce 0x7c08f401581a2 0xc0088015074a 0x1ec4038809c8023)) (q (w 0x81a001c0110006 0x4400780e50242 0x19a001c4170006 0x50c248806d0012) (w 0x3e01484ca8013 0x32c12b804b0b49 0x41437f81030166 0x4b4005823e8023))) (q (q (w 0x2e08187470516 0x124400881df02b6 0x1c8c179401583be 0x12c087801303ea) (w 0x160828003000a 0x2b413880090df5 0x61c1c180050252 0x1c0ef8491002a)) (q (w 0x2a002c0030002 0x427280098022 0x1fc0ef81b70006 0x1600380050316) (w 0x40c2f480b30039 0x4dc02b4011826e 0x4e0018001000a 0x13ac270801b0171))))))) (q (q (q (q (q (w 0x12402940158922 0x1d1c05980cb0516 0x400a810502ce 0x48a00ac1df0006) (w 0x3627984e1001a 0x50401e849700cd 0xa2c3ba86e904e2 0xc000800d0e8e)) (q (w 0x4c00a849103be 0x12440078007000a 0x1c0018001002a 0x3940db8013000a) (w 0x16003807f0026 0xa8401680db0015 0x2e0ef800302ce 0x1ec408f807f0049))) (q (q (w 0xc00080050016 0x1fc0a3400b800e 0x1c002800b01ca 0x77c00180010046) (w 0x180c09c4005800e 0x2e002800700fe 0x2c00881870011 0x1c0ef80030002)) (q (w 0x1d1c10e872e8013 0x400280090016 0x1600381df0006 0x46c003807f01a9) (w 0x1f5c05b4005800a 0xdec1c184a90186 0x1400180010236 0x2ea004c0070252)))) (q (q (q (w 0x1c00481e50626 0x62c0044005800a 0x57c002c007000a 0x3940cc80d08013) (w 0x24003849106be 0x12441bd80428017 0x10dc254800901ca 0x1600280070016)) (q (w 0x682004c1270ab1 0x1e140498191050e 0x49c203400b800a 0x352006c16b01da) (w 0x3e400385ad0016 0x11c096400f8016 0x101c132824e8023 0x14ec1ec8011001a))) (q (q (w 0x86408f849106c6 0x14003800b00be 0x4007817f0b4e 0x47c0c980d10006) (w 0x13c00780070016 0x1c005811f0326 0x64c2488009001e 0x3c08f80070016)) (q (w 0x1c0058193029e 0x562004c00f023e 0x3c08f8009024e 0x1244003800b0326) (w 0x78414482268013 0x3600280e101ba 0x1ce4006809b020d 0x400281490386))))) (q (q (w 0x26004847f0006 0x2400180290001 0x17ac06385ab0922 0x4ac00581528013) (w 0x1e143bb808501ca 0xe40018001000a 0x60048019000e 0x2c3d581930265)) (w 0x12a400c80070072 0x48001086e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h84 h86 h90 h95 h109 h111 h125 h128 h136
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1736 98),(R Z3906 u103 103),(R (R u1 Z18 1) u2 2)⟩,⟨Z615,(R u111 (R u109 Z2303 109) 111),Z3985,Z615⟩,⟨Z1063,(R Z2804 u86 86),Z4072,Z1063⟩,⟨Z1439,(R u63 Z3135 63),Z4158,Z1439⟩⟩,⟨⟨(R u65 Z130 65),(R u109 Z1898 109),Z3927,(R u65 Z130 65)⟩,⟨Z701,(R u109 Z2364 109),Z4011,Z701⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2884 u184 184),Z4093,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3233 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z315,Z2031,Z3947,Z315⟩,⟨Z786,(R u98 (R u82 Z2583 82) 98),Z4034,Z786⟩,⟨Z1235,(R (R Z2964 u123 123) u125 125),(R Z4111 u103 103),Z1235⟩,⟨(R (R Z1551 u86 86) u90 90),(R u63 Z3272 63),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨Z512,Z2178,(R Z3965 u79 79),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),Z2681,(R Z4053 u103 103),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1370,(R u63 Z3031 63),(R Z4139 u112 112),Z1370⟩,⟨Z1646,Z3747,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R Z1745 u66 66) 98),Z3913,(R u65 Z27 65)⟩,⟨Z620,(R u111 (R u109 Z2315 109) 111),Z3991,Z620⟩,⟨(R Z1070 u86 86),(R u63 Z2814 63),Z4076,(R Z1070 u86 86)⟩,⟨Z1456,Z3185,Z4162,Z1456⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1950 98),Z3933,(R u65 Z226 65)⟩,⟨Z722,(R Z2381 u112 112),Z4016,Z722⟩,⟨Z1187,(R (R Z2907 u119 119) u128 128),Z4098,Z1187⟩,⟨Z1502,(R u63 Z3240 63),Z1502,Z1502⟩⟩,⟨⟨Z332,Z2064,(R Z3952 u112 112),Z332⟩,⟨Z792,Z2613,(R Z4039 u107 107),Z792⟩,⟨Z1274,Z2994,(R Z4117 u107 107),Z1274⟩,⟨(R u63 Z1562 63),Z3327,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z525,(R (R Z2193 u47 47) u171 171),(R (R Z3969 u79 79) u103 103),Z525⟩,⟨Z934,Z2700,Z4058,Z934⟩,⟨(R (R Z1393 u95 95) u123 123),Z3071,Z4144,(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3868,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1794 u103 103) u107 107),Z3917,(R u65 Z31 65)⟩,⟨(R Z643 u45 45),Z2341,(R Z3996 u107 107),(R Z643 u45 45)⟩,⟨Z1139,(R u63 Z2821 63),(R Z4080 u103 103),Z1139⟩,⟨(R Z1470 u157 157),Z3221,Z4166,(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1983 u47 47) u167 167),Z3939,(R u65 Z239 65)⟩,⟨Z777,(R (R Z2460 u47 47) u176 176),Z4020,Z777⟩,⟨Z1202,Z2918,Z4102,Z1202⟩,⟨Z1514,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z2122 34),Z3956,(R u65 Z443 65)⟩,⟨Z814,(R (R Z2642 u119 119) u123 123),Z4045,Z814⟩,⟨(R Z1286 u90 90),(R Z3016 u90 90),(R Z4121 u107 107),(R Z1286 u90 90)⟩,⟨(R u63 Z1571 63),Z3495,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z546,Z2229,(R Z3975 u79 79),Z546⟩,⟨Z963,(R (R Z2748 u119 119) u125 125),Z4062,Z963⟩,⟨Z1404,Z3111,Z4150,Z1404⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3898,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1837 98),Z3923,(R u65 Z117 65)⟩,⟨(R u109 Z654 109),Z2345,Z4007,(R u109 Z654 109)⟩,⟨(R Z1155 u151 151),Z2865,(R Z4086 u112 112),(R Z1155 u151 151)⟩,⟨Z1479,(R (R Z3225 u125 125) u128 128),Z1479,Z1479⟩⟩,⟨⟨Z308,Z2016,Z3943,Z308⟩,⟨Z781,Z2538,Z4027,Z781⟩,⟨Z1228,Z2958,(R Z4107 u103 103),Z1228⟩,⟨Z1536,(R u63 Z3268 63),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),Z3960,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2652,Z4049,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1364 u155 155),(R u63 Z3024 63),(R Z4135 u112 112),(R Z1364 u155 155)⟩,⟨(R Z1629 u160 160),Z3613,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨Z598,Z2242,(R Z3979 u79 79),Z598⟩,⟨(R u18 Z972 18),Z2781,Z4066,(R u18 Z972 18)⟩,⟨Z1418,(R (R Z3122 u123 123) u128 128),Z4154,Z1418⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3902,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1737 98),(R Z3909 u112 112),(R u65 Z24 65)⟩,⟨Z616,(R u111 (R u109 Z2304 109) 111),Z3986,Z616⟩,⟨Z1064,(R Z2805 u86 86),Z4073,Z1064⟩,⟨(R (R Z1444 u84 84) u90 90),(R u63 Z3137 63),Z4159,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z172,(R u98 Z1937 98),(R Z3928 u103 103),Z172⟩,⟨Z713,(R u109 Z2365 109),Z4012,Z713⟩,⟨(R (R Z1181 u95 95) u119 119),Z2897,Z4094,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3236 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z317,Z2053,Z3948,Z317⟩,⟨Z787,(R u98 (R u82 Z2586 82) 98),Z4035,Z787⟩,⟨Z1248,Z2965,(R Z4112 u103 103),Z1248⟩,⟨(R (R Z1552 u86 86) u90 90),(R u63 Z3274 63),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨Z518,Z2179,(R Z3966 u79 79),Z518⟩,⟨(R u18 (R Z900 u2 2) 18),Z2690,(R Z4054 u107 107),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3035 63),(R Z4140 u112 112),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3756,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1746,Z3914,(R u65 Z28 65)⟩,⟨Z621,(R u111 (R u109 Z2317 109) 111),Z3992,Z621⟩,⟨(R Z1072 u86 86),(R u63 Z2815 63),Z4077,(R Z1072 u86 86)⟩,⟨Z1457,Z3187,Z4163,Z1457⟩⟩,⟨⟨(R u65 Z231 65),Z1968,Z3935,(R u65 Z231 65)⟩,⟨(R (R Z747 u47 47) u143 143),(R (R Z2456 u47 47) u176 176),Z4017,(R (R Z747 u47 47) u143 143)⟩,⟨Z1190,(R (R Z2909 u119 119) u128 128),Z4099,Z1190⟩,⟨Z1503,(R u63 Z3241 63),Z1503,Z1503⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z2089 u45 45),Z3953,(R (R Z348 u79 79) u103 103)⟩,⟨Z793,(R Z2616 u179 179),(R Z4041 u112 112),Z793⟩,⟨Z1277,Z2997,(R Z4118 u107 107),Z1277⟩,⟨(R u63 Z1563 63),Z3328,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z530,(R (R Z2195 u47 47) u171 171),(R (R Z3970 u79 79) u107 107),Z530⟩,⟨Z935,(R Z2722 u181 181),Z4059,Z935⟩,⟨Z1394,(R Z3092 u188 188),Z4145,Z1394⟩,⟨Z1659,Z3895,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1826 98),Z3918,(R u65 Z32 65)⟩,⟨(R u109 Z651 109),Z2342,(R Z4000 u112 112),(R u109 Z651 109)⟩,⟨(R Z1151 u151 151),(R u63 Z2823 63),(R Z4081 u107 107),(R Z1151 u151 151)⟩,⟨(R Z1471 u157 157),Z3222,Z4167,(R Z1471 u157 157)⟩⟩,⟨⟨Z288,(R (R Z1984 u47 47) u167 167),(R Z3940 u79 79),Z288⟩,⟨Z778,Z2499,Z4021,Z778⟩,⟨Z1216,Z2919,(R (R Z4103 u103 103) u107 107),Z1216⟩,⟨Z1516,(R u63 Z3265 63),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z2125 34),Z3957,(R u65 Z446 65)⟩,⟨Z815,(R (R Z2645 u119 119) u123 123),Z4046,Z815⟩,⟨(R u18 Z1293 18),(R Z3017 u90 90),(R Z4122 u107 107),(R u18 Z1293 18)⟩,⟨(R u63 Z1572 63),Z3496,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2230,(R Z3976 u79 79),(R (R Z560 u79 79) u107 107)⟩,⟨(R Z964 u84 84),(R (R Z2752 u119 119) u125 125),Z4063,(R Z964 u84 84)⟩,⟨Z1407,(R (R Z3118 u123 123) u128 128),Z4151,Z1407⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3899,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1839 98),Z3924,(R u65 Z125 65)⟩,⟨(R u109 Z663 109),(R Z2354 u45 45),Z4008,(R u109 Z663 109)⟩,⟨Z1156,Z2869,Z4090,Z1156⟩,⟨Z1490,(R (R Z3226 u125 125) u128 128),Z1490,Z1490⟩⟩,⟨⟨Z309,Z2019,Z3944,Z309⟩,⟨Z782,Z2539,Z4030,Z782⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z2959 u123 123) u125 125),(R Z4108 u103 103),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1542,(R u63 Z3269 63),Z1542,Z1542⟩⟩,⟨⟨Z486,(R u98 Z2158 98),(R Z3962 u79 79),Z486⟩,⟨(R u82 (R u65 Z859 65) 82),Z2670,Z4050,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1366 u155 155),(R u63 Z3025 63),(R Z4136 u112 112),(R Z1366 u155 155)⟩,⟨(R Z1630 u160 160),Z3639,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨Z603,Z2265,(R Z3980 u79 79),Z603⟩,⟨(R u18 Z985 18),Z2782,(R Z4067 u103 103),(R u18 Z985 18)⟩,⟨Z1426,(R u63 Z3125 63),Z4155,Z1426⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3903,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1740 98),Z3911,(R u65 Z25 65)⟩,⟨Z617,(R u111 (R u109 Z2306 109) 111),Z3988,Z617⟩,⟨Z1065,(R u63 Z2808 63),Z4074,Z1065⟩,⟨(R (R Z1446 u84 84) u90 90),(R u63 Z3139 63),Z4160,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1943 98),(R Z3929 u107 107),(R (R Z190 u66 66) u84 84)⟩,⟨Z720,Z2374,Z4014,Z720⟩,⟨Z1182,Z2898,Z4095,Z1182⟩,⟨Z1500,(R u63 Z3237 63),Z1500,Z1500⟩⟩,⟨⟨Z320,Z2056,(R Z3949 u103 103),Z320⟩,⟨Z789,(R u98 (R u82 Z2587 82) 98),Z4036,Z789⟩,⟨Z1260,Z2966,(R Z4113 u103 103),Z1260⟩,⟨(R u63 Z1557 63),Z3321,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z519,Z2180,(R Z3967 u79 79),Z519⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R Z2696 u84 84),(R Z4056 u112 112),(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3036 63),Z4142,(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3794,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1763,Z3915,(R u65 Z29 65)⟩,⟨Z630,(R (R u109 Z2327 109) u125 125),(R Z3993 u103 103),Z630⟩,⟨Z1129,(R u63 Z2817 63),Z4078,Z1129⟩,⟨Z1467,(R Z3200 u190 190),Z4164,Z1467⟩⟩,⟨⟨(R u65 Z232 65),Z1977,Z3936,(R u65 Z232 65)⟩,⟨(R (R Z748 u47 47) u143 143),(R (R Z2458 u47 47) u176 176),Z4018,(R (R Z748 u47 47) u143 143)⟩,⟨Z1191,(R (R Z2910 u119 119) u128 128),Z4100,Z1191⟩,⟨Z1504,(R u63 Z3243 63),Z1504,Z1504⟩⟩,⟨⟨(R u1 Z423 1),(R u109 Z2096 109),Z3954,(R u1 Z423 1)⟩,⟨Z795,(R Z2619 u179 179),Z4043,Z795⟩,⟨(R Z1282 u90 90),Z3003,(R Z4119 u107 107),(R Z1282 u90 90)⟩,⟨(R u63 Z1568 63),Z3445,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z531,(R (R Z2196 u47 47) u171 171),(R (R Z3972 u79 79) u112 112),Z531⟩,⟨Z960,Z2736,Z4060,Z960⟩,⟨Z1400,(R Z3094 u188 188),Z4146,Z1400⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3896,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1827 98),(R Z3919 u79 79),(R (R u65 Z34 65) u66 66)⟩,⟨Z652,Z2343,Z4002,Z652⟩,⟨(R Z1153 u151 151),(R u63 Z2824 63),(R Z4082 u107 107),(R Z1153 u151 151)⟩,⟨(R Z1473 u157 157),Z3223,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2011,Z3941,(R (R Z296 u66 66) u86 86)⟩,⟨Z779,Z2525,(R Z4023 u107 107),Z779⟩,⟨Z1217,(R Z2934 u185 185),(R (R Z4105 u103 103) u112 112),Z1217⟩,⟨Z1529,(R u63 Z3266 63),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z2134 34),Z3958,(R u65 Z447 65)⟩,⟨Z820,(R (R Z2646 u119 119) u123 123),Z4047,Z820⟩,⟨Z1341,(R u63 Z3019 63),(R Z4123 u107 107),Z1341⟩,⟨(R u63 Z1573 63),Z3560,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z565,Z2233,(R Z3977 u79 79),Z565⟩,⟨(R Z966 u84 84),Z2753,Z4064,(R Z966 u84 84)⟩,⟨Z1412,(R (R Z3119 u123 123) u128 128),Z4152,Z1412⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3900,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1852,Z3925,(R u65 Z126 65)⟩,⟨(R u109 Z664 109),(R u109 Z2361 109),Z4009,(R u109 Z664 109)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2874,Z4091,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z310,Z2020,Z3945,Z310⟩,⟨Z783,(R u34 (R u18 Z2557 18) 34),Z4032,Z783⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2960 u123 123) u125 125),(R Z4109 u103 103),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z1547 u86 86) u90 90),(R u63 Z3270 63),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨Z498,(R u98 Z2160 98),(R Z3963 u79 79),Z498⟩,⟨(R u82 (R u65 Z862 65) 82),Z2678,Z4051,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1367 u155 155),(R u63 Z3029 63),(R Z4137 u112 112),(R Z1367 u155 155)⟩,⟨(R Z1631 u160 160),Z3641,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨Z612,Z2269,Z3982,Z612⟩,⟨Z1023,Z2787,(R Z4068 u107 107),Z1023⟩,⟨Z1427,(R u63 Z3126 63),Z4156,Z1427⟩,⟨(R u98 Z1731 98),Z3904,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1742 98),Z3912,(R u65 Z26 65)⟩,⟨Z618,(R u111 (R u109 Z2313 109) 111),Z3990,Z618⟩,⟨Z1069,(R u63 Z2811 63),Z4075,Z1069⟩,⟨Z1447,Z3184,Z4161,Z1447⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1944 98),(R Z3931 u112 112),(R u1 Z205 1)⟩,⟨Z721,Z2375,Z4015,Z721⟩,⟨Z1184,(R (R Z2906 u119 119) u128 128),Z4096,Z1184⟩,⟨Z1501,(R u63 Z3238 63),Z1501,Z1501⟩⟩,⟨⟨Z329,(R (R Z2059 u103 103) u112 112),(R Z3950 u107 107),Z329⟩,⟨Z790,Z2594,(R Z4038 u103 103),Z790⟩,⟨Z1273,Z2992,(R (R Z4115 u107 107) u112 112),Z1273⟩,⟨(R u63 Z1560 63),Z3325,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z522,(R (R Z2191 u47 47) u171 171),(R Z3968 u79 79),Z522⟩,⟨Z917,(R Z2699 u84 84),Z4057,Z917⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3037 63),Z4143,(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3854,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1782,Z3916,(R u65 Z30 65)⟩,⟨Z632,Z2329,(R Z3994 u103 103),Z632⟩,⟨Z1135,(R u63 Z2820 63),(R Z4079 u103 103),Z1135⟩,⟨(R Z1469 u157 157),(R Z3201 u190 190),Z4165,(R Z1469 u157 157)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1979 u47 47) u167 167),Z3938,(R u65 Z237 65)⟩,⟨(R (R Z749 u47 47) u143 143),(R (R Z2459 u47 47) u176 176),Z4019,(R (R Z749 u47 47) u143 143)⟩,⟨Z1192,Z2912,Z4101,Z1192⟩,⟨Z1512,(R u63 Z3245 63),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z440 65),(R u109 Z2109 109),Z3955,(R u65 Z440 65)⟩,⟨Z796,(R (R Z2641 u119 119) u123 123),Z4044,Z796⟩,⟨(R Z1285 u90 90),(R Z3015 u90 90),(R Z4120 u107 107),(R Z1285 u90 90)⟩,⟨(R u63 Z1569 63),Z3489,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z541,Z2223,(R Z3974 u79 79),Z541⟩,⟨Z961,(R (R Z2747 u119 119) u125 125),Z4061,Z961⟩,⟨Z1401,(R Z3096 u188 188),Z4148,Z1401⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3897 u79 79),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1828 98),Z3921,(R u1 Z101 1)⟩,⟨(R u109 Z653 109),Z2344,Z4006,(R u109 Z653 109)⟩,⟨(R Z1154 u151 151),(R u63 Z2826 63),(R Z4085 u112 112),(R Z1154 u151 151)⟩,⟨Z1478,(R (R Z3224 u125 125) u128 128),Z1478,Z1478⟩⟩,⟨⟨Z300,Z2013,Z3942,Z300⟩,⟨Z780,Z2537,(R Z4025 u112 112),Z780⟩,⟨Z1218,Z2948,(R Z4106 u103 103),Z1218⟩,⟨Z1530,(R u63 Z3267 63),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),Z3959,(R u65 Z449 65)⟩,⟨(R (R Z827 u79 79) u112 112),Z2647,Z4048,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1363 u155 155),(R u63 Z3023 63),(R Z4134 u112 112),(R Z1363 u155 155)⟩,⟨Z1606,Z3582,Z1606,Z1606⟩⟩,⟨⟨Z597,Z2240,(R Z3978 u79 79),Z597⟩,⟨(R Z967 u84 84),Z2755,Z4065,(R Z967 u84 84)⟩,⟨Z1413,(R (R Z3120 u123 123) u128 128),Z4153,Z1413⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3901,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z1886 109),Z3926,(R u65 Z128 65)⟩,⟨Z681,(R u109 Z2363 109),Z4010,Z681⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2883 u184 184),Z4092,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3232 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z314,Z2021,Z3946,Z314⟩,⟨Z784,(R u98 (R u82 Z2577 82) 98),Z4033,Z784⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2961 u123 123) u125 125),(R Z4110 u103 103),(R (R Z1234 u84 84) u86 86)⟩,⟨(R (R Z1548 u86 86) u90 90),(R u63 Z3271 63),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z2163 98),(R Z3964 u79 79),(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2679,Z4052,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1369,(R u63 Z3030 63),(R Z4138 u112 112),Z1369⟩,⟨Z1643,Z3706,Z1643,Z1643⟩⟩,⟨⟨Z614,(R (R Z2271 u107 107) u112 112),Z3984,Z614⟩,⟨Z1038,Z2793,(R Z4070 u112 112),Z1038⟩,⟨Z1430,(R u63 Z3128 63),Z4157,Z1430⟩,⟨(R u98 Z1732 98),Z3905,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
