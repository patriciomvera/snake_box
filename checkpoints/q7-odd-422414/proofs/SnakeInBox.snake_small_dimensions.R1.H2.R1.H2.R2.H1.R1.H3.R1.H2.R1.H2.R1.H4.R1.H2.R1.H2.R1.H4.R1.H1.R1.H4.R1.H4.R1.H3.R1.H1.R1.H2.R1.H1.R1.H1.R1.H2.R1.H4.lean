import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 30239724199943) (lf 7315497035) (lf 7986667575)) (node (lf 113809185431691) (lf 11745419407) (lf 16443416787) (lf 3350935)) (node (lf 47832447000599) (lf 531455546046693414) (lf 778271) (lf 95667980976156)) (node (lf 121506572230797) (lf 105565599940766) (lf 132507057873101) (lf 16912449590))) (node (node (lf 13355835527) (lf 15637749897) (lf 61028197523471) (lf 8255332443)) (node (lf 7600842271574514024582) (lf 132503030849705) (lf 4353854987594686316566) (lf 3318163)) (node (lf 1253401) (lf 1531963) (lf 16309379299) (lf 10603749406)) (node (lf 423355409148067854) (lf 630857) (lf 7584210991) (lf 131954281152576))) (node (node (lf 9597722763) (lf 129205167022219) (lf 5436465169) (lf 139104597409980)) (node (lf 7674638247921714299016) (lf 1466419) (lf 14564384981) (lf 86871082516496)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 1621353596925313064) (lf 14362001443)) (node (lf 35736342732825) (lf 118211393151111) (lf 132506990739632) (lf 14362034262))) (node (node (lf 95118293082253) (lf 61026184060967) (lf 1080978823225868432) (lf 1056893)) (node (lf 14161436819) (lf 12685058227) (lf 6241869901) (lf 10939990040)) (node (lf 102814874558611) (lf 139101174472885) (lf 4501501008774590709802) (lf 11677679662)) (node (lf 352291) (lf 15638012041) (lf 2007157) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 783718705347707014) (lf 13758980237) (lf 15638143161)) (node (lf 96217938927759) (lf 62125695688745) (lf 14564368533) (lf 3260741)) (node (lf 47832446984199) (lf 1515577) (lf 6376054863) (lf 113260167282716)) (node (lf 121508719730829) (lf 576496490458251296) (lf 130307900154029) (lf 117660227125306))) (node (node (lf 7305658333200028598407) (lf 58827026571307) (lf 4058707078016750108686) (lf 8255135803)) (node (lf 88520417992841) (lf 106114751766673) (lf 118211661586583) (lf 3342691)) (node (lf 119307280507029) (lf 549472143847800858) (lf 893029) (lf 128653464518686)) (node (lf 10671579279) (lf 1745101) (lf 13503521126143666798638) (lf 14362001475))) (node (node (lf 10403045515) (lf 3020251149) (lf 7583965201) (lf 1056891)) (node (lf 1204243) (lf 102816485367955) (lf 14564384921) (lf 102264245534736)) (node (lf 32437673631771) (lf 68723839311925) (lf 1908937) (lf 15704809578)) (node (lf 2214797329) (lf 5436416071) (lf 1990771) (lf 133055269191766))) (node (node (lf 1171471) (lf 495422350444281894) (lf 133605092925651) (lf 1056833)) (node (lf 117108257235091) (lf 12416622741) (lf 8389369941) (lf 105563317338136)) (node (lf 711654513434574986) (lf 139100905971869) (lf 129207851638955) (lf 133052584837166)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 16980549875) (lf 1466531)))) (node (node (node (lf 4764852231) (lf 12416524455) (lf 15906611405) (lf 134155989614776)) (node (lf 113811198697611) (lf 62126769446957) (lf 9003002018649834406036) (lf 3211591)) (node (lf 87421443301511) (lf 106115288703129) (lf 576512435524665424) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 12953526449) (lf 139104127393965) (lf 131953878499386))) (node (node (lf 110511187435657) (lf 96218878664843) (lf 113813078204559) (lf 4722929499901061333052)) (node (lf 114910844559503) (lf 132504104607913) (lf 118211594469526) (lf 3285391)) (node (lf 119309428007063) (lf 103916399648939) (lf 15637995687) (lf 11677319203)) (node (lf 18144022470681) (lf 12027664485213765386246) (lf 4722875450107926216752) (lf 16241279043))) (node (node (lf 13624369291) (lf 12685025453) (lf 114912858284177) (lf 1007735)) (node (lf 10403094675) (lf 837768498751226002) (lf 67626206978123) (lf 9664413712)) (node (lf 50029859659795) (lf 106115557187741) (lf 16175145129) (lf 16241680498)) (node (lf 88521357631633) (lf 14564270279) (lf 134706483716307) (lf 16107044954))) (node (node (lf 43433863553039) (lf 97318524510375) (lf 133055269994707) (lf 3293443)) (node (lf 117108525703317) (lf 16443154581) (lf 139103053652125) (lf 10201284632)) (node (lf 837756402512576650) (lf 9298010295745849426076) (lf 129758144315562) (lf 548918)) (node (lf 1417379) (lf 129206509461643) (lf 139104664576181) (lf 1417379)))) (node (node (node (lf 11208302727) (lf 11879653513) (lf 1695823) (lf 8389615723)) (node (lf 6420178585566483398790) (lf 106114751783085) (lf 65426781003799) (lf 3244363)) (node (lf 118208171532423) (lf 12953526441) (lf 576512435256164384) (lf 95668115193886)) (node (lf 18144022454295) (lf 581699) (lf 1135037413930401964) (lf 113262583201856))) (node (node (lf 1138699) (lf 129204227498123) (lf 114363102445710) (lf 139104664527037)) (node (lf 114910844559497) (lf 8855301943827497320616) (lf 5973401625) (lf 3187075)) (node (lf 119309428072601) (lf 1548349) (lf 127558517047462) (lf 12482723875)) (node (lf 2214846489) (lf 14430052551) (lf 132507057856689) (lf 128656685744206))) (node (node (lf 86321394720907) (lf 15906349229) (lf 1080978823360118984) (lf 974943)) (node (lf 12013723795) (lf 1089973376418857106) (lf 4501428942933745811482) (lf 138548129792016)) (node (lf 50031738707987) (lf 103916399599773) (lf 61030076801099) (lf 105564793733166)) (node (lf 106113677893777) (lf 15638077641) (lf 134156727894226) (lf 16241279077))) (node (node (lf 43432789794823) (lf 97318524477583) (lf 6241853525) (lf 3178789)) (node (lf 17044108140563) (lf 65424633258023) (lf 138553297830044) (lf 133051108442136)) (node (lf 86322065875085) (lf 1581215) (lf 68727060930667) (lf 827446)) (node (lf 1482925) (lf 128656686538890) (lf 139104664330421) (lf 1482925))))) (node (node (node (node (lf 1138823) (lf 11745435815) (lf 14027432139) (lf 16443580633)) (node (lf 87420906365063) (lf 792729753094504590) (lf 14295916693) (lf 3178821)) (node (lf 30238650327059) (lf 531455546046693398) (lf 6376087639) (lf 10469425180)) (node (lf 121508719763613) (lf 1581121) (lf 132507057873069) (lf 105565599039546))) (node (node (lf 11208417415) (lf 8560118009301034123400) (lf 4058707078566841499718) (lf 8255332411)) (node (lf 79724190736521) (lf 106114751783057) (lf 119311441748167) (lf 3195235)) (node (lf 48932092911641) (lf 33539064422427) (lf 133056612294818) (lf 113260301500446)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 7449960527) (lf 133053792796736))) (node (node (lf 10403029131) (lf 6862972516324592599178) (lf 62127843434513) (lf 139104597278908)) (node (lf 7674638256168252850316) (lf 32439284441139) (lf 119311441764505) (lf 10939924496)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 1974505) (lf 14362632278)) (node (lf 2214830105) (lf 13893165191) (lf 132506990543024) (lf 14362124374))) (node (node (lf 112710479126669) (lf 61026184060943) (lf 1728595) (lf 8658067521)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 8389369947) (lf 95667712540696)) (node (lf 102814874558603) (lf 106115557073053) (lf 130307900334283) (lf 11677769774)) (node (lf 811043) (lf 8560262142083443769480) (lf 68727329415253) (lf 133057014022256)))) (node (node (node (lf 1335435) (lf 1384489) (lf 14832771277) (lf 16376463576)) (node (lf 113810124972175) (lf 35737416622097) (lf 16443482325) (lf 3293509)) (node (lf 84023517546404981246148614) (lf 35737953558581) (lf 6376054815) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 576496490189815840) (lf 139104396091597) (lf 12482986042))) (node (node (lf 84122371432583) (lf 58827831894059) (lf 114912858300615) (lf 2072701)) (node (lf 97316511015049) (lf 132504104607917) (lf 118761685926086) (lf 3309929)) (node (lf 101715631349911) (lf 549471593488007194) (lf 958565) (lf 131951999451166)) (node (lf 10671546511) (lf 14228750536) (lf 1974385) (lf 737347))) (node (node (lf 11476787339) (lf 11879686315) (lf 132505178595533) (lf 1056887)) (node (lf 1812127763) (lf 133603213615283) (lf 14564368537) (lf 105562780467216)) (node (lf 50029859676187) (lf 68723839311917) (lf 1908905) (lf 16107044899)) (node (lf 4362346521) (lf 7047094345) (lf 4501537042520553046098) (lf 138552827412566))) (node (node (lf 17043571204107) (lf 495422350444281870) (lf 118211795902611) (lf 3162371)) (node (lf 99516339626131) (lf 16443187381) (lf 8389369933) (lf 10201096216)) (node (lf 837756402579759250) (lf 139100905906333) (lf 129758144512202) (lf 138550143057966)) (node (lf 1859747) (lf 129206509478091) (lf 16443662549) (lf 1859747)))) (node (node (node (lf 4764917767) (lf 11342766217) (lf 14832738445) (lf 15571026104)) (node (lf 113810124955783) (lf 35737416572945) (lf 1761367) (lf 3342663)) (node (lf 118208171548823) (lf 12953526453) (lf 423388948413939744) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 12953526433) (lf 1135039063399416012) (lf 133053390143546))) (node (node (lf 110512261177481) (lf 129204361732267) (lf 114363102478534) (lf 4722929499901061201980)) (node (lf 97316510998665) (lf 132503030800529) (lf 1777753) (lf 3277173)) (node (lf 101715094446217) (lf 12550824107) (lf 15235342503) (lf 11678277678)) (node (lf 35736342749213) (lf 118211393167559) (lf 4722875450107926020144) (lf 16912449603))) (node (node (lf 13624500363) (lf 11879686285) (lf 132505178595473) (lf 1007727)) (node (lf 12013707411) (lf 1089973376486105250) (lf 67626206978075) (lf 128652524994576)) (node (lf 32437673615371) (lf 139101174472891) (lf 132506789159081) (lf 16912769148)) (node (lf 88521357598865) (lf 15638012103) (lf 134706483716275) (lf 16241279066))) (node (node (lf 25840603750411) (lf 11879702699) (lf 117661972979858) (lf 3326211)) (node (lf 954862087250813074) (lf 9002857885867424759956) (lf 138553297895628) (lf 10201374744)) (node (lf 33537319477275) (lf 9298023808193998979228) (lf 1062978719843958954) (lf 13825065014)) (node (lf 1482915) (lf 128656686547147) (lf 16980549845) (lf 1482915)))) (node (node (node (lf 13355786375) (lf 15637815465) (lf 61028331806795) (lf 8389615707)) (node (lf 7600842263877932630150) (lf 97318524526737) (lf 4353854988144777773126) (lf 3342667)) (node (lf 711652314142883974) (lf 12953526425) (lf 1859683) (lf 10603642910)) (node (lf 423355959239458838) (lf 614467) (lf 1135039063399170220) (lf 117660629778496))) (node (node (lf 2885787659) (lf 102816082649227) (lf 113813011087502) (lf 139104664395965)) (node (lf 114910844690577) (lf 8855234388183685070992) (lf 5973385241) (lf 3219847)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 15570878630) (lf 12483584058)) (node (lf 35736342749201) (lf 118210990497927) (lf 132507057660081) (lf 131955220676686))) (node (node (lf 112709673787531) (lf 15906218125) (lf 941365585509941392) (lf 909407)) (node (lf 14161207443) (lf 7852171315) (lf 4501428942383386017818) (lf 85772107743256)) (node (lf 50031738707979) (lf 139100906021037) (lf 4501501009324950700106) (lf 11677491246)) (node (lf 106113677861009) (lf 14027399305) (lf 134156727894194) (lf 16912449637))) (node (node (lf 43433863667727) (lf 11879702671) (lf 7852466261) (lf 3309861)) (node (lf 17044108140551) (lf 65424633258007) (lf 778331) (lf 138548666662936)) (node (lf 103914386186389) (lf 1532079) (lf 62129722712141) (lf 15704342582)) (node (lf 98967590600866) (lf 1679437) (lf 1135041812513849524) (lf 98967590600866))))) (node (node (node (node (lf 1204359) (lf 11342766215) (lf 14832738507) (lf 16443580601)) (node (lf 96216999387271) (lf 1450033) (lf 14832836821) (lf 3195205)) (node (lf 30238650327047) (lf 531455546046595094) (lf 6376087631) (lf 102265050841116)) (node (lf 103914386137229) (lf 576496490458316848) (lf 139104127639757) (lf 12482797626))) (node (node (lf 13355901063) (lf 1400875) (lf 4058707078566841499662) (lf 8255266907)) (node (lf 97316511015053) (lf 132504104607919) (lf 119311441748119) (lf 3228003)) (node (lf 84122774184073) (lf 549472143847866410) (lf 827491) (lf 117658348077086)) (node (lf 10805829775) (lf 1679561) (lf 7449960495) (lf 138551351017536))) (node (node (lf 11476770955) (lf 8633859947400709554314) (lf 7583965261) (lf 139104060407996)) (node (lf 7674638256168252850312) (lf 32439284424723) (lf 14564384969) (lf 95667175669776)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 16175145161) (lf 737315)) (node (lf 2214830097) (lf 14430036103) (lf 132506722107568) (lf 128657222615126))) (node (node (lf 918828891648401546) (lf 61026049810471) (lf 63228026216531) (lf 1056881)) (node (lf 86321931657363) (lf 16443154611) (lf 6241869853) (lf 10200989720)) (node (lf 102815008776339) (lf 139101174472877) (lf 130307900334251) (lf 128654538260526)) (node (lf 1368227) (lf 1663051) (lf 13724904574675183108148) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 7046766631) (lf 15906513101) (lf 16376463544)) (node (lf 113811198713999) (lf 62126769446959) (lf 14832803989) (lf 3342661)) (node (lf 87421443301523) (lf 35737953558569) (lf 6375989279) (lf 10469720092)) (node (lf 8117288054694580748428) (lf 12953559225) (lf 139104396091565) (lf 12483076154))) (node (node (lf 92919001325703) (lf 90068884478223274941366282) (lf 114912858300559) (lf 68727732019293)) (node (lf 114908697059465) (lf 132503030833297) (lf 118761685926038) (lf 3342697)) (node (lf 101715094462601) (lf 12685107379) (lf 15638225095) (lf 133051511095326)) (node (lf 720663361889681550) (lf 1630279) (lf 62129856946225) (lf 15704342595))) (node (node (lf 13624270987) (lf 12684992683) (lf 114912858316945) (lf 1056879)) (node (lf 5570256915) (lf 133602810945683) (lf 14564270233) (lf 113259361976336)) (node (lf 50031738724379) (lf 68723839311901) (lf 15638012073) (lf 16107462768)) (node (lf 4362346513) (lf 7047159881) (lf 4501537042520553046066) (lf 827482))) (node (node (lf 25840603766799) (lf 495422350444249102) (lf 133604958691475) (lf 3187075)) (node (lf 117108525670547) (lf 12685058197) (lf 8389369885) (lf 113259898847256)) (node (lf 837756402579759242) (lf 7084401006900703232156) (lf 129758144512170) (lf 12482723894)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 16443662517) (lf 10773348927599370633250)))) (node (node (node (lf 9597689991) (lf 15637749927) (lf 15906480269) (lf 134155989614776)) (node (lf 113811198697607) (lf 62126769446953) (lf 65426915254355) (lf 3162443)) (node (lf 118207768879239) (lf 12416622745) (lf 576512435524665376) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 12953460897) (lf 1135039063399415980) (lf 138550948364346))) (node (node (lf 900812294115631238) (lf 102815948431499) (lf 936862535504150670) (lf 4722929499900524331068)) (node (lf 114909770817677) (lf 132504104607889) (lf 5973401685) (lf 3309941)) (node (lf 119307280490633) (lf 12550824091) (lf 15571108038) (lf 442403)) (node (lf 2214846493) (lf 13893181639) (lf 4722875450107657584688) (lf 117661569302606))) (node (node (lf 7453250302387237781643) (lf 15906250925) (lf 132505178579089) (lf 1007711)) (node (lf 14161191059) (lf 1089970077883973778) (lf 4501428942933745877066) (lf 131951059927056)) (node (lf 50029859659787) (lf 103916399665309) (lf 15638012073) (lf 11677384750)) (node (lf 88521223381137) (lf 13490512009) (lf 134706483585203) (lf 16912449626))) (node (node (lf 43432789794827) (lf 97318524510351) (lf 133055135768722) (lf 3350935)) (node (lf 954862087519248530) (lf 65424767508519) (lf 121510263619740) (lf 128653061865496)) (node (lf 3394471143134332141580) (lf 1581243) (lf 129207784521898) (lf 14362001462)) (node (lf 1417385) (lf 113263389532298) (lf 16980549813) (lf 1417385)))) (node (node (node (lf 10134610055) (lf 12416524425) (lf 44535523139599) (lf 8389615675)) (node (lf 7600842271574581174410) (lf 132503030849709) (lf 4353854988144777773078) (lf 3277139)) (node (lf 963853893275631750) (lf 12416524441) (lf 13060772240729089523746) (lf 102265185058846)) (node (lf 423355959239458830) (lf 680003) (lf 7584211051) (lf 12885639232))) (node (node (lf 2885804043) (lf 129205167055019) (lf 1712209) (lf 139104127525053)) (node (lf 6493974569610265067656) (lf 8855301943827497320592) (lf 5973286937) (lf 83572547584016)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 15168225446) (lf 12886237248)) (node (lf 2214846481) (lf 13490512007) (lf 132506789224625) (lf 133054732320846))) (node (node (lf 95118293049483) (lf 8707709976289488486540) (lf 1080978823360118928) (lf 576527830432464990)) (node (lf 12013756563) (lf 7852236853) (lf 1810525) (lf 86871619387416)) (node (lf 87421711769747) (lf 139100906021021) (lf 4501501009324950700074) (lf 113261375242286)) (node (lf 864779649745649816) (lf 15638143177) (lf 134156727763122) (lf 131957099724906))) (node (node (lf 87420906365067) (lf 11745452199) (lf 14564368595) (lf 3326245)) (node (lf 30238650343447) (lf 65424633159703) (lf 778327) (lf 86871887822876)) (node (lf 121506572230805) (lf 1532063) (lf 68726792478797) (lf 16107044918)) (node (lf 1368103) (lf 5436448843) (lf 7986896983) (lf 1368103))))) (node (node (node (node (lf 1335431) (lf 11745419399) (lf 15906480331) (lf 16443449529)) (node (lf 113809185431687) (lf 62125695688749) (lf 16443449557) (lf 3227973)) (node (lf 47832447049751) (lf 531454995955236886) (lf 6376087583) (lf 105563585773596)) (node (lf 121508719730837) (lf 576496490458316832) (lf 139104127639725) (lf 113262180548666))) (node (node (lf 13356032135) (lf 32438747504683) (lf 4058707078566841466894) (lf 8255266875)) (node (lf 114908697059469) (lf 132503030849681) (lf 119311441649815) (lf 3309923)) (node (lf 101715094462613) (lf 549472143847866394) (lf 860261) (lf 10603937822)) (node (lf 10671579287) (lf 1745097) (lf 7449731119) (lf 13825065027))) (node (node (lf 13624254603) (lf 8633913990596238000266) (lf 7583965257) (lf 1139544861982818492)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 119311441666201) (lf 9664118800)) (node (lf 1269787) (lf 68723570860061) (lf 16175145129) (lf 1335386)) (node (lf 4362346525) (lf 963883583378350214) (lf 1085497268139327664) (lf 131955757547606))) (node (node (lf 918828892453707914) (lf 61026049777679) (lf 102158438002440724053245970) (lf 8657969217)) (node (lf 99516071190675) (lf 12685090997) (lf 68725718605853) (lf 102264782405656)) (node (lf 102815008776331) (lf 139101174472861) (lf 130307900137643) (lf 131953073193006)) (node (lf 1400995) (lf 58829979639883) (lf 13724936101521842143284) (lf 138554706460786)))) (node (node (node (lf 89070240874630) (lf 11879653543) (lf 14027432077) (lf 16376332472)) (node (lf 113810124955787) (lf 62125695688721) (lf 16443416725) (lf 3162439)) (node (lf 118207768879251) (lf 35737953558553) (lf 6241853473) (lf 128653330300956)) (node (lf 8117414157133615939732) (lf 12953559217) (lf 132507057627309) (lf 128655343566906))) (node (node (lf 92919001391241) (lf 102816082665643) (lf 114912858267791) (lf 4722929499901061333084)) (node (lf 114909770817679) (lf 106114751733905) (lf 118761685827734) (lf 3211631)) (node (lf 119307280507017) (lf 12685107371) (lf 15638225063) (lf 138549069316126)) (node (lf 1318945) (lf 12027628456416746422278) (lf 4722875450107926216784) (lf 16107044931))) (node (node (lf 11476885643) (lf 15906218155) (lf 132505178595529) (lf 1056863)) (node (lf 10134659219) (lf 133603213598867) (lf 977398781112287384) (lf 117657408552976)) (node (lf 32437673615379) (lf 106115557187757) (lf 16175145161) (lf 16241279011)) (node (lf 88521357631641) (lf 14027399367) (lf 4501537041969656250418) (lf 15704342618))) (node (node (lf 43432789811215) (lf 495421800352890894) (lf 133605092909203) (lf 3195139)) (node (lf 99516339658901) (lf 16443220149) (lf 139103053717661) (lf 117657945423896)) (node (lf 837755303000948874) (lf 9298023808194401697964) (lf 1062978719843958954) (lf 12885426230)) (node (lf 1384611) (lf 129206375243915) (lf 139104664576213) (lf 1384611)))) (node (node (node (lf 10134560903) (lf 12416589993) (lf 8707854109071898132620) (lf 8389615731)) (node (lf 113811198828687) (lf 62126769446929) (lf 65426915254295) (lf 3195211)) (node (lf 118208171532435) (lf 106115288604825) (lf 576512435524599840) (lf 10940039198)) (node (lf 1302559) (lf 869298094524989600) (lf 1080994218401956012) (lf 12885450816))) (node (node (lf 900812294652502150) (lf 129205167038635) (lf 114363102478478) (lf 139104664527069)) (node (lf 114910844559501) (lf 7084346957107568115856) (lf 5973401673) (lf 3252619)) (node (lf 119309428007061) (lf 846779546229620890) (lf 15571108006) (lf 1335350)) (node (lf 35736342749209) (lf 113812943986823) (lf 132507057856721) (lf 13825163342))) (node (node (lf 42333143965709) (lf 12684992653) (lf 132505178546321) (lf 974959)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 4501428942933745877018) (lf 133050571571216)) (node (lf 50031738740763) (lf 139100906021045) (lf 1925227) (lf 102266258800686)) (node (lf 106113677893785) (lf 14564335817) (lf 133605898215603) (lf 16107044965))) (node (node (lf 25840603750407) (lf 11879702695) (lf 133055269986450) (lf 3211543)) (node (lf 1237015) (lf 65424767508503) (lf 138553297895580) (lf 131951596797976)) (node (lf 121506840682651) (lf 1581231) (lf 1941613) (lf 737334)) (node (lf 1482921) (lf 128656552321162) (lf 16443416757) (lf 1482921)))) (node (node (node (lf 11208351879) (lf 15637881001) (lf 61028331806735) (lf 8255332459)) (node (lf 7600842271574581174406) (lf 97318524493969) (lf 4353854988144777674774) (lf 3211609)) (node (lf 963857191810515078) (lf 864792845361676440) (lf 13060808269526108487714) (lf 105563719991326)) (node (lf 423355959239426062) (lf 811075) (lf 7584211023) (lf 128655746220096))) (node (node (lf 5033385995) (lf 129204361715851) (lf 7583965263) (lf 139104597410012)) (node (lf 7674566190327676371080) (lf 8855301943827497287824) (lf 12691760790363645214744) (lf 85771570872336)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 1908841) (lf 13825761358)) (node (lf 4362346527) (lf 14430101703) (lf 132506990739664) (lf 138552290541646))) (node (node (lf 112710479093899) (lf 1433647) (lf 1080978823360086160) (lf 8658067569)) (node (lf 14161240211) (lf 12416622771) (lf 6241869909) (lf 10200834072)) (node (lf 87421711769739) (lf 106115557138589) (lf 4501501009324950503466) (lf 117659421818926)) (node (lf 864779649745617040) (lf 14564270217) (lf 133605831098546) (lf 133056611369066))) (node (node (lf 96216999387275) (lf 11745452175) (lf 14832804051) (lf 3326251)) (node (lf 47830836387863) (lf 252231819058266134) (lf 778319) (lf 10940022812)) (node (lf 103914386186381) (lf 1433759) (lf 139104396091627) (lf 16241279030)) (node (lf 30239724216359) (lf 6241755211) (lf 7986896951) (lf 30239724216359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa614782970eb1 0x1fa4362828d0d95 0x167c27f84228fd3 0xf5c1d547eb887e) (w 0x10ec1e784368fdb 0x1fc6145838a8fdf 0x2623f9c1570335 0x113421b47f58096)) (q (w 0x14d23fcc08d0fef 0x131c1d547fb8a42 0x6fc28085188ffb 0x200614b85b48fff) (w 0x1fb2401c01d0871 0x201e21c88058806 0xeaa404c1cd0a31 0xeaa405c44d08a2))) (q (q (w 0xfb41d5480d882e 0x20461d6849a901f 0xe2a409c43d0a31 0x13943884815851a) (w 0x41c3f948178fa2 0x1c4240cc4fd037e 0x72428c481b867e 0x454257481d8892)) (q (w 0x1894313878a903f 0x13ec27e87c09043 0x20960ab819c9047 0x201c21d4827837e) (w 0x13ec2808726900f 0x20ae115826a9053 0x20b60f482cf001d 0xe12417c3bf0f81)))) (q (q (q (w 0xa3413448318682 0x20d600c80369067 0x20de1e783d7095d 0x6e441cc0fd033d) (w 0x20f616f82d09077 0x20fe126824f0c81 0x16fa420c341070d 0x11f440248438afe)) (q (w 0x211e2648612908b 0x1e52424c5e90bb9 0x1e0a425c7a506a2 0x212e425836706ba) (w 0x21361bc83770e31 0x1dca427c743001d 0x1cba428c755012e 0x1c7a429c71f06ce))) (q (q (w 0x19a437448558cd2 0x2166281872690af 0x216e3c5861b0f29 0x1e7242ec6690f05) (w 0x1d1c007485f8cd2 0x1e2c0b081630e8f 0x218e3a9800e90c3 0x3a39ec73d001d)) (q (w 0xefc219473b8e76 0x1ff626187fc90cb 0x219e3b080970f6d 0x21a63a3808f0f6d) (w 0x5ae0b6800902d5 0x5b6391850b0f69 0x5b428685090e49 0x1426160832682db))))) (q (q (q (q (w 0x21ae3cd86010edd 0x21b638d86010e49 0x1e0239bc737001d 0x1324307486f8c02) (w 0x1d0e3a181fa90e3 0x7ea341c6830745 0x167c39147538ea6 0x167c3cc48738e56)) (q (w 0x19d433e48758f42 0x17a4307467583da 0x21de1be876c8cfb 0x21e63cc808f0e79) (w 0x15b243dc5e90bb5 0x13f428b487d8a42 0x22062a187e490ff 0x1f1a441c5e90c15))) (q (q (w 0x162c2e148858a86 0x22262a18766910f 0x262445c19f0e31 0x223621c8433009a) (w 0x20843c786290f9d 0x216642c87249043 0x216428585070f81 0x1cac2ce872890b3)) (q (w 0x1c8c2d18728911f 0xd0419f87149123 0x1c4c19f87929127 0x1c3c1a687e0912b) (w 0x22662d38798912f 0x1ccc007489b8eb2 0x1cfe39f800e913b 0xfac11985890add)))) (q (q (q (w 0x130c23584ac913f 0x83c10a85c49143 0xf5c1ee85c49147 0x1f742d28766914b) (w 0x16842ce8764914f 0x15c429148a7914e 0x9642b848a980a2 0x10342cd48ab849a)) (q (w 0xe9c1d48460915b 0x22c61e18438915f 0xc9a459c64f0fe1 0x12c05e48b5858e) (w 0x85c15b48b7808a 0x22c45986d09173 0x13ec3db879d10ce 0x15e4317486789fe))) (q (q (w 0x22f610f83e29177 0xc1a45fc43d0871 0x8ac13748c1858e 0x19e435c866a9187) (w 0x4ea462c1ed0002 0xf7c01a48c78156 0x19b433580009193 0x19b62bc86348cd7)) (q (w 0x18c2465c0250871 0xb1c19248cd8bc2 0x23461428388919f 0x1eda469c2850715) (w 0xeaa46ac4fb09fe 0x1442ba48d7889e 0x1342ba48d9809e 0xa3c2da48db8096)))))) (q (q (q (q (q (w 0x237e2bf856c91bb 0xe1a470c5e10b99 0xb1c18048e3867e 0x239e2bf863e91cb) (w 0x173a474c06904d5 0x15dc2d948eb858e 0x23be07e830291db 0x18fa478c2c70605)) (q (w 0x156a479c64505de 0x16ec2cb48f58aee 0x23e62a285be91ef 0x21a247dc3390711) (w 0x235420c809309f6 0x1a5635c869490d3 0x23f604980971139 0x190a47fc3530c85))) (q (q (w 0xa2c36a49018be6 0x97c14689038ece 0x240e3f48902920b 0x16ca483c3b50871) (w 0xefc21d49098af2 0x243602484369217 0x1c1a487c3b30755 0x12141d54911868e)) (q (w 0x245604b84369227 0x21e248bc3b30865 0x182a43cc7990126 0xf4425649198bc2) (w 0x247627d879c9237 0xeaa422c845095d 0xf04258491f890e 0x248e1e883aa9243)))) (q (q (q (w 0xeaa492c5770c5d 0xbac2fd492788fe 0xdb2494c60b0c26 0x7d415e492b85c2) (w 0xa142da42bd857e 0x24b628d855a857f 0x3a497c5790b5d 0xb1446246e18dc2)) (q (w 0xd8c0c542c38586 0x7bc00742c580ba 0x24c61ec83aa83df 0x18fa499c5e10c65) (w 0x193c1c54935890e 0x18ec1778372926f 0xce01983aa86e7 0x24e633086690f49))) (q (q (w 0x13e249dc3d1078d 0x146227bc4f70752 0x14421d44f98892 0x207a49ec08f035a) (w 0x122c2ec493f8ffa 0x1554262860a9283 0x182c10f860e9287 0x246e48d84b0928b)) (q (w 0x251e3aa806d0d8d 0x3024a4c6290fa1 0x66a4a5c40b0826 0x158c2cb46558caa) (w 0x18fc2ec840704b2 0x3fc0cd494d8c86 0xd04193494f8a16 0x13ec330865c92a3))))) (q (q (q (q (w 0xf641e7853a92a7 0x255e29085d892ab 0x7ea4acc2590c7d 0x251431f82e704b2) (w 0x10442cc495b8c1e 0x12a4253849092bb 0x258615885c092bf 0x258e2cf843f0849)) (q (w 0x18642ce85790ab5 0x6c1ea803692cb 0x17124b4c21d12cf 0x55c26c496b8a86) (w 0xf9c0a584d892db 0x9544ae496f8c4a 0x15824aec5c50b7e 0x163c1d5497187ce))) (q (q (w 0x6724b9c8a50b82 0x5240cd497580de 0x30c00a803692ef 0xefc2584015818e) (w 0x186c27184d892f3 0x10e400f888c92f7 0x2436028890c92fb 0x1a6a4bfc21d0069)) (q (w 0x41f486730d02 0xfac2c2856a9303 0x261604584389307 0x18ba4c3c43f0b5d) (w 0x127a4c4c4e30c36 0x1104212498b8202 0x1bc0cf498d80de 0x2646083849e931f)))) (q (q (q (w 0x14524a7c1b9129d 0x41c0cd499389ca 0x265e30d876a932b 0x14524ccc5470a6d) (w 0x110428c499b89c6 0x267e271862e933b 0x1dac4d0c35d0e01 0x1daa4d1c4e309ca)) (q (w 0x265c2f085ef133e 0x1a341d149978bde 0x267e30e865c8d1b 0x26624d2c02b0275) (w 0x26660fd859b040a 0x1d624d3c1cb070d 0x10f428b49a9909a 0x26b627185109357))) (q (q (w 0x26be3ac83410ead 0x19724d8c1bd0a31 0x90441649b38c36 0xb440048242936b) (w 0x26e61be8718936f 0x26ee1a3814d064d 0x26f625580250959 0x10ca4dfc1cb0a29)) (q (w 0x14424e0c4370042 0xdf44d749c3887a 0x1d824d7c719109a 0x14842ec8577132e) (w 0x27163328766932f 0x15fc4e3c6610ed5 0x19724cbc997138a 0x22c38c49c58cbe))))))) (q (q (q (q (q (q (w 0x10fc2d949c98d8a 0x9c4da89b69397 0x7ec2a585350a6e 0x17642ef857505ca) (w 0xeac20385890a42 0xc924cbc733132e 0x55c26b49b78682 0x273e0df8718939b)) (q (w 0x13524c3c665130d 0x6f438c49d189f6 0xf9426a49d38d8a 0x275e41e861093ab) (w 0x15d24ecc43f0a21 0x166c26a824f07ca 0x84430949db8752 0x190a4eec54b0a6e))) (q (q (w 0xeac23e847f12b6 0x1d524adc5850bd2 0x26243b049df8c02 0x15dc2f085e90ed6) (w 0x128c4da89d69313 0x16bc29f8535078a 0x15d43ae859f087e 0x11cc203840d10ca)) (q (w 0x3842bb87330756 0x265c29089890bb6 0x13ec30d84e313b6 0x1d9c290899708c6) (w 0x256c3b587610c56 0xe8a4c4c733132e 0x9c1e346878d0e 0x276e29a89d78a6e)))) (q (q (q (w 0xca24f0c3c30a79 0x150c30549e382ae 0x11f44f3c48113cb 0x265c4c485810756) (w 0x26244ad89c69313 0x27424adc9970e66 0x265e30d898989c6 0x26b24e3c14709ad)) (q (w 0x72c28c49e989f6 0x27b62f4863e93d7 0x27be0de81cd1351 0xcaa4d9c4fb1365) (w 0x66a4f8c75702ae 0x73436249f381fa 0x27de4f786c493eb 0xe8a4fcc02b017d))) (q (q (w 0x138c3b0468b8d16 0x27f60dc851493f7 0x27fe0dc81cb1351 0x13243718a018a2a) (w 0x2722502c4b31407 0x145a4e4c1bf039a 0x26843ab4a0789c6 0x14524d0c1570296)) (q (w 0xe243ac4a098966 0x1b144f785169417 0xc0a506c43d08a6 0x26e43ab4a0f820e) (w 0x25b6314896c9373 0x2846314814d09b1 0xb04112833313e1 0x1d5c4d7832493e3))))) (q (q (q (q (w 0xb04112833313e2 0x5344dc49af8c36 0x3c424849b98296 0x15ac02983f48923) (w 0x272421b49f18ada 0x138c31f876a9427 0x41c3aa4a1589ba 0x28660da819a942f)) (q (w 0x286e198824d0485 0x176250ec3bf0955 0x28862908a1f8bd6 0x1daa511c3ad0fd5) (w 0x10143b08645135e 0x14c50d8a210756 0x21f429085df0ad6 0x16fa399c73312b6))) (q (q (w 0xc3c1c549af8a86 0x20d610988349443 0x82216bc1e905ad 0x7ac291420983ca) (w 0xb560f482d48a47 0x91a121c1e70485 0x79c122424783ce 0xb660f482d8848b)) (q (w 0xb42169c1e905a5 0x7a441e42d183d2 0x240e1c18902907b 0x23f2434c8691051) (w 0x7a450d48fd811e 0x7860f0822c9437 0xec2116c6690ffd 0xe6c1f443b18732)))) (q (q (q (w 0x1506293854087d3 0x17922f3c52b0bcd 0xe74233452b8a56 0xebe1cc83ae88cf) (w 0x147228fc1e30a3d 0x140441d451d83c6 0x1ffe08788a08bcb 0x25ea3f9c5070fe5)) (q (w 0x199440e483b89f6 0x13e633284f8903b 0x254a413c501104d 0xe6c4c048a18c36) (w 0x22a60f588a892a7 0x127a433c8671051 0x186c26a497b89fa 0x289633485149303))) (q (q (w 0x25d2513c4ff0a31 0x13ec4cd49758a1a 0x28a6280819a9337 0x135a515c6650b5d) (w 0x18044c84a2d89f6 0x262e25c898a9323 0x2662517c6010cb9 0x19c40004999800e)) (q (w 0x19ce33980008ce3 0x7b2000c66f0001 0x19ec0f6466f8cf2 0x19e634283a283db) (w 0x16a21d1c6890745 0x1ae434745a98d5e 0x1a1635d86a28cf7 0x2344c6bb0d2d)))))) (q (q (q (q (q (w 0x1aec33c40018d76 0x1a3e35b86a48cf3 0xe8a343c6b70d0d 0x1a8433843a38d62) (w 0x1a2e350868a8ce3 0x19ca33fc6810cfd 0x79400746738d02 0x7ce0f9800e83cb)) (q (w 0x3a0f5c1eb001d 0x7a400741e783ce 0x7c60f8800e83d3 0x3a340c717001d) (w 0x1d3400746978ea2 0x1a8e37f800e8d43 0x3a352c749001d 0x1c0fd400f8d86))) (q (q (w 0x2e00581fa800f 0x147a006c00d03f5 0xe7c28e41fb873e 0x7ee29281fa8a3b) (w 0x23da28ec5250a39 0x198c418451f881a 0x1ac628589948d5f 0x25b235bc4ff12c5)) (q (w 0x168441946b98a0e 0x1b0e02788a88d77 0x266a37fc1bd12e9 0x142c4c847178cc2) (w 0x1d36300898a8e93 0x11ca3a8c3ad0865 0x20c607081e9078a 0x20ce005800703d1)))) (q (q (q (w 0x1352454c6250cb9 0x10442e148f787ce 0x11cc07085da92c7 0xc8e191855e92db) (w 0xc9a4c5c3410711 0xf9c26d499182ae 0x28c6080849c932b 0x177a4a0c47f1281)) (q (w 0x2592519c5db0902 0x168c4544a3587ce 0x28e6453865c946f 0x1c6251dc5a30cb9) (w 0x1341fb4a3d833a 0x290621c8433147f 0x16fc2e282550b31 0x229c45487649487))) (q (q (w 0x190c12c8596948b 0x29262738980948f 0x2792525ca3b0ec9 0x11a450e4a4d8bd6) (w 0x294606d8472949f 0x912529c51b0bbd 0x1c44e4a558096 0x177252bc00b001a)) (q (w 0x296e1608a5988c6 0x294a496c5771259 0x136a529c2c108c6 0x150c4ae4a5d828e) (w 0x150c46885c492bb 0x29861a9864494bf 0x2132531c107033d 0x188432e4a17942e))))) (q (q (q (q (w 0x299e2cf865c94cb 0x295a534c3e71301 0x135a535c3130632 0x15dc2d74a6d829a) (w 0x29c61ae864294df 0x15d4539c24f0b35 0x29de2f085ca94eb 0x15fc4f84a798a36)) (q (w 0x29f6026889c94f7 0xe2a53fc61f0cb9 0xf9c2114a818612 0x299c3b34a838b46) (w 0x161c1738a56950b 0x2514307863f0c86 0x18845424a878be6 0x2a2607f819e950b))) (q (q (w 0x18fa545ca810c1d 0x2a362f98a47948e 0x135a547c1470d61 0x1912548c14b09ce) (w 0x188426a4a9385de 0x64406880f2952b 0x842584a97832a 0x2a6e202856a9533)) (q (w 0xa1422a89f50711 0x295c2a385c10b7e 0xce41b3836b0eb2 0x162c50a86450be2) (w 0x27d6272870109ba 0x1d6454ec1c71449 0x151c1288a5706c2 0x13c42df85c30e02)))) (q (q (q (w 0x162c31f86410816 0x2a864ea856a953f 0x268e26e89a30c89 0x1442551c9d90ecd) (w 0x2a9632e84d50836 0x14da008c0110761 0xb1c3aa43b183fa 0x119455247578eae)) (q (w 0x2a9e08984ac954b 0x2aa627784f10755 0x1d641b38aab8c8a 0x2ab60da81bf0e02) (w 0x52c4d08aab0e01 0x2aae28d85ce9343 0x1ccc29084631541 0x17bc23484909543))) (q (q (w 0x2abe11081428923 0x295a49ac4851269 0x72c3714ab1855a 0xeb423184aa9567) (w 0x11d255ac7eb09aa 0x2ade25784ab01b6 0x151429a4ab98772 0x146c2e64abb8772)) (q (w 0x2afe23184d6957b 0x12ba560c3b90a69 0x3342334ac38772 0xf4c1e785be819b) (w 0x170c1ec85c088cf 0x2b1e08984ae958b 0x33641d80cd09a9 0x4621280110845)))))))) (q (q (q (q (q (q (q (w 0x15f41d1869d0199 0xf9c3ad87630c5e 0x108e1e2881e819b 0x15aa2bec2b50b89) (w 0x23442e0469d8a42 0x17bc23485d8903f 0x2b261dc853a91a3 0x2fa565c35f0015)) (q (w 0xad41cb4acd8812 0x1ab633a86ac959f 0xe1a568c0230411 0x83c1044ad3837e) (w 0x2b5e126824295ab 0x256c12783a50b35 0x2b66290869d0aea 0x14da56dc2e505a1))) (q (q (w 0x146256ec53d07a6 0xc241c34adf887e 0x1a7420289f095c3 0xf142574ae38a42) (w 0x2b9e17082d495cb 0x210a50cc1491431 0x2272574c3d707ba 0x11ca575c115021e)) (q (w 0x2ada576c3f50012 0x2ae2577c3a7079e 0x15145214ab9874e 0x15144214af1874a) (w 0x51406780f495e7 0x13b428b40cf8286 0x21fe21e887e95eb 0x15ac2ba841114e5)))) (q (q (q (w 0x26ae4d58a5e94e7 0x145a52fc11915c9 0x17fc3aa4af7887e 0x2bee013820895f3) (w 0x1d5a57ec58b0c7d 0x2bec29a475786fa 0x13142574afb8a6e 0x51c0ce4aff8772)) (q (w 0x279424089289603 0x277457d4b038a86 0x85c558845a960b 0x16fa558c5c10b7e) (w 0x15aa583c58108aa 0x153c1d54b098b02 0x131426083aa9617 0x2c3e259822c961b))) (q (q (w 0x2b02588c5490a69 0x12d42884ac18a92 0xf444ed4b1389d2 0x132c1d54b158a6a) (w 0x122c4944b17899a 0x1fb258cc54313ca 0x24a258dc4850816 0x295a58ec3a70a9e)) (q (w 0x184c1288b1f842e 0x150c32285c10bea 0x1912590c57f11ce 0x204a591c5871156) (w 0x150c57485bf155a 0x184a556c4b30afe 0x150c5824b258636 0x2ca61088208964f))))) (q (q (q (q (w 0x2cae2c3835b0c89 0x2cb62fa83570c85 0x24a2597c0ff12f5 0x295a598c3a707b2) (w 0x17dc558831d0b06 0x279458e89290c26 0x10642cf87670a86 0x2cd62a189289667)) (q (w 0x167c59987670752 0x2a9425c86e30cba 0x18842fe876b09c6 0x1da2599c7690ec2) (w 0x2ce63b08b3794ca 0x17dc1d489251561 0x279449486130bc2 0x167c3b38ab90a86))) (q (q (w 0x1d7c32e876b0832 0x18843b584e31666 0x1da457c87610ed2 0x2cce17785fa924b) (w 0x161c59dc36b0c89 0x1d640e68516967b 0x295c22b82ab0d8a 0x85c21e840b1562)) (q (w 0x16fc26e86130bea 0x2c842a189e50b82 0x249454284190afe 0x1da457c87690ec2) (w 0x170410b8612924b 0x295a542c57f0aa2 0x2acc3ac4ab18bea 0x2c862cf88889567)))) (q (q (q (w 0x28ea59cc59f1671 0x1d843b287690c42 0x24be21f892e9477 0x1da457c89251475) (w 0xda41b58a56924b 0x2cfe4d087189477 0x15f25a0c5910c89 0x7243ac86c508aa)) (q (w 0x132437187170396 0x1d9c3af8543161a 0x1da43108a67154a 0x1d8427189250966) (w 0x2a8e2a18aa29687 0x1d845a2c4e30966 0x12cc5124b47924a 0x1b8c2be87590396))) (q (q (w 0x11043b386c50992 0x2d26288843d087e 0x2d0c2fe875f168e 0x12cc3b4876109c6) (w 0x28943ac4b43924a 0x2be657c8768968f 0x13742728b3d0e01 0x2d36590865c9697)) (q (w 0x2d3e3b487610c42 0x249459c8aad0ecd 0x1d9a556cb430ed6 0x2ce621e843f1086) (w 0x132437189ff0a31 0x2ce659c89250966 0x1d7c58a84651555 0x2ab438c87571672)))))) (q (q (q (q (q (w 0x1da43b086210832 0x2d3c5a1876b124a 0x1da43b086211496 0x256c550475795f2) (w 0xf7432884e3124b 0x128c3994aa18ec2 0x1fec29083d1162a 0x10643ab8aa1155b)) (q (w 0x2ce62a489249543 0x1d5c3b584e30ca2 0x2d3e2908b049687 0x1dac55087571686) (w 0x28544924aa18ec2 0x2ab432883dd12b6 0x27b2492c5e90832 0x28562a4895b15c6))) (q (q (w 0x17a420c89250c16 0x24963ab8aa10ec2 0x28ae21f85791455 0x1b142be89bf0eb1) (w 0x10f421f84410ece 0x72c5124aa18a22 0x12cc2718b489687 0x163c15685c69693)) (q (w 0x2d165a28b488b8f 0x2bc25a4c3411355 0x277c3af4af187ae 0x2d163b58b4516a3) (w 0x13943218a3b0e01 0x2a8c2a58b5389ba 0xd9c4d387589547 0x139432187010672)))) (q (q (q (w 0x1834550830909ba 0x12cc26486e31546 0x2d145a887570bd2 0x2d160ab883a9547) (w 0x1d9432b892f1111 0x194445d492f8a7e 0x163c52b48bb89c6 0x290c2df831d16ab)) (q (w 0x1444550843d0dc6 0x332550c76b09c6 0x1d5c2e484bd0976 0x171c36240cd89c6) (w 0x145c21e84411486 0x17445538719037e 0xc6c57d8a570eb2 0x2a8406686e3063a))) (q (q (w 0x17b424984e30ca2 0x178445d87670c26 0x1d943b5892f0c16 0x1d62066cb510eae) (w 0x295c3808365038e 0x19022e3c2e71476 0x10fc28b85c714de 0x14fc4a2860f0cae)) (q (w 0x22243ab85e90c16 0x1d5c06685e90c16 0x3342f4894516a6 0x33649287571546) (w 0x1d82444c0f71451 0x186c5a640cd819a 0x106455648bb819a 0x186c45d8a4b0eae))))) (q (q (q (q (w 0x1772492c761019a 0x1daa497c5ed0596 0x106450a4925924a 0x29be066865c9497) (w 0x249420c8a4b1559 0x33445449258eae 0x1d8449287650b46 0x292e30d8a6e924b)) (q (w 0x295c53583151565 0x168c5a7876494df 0x24943ab88bb1496 0x18405e48bb8ed6) (w 0x17142c18b1e9497 0x22ec3b04aa18b7e 0x189450a87649177 0x19742f4860b0ec2))) (q (q (w 0x182c59080cd0832 0x22ec3ab89250bd2 0x1d5e2c68640819b 0x22ee1d5858b13d9) (w 0x2b02492c96d0bb1 0xf943a8496d8a42 0x28561f588648ea3 0x1d4624d875109a9)) (q (w 0x150c4534aa38966 0x2ace2c083aa955b 0x126a58fc3bf0a69 0x270c5514b2188ca) (w 0x28143af85fd08ca 0x1da4066875d0c42 0x23f451e4a058966 0x28143b04a3d80d2)))) (q (q (q (w 0x2a8e1f583aa940b 0x254c34983a1075d 0x90a065c0cb0ce6 0x17dc30743a1849e) (w 0x6ac575811a92a7 0x12bc21c846b003a 0x287455c83bf0756 0xf0440184ae95d7)) (q (w 0x2bae1f88aea9007 0xeac5a6c4ef150d 0x2854575886496af 0x148c5568b1e942b) (w 0x3343ae8b37142a 0x2bae040843a942b 0x2a1a5acc4810755 0x20444e4a8788fe))) (q (q (w 0x275421d4b5b810e 0x11ac4f288af16b6 0xefc2318ab70902 0x28543b48621143a) (w 0x2814066875d15f2 0x1a0c34a83e893ab 0x6644e489a88d2b 0x10cc21b83ad0942)) (q (w 0x73403086c48333 0x29bc07887590316 0x183c4a287010636 0xeac2f0833902e6) (w 0x1dac598862f0c6a 0x179a0b9c1af028e 0xb6e2e585cf05b6 0x6622f3c5f30755))))))) (q (q (q (q (q (q (w 0x145c26a84d707ca 0x66623286210eba 0x111c34385e30b95 0x1a2434785a90a3a) (w 0xff401f83e90d32 0x1d6c3b184d509ae 0x119406681990c42 0xfec5ab41998aae)) (q (w 0x10cc34a8701076a 0x12d41f2803f1372 0x1d4426a84d7096e 0x155c3ae875b0ec6) (w 0x172e2c3864087fb 0x28022e3ca6f0b8e 0x147416d45e38972 0xe8c34586b30d4e))) (q (q (w 0xe8e4e4875885b7 0x3340cc83fd0ed5 0x32a0ccc4650c42 0xfc24d849d0026) (w 0xfec20081728197 0x135c371803f0d2a 0x144425b84b909aa 0x1d8c3b58b130a2e)) (q (w 0x1da423286210eb6 0x29e45824173887a 0x2d341d585490c16 0x12d438082db07f6) (w 0x135c06589b9096e 0x1cc43ad876309aa 0x18ac2ab84650c42 0x2cdc3b4819902e6)))) (q (q (q (w 0x33457c89d50ebe 0x2c12065c557140a 0x2cdc0658523155a 0x28c2065ca0515f2) (w 0x7c59441738972 0xb6e54683aa8333 0x10e2065c0cb0ec1 0xefc432880314fa)) (q (w 0x126c00983ae87f7 0x11943a84013893a 0xfec06d84ae87fb 0x10ca1fdca1d077e) (w 0x6ac44544019022 0x2ada344c06901ee 0x10da347c3a70766 0xfc42ba86a78096))) (q (q (w 0x1cc61f58b088d67 0x822445c62107f9 0x85421c89a9803e 0x148c58f83bf0a7a) (w 0x275600182089373 0x295a500c0e901c5 0x13d2502c36506c2 0xa5433a4a15874e)) (q (w 0xd9c32142918522 0x28c650286428ceb 0x1ccc537c46d0755 0xf0c1da889d14fb) (w 0x152453e8b5a951b 0xfac54687fb0872 0x29f62908ad90d66 0x1b124e7c9cf0eb1))))) (q (q (q (q (w 0x10f43b3844914fa 0x3343ae80cb0a22 0x2ab630d876094fb 0x27fc1fd84c90dc5) (w 0x1a2c35a852a9613 0x334584875c8a57 0x1d543008a388d6b 0x1ad43af87650c32)) (q (w 0x29f428a8511087a 0xfac34e46b58ed6 0x25b4468895b0756 0x25142e34a7d8a42) (w 0xfac20045c78c1e 0x1ccc1d5860108c6 0x132426684cb0ebe 0x10f437187550b8e))) (q (q (w 0x1d7428a851113fe 0x2682200c5e9019a 0x293c1d545c7881a 0x1b8c22684510992) (w 0x27bc4ff8b090d8a 0x144421e8b089343 0x293e066875d0a2a 0x273e1ba837d139d)) (q (w 0x2912589c4051225 0x1d843aa86010802 0x2cde45487608803 0x1ad452784010ebd) (w 0x2ab43b544018196 0x10f44d085168d6b 0x277c4504a4f87f6 0x293c3af876b0ec2)))) (q (q (q (w 0x2ab6066875d0966 0x1d845468b390ff5 0x229c56c83eb07e2 0x3343ae86b5155a) (w 0xb7423d852a8d6b 0x11ee1f8843685bb 0x18ba295c469143d 0x100216ec63505ba)) (q (w 0x27b235ac0cb0d6a 0x255c4ad892508fe 0x17a42a4852114fa 0x17a430580cd0eba) (w 0x100425980cb0d6a 0x334527875c8d6b 0x1d7c06584010966 0x2cdc3b2440193be))) (q (q (w 0x100620086b5114e 0x16fa35ac3eb0fed 0x112c2a18865080e 0x1b142298a428ecb) (w 0x1b8c26781c90752 0xeac23e87328fef 0x14843fd8731076a 0x1d642038a1292af)) (q (w 0x114c2be83ab0b7e 0x27bc3fb86c50996 0x1d744ab8af10a2a 0x150c0658a03019a) (w 0xfac21947f78802 0x235e22588d692af 0x279450e85d1163d 0x113c48b4a038a86)))))) (q (q (q (q (q (w 0x284e23784ac922f 0x1d742008a030195 0x2d3a501c7f7019a 0x17b45504a4f8a86) (w 0x1d7a546c60b0c26 0x118c3b0861b0ea2 0x270c546854f0e66 0x2d523a8c0cd0eba)) (q (w 0x171452185ed042e 0x150c4f286130b7e 0x1d7c4ef8751151b 0x1fdc50189c30ed6) (w 0x2a323a8c4010196 0x1d4450684b3149e 0x1004066875d0196 0x19041c78b468ea3))) (q (q (w 0x112c2c589ff0b86 0x12cc2648b0d0dc6 0x2ba449a83aa8fef 0x178c37149df8afe) (w 0x85c2e245e3899a 0x295c2a1860d1407 0x190c2ee858d05c2 0xeac242847d126a)) (q (w 0x270c2f484b3153e 0x12cc3fb875f0bc6 0x178e066875d0bd2 0x19023fbc5e913c9) (w 0x1fda4e1c5c304a2 0x100406587510bc6 0x219451f84388197 0x41c3f94401877e)))) (q (q (q (w 0x1d4617082d08bc7 0x12c2506c54712c1 0x10e45ad846f021e 0x2a362bf8ac4947f) (w 0x182a54fc405124d 0x11f45434aa18a92 0x17a429085d9124a 0x2ab62a18b1e950f)) (q (w 0x27ee06589fb0ed5 0x25e456cc47d08e9 0x10e4026889d003a 0x2bc61df886507f6) (w 0x287259bc5e50ea9 0x2ce61df84af01b6 0x1c643fe8b370dc5 0x10e404583eb00d2))) (q (q (w 0x10f4362886507f6 0xefc3b3851909f2 0x28e4066875d0ebe 0x1d8457c87690c42) (w 0x2cde107853a87f7 0x191451d85470b82 0x121c50e4b478afe 0x16dc1d586470902)) (q (w 0x85451d89b90896 0x148c29e85351576 0x27ec26e83fb168e 0x32c3b084e50e02) (w 0x1d7c066875d077e 0x26e62608b4c87f7 0x15ac2b683f10485 0x268e2bf8b4b1346))))) (q (q (q (q (w 0x12cc1df89b9156d 0x32c3b084e50e02 0x2b424dcc0cd0eba 0x14f429a84af042a) (w 0x26e429184b3077e 0x3343ae875f07f6 0x19ec00943fb93f6 0x3343ad87630d06)) (q (w 0x1462009c4650bfa 0x137c2708013088e 0x1da43b083fb0ece 0xd9c50540138196) (w 0x29e447344df8672 0x188426e80131346 0xfec23285fd0196 0x3343ae87610ed2))) (q (q (w 0x204429a401393f6 0x148c3108a390a86 0x17f43b084650026 0x295a009c3fb0ed2) (w 0xeac32285f90b1a 0x151c2a28a3b16a6 0x19ee272870109ba 0x1a0e2a5831d0c25)) (q (w 0x1d8e5a58ab116a5 0x2c142a186211471 0x1da434187630a46 0x12cc25c86e30196) (w 0x1d841fd85fd0026 0x2c42009c76913f6 0x10341d543fb876a 0x14d410a8a568ec7)))) (q (q (q (w 0x17641da8add05ca 0x26e629087330bbe 0x3343ae8a7d150d 0x210a505c9fb0026) (w 0x28ec3998553089e 0x15fc47386450ba2 0x139438084dd1346 0x201c2f7894c8e67)) (q (w 0x25e425586890876 0x23f459f494d877e 0x10e41d28407147a 0xefc3b0840110ca) (w 0x8242e889429347 0xc1ec8955163e 0x11a420183f70756 0x1c642e383aa9287))) (q (q (w 0x1a2451e88fd106e 0x11bc4d189430876 0xefc3b0894d08d2 0x32c26e80cd0eba) (w 0x171e4fd80131416 0x171c4fa88130801 0x32c066875d16a2 0x282c3b089fb0026)) (q (w 0x17bc26f86428b8f 0x17141da82850756 0x1374066875d1482 0x27d433d84e50e02) (w 0x4c50585c7148a 0x204c06589fb0ec2 0x17a44a28b5289bf 0x32c3b0801313f6))))))))) (q (q (q (q (q (q (q (q (w 0x1d7a009c4df0966 0x274a26fc5fd1612 0x12722e3cb5b11fa 0x1194408468988ca) (w 0x2bc42e3875f0872 0x137c3b080cb0a1e 0x3343ae80130ed2 0x4c26f8a649023)) (q (w 0x1d7a409c0cd0eba 0x10e41d683bf1642 0x2c5c09e44df89be 0x63c0ca80d70146) (w 0x1914371858501ca 0x1d6438c83670372 0x229c26f89c90116 0x3343ae88111026))) (q (q (w 0x4c28781af09ba 0x1d84272870113f6 0x4c4fb87690196 0x65402c817089bf) (w 0x1d640788367031e 0x65c0dc81bf0dc6 0x1ff45634811835e 0x297247ec3bf1027)) (q (w 0x3dc21d81ad07ca 0x119424d849d075a 0x204438c88fd0ebe 0x171c4ff89cf0dc6) (w 0x1da4310850f035e 0x11441d584dd15f2 0x139438084df089a 0x4c4fd80cb0ec2)))) (q (q (q (w 0x6b22e3c0cd0eba 0x285c1c0881182ba 0x285c1d188fd81ee 0x1ffc3af8465093a) (w 0x171c4ff89cf0dc6 0x2be43b4850f035e 0x137c22684510756 0x32c3b084e50e02)) (q (w 0x27dc066875d0026 0x86451d43a38026 0x64426fc0c3017e 0x19122e3c90d00b2) (w 0xeac203840909be 0xecc1e0889d0ffe 0xeb42e38b210ebe 0x2d4226fc4370872))) (q (q (w 0x12441d549439342 0x28fc22684510ffa 0x23f424f494d877e 0x171c1d683c3113a) (w 0x273c28781af0872 0x27fc371894d0ebe 0x32c26e89fb0026 0x165a24fc0cd0eba)) (q (w 0x18fc321895b06d6 0x113422883ab0bde 0x96c4dc8596913b 0x63c0ca80df082a) (w 0x1d6407283670c8a 0x1b8c24f89c916b6 0x4c4a181af13fe 0x27ec2728701113a))))) (q (q (q (q (w 0x3343ae80cb09ba 0x1d8400983a313ee 0x143c0d784de8747 0x1da457c89ff0dc6) (w 0x139438083a308a6 0x32c26e89fb0ec2 0x127e00980cd0eba 0xad426fc31b072d)) (q (w 0x127c4e4875906ce 0x1c040d780cd0eba 0x1b8c065876109ca 0xe8c00989fb13fe) (w 0x143e4fa8760893f 0x171e21b85c707ed 0x27243ac867b0af9 0x127c399850f0b8e))) (q (q (w 0xe8c4f786c508a6 0x1d743b084e50e02 0x4c0d784dd019a 0x12aa009c9fb0196) (w 0x1a22065c3b308de 0x62a066c5fd01fe 0x172458e43a386be 0xf445748a40893f)) (q (w 0x1374289450f874a 0x15f62fa860e8a27 0x171e2a886031461 0x295c50285f50c85) (w 0x16fc2e2858d0562 0x104432045c78b8e 0x154430183ab140a 0x183233dc48507ba)))) (q (q (q (w 0x16fc31b858d14d6 0x19a43ac85c70cf6 0x19843b586650ece 0x190c2c585e68b8f) (w 0x153c2a88a050c8a 0x295c2fa86148cf7 0x17142c682b114d6 0xaac55846c58b7e)) (q (w 0x1c0650285c30c82 0x18dc2c68a6b0c1d 0x1b142a8867b0e02 0x1d9c33487590b8e) (w 0x171e330876b0cca 0x1b1632289611409 0x29ac380c4870c19 0x1b142c5858d0756))) (q (q (w 0x1d641eb8b1b0cf6 0x1dac33287670cd2 0xeaa362c5c70cc2 0x281420586410916) (w 0xf642db85510cf6 0x1cce2fa86408cf7 0x25841558a0514ae 0x29ac309489d8b82)) (q (w 0x1b1433d889d0b1a 0x1d9c33487590b8e 0x171e330876b0cca 0x18fc33dcb1b0c15) (w 0x4e2e380128d8b 0x16fa2e3c4651529 0x26ba3acc3ab0822 0xc6430947678822)))))) (q (q (q (q (q (w 0x227624385fa8ed7 0x36c0f248fd8c1a 0x18943bd49438046 0x1dec2d18772929b) (w 0x26862718a2492c3 0x1df24d1c15d0e6d 0x15e43bd49b989f2 0x167c2d088509393)) (q (w 0x274e2908574939f 0xfda4f7c4390ee5 0x201a4fac43b089a 0xf0425789f788fa) (w 0x167448449fb9242 0x268e0af89a29213 0x27fe25c84fd0a31 0x1dda336c6190cd9))) (q (q (w 0xa341c44a0587ce 0x285e2728a9c9417 0x221a480c4ef1201 0xfac3fc488788aa) (w 0x25a411086129463 0x2c39b4a3992ce 0x273c4f74a3b801a 0x72c4ce49cf8b3e)) (q (w 0xa94153876f0d8e 0x12cc58b86e5114a 0x1df41d2865b0c9a 0x26762d387550b3e) (w 0x14ea4f7c4e30eed 0x16943aa8a3d84ee 0xf74421877b114a 0x13e251fc3d707a2)))) (q (q (q (w 0x23438d86c7037a 0x1d543b9865b10a2 0x1df43b984390b42 0x12cc4f78781147e) (w 0x21464ce83d707a2 0x23436384490a21 0x196c32685a10eaa 0x7c13c8ad493df)) (q (w 0x17144f7877c947f 0x10e429d8773147e 0x26743b983d70966 0x21461e883dd10a2) (w 0x170a4cec3a91481 0x26741d5840704f6 0x1d5442884330872 0x1dcc2ce877d0b4a))) (q (q (w 0x28b24cec77b0b46 0x1c51d49ef89ca 0x29762a18842948b 0x138c55283fd0ee5) (w 0x26bc2c08b0d0eea 0x19342598a5d0f02 0x267432d86570ca6 0x17621fec7770efe)) (q (w 0x1d5252ec48708fa 0x21f43b982710b4e 0xeac2c087310b86 0xff4290853d14ba) (w 0x2092138c99d10a2 0xdec3b7876d0376 0x1a43bb865b06ee 0x16843aa808d0d8e))))) (q (q (q (q (w 0x273c38d859f0ee6 0x1df42cf87730872 0xdfc38d427184e2 0x2676116876e87fb) (w 0xdfc3b7822d0e35 0x169c3aa89cf86ee 0x2996138843d0966 0x1e02404c8090edd)) (q (w 0xa2c4c549ad935a 0x1db43b78781039a 0xdf41bc88e70eaa 0x1b1c1d5848706fe) (w 0x214432684530896 0x29943b982711636 0x16841bf875494d7 0x1b1a535ca6b0efa))) (q (q (w 0x297253cc4531362 0x1fcc3b64a7d8a42 0x1d541bb899c950f 0x10f4259877d0b42) (w 0x29e41388a6b0e36 0x29943b98a6b0e36 0x10f432d864d0966 0x12cc4d8499d84e2)) (q (w 0x1b1c21e865b0c9a 0x9c42ce877d08a6 0x26743bd85a30ee6 0x1dec2d2875507fa) (w 0x24421d4271933a 0x26c623e8472933b 0x190a532cb210efd 0x12cc4d64a6b8ea2)))) (q (q (q (w 0x26b63bb865b0c9a 0x10dc21e84b3139d 0x297453249cf8122 0x2a96170864294f3) (w 0x17741bd8a6b1485 0x29e2535c52d0a46 0xeb432d86570966 0x241388a6b04e2)) (q (w 0xeac23e8487090a 0x1dec2ce877d10a2 0xfc43bb83bf0eea 0x9c44e7842b07da) (w 0x29ae5908776939f 0x1acc2908a798efe 0x1dec1d6865b0cae 0x169413883bf0eea))) (q (q (w 0x2ac625989cf0eaa 0x195c2598a7d14c9 0x1ddc13883ad0cb6 0x1dd4558844b0756) (w 0x16843bd877d077e 0x21444e787550b4a 0x12cc59049cf84e2 0x196c32b8271075a)) (q (w 0x14b42df4ab18eea 0x2b1e398844b0b02 0x1dd2568c27f086d 0xeb4290877f14d6) (w 0x2b442ba4a6b877e 0xfac32d865714d6 0x2b1c3be85a10eaa 0x29e2535c2710966))))))) (q (q (q (q (q (q (w 0x1dd4535840d0d3a 0x195c25983eb077e 0x29ae13883ad0cb6 0x2c343bf8ab10eed) (w 0x29ac1d58a7d14d6 0x1d9c1d54a6b90a2 0x1df442884851636 0x29e6535877b0b3a)) (q (w 0x28ec558c3690c85 0x13943c087030b1a 0x17142a3851509c6 0x1df432d864d0966) (w 0x29ac3bd83c30b3a 0x121c53c877704e2 0xa743218598958f 0xeac2438a79158e))) (q (q (w 0x1d542ce877d10a2 0x2b1e535877b0b4a 0xa0a4d6c43d1359 0x29741bd8533048e) (w 0x121c31f85bb0b1a 0x112c1d589ad14ca 0x196c32b84b3085e 0x1d544e783ad10a2)) (q (w 0x1dd42ce877d0b4a 0x9c4535877b077e 0x2b1a4d6ca790eee 0x17d430682e7039a) (w 0xa8451d89af0b16 0x1dbc14e82710786 0x171415386c7054a 0x16943aa89ad0a86)))) (q (q (q (w 0x29ac3bd859d0efa 0x1c0c0b0819294cb 0xce41a680e70eda 0x138c4d584cf1692) (w 0xefc428865b0c9a 0x29e43bb89cf0e6e 0x9c41e182a11476 0x10541d48781053a)) (q (w 0x101c48a871b0376 0x1b1c4d78a651486 0x1714152876f054e 0x16943aa89ad0a86) (w 0x29ac3bd859d0efa 0xa9440486c681cf 0x26bc2e0843d08aa 0x196c32684b30b02))) (q (q (w 0x1df42a185a70eaa 0x1dcc2d1877b0b3e 0x2cbc1fe465b81ce 0x2c5c58686e50eea) (w 0xeb432b84b30cb6 0x1dcc2d3875504e2 0x80c29b40e781ce 0x196e04b843884e3)) (q (w 0xfda404c47d14a1 0x5840c748518806 0x19724d6c35d122b 0x8644b349cf8cd2) (w 0x291251dc0bf0186 0x2452528c36306be 0x3440ca491581d6 0xf8400a40d18322))))) (q (q (q (q (w 0x1912532c0c70442 0x29d2535c25104aa 0xeaa53ac69d0a42 0x17b42ed4a7987ba) (w 0x9442e14ac78596 0x1a262fe868895a3 0x6340c7825700c9 0x2bc61f384d895d3)) (q (w 0x2be606b890d0e6d 0x2c2618883171489 0x2c460a585070339 0x10da597c1c50df9) (w 0x8ac2ae4b3f8132 0xf040438438968f 0x2d360fe826c9697 0x1aca5a7c44f0865))) (q (q (w 0xb9416a4b51881a 0x182a5aac33716a7 0x250c2574a7794ee 0x8ac2b04b578956) (w 0x2d7e201845a96bb 0xcfc327830f070d 0x2d8e56c84ae96c3 0x17625b2c0d903d1)) (q (w 0x10e25b3c5df15b6 0x211421c485190a2 0x2da614b898a908b 0x1d1a5b5c37f1051) (w 0x8225b6c119022e 0x2dbe29a853d042a 0xa2c3e884530da1 0x72c5104b71851a)))) (q (q (q (w 0x100c5b888130de2 0x1bc25b9c43b0872 0x734459830f0992 0x6ac04584af0da2) (w 0xde448e864f16e6 0x102451d48b38eee 0xa2c5b886d1086e 0xc3c4338b0d0716)) (q (w 0x193c26486f10396 0x22cc3bb8379123a 0xeac3ff87468c9f 0x31420380471472) (w 0x1b4421b85c30186 0xa341458b710fa2 0x24744338937050a 0x6b2433c3b30782))) (q (q (w 0x1d1c07a893782be 0x120406a82f110d2 0x1bc40898aa7027e 0x1ddc184830f0c1e) (w 0x22cc1e08379123a 0x208c5b587610c9e 0x1d1a07ac82911aa 0x2a9c0d680df02be)) (q (w 0x1bc4386808b0226 0x7340e581c70da2 0x21a407a886690d3 0x247445983c10c9e) (w 0x208c46a882906f2 0x1bc207acb6b0ec2 0x7045b0464f8396 0x248423e84ae8383)))))) (q (q (q (q (q (w 0x120c09f48678782 0x3d627d80f490d3 0x22c2459c3e50ac1 0x10442cd491d8126) (w 0x15d41d0856a96c3 0x2dae1ee853a8743 0x2dc637781170dc1 0x2dba5b9c3bf0a79)) (q (w 0x104427a4b75877e 0x16c25bbc6430c82 0x2dee3098b798a7e 0x11825bec28d1441) (w 0x21144bc44618816 0x2312422c3bf1216 0x14ea292c39f0a4a 0x68c42248c5877e))) (q (q (w 0x12ba5bfc82901ea 0x23521e9c3dd07a6 0x18ec59948d596fe 0x2dfe11583249667) (w 0x2e0600f80210a79 0xe825c1c28d04d5 0x69446a4b858862 0x47207ac0f51052)) (q (w 0x208a0d2c0030012 0x150c29b40f581ea 0x20a616083249047 0x2bec58282110e01) (w 0xed45b548d58a6e 0x2e261458388970f 0x20ca5c5c8a51565 0xb7c199856d0b0e)))) (q (q (q (w 0x2e363078945107a 0x2e3e2f48b0d1249 0x29e641e8a790c19 0x17640708b8f1719) (w 0xb425c6c5e90bb6 0x101417085730662 0x15ce2c2863f0c82 0x20cc2c3835b0c81)) (q (w 0x183c4a2883d05be 0x2e3c52e8b8c971f 0x176c2ec80e10ae6 0x17142cd45738bd2) (w 0x183418f81f5042e 0x2c5c1d5880507ba 0x2b1c1ba856d0aea 0x3842b98a790666))) (q (q (w 0x29e652e85db0bb2 0x2e362b684070ae9 0x167c33384431001 0x2e3e32f899e9003) (w 0x1acc5b784a3078d 0x14f2359c003047e 0x90c0f382071062 0x38419982d103f2)) (q (w 0x2e341d2840d0d66 0x128c13e853c8d67 0x15ac1f789250486 0xccc16881f90d66) (w 0x17640708a79171a 0x1b02359ca5d0bb6 0x1b32418c07100f6 0x29e6418872300da))))) (q (q (q (q (w 0x3f45c8c07b033d 0x2e5638b879c9727 0x282a56fc66515bd 0x6f43654b97869a) (w 0x18040b94b998e3e 0x261e2cf898682e7 0x1caa5cdc5830ad9 0x2e763be88850d62)) (q (w 0x2e7e3bb86010f81 0x1ddc3c08a490e05 0x2e8642c8a498602 0x2e845d1c64b0b5d) (w 0x10f40fe8b9d0b42 0x2e041e184390a7a 0x14fc16083f103d2 0xf1c5b74b9d87ca))) (q (q (w 0x2e8a5d0c3f50006 0x1c42524ca490b42 0x29243e8872b0296 0xf9429f82c1173a) (w 0x2e0421c843d10b2 0x7a41e1853d03fa 0x6409e81af07e2 0x7a41e1853d1286)) (q (w 0xc7c0c98ba107e2 0xdec1ba833512b6 0x14ac4a0848306fa 0xc2423185730756) (w 0x15dc2ba8b8d1736 0x8dc2b6825b04b2 0x183c16f8833107a 0x384359860b128a)))) (q (q (q (w 0x1f924adc5db0bb2 0x15244ad4a498cce 0x16ba359c6b30c16 0xa343cc495b8cbe) (w 0x2e762d785b1087e 0x15ac2cd83a91249 0xf643084ba180a6 0x1ec38f4ba387ae)) (q (w 0x1c34b4ba58f32 0x1c39d4ba78016 0x1a025d4c00d0016 0x2eae00680070016) (w 0x1c005800d0e79 0x16662068598975b 0x1cf25d7c5c10b8a 0x145a5d8c16502ce))) (q (q (w 0x2b741e34bb38882 0x2ede1f3883a976b 0x14da5dcc5210a79 0x11fc2394bbb8a42) (w 0x2efe2c3856c977b 0x118c5164bc18466 0x110422487ba9787 0x138c2728714978b)) (q (w 0x2f262728704978f 0x1f525e5c57f0b81 0x2f1e5e3870d09da 0x19a5e6c5e90c81) (w 0x2f3e05e80c5081e 0x281a5e8c4110b2d 0x178452c4a078892 0x2f4e28d855c94b3)))))))) (q (q (q (q (q (q (q (w 0x190a5eac5790e51 0x46a5e8c64117a2 0x11625ebc4ad137a 0x2f6620683d90b6e) (w 0x122c554840b09e9 0x2f762c1857097b7 0x16d25efc2331735 0xe9422f4be18b42)) (q (w 0xea422d445d88ba 0x2f8e10b85c088bf 0x2f9604080870d01 0x14dc29a83cf1145) (w 0xacc5d54be78aa6 0xc409e4be9855a 0x1cb4310872697d7 0x16341078baa97db))) (q (q (w 0xe2a5f7c5bf0b8a 0x28cc1d54bf18cd2 0x15fc54988e697e7 0x19045ed86449527) (w 0x2fd62a185c097b7 0x29b2568c58d15a1 0xd5c3204a6d8c52 0x12144f24bf78bea)) (q (w 0x17142a78aa909ea 0x2fdc59684110bea 0x19ee2db867a97f3 0x1c7a5fdc0f51685) (w 0xc4c5a1c6dd1686 0x182c30684b3162e 0x16e426e85f501ea 0x2fdc208867b17f2)))) (q (q (q (w 0x2f8a33dc5f5165a 0x15444a286130c6e 0xc6418e8b4297c7 0x2d0e25980f509ba) (w 0x16fa5fcc6690a31 0x2c6c5a1860d0c6e 0xe1a5a1c55117c6 0x19a44d34be38cd2)) (q (w 0xce438f86dd134f 0x190c1848319063a 0xc125fec5510c1a 0x1b7418781010762) (w 0x148c5868b170e4a 0x2ffe38d857f0b16 0xd7437e81c7103d 0x19a45ff86450672))) (q (q (w 0x2d0c5fe85e90aa2 0x2ffe2ff871a903f 0x2ffc40f83750e3d 0x2d0c5fe85e90e5a) (w 0x2ff62918536903f 0x184c2f48c018422 0x154440f8a85128a 0x184a33dc67b1756)) (q (w 0x17a42a88a851802 0x17d4305481f928a 0x2aa447186fc9803 0x1b7433481cb0c86) (w 0xb9c18983150e3e 0x238e2a785f50612 0x183a601c57f0c81 0x2eac2fa8c0111c6))))) (q (q (q (q (w 0x19ee33d871d103e 0x1c7c26e84b317f5 0x183418a86dd0626 0x2d0c5d548e38bea) (w 0x238e2a1867b11c6 0x1c7a5a1c6691441 0x18341848319134e 0xce42c58b170dba)) (q (w 0x9aa4d3c6430c7e 0x2fbc29b4bfb94f2 0x210c4d385e90a46 0x3d40e68bf8934f) (w 0x1b0438f843d0966 0x2fa64d38be90562 0x18324f5c66913d5 0x27ac38f8bef8632))) (q (q (w 0xeac36e80f50be6 0x2fa42e0858b162e 0x269c1eb843d0966 0x238c2a1867b1756) (w 0x190c173860c8cf7 0x150c471867b0bea 0x238e1f387268cf7 0x26824d3c4570755)) (q (w 0x14c50d49a181ea 0x1c9a4f5c87d0d3a 0xf443fd4a1b89c6 0x241d04be987ba) (w 0x26d45d5820305a2 0x14842ec85df0bda 0x17545d0868097f3 0x3d424d4ba181c2)))) (q (q (q (w 0x2fe4231871b0c02 0x1c942908b8d0966 0xeac1f5869d0b12 0x2e842ed449b94fa) (w 0x126c29b4ba18bb2 0x1a742c28ba10c06 0x29f41d5873107d6 0xf0c1df83ad0a42)) (q (w 0x27745d5449b876a 0x300629085ed1743 0xfc434e852116a1 0x2d442b98a7496a3) (w 0x2794070868107e2 0x148424d8c010bb6 0xfac537449b8786 0x93c11c869d0d02))) (q (q (w 0x126e1da83c30936 0xfc41d5846d0d01 0x148424d8575171a 0x14da24dc3b50786) (w 0x2fe45d58a6f8a96 0x2e341f5869d0b12 0x17642f585ed0756 0xed41e185210936)) (q (w 0xf1c00284728937 0xf1423786808b13 0x110c2e2872a94eb 0x3043608831084e) (w 0x93c5d048318b4e 0xf44576869d0aea 0x17ac24d8521074a 0x126c53a85890bda)))))) (q (q (q (q (q (w 0x9c5fc45898bd6 0x93c5d5854b0a6e 0x1c8a013c5210d3a 0x101c4d7872b1446) (w 0x2e3401383e50806 0x17b42f5849b0756 0x21cc4e240278a42 0x7d457d8bdf0e56)) (q (w 0x2e8430e849b0a42 0x20b438e871b0c02 0xee41de872502da 0x177c01383d10a92) (w 0x126c29085ed0b12 0x38416840278e5e 0x148401386b282db 0xef62908572804f))) (q (q (w 0xf442a4837b1609 0xb444da8b8d0756 0xc29085eb0bda 0x1acc1de80270012) (w 0x84c41845898a42 0x2eac4568719041e 0x1c8c127823f008a 0xeac1dc8aec808b)) (q (w 0x177c24d8575171a 0x1c6629085891466 0x126c1d680f50089 0x14dc029869d11b6) (w 0x1c6411c8bab0a96 0x176c2f683bd004e 0x2772022c5210b12 0x1142c083ab114a)))) (q (q (q (w 0x2eac2a58537041e 0x1c6402982390d3a 0x16242ed8a330bda 0x9e29083bd004e) (w 0x1484001823f16dd 0x81c3404045804e 0x17642ed824301c2 0x14f40fc85ed158e)) (q (w 0x8e602280270a42 0x11cc24dc00516dd 0x8e45d582330902 0x9c29e87fb042a) (w 0x176c3018b570a42 0x2eac11b804502da 0x148429e82150472 0xb42022c0270ff6))) (q (q (w 0x1142ef449b8936 0x2eac11982370936 0x148429e82150472 0x1aca022c0270ff6) (w 0x1fec2a483ab0bd6 0x14840228b8d004e 0x1162a483aa804f 0x1cba10ac05102e1)) (q (w 0x2d0a11cc71d0c3a 0x38416b449b8396 0x29b216bc2e50baa 0xf9c3f0458989ca) (w 0x1c6625c86f88bab 0x20c61b1835f1755 0x10c456c41500c9 0x236e0c781950c8a))))) (q (q (q (q (w 0x271615882ab1755 0x12b42ec80d915b5 0x288e5198a5d08d2 0x29d618c83131755) (w 0x2e2a56dc0270e59 0x184c5d7860d090e 0xe941fb87ee95db 0x2d462a88bae9687)) (q (w 0x27ca5c5c2970b65 0x19fc34d49f38362 0x1a6e1ea80348cff 0x2e860df81cd0d81) (w 0x1dda5efc5f11561 0x2fe62d0865d0c52 0x2cc600cb170289 0x2e457c4c0580c6))) (q (q (w 0x2be609f8145002e 0x5c421b80d7118d 0x2c6c4868b17080a 0x30140c5819515f2) (w 0x231e1ba8379072e 0x17f43bd8ae30efd 0x1adc5fc877707ce 0x6543b9841100f6)) (q (w 0x291433280ef118e 0xaa415780630efa 0xe3c1c88395056a 0xde438d83770eaa) (w 0x63a57cc3750eda 0x144e0de85131602 0x652580c415135d 0x11243be8b010ece)))) (q (q (q (w 0x3d458b84b30a26 0xac41558a448a27 0x144c07789b90ecf 0x2be44a386c7037a) (w 0x1c6c1c78377072a 0x1dd458b84b306f2 0x264a289c0f50992 0x102421b4993836a)) (q (w 0x1ec4a380bf0ee6 0x19124dcc75500d2 0x5240ce4b018b0a 0x264c3bb4bf9836a) (w 0x1ccc3b349938966 0x19943c0877d0b16 0x144c38189930cc2 0x1c6c1c78b1701ea))) (q (q (w 0x259c21c451386f2 0x251c4dc8773055e 0x1d541ca806900f6 0x264e1bc871b06ee) (w 0x1dca4dcc8250eed 0x26e2602c77d087e 0xde438d89930372 0x144c37283750eda)) (q (w 0x2c345448774980f 0x144c3728c070372 0x7a2604c3790e36 0x63c17980dd1162) (w 0x11c1d584870912 0x10dc52283d11476 0x1dcc15482af0872 0x3024034807b128e))))))) (q (q (q (q (q (q (w 0x1d541c78391072a 0x144c1bc871b06ee 0x201c3b94c09980e 0xddc3aa806900f6) (w 0xf440cf83790e36 0xde438d84850756 0xdd44bb876c9817 0x2c343ba80ff0372)) (q (w 0x302438183790e36 0x1dd407f81b91816 0xde438d8c07161a 0x672289c5130dca) (w 0x2be40a386c7037a 0x133c5fc87030322 0xe3c1ca83a9081e 0xdd43b683790e36))) (q (q (w 0x2be63ba83d71636 0x1b9407f81b9033d 0x144c3ba8af9162e 0x2be61bc871b01ea) (w 0x65451481490e05 0x1b9424480ff0372 0x2dc2268b170756 0x2be403d89470ee6)) (q (w 0x1d541c783950eea 0x2c6c1ba876d06ee 0x1c6c07a851307ae 0x198428c4af986f2) (w 0x10340dc86450f02 0x2be42648b0d0dca 0x3d4289843d1636 0xde438d838f0966)))) (q (q (q (w 0x2be63328be08a27 0x16f43be8755087a 0x184c29f8377050a 0x2f825fcc3910a26) (w 0xaa45f0c6c70892 0x1d5414285f7148a 0xa145f04c078cca 0xaa43be86650eaa)) (q (w 0x1df4603804497c3 0x86c29f860f06ee 0x301e28983910c26 0x1d9c2a785f70755) (w 0x144c309860f180e 0x25dc38147678722 0x1dcc09f88c701ee 0xe3c4dc807b1326))) (q (q (w 0xaec17887670eaa 0x3d42a1821b03f2 0x183c309839517f2 0xdd43b683910a26) (w 0x264e1bb83790e36 0x1dcc0a3807b0341 0x4fc463818b01ee 0x6e438186e500c6)) (q (w 0xbc415d8993036a 0x86c3b3838f03f2 0x184c1ca80f50a86 0x1c6c1c885130c1e) (w 0xe561bb875506f2 0x150c1ca8be11489 0x144c309853f0436 0x29121cac3770722))))) (q (q (q (q (w 0x15c2289c2a9055e 0x231e2018767881a 0xc9a4c9c0170069 0x18741a389b98292) (w 0x2fe6077814497c3 0x2cfa603c07b0ee5 0x27061bc83771382 0x197210ac0d10429)) (q (w 0x17e41d54b3f8b4a 0x302e0de871a9813 0x247a415c5a51055 0x2c6c5ed8643081a) (w 0xc545fc491f87ae 0x69c0c54c0d962e 0x3bc5fc813d05ce 0x4340888736981f))) (q (q (w 0xe941d484ce9823 0x147e12a851e9827 0x2cca404c4a51011 0x2345ad4b338916) (w 0x2e665d08b9896b7 0x262a5d0c08b17c9 0x197c484498b8cc6 0x24561aa89149213)) (q (w 0x23e2419c00d1065 0x197c3364be5889e 0x1a2628186888cdb 0x12424b7c50512dd) (w 0x141c54844918986 0x26ee30d89ba9523 0x2092577c3d715dd 0x17f459048258a0e)))) (q (q (q (w 0x143e1eb850e9643 0x298a60ac0f50025 0x14044e74a638a16 0x78e0f18524939f) (w 0x2d1a292c66515ed 0x13f43a64af78c4e 0x1a561cd86948e9b 0x2d425a3c66716d1)) (q (w 0x73c6074b6983ea 0x299e3328a66981f 0x136a60bc6630c65 0x13ec28b4c198a06) (w 0x33628380cc9837 0x2a22283c6651739 0x197c5bd450b8a16 0x2dee27d85149513))) (q (q (w 0x27a53bc5ff14ed 0x124204ec09d0006 0x186c548409f89de 0x5ce27e81728923) (w 0x1a3a27ec5031641 0x13fc292468f898a 0x2a462d28af68a4b 0x285a515c5a31455)) (q (w 0x13fc56f4a1789f6 0x2bde3338b7c95bf 0x299a4b8c5a312e1 0x141451b44ff89fe) (w 0x299e3308af4946f 0x267a283c5a10a0d 0x140c2e34af58cc6 0x2c8633388148b8f)))))) (q (q (q (q (q (w 0x2d22281c5031115 0x19a44d5488b8cd2 0x29fe2fe8a7e9357 0x1c525a4c24f0b2d) (w 0x7454c4b7d836a 0x1fec29089d69533 0x2e7620183f493af 0x1c1a513c43f144d)) (q (w 0x14c1214c1d8386 0x90a60fc56d0ad6 0x21f434e80530496 0x1ab635685409843) (w 0x3062611c2ef0c19 0x2443404c1988ca 0x2e342cd4c25812a 0x2ed429e4c278ada))) (q (q (w 0x16fc20a8a42976b 0x30ae1f080369853 0x7aa616c4431211 0x30be003800b001a) (w 0x17ea618c00d03c9 0x110c3de4c338902 0x139c3364c358dae 0x30e6271866c986f)) (q (w 0x19ca61dc4ed0a49 0xd3433640fb81f6 0x2d865b085708ce7 0x244a499c9330c1d) (w 0x30f625684b107a2 0x30fe2f984850c1d 0x31061ec83d70c25 0x1b0255fcabf0bb9)))) (q (q (q (w 0x29643194c43851e 0x9c3944a5989ae 0x185c30c8c458e5a 0x183444e8612988f) (w 0x1732624c3190a96 0xc4c6174c4b8c2e 0x248a5f7c60d17de 0x23562a18b0511aa)) (q (w 0x2dc2626c31f0c1d 0x1b825b8c4930232 0x313e003800b001a 0x1a924acc9590c85) (w 0x3146006800b000e 0x314e006800703cd 0x3400580070e7d 0x183431c85c098ab))) (q (q (w 0x184c48f85c498af 0x316e158855118b3 0xeac2c58bdb0b85 0x30fc1d54c5d8be6) (w 0x317432086430b16 0x183261fcc590a9e 0x1c3262cc6410b72 0x6744128c5d8292)) (q (w 0x316662c8c3e98bf 0x30bc630c54315f5 0xddc62c85f50556 0x2dfa61fcc3f18b6) (w 0x295a62cc2c70c46 0x314462c8a5786ee 0xd4c5d4833911be 0x20cc43d8ba703ce))))) (q (q (q (q (w 0x340058007185e 0x291461f836106ca 0x316661f836106ca 0x157a62dc5e90c19) (w 0x157e313822b0b4a 0x317245ac6231169 0x154462b4c5d82ae 0x30fe61f8c590562)) (q (w 0x170262bc6050c81 0xe3461f4c598722 0x30fc302864298c7 0xf9c35c4c6398c6) (w 0x270453a8c5518cb 0xc6418d8a6506f2 0xfdc03383930626 0x318c26e8aa90e8e))) (q (q (w 0x153c2db83751752 0x15fc628858b0b72 0x1634005800d000e 0x19e61f83130632) (w 0xc64189858d14ad 0x97c57d49c1987e 0x30bc03389c118c7 0x30fc18c83130b1a)) (q (w 0x270612f8c6080cf 0x30fc1898319185e 0x30fc18c831314ae 0x319e25c868894af) (w 0x249c4de4c698202 0x1704302875698d7 0x295c1b282ab187e 0x1c43de406780ce)))) (q (q (q (w 0x188c30f878e8eaf 0x41c07e86ee94af 0xb1c2ff8302987f 0x1db4115877a98db) (w 0x7140e186bc98df 0x63c021806498e3 0x17fc4724c73832a 0x5340ab86fc91cb)) (q (w 0x31de0a5870498eb 0x30fc37280ff0ee9 0x31e6005800e987f 0x19725d3c00d174d) (w 0x114c2e24c7b81ea 0x31fe286842898fb 0x27ca640c1070609 0x8dc5df4c838292))) (w 0xc3c0db8386977f 0x8361068540990b 0x46a2a0c54b0ed5 0x321e0048003062a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,807170154542482580947650297928),(9,11677712430),(10,515043509127709532471063355532),(19,133606434652190),(25,954875282531164297),(34,15638102220),(51,16980517057),(78,927837191354318991),(79,9335146994218279608473),(101,8966090515553747280019),(102,4243161012903637934105),(103,534854176828936409132123234440),(104,8117414157133615882380),(115,14563532854),(122,95),(125,1012654900665982928595003260938),(181,102265185861787),(182,116010960453811),(185,47834259185689),(204,101716503879823),(210,117657945956491),(224,3505174140419878133785),(240,10994736874783114616842),(241,29922832695026112912244742),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,23757471843),(260,95668787273862),(262,197919140020263),(266,4462632773285693789005807826985100),(278,48383880863775),(284,1135009371282956318),(289,837765199746654346),(290,1053937981860438154),(291,1053944578930204810),(312,127558516859049),(328,123616834470152191827386402),(350,1080969475564880016),(351,6530723924975274491984),(353,16616688732438838669006218255830958086),(354,58337054090517623562469515),(360,102266662445202),(361,133053390684339),(362,133052988022930),(363,134704335896755),(364,133053390676114),(365,9335133493865228107976),(366,174245343525690887222909672204452575641666),(401,302090619030650835145106874395),(441,9039899997201130422428),(458,12953460790),(464,8670987639222433071242),(465,58337349238422802915295372),(471,1468216364308684806),(472,15571107879),(478,16980533483),(489,128107534688406),(500,12175328513094859710474),(509,15168299209),(510,11744493598),(512,1053960524265021644),(529,118761685459079),(558,131955422773392),(559,959381633421082768),(560,1080985420631179408),(563,132506990485703),(573,1058460275534053515),(584,562999986703556637),(589,35737819283481),(591,1135039611745673331),(623,869298093987987609),(635,16913244316),(636,508958440845213713),(638,517963990832963654),(639,67078129066063),(641,515045622607832817354071015511),(643,7600923311626445979695),(644,806211407535628314),(645,391830761847857166),(647,1139543211440201929),(649,869293696008462390),(654,23757406307),(655,130307833077937),(657,16242262243),(658,62128581632032),(661,133605831139541),(672,14497095849),(687,486447588594638895),(697,139104530292962),(702,139102717935797),(708,423388398255300637),(716,1135037413930442924),(724,14462751817976563482670),(739,517964540790104138),(741,1139544861915447469),(746,9298212923638247186507),(753,3357699267022003896351),(754,30238650343438),(755,139104664256712),(807,83568924041249),(810,553960348433203222),(813,936862535235526815),(821,14351864145614343323654),(822,563012083009683516),(823,14315123789751604543522),(824,14942159955973048975366),(825,4612194984015327404061),(826,1139544860908855453),(828,14499591248083033849922),(829,1139543208419901470),(830,139104530137272),(831,2711851),(832,711649014735487006),(833,14496899225),(834,3219811),(835,14647165200672710262850),(836,517963990832963606),(837,14942313105852063088706),(838,15052993570294320398402),(839,133055337062601),(842,262473514573395310948597170186),(843,1089951383434608754),(845,896308694488260742),(846,133606502392010),(848,1080944184179867760),(849,702641815480746012),(850,1053922586415644778),(851,936862535503929483),(854,31737992437986521172475938),(855,562985691509096496),(856,391843406298734618),(857,134156727967970),(858,1058459725644046478),(859,62127709175822),(860,414381198463688735),(861,508942495175229478),(865,1090000867430719627),(866,1139544861982916817),(880,684627416971264024),(895,43432789884945),(896,127557913190584),(907,68725584363552),(908,1089954680358510679),(920,1085496717980852429),(921,139104060145845),(923,80273610948662),(925,837749804301860922),(926,864771402066083904),(927,927821796849270862),(929,963869287847886934),(931,80273610948698),(932,396364600662482975),(934,47833453879321),(936,103916332540050),(937,1135006073687965820),(939,8929151935873978343439),(940,8892375600151817486536),(945,130306356682952),(946,132505581248717),(947,1058460825156141226),(949,127557845917865),(1012,864786795631353905),(1013,62127709175878),(1014,119311240405196),(1015,113813011112078),(1016,4722659247634904252433),(1017,409860003831472150),(1018,6420237140058287759494),(1019,139104530342104),(1020,932357836364963985),(1021,133606435258566),(1022,119311441690777),(1023,118211795427475),(1024,508963937799643153),(1025,972895730972352647),(1026,119311240405195),(1027,977397681265098894),(1028,14564352151),(1029,116562259992721),(1030,71334740879533037279838348),(1031,954876934080757899),(1032,5903674262249538740366),(1033,968386083359547545),(1034,4722875425365424463904),(1035,131951865233501),(1036,3357699270320807403551),(1037,8855139778499468304443),(1038,508958440845156369),(1039,139104395919529),(1040,15704998011),(1041,16175087782),(1042,409860003831472142),(1043,409863304178294798),(1044,806211407535628330),(1045,481917598943272974),(1046,1094477525801844870),(1047,113812808876118),(1048,7121294485151041167390),(1049,98968060395688),(1050,109962371203209),(1051,118211527385238),(1052,3468235601431167705102),(1053,68725584248858),(1054,102266997989522),(1055,139104596893867),(1056,4722929468561154310176),(1057,1139543212648366288),(1058,118211392749710),(1059,127557778735257),(1060,139104530088114),(1061,851266649557827642),(1062,12952387614),(1063,963850593868234838),(1064,8634008583232654786698),(1065,6973580914923319853086),(1066,105563720523806),(1067,105563317870616),(1068,14362591327),(1069,138550948356154),(1070,105565599572026),(1071,12885958746),(1072,707150362641645626),(1073,1134987379708313724),(1074,118211460325578),(1075,968391031765778567),(1076,65289853522526062886723734),(1077,117660630048832),(1078,117658348347422),(1079,138546787573847),(1080,134154848501913),(1081,1080977170870689822),(1082,1080977173152391232),(1083,10670784566),(1084,7084265876919165763648),(1085,139104530219186),(1086,133606502391978),(1087,941322697039339552),(1088,138554102481008),(1089,139104530268376),(1090,128107466850390),(1091,1139543210634641553),(1092,83015275634714),(1093,72842392741188782034214944),(1094,62871780463815627174445190),(1095,1080992564033478686),(1096,1053955573106466846),(1097,1134992872366907451),(1098,8929061886975671803965),(1099,9298212941231439749181),(1100,927847083804196911),(1101,927847088032440384),(1102,1135041812513890484),(1103,8670987641972487217325),(1104,68727396483163),(1105,132505111175335),(1106,132505715417264),(1107,131957100232815),(1108,4722897968105995878491),(1109,129206173802669),(1110,1067447679351627914),(1111,131955691233424),(1112,114363101986951),(1113,7489927593560938135594),(1114,517946946456313882),(1115,6494024117452704669832),(1116,7084382987553988771984),(1117,9335147008512400982216),(1118,65289669010057027776749704),(1119,113812742193233),(1120,4353949547791886106646),(1121,4058765613814977445902),(1122,127557778923686),(1123,129206643695786),(1124,977373487780929670),(1125,936862532081139847),(1126,9039481125597648617532),(1127,4501523500931586908202),(1128,1139544311555875029),(1129,797207507151290400),(1130,1085491768702066862),(1131,132505379938511),(1132,129207784136843),(1133,626464157735231702525732356240),(1134,38689795687281930933755921),(1135,1139543212648317098),(1136,9039454100151123853362),(1137,711627570298839070),(1138,517946396499173414),(1139,1139544862318485724),(1140,644075223075119146),(1141,36876591447815424003498039),(1142,8744333213820420489264),(1143,4353683833214512390169),(1144,4353949547791953354774),(1145,139104060407989),(1146,8744306190573187645514),(1147,36876185524866912287866959),(1148,132506990543049),(1149,851250702679670816),(1150,9298249011817350627508),(1151,1139544860908855483),(1152,139102516641949),(1153,1080959577744744497),(1154,1080943079768596527),(1155,114363102470286),(1156,563012083009585200),(1157,118211393175694),(1158,114363102093451),(1159,968390482010407111),(1160,7084252354570109820987),(1161,121510599164104),(1162,8117409665079062012051),(1163,1085485721589465289),(1164,15571026037),(1165,118211594494102),(1166,114363102126215),(1167,139102785249468),(1168,968389382498336903),(1169,119311240364231),(1170,1099011914909532372),(1171,121510196510920),(1172,1135040162575352020),(1173,7084401006900636123292),(1174,8744779075131332714570),(1175,133604757168309),(1176,128107333427404),(1177,65288783237538580517322812),(1178,139104060383445),(1179,5903674262249538699403),(1180,16913006721),(1181,977398780709625990),(1182,7637843847213575487627),(1183,968386083359498375),(1184,133605831188693),(1185,116009685147786),(1186,16376332457),(1187,783705503623798799),(1188,131949650640955),(1189,8154384215269987958920),(1190,128651115585590),(1191,47830836396057),(1192,4612235493320014839834),(1193,118761551495349),(1194,14027399334),(1195,1058460275534569670),(1196,139104597278893),(1197,4612194985665668907088),(1198,1135039612953796816),(1199,73752592532275843088703636),(1200,128656685785142),(1201,1085489020191482032),(1202,563012083009732682),(1203,109412682498185),(1204,109413823348873),(1205,16174940336),(1206,133606435119305),(1207,3948017612972643049501),(1208,4501487493027436552234),(1209,8892375597952793968813),(1210,355801964828901393),(1211,3468253615829677219862),(1212,118211594543254),(1213,531473140380385302),(1214,62871780463815627778539664),(1215,900821639964467334),(1216,4612109407376003186762),(1217,1139539913509298381),(1218,936862535235395729),(1219,62129655578703),(1220,563017029738184778),(1221,562985691509030944),(1222,4058707078016749789201),(1223,3468343687822224572433),(1224,4501415414540529975327),(1225,900812294585450633),(1226,36876185524866361928048666),(1227,68725584314442),(1228,76171071410338254386724999),(1229,576529477887787040),(1230,932356186829086859),(1231,4722929497701635309627),(1232,562999987106488352),(1233,716158662817660982),(1234,55616491349509745386070151),(1235,1085484072456257681),(1236,95668787273871),(1237,8891754032474874150944),(1238,76472675500278829288685715),(1239,16175169744),(1240,119311374639250),(1241,576529479699906651),(1242,8966176068551625236614),(1243,4612235493320014839850),(1244,4501275802401721540637),(1245,562999985160208413),(1246,118761685926023),(1247,4722789871818059030553),(1248,132506319126575),(1249,9335151512113102061741),(1250,8892199937224012447774),(1251,5719040153687721467986),(1252,1053911039865626678),(1253,4722875450107926011952),(1254,36875705900513246224801823),(1255,549504033107746847),(1256,549489738181656650),(1257,133606435012778),(1258,95668787273867),(1259,8966176093292985958600),(1260,4722875441310759321679),(1261,1044959372726878408),(1262,15168372905),(1263,1139543212648243404),(1264,124258706833543),(1265,4501415414540529909791),(1266,16376537304),(1267,132505648406739),(1268,576529477887787088),(1269,8966180598540202827950),(1270,139104530301148),(1271,549489187821428762),(1272,1062978719843991756),(1273,3468235600881277681689),(1274,70729872118832601561677962),(1275,977397131509285006),(1276,62870046267194771252543623),(1277,968387729405624455),(1278,4722789871818058752025),(1279,576508586428203033),(1280,64383048328715367900954771),(1281,1085495067505270953),(1282,58829174300726),(1283,38690238422645002025041937),(1284,977351494192562208),(1285,4722875425365692899360),(1286,132506990420137),(1287,4353823445353052389407),(1288,3468402267055859392541),(1289,1094493471136465043),(1290,121509726724252),(1291,50033685176349),(1292,423370802646458390),(1293,86869807964190),(1294,118761685926095),(1295,133605831123154),(1296,4722659247085215547417),(1297,1094498968695120058),(1298,423388948413816864),(1299,576522880616620064),(1300,17594266632214),(1301,563012083009781839),(1302,549489738181656602),(1303,4722915982503632887863),(1304,1058459725644292241),(1305,133605831123122),(1306,4612194984015730270287),(1307,576525630670856271),(1308,118760611709065),(1309,62871485144761566481203340),(1310,127556637827247),(1311,11879637135),(1312,1053956675907190982),(1313,9298244509318241714380),(1314,98967590600758),(1315,9335151511563212128460),(1316,1135039056150757441),(1317,53199119357155448965939336),(1318,133606837780693),(1319,1094507216374530222),(1320,869298643206905910),(1321,133597307232307),(1322,1053937981860438159),(1323,128655343706227),(1324,40378910957826703127137852536375443482),(1325,134156726722611),(1326,133605831155925),(1327,118761685508231),(1328,1139540462862344379),(1329,391843406298734606),(1330,70427603630808318149271692),(1331,563001635836788765),(1332,37782879889577884168896591),(1333,139102986313901),(1334,3468402267056396263453),(1335,15167987878),(1336,1139544860908806301),(1337,9298240006267967611082),(1338,869296444452093982),(1339,70125667080590717694394423),(1340,927828394320977935),(1341,9335137998015013961932),(1342,133606435135701),(1343,4722884457307113766999),(1344,833236304170188832),(1345,3948026620171965292614),(1346,1139543212648235177),(1347,6862598652675005603862),(1348,65288783224021183760269360),(1349,9002983955862879862816),(1350,1139543212648112304),(1351,698105774689484831),(1352,486447590205251631),(1353,1139543212648267957),(1354,4243174525901812154442),(1355,544757697290793403921059741836),(1356,118211594018951),(1357,1062978719844114637),(1358,423388948413816861),(1359,121510196502728),(1360,16376332489),(1361,1058462474557808840),(1362,1139544860908757171),(1363,972895731106177177),(1364,139103053611165),(1365,8375371313497579864114),(1366,132506319511759),(1367,70427898814747242860322966),(1368,1139544860908757149),(1369,1085497818096500936),(1370,4381532825482060410886609703657546),(1371,1089989871509602502),(1372,133055404237001),(1373,132506319511753),(1374,8375371313497647243314),(1375,604188187982397543951496863770),(1376,15168364745),(1377,118761685852310),(1378,132506990485680),(1379,133605830910133),(1380,127557778874534),(1381,7121294487350735511691),(1382,62871706699349633019265160),(1383,8892199941622528737425),(1384,1139543210836074669),(1385,576496490458316831),(1386,97318457368710),(1387,851282595832750218),(1388,133055471313042),(1389,129203220398110),(1390,15168250022),(1391,62128313196576),(1392,833236304170287136),(1393,1094504467595501774),(1394,118761685434503),(1395,133053592002706),(1396,544755278406032920444406988938),(1397,932356186828841099),(1398,76171219033845833395470508),(1399,133055337078985),(1400,36876185524866912287842330),(1401,1139543212648169673),(1402,4612217503662865915963),(1403,4169256924873861890073),(1404,508963937866612783),(1405,127558516850856),(1406,1139544862318362829),(1407,14430052502),(1408,1139539913106628796),(1409,1135040163179331795),(1410,127558517194926),(1411,1085496718383489169),(1412,869296444452053046),(1413,132506789249228),(1414,14564384972),(1415,119302380855327),(1416,409845160357371918),(1417,121510599155912),(1418,1044959372928270542),(1419,14564294809),(1420,1135040163179372760),(1421,14832836817),(1422,1135040163179331785),(1423,127558517186767),(1424,508942495779250208),(1425,1139539913106604205),(1426,127557845917849),(1427,132506319519918),(1428,101716503879814),(1429,1139539913106481325),(1430,139102986395829),(1431,711654505246343185),(1432,1135040161501552841),(1433,134706416558269),(1434,1135040163179331796),(1435,127556637827241),(1436,118761685901459),(1437,1139540462862180509),(1438,1139539913106366621),(1439,4722915986902551871535),(1440,1139531665762648237),(1441,1053956125748215946),(1442,562999986166915103),(1443,4612194960923368357905),(1444,1080994218401956011),(1445,968388282986668167),(1446,752161614132011022),(1447,1085481323207401670),(1448,9298244509314483323049),(1449,134706416214162),(1450,74055635522307258066354322),(1451,972895730300936330),(1452,134704336044232),(1453,932325396946477102),(1454,36876296263881447094837295),(1455,941365585442832528),(1456,76171182131344440615600298),(1457,8929192521607073153170),(1458,98416425255046),(1459,1094498968359354514),(1460,1135039612953428137),(1461,119310502117542),(1462,968361341193633882),(1463,124258102919302),(1464,7932816107608877383704),(1465,124259244040358),(1466,1017931727178678406),(1467,1139544860371943580),(1468,8596759261230744305712),(1469,576511335945928736),(1470,1134992876326101023),(1471,4501487472134567903279),(1472,15167774855),(1473,4169459592354651783182),(1474,581900130410785320858819879050),(1475,119310904795302),(1476,4722659249833927507985),(1477,38689795687284129957158929),(1478,129207784546474),(1479,4612217505313207337019),(1480,3468343696068628963350),(1481,28412671594231251891118105),(1482,864759853837975584),(1483,38690238422629056153649181),(1484,105563720646689),(1485,1085496717980573866),(1486,114912791191690),(1487,14362271834),(1488,932325396946477086),(1489,134154445988024),(1490,7600923336362504347663),(1491,1089970077414260850),(1492,837768498281513018),(1493,810742502202261534),(1494,864790096045736000),(1495,9298244509318241452204),(1496,7084391984856363483200),(1497,4722789871817454780433),(1498,1017931177355690118),(1499,563008783400951834),(1500,133606434980006),(1501,133606435258534),(1502,121510397894802),(1503,1139539913509134509),(1504,1139539913509036205),(1505,950326597759229978),(1506,131955220422673),(1507,16912711773),(1508,837755298839748666),(1509,1139543212648366256),(1510,139104530301116),(1511,435806883542358030672054009992),(1512,9335151511563211866284),(1513,8375371309099063795754),(1514,8633787863964255625246),(1515,7969961829221736317074),(1516,130307765969102),(1517,1139540462124204220),(1518,1085496716369961130),(1519,1139544311152943261),(1520,562982392370028573),(1521,35738154893344),(1522,132506990534857),(1523,132506319397033),(1524,133606435135689),(1525,65289410570967669760229521),(1526,133051511169054),(1527,1099005867662516396),(1528,35737886392352),(1529,1094498967956816050),(1530,16175169712),(1531,139104060137653),(1532,65288783476248604570755208),(1533,62265509529859517418168362),(1534,133056612335782),(1535,86869405491230),(1536,7527100332376132321416),(1537,1139544862318485692),(1538,131955220422710),(1539,927771213206642703),(1540,1139545409590984885),(1541,86865042743313),(1542,7527086821577518686344),(1543,65288672696703320975310984),(1544,716156463526002742),(1545,119311374590104),(1546,1425454),(1547,4612235521359776063548),(1548,4501523517975896342554),(1549,576511335945863200),(1550,864776894657339417),(1551,8707921672960638042284),(1552,8966180598540001484974),(1553,127556033904821),(1554,7637740263321761865758),(1555,9298240006267967209642),(1556,9298244509318241714317),(1557,1049431082355728518),(1558,4612194984014454849553),(1559,124806650757288),(1560,6641602578041531351174),(1561,1135041812513841332),(1562,8929151952371149840465),(1563,4612194984015260254237),(1564,563012083009675324),(1565,563012081130143773),(1566,995413729243398294),(1567,117657944973335),(1568,14027399352),(1569,5829819707764255350814),(1570,86869069873182),(1571,86869808209950),(1572,1135040159957811369),(1573,4612217506962810355762),(1574,9002983991054970454168),(1575,810742502202212376),(1576,1053941280395296874),(1577,810742502403670154),(1578,927840490828922958),(1579,1139540463734718649),(1580,1085497268139204793),(1581,139104530268344),(1582,85765866643483),(1583,5755807521800093687822),(1584,132506319175848),(1585,127558516801583),(1586,3948017612972643278879),(1587,517963990765346838),(1588,517963990765592601),(1589,8154433776310325674119),(1590,517946396499173398),(1591,1053944571010342955),(1592,83572547657757),(1593,544755279439118145865691332752),(1594,711654509138894875),(1595,6862891406993494630427),(1596,54408008319304680359378960),(1597,70376932425838),(1598,1085495067438088337),(1599,4058639521273291726862),(1600,4353823445353052291103),(1601,3468253628474060939289),(1602,4722659249834464370713),(1603,833265447470293131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b2644c5f51271 0x67a645c5a700f6 0x248c2194c8d80da 0x184c2df85630b02) (w 0x17dc2a188d718c2 0xeaa647c2eb03ee 0x18043e44c9187f6 0x1fa43d04c938bfe)) (q (w 0x29241c247e9920a 0x16943dc43858d5e 0x85c15c4a498b4e 0x325e00482d0992b) (w 0x30c05f82190571 0xc5418e8c549933 0x327606c84ac9937 0x16343e2859d0f8d))) (q (q (w 0x9540614c9f967a 0x1b40ce4ca184b6 0x1a44124ca382ae 0x329e0368724994b) (w 0x32a627584e90d19 0x2782655c28d0ebd 0xf3428c49e1840e 0x196432b84470b5e)) (q (w 0x19660b0884e8b5f 0x62a656c3e50d71 0xc245904caf80b2 0x32ce2908c929963) (w 0x7aa458c0871161 0x138c3e04cb582c6 0x2e3e2ce8b8e996f 0x278a65cc20f15f5)))) (q (q (q (w 0x19aa4f1c3410c3a 0x150c3064cbb82a6 0x32fe14286ae997b 0x1e6c11289e30f81) (w 0x29be1018a6e93c7 0x198c1c34cc18a42 0x32143774cc38682 0x278c3924cc58eea)) (q (w 0x2b4c39249e38f12 0x15c2569c6630682 0x33262c08cc787d6 0x31ea665c5830e85) (w 0x1aca666c6630c3a 0x21f42908577119a 0x1e6c1a086630c3a 0x26443e04ccf8f8a))) (q (q (w 0x334e1a0861d19a3 0x26aa66ac7c9058e 0x33543cd4cd7996e 0x333e66787250eea) (w 0x335a66ac2970d9d 0x33541c44cd7837e 0x261c3da8807011a 0x183c29f852d0996)) (q (w 0x23340df85db0c1a 0x3d466b87c70af2 0xc241a086630c3a 0x1dd4569830f0dde) (w 0x233666787250f36 0x22740fc8277175d 0x221465e86130a6e 0x1f1c0df8cc30612))))) (q (q (q (q (w 0x148c3cd862b0b3a 0x23346498ccd0aae 0x1e6c3ba89e3199e 0x11ca466c7250f12) (w 0x23324f1c5df1466 0x179437748cd86fe 0x2b4e4dc870a8bcb 0x33362f683130c1d)) (q (w 0x30da503c65f140d 0xddc4664c37868e 0x1c94669879a919b 0x23363c488cd0582) (w 0xe1a667c1050cd5 0x29341d54cd385ee 0xdfc4664cd5962e 0x335e3f987c0919b))) (q (q (w 0x1d0a466c3771199 0x2f2a66cc36906d6 0x39408f4cdb8a8e 0x337e334838899bb) (w 0x17a43214ce1867e 0xc242a18c5a99c7 0x7044f94ce5870e 0x154c4aa85c48383)) (q (w 0x3122a9c58b0756 0xce45f149f38062 0x152c62d4ce78f36 0x3364673830919d3) (w 0x18a40ab8bc299cf 0x135c23188489787 0x1f040ab862910b2 0x18dc5e644d78e4a)))) (q (q (q (w 0x21643148157157e 0x339c67184dd0f82 0x23343e587250f12 0x2afe61f8cd690b3) (w 0x1e243858ce10f35 0x167429087c499af 0x1e6c3348ce499c3 0x101c3fc87b499cb)) (q (w 0x1b3c29f8b17130e 0x1f1c14b8c5b0c1e 0xdb466b82e719ca 0x338c31f857704b2) (w 0x1f2c385879b067e 0x1f2c2f48789119a 0x135a66bc859119a 0x23343e58cd709ba))) (q (q (w 0x5240e044d78f12 0x1e6c392870b0dde 0x1dd43c4885909ae 0xa1466f879a8383) (w 0x167459e87c489af 0x14dc10d88850e86 0x67242cc51b03fa 0x78c0a9832b007a)) (q (w 0x21641838103020a 0xb1c3118c930b9a 0x190c2f085f50f92 0x1f2c3ba838b061a) (w 0xcec19e8339050a 0x273c3cd866901ea 0x1dd43e486231926 0x324c32e41538f36)))))) (q (q (q (q (q (w 0x17363e4862303c7 0x54e26b81530e49 0x1f24163862319a1 0x1a0a26bc7890eea) (w 0x16743e28b01162e 0x1d0c10185530f8e 0x191464f85f50be6 0x1f2c26b83390c86)) (q (w 0x17343ba4553919a 0x3d43c4879b0cd2 0x327e58b861290b3 0x334618e858b0aa2) (w 0x54c2a986690b99 0x23343ba878901ea 0x54e0e087250f36 0x154e668858d0e85))) (q (q (w 0x1c922e6c623064d 0x1f2416386231372 0x33463cd833f0eea 0x54c385833f1371) (w 0xb1c31187250f36 0x1e243ba81c10f92 0x1f1c67085d882a7 0xda4168855301c2)) (q (w 0x135c2f489ed0c86 0x194c56988cd0f96 0x54c16087250f12 0x336418e8ce889af) (w 0x1f2c42c85e90c86 0x24aa26bc8cd09ae 0x17a44f6864304b2 0x1f2c26b870b19a2)))) (q (q (q (w 0x135e3c488cd02a6 0x64c32381d51159 0x34c0fc82e5031e 0xb64169800901ba) (w 0x75412d88ac8aa7 0x374069818f0326 0x174c16b8b670012 0x1c2c2a986430c8a)) (q (w 0x54c26b8339067e 0x1e6c46687cb0f12 0xb1c0e087c882a7 0x7063ba87890582) (w 0xc3c662864b0605 0x1bbc3ba8725187e 0x1f2464988f085af 0xce467187ca89af))) (q (q (w 0x7040a9879b05ae 0x30fc18784d7119a 0x1dd43c481530dde 0x26420a9c7250f36) (w 0xb5e39287c10c52 0x414335803d0655 0x18a40cd819d0206 0xc34337803d82ae)) (q (w 0x1dd43a087c30f52 0x115c4f941058f36 0xa5436787c703aa 0xf4034866f0526) (w 0x1d043e187a9033a 0x4141c5828502ae 0x1c2c55487c10cd2 0xb5c19e833f0676))))) (q (q (q (q (w 0x3d4392879b0eea 0x1e240e08153157e 0x6fc39288cd0f96 0xf61bf879b0e4a) (w 0x10da082c4890329 0x16ca0a9c7ef08c2 0xd943a141c18b3e 0xf61bb803c8527)) (q (w 0xc9214ac28d1315 0x118613482d785f2 0x135e1a0866315c1 0x2bb4309848712e5) (w 0x1f1c4428bf5197a 0x15e41f3855e8aa7 0x19ae01e83808c8f 0x14843fd873111a9))) (q (q (w 0x10dc2b18b0490b3 0x114c0458b17135e 0x73437786cf160e 0x1ed465b89ab0396) (w 0x169c3e387c5110a 0xd043af85a10b4a 0x233657a87ca915b 0xd04331861d0c65)) (q (w 0x32cc35985e1196e 0x1f2c45688cd1926 0x187423048d58eea 0xc7a4b9c3411257) (w 0x10340fc845719aa 0x2fd45b48baf0b8a 0x154c3e388850d9e 0x25cc142828d0516)))) (q (q (q (w 0x324c46a87c50456 0x1e2407a88ad119a 0x1f2c01e875f0eea 0x2bea2a9c66b0f36) (w 0x10441d5466b8a7e 0x2bea456c5c3114a 0x323c44e48cd8b72 0x216418d8b25197a)) (q (w 0x264615a8c7c91ab 0x1d7c03688d50bc9 0x1dd43e289910d9e 0x169c3e387b5110a) (w 0xf43af85a10b4a 0x1e222f2c7250aa6 0x23563e58661133e 0x1f2c30e82d704dd))) (q (q (w 0x1f1c4428c7c85af 0xa2416183249373 0x1ea414289b9050e 0x1ed430e87410f86) (w 0x1ec03686cf1256 0x1d7c16b807300ee 0x23543c487cb007a 0x53c65d42878eea)) (q (w 0xbe40ff866f0656 0x1ea41378201029f 0x18743af87410f86 0x7fe1a183450eea) (w 0xa2461f82c305fd 0xe5c4dc83090636 0x1f0c3d48269050a 0x53a137c7750e82))))))) (q (q (q (q (q (q (w 0x18743a087c30f52 0x1b3c0ec826f00ee 0x1dc03d806d0f6a 0xd0c38581ff00e6) (w 0xa1c19c8347068a 0xf43af877511aa 0x53e2a987890f96 0x3d43e58661133d)) (q (w 0x2fa458241ff8f12 0x17ac5c683ab0a92 0x1f140ff8cb30d66 0x1e240a782250456) (w 0x3d401e875f0eea 0x3d433085e503c6 0x1e243e5861d0eea 0x40c667414f8e4a))) (q (q (w 0x154c1bc814e8207 0x7fe31487c0829f 0x28ca137c66918f5 0x2b1446b8bdb13d6) (w 0x15fc2908c210b86 0x169c3e387c50f6a 0xf43af85a10b4a 0x162c1d54287829e)) (q (w 0x2fd4452847d0513 0xa1414687c713ca 0x32cc3e2822b08c2 0x17a4160887b0bba) (w 0x1dd465985728587 0xb5c5bf87c485af 0xa1c3ba865d0586 0x1d7c0a780f50cd2)))) (q (q (q (w 0x235a143c789007a 0x26bc36282c38be6 0x1f1c44287b50afe 0x197417cc5a10b4e) (w 0xbfe6498b3f0f8a 0xf43af8775050e 0xa1e33480f5029e 0x188c3e283bd0f91)) (q (w 0x1e2414383438c4e 0x1f12143c79b029e 0x249428d85211522 0x2f34671857709de) (w 0xbe43e243458bd2 0xd1417f42f98b4a 0x1c2c19c866901ea 0x1e6c14381ff067e))) (q (q (w 0xf43af87750f12 0xd841494287829e 0xbfe4aa88f88527 0xa4c1a2c54b17dd) (w 0x15dc548429386ca 0xa4e28d8293179a 0xd1e3e285e910f6 0x20a2149c5e90525)) (q (w 0x53c1de87c50456 0xd1c01e875f0f12 0x1d7c0a78287077a 0x1dd40f18789007a) (w 0xf43af85a101ea 0x53c03387c70cca 0x53c3c48343050e 0x17640fc816c83c7))))) (q (q (q (q (w 0x190a1a1c59710f6 0xa4c1a143478bde 0x2f3467187c50822 0x1d7c3c483bd0bd2) (w 0x19c0f18339007a 0x31ea0f1c287029e 0x199401e875f05f2 0xa1c0a780670f8e)) (q (w 0xf40f18c92807b 0xf63c481ff0eea 0x1c920a7c57f0b85 0x121445641e3987e) (w 0xa1e28d88e083ff 0x2962149c3391169 0xd0e30e84e302ae 0xd0a230c5211769))) (q (q (w 0xd0e30e81570a12 0x12fe33c869f097d 0x142612582550ae1 0x170c2e2858f1615) (w 0x15ce22a89a68aa7 0xab43a145538aa6 0x184061458f8566 0xbac17386408b2f)) (q (w 0x338c1ee8aa88bcb 0x23e233cc67d18b6 0x115c2e2469f88ae 0x7540c847c38a8a) (w 0x22b62fa8bd09053 0x209246acab30b85 0x26e436748e180f6 0x4bc05f48f9851a)))) (q (q (q (w 0x267e57685c09257 0x269e3ef85a30f79 0x27ae30c861b0f9d 0x29124f9c6170fa5) (w 0x1dda559c35506b2 0xc244694abf8e2e 0x2b4e2d28a7e958b 0x128252cc61b14b1)) (q (w 0x223a576c399073a 0x125c0cd4af5804e 0x186c4f94b0b8a2a 0x9e013889093e7) (w 0x283a5dac4b312f5 0x323e1608a0f8c02 0x32ce12c825117e9 0x1f4265bc07b14c5))) (q (q (w 0x16743dd4cbb8b3a 0x150c3be4cc58b46 0xf861f08034999f 0x2f14366843f0da9) (w 0x1f5431087e6978b 0x152c29d49f393e6 0x12141ee84ce99a3 0x171266ac60f0c1a)) (q (w 0x114c66bc5510566 0x338656f877c99b3 0x1b72603cc070e35 0x33962498c3f0202) (w 0x2e6a673cabf0f01 0x1c5c3784b9b846e 0x21662a1885899d7 0x183a629c00b18a5)))))) (q (q (q (q (q (w 0x331a676c5f5062a 0x18943ef4cc78b0a 0x2a8c2b54cef8c42 0xab415988329547) (w 0x33ce2728b7a99e3 0x1df2585cb0b0cb9 0xa344e54cf594c6 0x33de2d987d09397)) (q (w 0x1eea504c4dd1411 0x8b267cc5a70b42 0x1c43654cfb887a 0x138c60d4cfd8f32) (w 0x1b6427186d09837 0x340603d8b1099ff 0x1cba681cb110e0d 0x52c3e84a1b9436))) (q (q (w 0x185c3e44d058e22 0x3426334879a9a0f 0x2c2a685c3090c25 0x1c7a585c1570c52) (w 0x1f52686c79d0bc6 0x98c4c54d0f8c3a 0x3446314865d104a 0x344e3848a170f6d)) (q (w 0x34565d288250f39 0x1dda68bc5430c25 0x195268cc7c1020e 0xab42cb465589a6) (w 0x195632a85148b2f 0xe2a68dc1bf17e1 0x1f4a68ec66904c6 0x33be67787cf0c3e)))) (q (q (q (w 0x64232cc1630cb1 0xbc05e4d1f80c2 0x348e67d80c69a43 0x31e6003800d18f1) (w 0x3496001800502e1 0x165a693c521114d 0xce412e4d2988a6 0x34b60ab876c9a57)) (q (w 0x632697c58705b5 0xdac68f4d3180c6 0x85610a84169a3f 0x63a699c0ef0275) (w 0x343a69ac0ef06d2 0xfc1f44d0f8c52 0xbd617a8c8a807f 0x42a645c5470b89))) (q (q (w 0xdac5e6410b8cee 0x198c68846778b0e 0x34de02c80be9a23 0x64269cc6671415) (w 0xbc09d4215842a 0x71c0e686be9a77 0x34fe2ff8ada9a7b 0x350618a85ed0c1d)) (q (w 0x27ac3ea86250fc1 0x1f7431287d093d7 0x1f9430d87d09a87 0xd641aa8baa9a8b) (w 0x1ee42bc87ba9a8f 0x352e58d818c9a93 0x1f2a6a6c3550e85 0x1394292486f90de))))) (q (q (q (q (w 0x1c00686a29a9f 0x152c3064d518016 0x6526aac31d1aa7 0x343504d5781e2) (w 0x1c226acc00b000e 0x11942e74d5b838e 0x1a926aec2c70b9f 0x138c3e74d5f82be)) (q (w 0x95405e4d618fc2 0x5640ad86709ac7 0x56e2f6860c82b3 0x1c1a338c1b50e0d) (w 0x162c4d74d6589ca 0x25be272896e9acf 0x314a6b4c1630e79 0x35b610d8d6b8496))) (q (q (w 0x2c00685ff0d2d 0x1cb26b7ca45000e 0x6d43824d7197fe 0x1e4c31387de9ae7) (w 0x187c3e24d7594ae 0x19c3ee4d778f92 0x344f14d798fc2 0xaac6174d7b9066)) (q (w 0xd941b08c2e9afb 0x1c726c0c54b1aff 0x1afa6c1c7290c4e 0x2f426c2c1b5037a) (w 0x4f26c3c1f906c2 0x310c3954d898046 0x362e41989e29887 0x1e526c6c61d0f1d)))) (q (q (q (w 0x1f926c7c6270c32 0x1cba6c8c6650cc2 0x8ac3ee4b7d96fa 0x18643974d938f22) (w 0x2cbc3604d958e52 0x10fc4844b2f9b0a 0x1e1c03d871c9b0b 0x3666311872c9b2f)) (q (w 0x340242dcd0f10b5 0x34fc38d4d01836a 0x1c14588878a9a1f 0x1c7431487269a7f) (w 0x188c30e87e69b37 0x1e5430b87929b3b 0x6f46514d9d9b3a 0x1bdc0e587a09947))) (q (q (w 0x188431487929b3f 0x6fc0dc86e89b43 0x1e2c31187d29b47 0x72c36e4da19b42) (w 0x18a43734da5837e 0x188437c4da78de2 0x18a43b64da98de2 0x12e432a4dab8eee)) (q (w 0x362a32ac0ff0cba 0x1d1a32ec00d185e 0x362e006800b000e 0x36b60dc81b50db5) (w 0x36b436e81c30df9 0x28362bf8a0c9b5b 0x2bc2285c07b0a15 0x14fc2834af18c4a)))))))) (q (q (q (q (q (q (q (w 0x1b6c0e486be8a0f 0x93c34e46bf98e2 0x12e436e4c7193a6 0x1bec25c87ca9b5f) (w 0xaa415a8d589b63 0x6f40e486dc9b67 0x1b040dc86bc9b6b 0x35243df4db59b6a)) (q (w 0x1bb40e187089b6f 0x1bdc0e187109b73 0x1efc6a486348387 0x36f629287a09b77) (w 0x62c0c8848d01e5 0x76415483969b7f 0x370e1af8ba69b83 0x362a6c6cd8f1b19))) (q (q (w 0x1eda6e2c36306be 0x37263c38dc78fe6 0x37226e5c83310f5 0x15fc60f4dc99722) (w 0x363c6c687e09b9b 0x112414789089b1b 0x373e27185249b1f 0x37026e8c40500a9)) (q (w 0x6e43f94dc186c6 0x1e540ab87d49ba7 0x219420385c29bab 0x114c15a8dd78802) (w 0x25a41ef84ae9bb3 0x55c3644969806e 0x67c0cd806d0da2 0x2b2e1b18aca8337)))) (q (q (q (w 0x376e3de84410dad 0x37763ca822b0fc1 0x1f8a575c3f115d5 0x7641cb4ddf8a4a) (w 0x120455b4de186a2 0x12ba6f1c3bf143a 0x1c6184de5877e 0xd942e54c318016)) (q (w 0x25264a487908b97 0x1e4a6f3c3bf100d 0x2f243c54de982ae 0x37ae0ec818e9793) (w 0x2d460fa82b116a1 0xaea6f6c43f0dd9 0x2b2c1cb4def84aa 0xa141cb4df183ae))) (q (q (w 0x25dc3f9870c9be7 0xd440eb83969beb 0x1bdc25c87c69bef 0x37ee33687d09bf3) (w 0x1e2637384b90f11 0x16542c9840d1941 0x1d5e3ab86d68b27 0x3092615c2211855)) (q (w 0x97c3f44c25812e 0x2dc60898b708fd3 0x2a0a6d9c2af1b65 0x13ec2c44a838a0a) (w 0x14062808a188b13 0x32024b8c62512e1 0x7dc6244a198c02 0x281e27d8a069893))))) (q (q (q (q (w 0x1ab25bfc62716fd 0x19942d746ad8a4e 0x2cfe3138b3e8b5f 0x25ca640c4fb1945) (w 0x169c4e549738cae 0x328e0dd8b889397 0x3572646c1bb1919 0x169c1354d5d8c42)) (q (w 0x14362868b909bfb 0xd0a281c5fd0a05 0x1414578434389f6 0x14161eb8b3089f7) (w 0x35724e5c6671395 0xab42a94af18c02 0x2cc60da8b108aa7 0x117a1a1c6610685))) (q (q (w 0x845b1445f874e 0x93c6294b639532 0x27be0a689ee9723 0x1b42147c28f1859) (w 0xe5a616c6c90c52 0x2bb43d44d5d86be 0x380603686d29bff 0x1b22701c44919fd)) (q (w 0x9d421b4e05940e 0x296c53642758ae2 0x6c43894a5b864e 0x1ec41541b18df2) (w 0x36666cc871c94db 0xe5a703c14d09f5 0x79c6134e09855e 0x368c6d2871e9c17)))) (q (q (q (w 0x7260e486ca9c1b 0x383e3c181cb0dcd 0x1e72414c0591051 0x7546574e118c4a) (w 0x1c1c0b08d68995f 0x2ec65d8871f036a 0x35a63de86210f6d 0x1ba2709c08108f5)) (q (w 0x18a43a34e158392 0x75409d4e178e76 0xda40064e1981ca 0xc45548d1f031e) (w 0x1c7a70dc0e5005e 0x11a42ee46718ce2 0x387e0ea818a9c3b 0x1e72710c069104d))) (q (q (w 0x1e72711c7830c52 0x6fc37e4d659aca 0x1c8a338c671038e 0x1e62712c799037e) (w 0x26563cf879d132a 0x232609f88c90275 0x584713c1bf0d01 0x1cf25d8c6711762)) (q (w 0x6fc7114e279c4e 0x38ae01880be9c53 0x1a9a716c2e30325 0xb9455246a780a6) (w 0x2a9619f832885cb 0x10ca683cd070f95 0x77c6394e2f91ae 0x37406f85de9c63)))))) (q (q (q (q (q (w 0x10b621683f49c67 0x38d60e681cb0d79 0x2ec633881631761 0x384a714ce291b35) (w 0x71c3514e3788a6 0x38ee4a084f29c73 0x1b2a71ec47d0755 0x71669e8707038a)) (q (w 0x34f64ac836d0c85 0x38fe2b885090485 0x1443384751241 0x24860028b6290cf) (w 0x10e25b1c5ef1c39 0x23c23d4e1d809a 0x2d5c0f58b7288f7 0x31b259cc3bf1672))) (q (q (w 0x33940f14e4181fa 0x21941f88b3883c7 0x641044ce59006 0x14ec1f188a304ee) (w 0x314a00cc5450b8a 0x10142004e438556 0x2d1c3b6440190ca 0x6b2722c7810d8e)) (q (w 0x45c5094e47811e 0x382e0f88e0a9427 0x7aa724c37d0079 0x7ac7054e4b923a) (w 0x393633987ca9c17 0x10ca727c30f0fe1 0x150c58a4e518ac6 0x1f1472687c69ca7)))) (q (q (q (w 0x83c5b44e4d8e16 0x31842a1853716d3 0x17dc18f86129cab 0x395e4f289dd0a86) (w 0x5960b281670d41 0x2dd20b3c08f0d41 0xfdc21d4e5986fe 0x39761be87909cb7)) (q (w 0xfca72fc10118d9 0x167c3ee4e61880a 0x37ec3e74e63998a 0x39961158dfc9bf7) (w 0x399e010801d095d 0x1e743cf8c370f49 0x37d261bc7a10e0e 0x3d44e64df581ea))) (q (q (w 0x23de07a88f6939b 0x1e7a734c98b0e3d 0x6fc3ce4e6b837e 0x1e641a08dba9cdb) (w 0x7343664e6f9272 0x7343ce4e718f32 0x7343694e738da2 0x39de632872a9ceb)) (q (w 0x1ca2736ce6d0e4d 0x1ae43974e6b9cd6 0x39ee146882a9cf3 0x6ce39381b30e19) (w 0x1e72508c0f51421 0x72c37a464f8c9e 0x3d428a4e7d8f3e 0x1e741a08dfa9cff))))) (q (q (q (q (w 0x3a0673787be9bf7 0x13ea73bce770fa1 0x1492191c3e70646 0x3f43f944fb837e) (w 0xe941d384f29d07 0x158452984d49d0b 0x3d41f3822b16fe 0x158607a8bb289ab)) (q (w 0x1e7a529c5ed13c9 0x1eda5bfc7990b46 0x13ca5d9c7cf0b46 0x3a1e4ae840b149a) (w 0x38ea744c2a70701 0x38ee57185210822 0x362a499c3091265 0x258a745c2b3055a))) (q (q (w 0x38ec74349638816 0x3a3e1bb80129d1b 0x3a46202850912c5 0x3a3e07a8a491d1d) (w 0x362a749c2b512c5 0x3d45344e958aa2 0x331473187b894d3 0xc8e2bc8322998b)) (q (w 0x1a92731c46f05a1 0x33144d94e9780fa 0x1c424d9ce3b1d1a 0xe12703c7dd1c0e) (w 0x2a22499c28d1266 0x1e6414686af0612 0x1f72544cd490f76 0x3d41bf801309aa)))) (q (q (q (w 0x3d41bf80131266 0x1e84336879e89ab 0xdfc0098a8909aa 0xc8c3cf44d581ea) (w 0xc8e1a087990f42 0xc8442d865709aa 0x24ce3368e7689ab 0x1f743cf84fb0e51)) (q (w 0xc8c26a8e811266 0xc8442d84dd1c76 0x13564d986571d1a 0x1e8227dc0d91079) (w 0x3a3426a865f0cc6 0x1762331c37909ab 0x374a499c60b0a5a 0x1bb43b989b381fa))) (q (q (w 0x191c3944a898e46 0x26cc3bd4dd38e56 0x2a246e98c650dea 0x1b3273bc60f0636) (w 0x2a246c7831b1b82 0x2a263dd87b918aa 0x1492740c1b90a49 0xc6c6e086d3037a)) (q (w 0x1f746288e810dea 0x17b45448dd318ca 0x13741bb80131cee 0x2a2607a84f70a82) (w 0x2a225eacbd50e55 0x198c26a8e8d1c76 0x176c1898e6289ab 0x12aa331c60f0bb2))))))) (q (q (q (q (q (q (w 0x38ec6fd49339266 0x2a2626a8e8d09ba 0x37ca4fcce6713f1 0x6e437889090636) (w 0x371421f83790e4e 0x1f3c29281af0a82 0x13dc54484dd1c76 0x3a3426a87d10f6e)) (q (w 0xf9c07a8ab489ab 0x216c26e8e3b0fc2 0x3a343f287d50642 0x367a26ac4d50f7e) (w 0x1f72544ce7f0cda 0x37ec1918a8913b2 0x13244ae8cc51cde 0xc8442d84dd1c76))) (q (q (w 0x1214279840b0966 0xc8e07a893909aa 0x1c8a544ce0d0a29 0x12cc26e86ed13fa) (w 0x145255ac0f50cc2 0x3d426e8e931b6a 0x1cac4d9877c98cb 0x3d433089d90dee)) (q (w 0x13741bc8ab518ca 0x198424284f30966 0x27f439349b38992 0x13244d986f106f2) (w 0x135425984dd0cc2 0x1f42191c0f50646 0x1caa4d9c7b7087e 0x26fc37d49d98372)))) (q (q (q (w 0x13743d289390992 0x3d426a83230966 0x13741bc8e7889ab 0x1efc3ea87e107ce) (w 0xc8e19184d51c76 0x13563db87f30e45 0x1c324dfc3bb127d 0x177a4fec79d038e)) (q (w 0x2ad62568b6701b2 0x4f2632c2a70f85 0x13d26e9c0e5021e 0x2b8c290841111a2) (w 0x28561d28a1495c7 0x37ce391843f0e55 0x38524e6c6291399 0x1fc7134dfb9c6a))) (q (q (w 0xb9c089831e9c2b 0x2d8c2968b77095e 0x182c33e883d10f6 0x398e50985e9128a) (w 0x1fcc37e8d4f0e55 0x353c6fa87269a9f 0x14b425780f709aa 0x24cc237883d10f6)) (q (w 0x17a4305867d0a86 0x19c419083231cc6 0x135619183211cc6 0x182c26a85491551) (w 0x1e8226ac3230bd2 0x25c26a7c6650cd2 0x1fcc6c54e638456 0x39de07e8a289cdf))))) (q (q (q (q (w 0x14b41d5847f0955 0x35fc5e684110a92 0x17a430589450cc6 0x1356191832109aa) (w 0x1c42331cd5b0f31 0x206c3d04d5b838e 0x104420589ae9037 0x35fe26a848509ea)) (q (w 0x1444331843f1b3d 0x35fc07a8d4f0a2a 0x137426a84c90966 0x3d46dc85149aff) (w 0x296e0a68a5a9b73 0x1454288843f0385 0x1eea0e1c0f51b72 0x19c0e186651c0e))) (q (q (w 0x132425984dd1afe 0x33a20e1c4d50646 0x361c1b28d8b0632 0x2ddc0e18d7f00ce) (w 0xc8c2f484d5090a 0x135426283231552 0x3d43148a5a8387 0x70c571832294b7)) (q (w 0xc8c26a84c51552 0x1e5451a87908387 0x9aa191c7870f1e 0x3d44e344d58fd2) (w 0x2b8e64e8bd6946b 0x1b024c6c0f51319 0x3d40ce4c9d8ac2 0xab41598ba8833b)))) (q (q (q (w 0x35fe23f8c3c99d3 0x361e4ae8b1b1d0d 0x1e2a6dcc6610f7d 0x5840f54e0786ea) (w 0x3a1e21f87dc9cf3 0x7ec35482911211 0x19b421f834912ca 0x1e543c1879107ce)) (q (w 0x1ce43c3878f0f1a 0x1aa60ce8c9c83f7 0x20b239cc20319a1 0x7ea668c5df137a) (w 0x70c2e484dd06f6 0x91419b41fb9b0e 0x1a0c5eb800902c2 0x32d40c54e8d985e))) (q (q (w 0xc7c0958127021e 0x13cc2098e8d03ea 0x24cc309848b0ba6 0x26f4255852d06fa) (w 0x146c191892f095a 0x70c6c384f703f6 0x1bb40e58af6996b 0x3a363cc87bb0ee6)) (q (w 0x14566df81af0a29 0x3a1a73cc1631cf1 0x3d4214842707ce 0x24e425985149d0f) (w 0x29e47434e9381ea 0xdc29d894b075a 0x91412581f50412 0x2842ee83370c06)))))) (q (q (q (q (q (w 0x39e47498009059e 0x13740098e8d06fa 0x104c264892f198a 0x1aa24a5c0f5161a) (w 0x5dc05f8b9914f2 0x145449c84dd028e 0x46400b80131d1a 0x141e28a990962)) (q (w 0x2c3458d84131296 0x24bc65a84b30992 0x146c19189391d0a 0x70c6c384f703f6) (w 0x12ba0bbc0f509ba 0x183c2968c2f190e 0x1bd228ac60b128a 0x25c439487dd1d02))) (q (q (w 0x14542648e8d0d53 0x4c1be8225046a 0x146c73c81eb066e 0x13744e3451581ea) (w 0x7e418f494b81ea 0xcdc12289450c1e 0xc57281151296 0xdf411286a89297)) (q (w 0x13247468a35066e 0x174428a80131296 0x5dc231846f0bae 0x7ec28d832313d6) (w 0x13740e18d8709ee 0x24e46dd417781ea 0x29e40cf8c9c8a2b 0x12b420580f7018e)))) (q (q (q (w 0x174464a821d09e6 0x38344a286130916 0x3d400984dd1272 0x14542a5837d0d06) (w 0x146c4f581c30646 0x84429d451589ba 0x252e1be8a888d53 0x145407a84c90966)) (q (w 0x60c0c483391272 0x5dc1ac8355185e 0x361c27b851b0646 0x5de0fd84dd0386) (w 0x1e44009828d1b09 0x1e1c3c787950f06 0x58439f401381ea 0x141c582432382c6))) (q (q (w 0x1efc3ae87bb1a92 0x2ec429286a08a0f 0xcda28ac16302c2 0x3344416846f03ce) (w 0x1540348e86938f 0x14544e3800b046a 0xdf45b789dd075a 0x141c5638413198a)) (q (w 0x14f228ac4dd0026 0x145400183c516ae 0x271e07a85168a2b 0x181409f8e810dc1) (w 0x351c0058d59001a 0x27742ef85db0952 0xdf4582832d16de 0x14e251ac359158e))))) (q (q (q (q (w 0xf140038b570a96 0xd640c18a350006 0x2b1c2838515030e 0x1bda0c1c4dd0026) (w 0x3d43be872b1726 0x12cc49c894a830f 0x4c0c180f50992 0x7ec0bb894109e6)) (q (w 0x398427b81c309ba 0x272c3b040139b0e 0x1f3c3e8857906f6 0x1edc3ea878b0f3a) (w 0x4e6c381c30026 0xde43c38d970d6d 0x1e441f38377182a 0x271a0bbc7870f1e))) (q (q (w 0xdd40bb4183978a 0x361c0e180131c0e 0x5de18b8df68027 0x4a0fdc1cb0a49) (w 0x251462640139c76 0x13de23f848b125e 0x1c72283c5250f21 0x282228ac78712de)) (q (w 0x14e607a8705038e 0x71c29c89e50a0d 0x21743c184dd0e0a 0x2c3455045078bd2) (w 0x1ade2788aa90a73 0x1e1c00985e90a0e 0xde428a45078386 0x70c382878b0f1e)))) (q (q (q (w 0x4c28385e90d6e 0x141e093818a8387 0x70e00983bd0385 0x263a28ac07b0339) (w 0x3d441c46b781ea 0x20e607a88a88ec3 0x1432454cdbd0f31 0x6fc38d494b81fa)) (q (w 0x1bd431286f092df 0x25364a68776931f 0x390a471c8e30e51 0xdec0e14a098562) (w 0x13de24284f6946b 0x60e6a786bf0305 0x60a35fc37d0385 0x316c64a821d018e))) (q (q (w 0x313a0c1c1dd0a96 0x2eb46ac8c5503f6 0x26bc0c1835b06ae 0xd6c20584130d7e) (w 0x13dc5bb84f50c7a 0x4c2f481c309ba 0x30bc6e54183946a 0x11fc5bb835b03f7)) (q (w 0x19f44a283151266 0x17a40e181830992 0x60e0e183750026 0x14e20e1c1630315) (w 0x60c55485e909e2 0x168c3f040138026 0x106c28b41838f7e 0x106e07a84d901ea))))))))) (q (q (q (q (q (q (q (q (w 0x14620cfc0f5033d 0x3d40d044f781ea 0x145e07a881c8343 0x144226cc0f509b1) (w 0x3d4250451181ea 0x127607a849c8943 0x109226dc0f509b5 0x3d4213442581ea)) (q (w 0x10a607a8428884f 0x289228cc0f51301 0x3d427c453981ea 0x18f607a897689f3) (w 0x2a5235fc0f5145d 0x3d4008481d81ea 0x222e07a888a8023 0x26aa499c0f514cd))) (q (q (w 0x3d453f497781ea 0x26ae07a8a9c9303 0x320a512c0f518bd 0x3d45c74a2f81ea) (w 0x299e07a8b3e946b 0x2b4a52cc0f514b1 0x3d45854a7f81ea 0x2a5607a8aec9513)) (q (w 0x344254ec0f51919 0x3d432a4aa181ea 0x66e07a819a8cab 0x37fa569c0f51b91) (w 0x3d44ca4aed81ea 0x26560a384da81eb 0x19843f180670fcd 0xde43964b0b8cca)))) (q (q (q (w 0x1dae2a8876a967f 0x6724a9c31312a5 0x23f43b54b8f8292 0x19c0fb85510632) (w 0x30fc0f1871a91fb 0x28425c9c49d03c7 0x4044bd4a1189ce 0x30fe0f1819e9763)) (q (w 0x35ea508c3e71421 0x170a626c9250bda 0x67a62fc5830a12 0x258c1d54c8381ee) (w 0x28965128d3e92c7 0x31de51487f318ed 0x67a646c3771829 0x329c3674c9d80da))) (q (q (w 0x2045868b38994f 0x32d64858865089a 0x14fc2a188dd0fc5 0x192c3b482090a76) (w 0x219421e83bf0cae 0x33466498cb50dae 0x28a2688c01d1241 0x34940c781570362)) (q (w 0xdd41c9838d0f26 0x378c63584830c1e 0x100c58683ab143a 0x45400e8d710872) (w 0x1a3c43380f70232 0x6c664983bf0fa6 0xa341c9c2831829 0x150c3f1838b050a))))) (q (q (q (q (w 0x6dc18785230ad2 0x35c437c853d0a76 0x45400e80230f46 0x192c43381b10232) (w 0x35c20d8cc93077e 0x148c5b7865b0ec2 0x1be41f580690396 0x13245868de7100a)) (q (w 0x6c464983bf0982 0x1ae427187e6900b 0xf941bd879305b6 0x2a7c3e9852316de) (w 0x378c4f2868f143a 0xea40d88b3907e2 0x324c1df8805156e 0x219e1bf872c8d73))) (q (q (w 0x148c1df8b6f0d72 0x6c44028b3907e2 0xddc5b746b99926 0x2c341f588058a46) (w 0x2012635c3bf1672 0x1ae43d18c6b07e2 0x6c664983bf0362 0x33442a087671619)) (q (w 0x148c485804b10ca 0x6c41df899d16ea 0x25e235ccc930006 0x130426484750236) (w 0x12bc07b8a9c8ecf 0x1b5c35c87a30ece 0x23c04087691ae2 0xefc0018009133a)))) (q (q (q (w 0x1ae664981b11216 0x1b5a3b3ce671671 0x1be422687e30a2e 0x13042648b0d1c5e) (w 0x6c443283bf0966 0x1ae43b348059926 0x324c0d8890b100a 0x1ae61d684268363)) (q (w 0x201614682f51641 0x192c36b8c3511b9 0x16d246ec1b10cae 0x1f9a54ec6570c96) (w 0x37041b287131876 0xa141cb82ef1ade 0x23740ed843f153a 0x183c2a081b10f7a))) (q (q (w 0x345c3f18b250a7e 0x237664984c90636 0xafe32b864b057d 0x35bc6e081b50e25) (w 0x183c15f839705de 0x6bc21f8b250a7e 0x15041bc8d7111ba 0x132418d8d170fc6)) (q (w 0xafe64981b10f7a 0x237415f81bd0dad 0xafe64683791ae2 0x972400c8010dad) (w 0x334c31e422f845e 0x1e4c3258713112a 0x18f40ea88008c7b 0x14fc1bf837b1ae2)))))) (q (q (q (q (q (w 0x1ef468b86130fc6 0x1e8c64984c90362 0x12ba400c1af057e 0x6c43de86570d72) (w 0x1e4a35ccc930992 0x1bc35c489586f6 0x376c6b881b10f7a 0x6c40ea81cf0dae)) (q (w 0x1e8c1bd863c8d73 0x2a7643388dd857e 0x6bc400812b0d72 0xeb422084268257) (w 0x74c25786d70eae 0x6c43de86570226 0x2fd2220cc930992 0x148c6b7858311a6))) (q (q (w 0x345c63082eb0612 0x35c440287e313ca 0x1a0c09587690882 0x13240d887bd0c96) (w 0x6bc15f87a31926 0x262c1be87928257 0x3052220c2bf0f46 0x110414686b986fe)) (q (w 0x1f8a220c2bf0f46 0x132455384411606 0xa0a220c62b1926 0x37c12686970092) (w 0x2f23abc18d032a 0x354099869700fe 0x30d626e89c69003 0x1b5c03088010eae)))) (q (q (q (w 0x14c41c58285052e 0x132432588dd0c16 0x305421f812b1926 0x1ef415f87a3100a) (w 0xc746b783090362 0x324c2648b030fc6 0x18ac61984411ae2 0x12bc5728c330c1e)) (q (w 0x324c264862b095a 0x4fc178860e8eaf 0x324c2648757062a 0x192c1c347578256) (w 0x1e4c02e81c29003 0xce41a683410e26 0xc740938d6f1002 0xafc3d18309062a))) (q (q (w 0x45408786970256 0x1b5a0e1cc930eae 0x1640c648018d6e 0x1e4c3f987d291bb) (w 0x30543ab80f706f6 0x1e8c68b87e3100a 0x1ef42208d71057e 0x324c26481c30362)) (q (w 0x110627187d28387 0x2ae23abc37b1829 0x2a7261dcc930992 0x70c3f38c3b1552) (w 0xdf44f78792953b 0x13243288aa708c6 0x2aa438987d31926 0x27be0e187e71876))))) (q (q (q (q (w 0x1da44f78d011ae1 0x2aa43e98713153a 0x1f9c0d887bd1876 0x32cc32249ef8386) (w 0x17cc6b783ab0b22 0x2a0a54ec9e50bea 0xd6c31e4c3b875a 0x18fc1778d6f06d6)) (q (w 0xafc3d18c6b8c8a 0x70c3f3868313de 0x34ba668cc930992 0x2a746688cd38b22) (w 0x1a0c6768d6f13de 0x324c26481c30fce 0x148c2c38c6a99a3 0xafc3d18cd11582))) (q (q (w 0x1a0c6768d6f13de 0x324c26481c30fce 0x282e19c8a0a98d7 0x334c1bf86450ed2) (w 0x12bc1dc8a9d0fc6 0x35bc635872d0226 0x1f9c34189ef19da 0x324c264864b0386)) (q (w 0xb6a0e1c2bf0f46 0x2a7459e836b1682 0xee46768aa91ade 0x71c3898683095e) (w 0x70c64984c90226 0xe124f7c2bf0f46 0xe16146860f0612 0x30cc18a82f1027d)))) (q (q (q (w 0x2c0c1a087e3070a 0x1da43c989ef0fce 0x44c553837f06fa 0xafc3d18c930992) (w 0x6fc6b8412b8256 0xafc3d181c30256 0x6c428687bc8257 0x4ac37c81b701fa)) (q (w 0x29c0688bd68387 0xa0c31e836f015e 0x160c2b2820306f6 0x17dc2408523063e) (w 0x345c2458e570be6 0x103458683ab13ca 0x31941538bf50b8a 0x6dc1c18c930a86))) (q (q (w 0x70c60a812b0df2 0x12f434642039ae2 0xcec44a42bf8976 0xe2a31ec291070b) (w 0x27be0db88958c96 0x1d3c15f863d1909 0x27bc0e18c150c96 0x1ec409586f9061e)) (q (w 0xffc00842bf8fb2 0x10fc32b86930a4a 0x192c1c28c848023 0x4414881c3182a) (w 0x27bc3a78601036e 0x4ac37c830f0fc6 0xafc3ec81b10f7a 0x1f8c09586f9097a))))))) (q (q (q (q (q (q (w 0x80c3f1843f09ee 0x6dc0d887bd0c96 0x466b8812b0df2 0x20020e1c2eb063d) (w 0x6c43de81b70022 0x4ac37c8d7101fa 0x1e8c03d8c8c8023 0x80c0dc819e8407)) (q (w 0x1be407e81b10f7a 0x460088d710256 0xdfc3d18af70ed1 0x4409586f906f2) (w 0xafe1bc87a28407 0x4ac37c82030396 0x110444542038022 0x234c5e543858fce))) (q (q (w 0x2fd2220c64b07ff 0x27741078b0d0b16 0x150c22085230a6e 0x1be40e58385061e) (w 0x1e8c1be87930256 0x4410187e306f2 0xffc29144419926 0x72c1c2844118c2)) (q (w 0xdf43d18793061e 0x1be4325837906fe 0x1f8c2a180110256 0xf9c21240118406) (w 0x80e034819e8257 0x2d621ffc3e50a31 0x1106309860f0a9e 0x271a28cc07b084d)))) (q (q (q (w 0x10f427b463d887a 0x194432b855c8d27 0x1ec612c81908e9f 0x27923eccb1719d9) (w 0x9544b548018be6 0x160c5fa48d3935e 0x13da54ec2ad13df 0x443bf4b418966)) (q (w 0x446d08c7a8023 0x22c3de85a706fa 0x5740d6837f0ed2 0x1c4c0e686d70cd2) (w 0x6fc39681af038e 0x20c03e869696b3 0x4f458d80be98d7 0x14420c0c18102fa))) (q (q (w 0x32fc0624511887a 0x4ec25983090a22 0x14463c98669027a 0x5e465fc573017d) (w 0x138c2884cd181e2 0x2e9c17586428a23 0x165c05f82b302fe 0x147c05e4cd3818a)) (q (w 0x247c49a89df02fe 0x1f9c669857308aa 0x334409e813b0a22 0x168463d41818302) (w 0x60428fc7e30a23 0x1a5c3e9802b1b42 0x2d6463581ad02be 0x441be837f0ed2))))) (q (q (q (q (w 0x1c4c0e686d70cd2 0x1cb40e586f9038e 0x31ea0c0c1af037e 0x16843348b598022) (w 0x32fa668c7690fc6 0x31ea65fc12501e2 0x34063de8cd38b4e 0xc41d58405086e)) (q (w 0x19a40088573017e 0x2fc096860e9a5f 0x34fc2298d009a7f 0x62c5998d2f090a) (w 0x36846688cbf031a 0x57c1be837f0ed2 0x444635869700b2 0x1c4c36b8181021a))) (q (q (w 0x71c0e6872d0df2 0x4433481bf0396 0x16843b44181835e 0x3346332851098d7) (w 0x60415f4d018022 0x34be1bb87a2857f 0x2f46e082af174d 0x34fe092812701de)) (q (w 0x1e8c15a8d010fc5 0xbc0968df09a03 0x34bc3b48d01017a 0x16402481631b42) (w 0x340636b86f90f46 0x1ef2697c311174d 0xdd40b84d4789fe 0x34be18b8d2e9a93)))) (q (q (q (w 0x1e8c06b8d011a91 0x27a43e94d018e26 0x31421e81450966 0x2e9c3f38661005e) (w 0xe5c1af818506ce 0x351a4f4c0611a5e 0x441ba8da10872 0x37ac24283ab07a2)) (q (w 0x2e9c077835f17f2 0xabc05b80b30fc6 0x18c69789e9056a 0x34824f4c71300c2) (w 0xd8c1af8ba7055e 0x1c4c4f48d3f0316 0x63458d814493d3 0x1f4c0ab81a09a43))) (q (q (w 0x1a407b8de10f26 0x3bc1d14d3f9a5e 0x34fc05282af174e 0xd8c2838dc08747) (w 0x34044f483a300c2 0x6d437c86d70e26 0xafc39681b9037a 0xafe0c087a3035e)) (q (w 0x351a1d1c31b1b81 0x36741d587e3089a 0x31c1b383d70ae6 0x5dc01783970286) (w 0x3c40778ba7055e 0x5de1d18d2f0022 0x4ec0c5802f1b85 0x5de1d18d2f02ee)))))) (q (q (q (q (q (w 0x3bc0c28e09174d 0x35745d349e99a5e 0x27a409d802f0166 0x1c4c1d18d2f02ee) (w 0x1cb40de81b50dae 0x6043d181af06f2 0x2cc09d4177857e 0x27a60bf8179072e)) (q (w 0x340609e8b1b018d 0xd7c0bd8d3b174d 0x10dc6a34d3b9a5e 0x2e45898aa913e6) (w 0x4fc0ca80310156 0x1f8c5d380ef0276 0x34ec1cb82b5055e 0x1c4c1d18d2f13d2))) (q (q (w 0x440de81b50dae 0xafc0c087a3035e 0x6043d18b3f02ee 0x1be40dc8b3e82ef) (w 0x5de0c087a302ee 0x6820c0c0b70329 0x14443b442bf80f6 0x167c63d43a386ee)) (q (w 0x34da4f4c0110f7a 0x4d40634b3f8102 0x144209ac063031a 0x34be3f186678cce) (w 0x34de02c815f0319 0x27cc2438a711b41 0x34fe1be872c9a77 0x1be26a3c37d1b41)))) (q (q (q (w 0x443e98655162e 0x1cb4329864902ee 0xd746778b011a8e 0x35264f987c91b42) (w 0x101c322835d1b41 0x35264f98d49161a 0x1ef26aecb011619 0x1f24219877f196e)) (q (w 0xeac1eb83d11aba 0x5dc1bd87691602 0x1cb44f9835d19de 0x368469d8d491a8e) (w 0xcdc5a98642996f 0x58c4f9835d0482 0xda69dc0091b42 0x1ec63f4d4987be))) (q (q (w 0x33ce67987129abb 0x1ef4224808b0dad 0x10b2513ca2709ee 0x336c5d3442d8806) (w 0x2a345ed835706b6 0xa343f1857f029e 0x368467789f3050a 0x35ee1ae87129ae3)) (q (w 0x115c4e38bdb09ca 0x1a0c38c4d85887a 0x361e2598ce50f92 0x18429d837d12f9) (w 0xeac27a83b50a92 0xd6c3208b2b0be6 0x33943e4497d8b0e 0x10244be83f499cb))))) (q (q (q (q (w 0x368411b8571008e 0xdec67789f30b0e 0x8dc1ad858704ba 0x9764f98cef1b42) (w 0x10e432a8a270e59 0x1f4c332801102ee 0x84438083aa92fb 0x1c062a5853707f6)) (q (w 0x14ec3bf83ad1761 0x12cc2a5860d0422 0x1f2458b86f90022 0x285c3894a27961a) (w 0xd841b48a178f46 0x2c8c3e98a27174e 0xeac24384850c86 0x14b42194a278966))) (q (q (w 0x179431f860d1636 0xd7450b4bb18bea 0xe8c1b64a1794c2 0x2064433436d8022) (w 0xe8e39c83bf0f92 0x1e8c1d186670ed1 0x19142fa8367174e 0x10ca1d1c0110c7e)) (q (w 0x219e51383d707a2 0x19141d18bb106d9 0x368443385850ad6 0x1f4c3328b230f26) (w 0xe8e50b864486db 0x285e26e81771cfd 0xe8e33284b30746 0x277a513c58510cd)))) (q (q (q (w 0x152c4218a618896 0xe8c11b8ba70fc6 0xe8e513857117ee 0x289e2bf8a61135d) (w 0x12cc1d18a1706d9 0x1dfc51387e30cca 0x19942d0865486db 0xa04635897c8747)) (q (w 0xf5c1e88b870872 0x1be451387e30966 0x25f658687c9162e 0x1c045d3836919e5) (w 0x24d432185870ac6 0x25f458983ab090e 0x1f8c33284b310ce 0xdb2433c177144e))) (q (q (w 0xdb63e9886707d6 0x277c73f86650fc5 0x7f456e48678966 0xdd43d1828d04d2) (w 0x15fc5f242698b42 0x24d413487e2926b 0x8f455482250ed2 0x10f433289c6847b)) (q (w 0xed45a784330fc6 0x13740bb823d0ad2 0x1a4214423d9552 0x10a627c87a084d3) (w 0x274227cc4650941 0x146c4b8493588ca 0x10a621486ca92fb 0x285e08c81170e79)))))))) (q (q (q (q (q (q (q (w 0x2742530c62118f5 0xb9c3214b2389ba 0x31a5d8c5f50c1e 0x136a12bc25104ae) (w 0x7dc44e4c6b87ce 0x365e20283f499e7 0x2eb26cec0d50959 0x182c6448dbd8cd2)) (q (w 0x24e45f2854f0b1a 0x162c2f28dbc9b87 0x24e410b8dc30756 0x16fc30289c31a2e) (w 0x85c6e183ab0b16 0x270e68b88d71272 0x17142e1854f0511 0x353c49c88d71386))) (q (q (w 0x270c4008d4e9387 0x1d9458649c39272 0x37264e18d4f1b87 0x26ba6e5c96b1a9d) (w 0x19a43cf4de191ae 0x1dbc63486e89bc7 0x37de40083aa9bd7 0x36f2501c5511405)) (q (w 0x37fe49c8ad105ce 0x1dba703c2c7141d 0x2b446de4e098cd2 0x2b4649c864511e6) (w 0x184a71dc2c70f21 0xc5430a4e439406 0x19a43d14e579912 0x280e5018dfe9cc3)))) (q (q (q (w 0x270c49c850f1a9d 0x338c13c8bfc9d03 0x121465e8a031172 0x234c2c583ab090e) (w 0x25ac2a18a27135e 0x24e44e18e81086e 0x32cc170865c84f3 0x148c1088ce30bba)) (q (w 0x32f42a185350a76 0xa0c5488c14944f 0x20f442e8009048e 0x16ec196851b0a66) (w 0x17742ec8cb30aee 0x378c49c8ce313da 0x13f47304bfd997a 0x289c1d6842f17fa))) (q (q (w 0x217c6e48d090966 0x24e422589df1636 0x270c46b847d090e 0x9e66a782791b93) (w 0x280e65e8a030c85 0x2c4c2c583ab090e 0x24e46a78dc9135e 0x9e613c8e811386)) (q (w 0x16346de8c891405 0x353c66c893915a2 0x114c6a74a0384f2 0x143c1d54ad184f2) (w 0x270c24289390b16 0x32266a78ad11406 0x2c4c21b808b0701 0x36f46448be517ee))))) (q (q (q (q (w 0x12140ff8553054e 0x24e46a78cd91386 0x7fe5688a0304f2 0x9e60ff86690f31) (w 0x26c24e1c6690e0d 0x14ec13b8209000a 0x12142ee83ab07a2 0x37fc6de864305be)) (q (w 0x148c2f48c5b042e 0x210c2c58b0d162a 0x150c4b589af11a6 0x280e6a781ff1272) (w 0x2b460ff866919f9 0x15c45f2c12b1bc5 0x19345ed832f10be 0x24e42dd843d04f2))) (q (q (w 0x280c1eb8b5f1a9e 0x2af46e64c8983fe 0x9442f08e651bc6 0x21741638bdb0c7e) (w 0x192c3248e091912 0xa1412f83d704f2 0x353c2dd89ed1cc2 0x32265018b1b1272)) (q (w 0xacc67ec2ad1b79 0x24e42dd88f31912 0x32265018b1b1a9e 0x9e4326812b10bd) (w 0x11544ef8de3087a 0x4ae5018d4f1272 0x18fc3018bcb17c9 0x4ac22d840d10be)))) (q (q (q (w 0x7fc49c864d1912 0x2c6c21e82791a9e 0x394a095ca0307ae 0x280c2b981ff0982) (w 0x2ff45134be59a9e 0x11f44ef8be50a46 0x15cc22a84870982 0x24e4095806915a2)) (q (w 0x4ae5018b1b1a9e 0x289c1e3802117f9 0x130423e89df0a46 0x15cc22a8be5090e) (w 0xf5c58d81ff1272 0x2fd2010cd4f1406 0x2b46291857104e6 0xa7415088f31b79))) (q (q (w 0x2bf25f2cd4f1272 0x10345f285c10c06 0x4ac60a802108b6 0x353c5018b1b07ae) (w 0x1dba010c1ff1272 0x3102095c6e90202 0xf3c29d837f1652 0xdfc04d4a0387b2)) (q (w 0xc3c636409b835a 0x24e43fb8e609653 0x8430547f78042 0x16fc2338bda97cb) (w 0x148c1bf8b2697fb 0x148c57d4c898afe 0x184c10b8dbd053a 0x2fd44f285f50a86)))))) (q (q (q (q (q (w 0x24e43fb85c91912 0x280a6e4cd4f0042 0x19145ed8d970006 0x92c1288dc90ae2) (w 0x26bc5fa82171b7a 0x150c2fa86131912 0x840ff893913ca 0x7fe6a787f70b92)) (q (w 0x1b2a3fbc54313b5 0x20042b94dc98cd2 0x30546e482a71b96 0x24e442a807b00de) (w 0x37260ff8d4f0042 0x337259dc58d1675 0x88c0a281430046 0xacc18e802f108e))) (q (q (w 0x1d847044cdd8aa2 0x3724309831d10ae 0x15440ff81f50cf6 0x215e49c80211a9e) (w 0x2e643388cdd1c19 0x6bc0ff8d4f0042 0x33f42e2485790ae 0x2aa42a784571cae)) (q (w 0x215c6a780211272 0x7fc70686711732 0x2cec6768dbc99fb 0x24e43388e0d19fa) (w 0x215c0ff8d4f0042 0x2cb4412885c99fb 0x353c49c8b3b1b7a 0x215467e88571b92)))) (q (q (q (w 0x270a42ec85f03fe 0x270e0ce885f0296 0x215467e8dc910ba 0x2aa44e1485d83fe) (w 0x24e45f2854f1387 0x215467e8dc91a9e 0x270a5f2c85d03fe 0x7fc42a8cfd1b92)) (q (w 0x34220ffc93910ba 0xf9440e8ab708ca 0x845e584670a12 0x18dc2f984dd10be) (w 0x215c2fa8dbd10ba 0x24e45f285e91cc2 0x119e6a781ff0a9e 0x11946848bfd156d))) (q (q (w 0x18dc2f98021103a 0x7fc2a78e610c76 0x24e45f285e91a9e 0x13742338de307ce) (w 0x8613c885f10ba 0x39c414e87f10eb9 0x16342a98bf50d9a 0x2004010879918aa)) (q (w 0xc244f285f5103e 0x162c64841ff9a2e 0x235c46989af185e 0x200440f85f503fe) (w 0x8463d41ff93ca 0x119e036819c84f3 0x153e44185b71799 0x1d766fa8c770f15))))) (q (q (q (q (w 0x27c242ac57f17b5 0x31ea42bc56b0806 0x6dc510485d8c46 0x276c1e7853490bf) (w 0xfa433f81e09273 0xfa632f87be83c3 0x31ea33fc51b14ed 0x1264514465f8cbe)) (q (w 0x270e22985c28933 0x1d5a4edc1c7138d 0x28861c180210fe2 0x33642c78ccb1385) (w 0x1c94653819c97cb 0xf41be872498ef 0xdd401e4c91837e 0x3246648879b1997))) (q (q (w 0x1ed267ecc950289 0x2b8409d4d0999a6 0x1d0c01688891922 0xd540bd80210f36) (w 0x324419c835106b2 0x2b8632c81470e4a 0x39243928c911111 0x12cc4cd4d4f828e)) (q (w 0x8418e81431b7b 0x353c32c802d1922 0x1d5a6e4c03d0f82 0x31a6e5cc9118ee) (w 0x6726f1c7c70b1e 0x1c946488dff80d2 0x372a704ce49028e 0x372e01e8e49028e)))) (q (q (q (w 0x372c05f83d70ec5 0x5e40be86451c12 0xc7409d814301e2 0x353c1ba8dc90f96) (w 0xf45708659005a 0x358c3a14dc99c92 0x31a6b1c0ef02f2 0x1d0c12a85910fda)) (q (w 0x4ea3f6c0ef02f2 0x121c30387ed1112 0x39fa3f6c1471922 0x32443f6864309ba) (w 0x12cc01086590056 0x266e4cd87ca8fdb 0x1c9464884b30fda 0x37247248ae10f82))) (q (q (w 0x4f23f6c021007a 0x28a403480f71ac6 0x358e0a38c91033a 0x3140bc801d0279) (w 0x1f1a6e5c02b018e 0x1fb46b14cab9956 0xac6e48e490e4a 0x50a3f6c03d0cb2)) (q (w 0x51c64888891502 0x2a026b1c6590056 0x2a063cd80211922 0x4ec0be86451335) (w 0x358c2598a811a9e 0x2b843e087251922 0xf432c802b1c92 0x2a063f6879b0042))))))) (q (q (q (q (q (w 0x31c11785731955 0x3c407781790e86 0x8be14286590056 0x4ec30386411335) (w 0x1f0464884b31a9e 0x8bc01086590056 0x37243cd87ed1502 0x266e01e8e4915c2)) (q (w 0x8bc4cd88890279 0x32443cd87ed1502 0x392457081470e4a 0xf432c802b1b92) (w 0x2632117c03d06ea 0x35323f6c3e70b46 0x754117488986b2 0x2a060538d4a9337))) (q (q (w 0x1c946488c830279 0xc740a14ae180d2 0x2b84072811f1957 0x32aa570c1d5005e) (w 0xbc0ea8ae1003a 0x163c09a8b1695c3 0x10f421f84dd0f8e 0x75464884f71cfe)) (q (w 0xf41ba802103ee 0x1ed409ac4b31336 0x11540634cab810e 0x18c58b4d4b80c6) (w 0x7546918ae11a9b 0xf41ba879b005e 0x348e3928ae10966 0x7bc6a7c0e50319)))) (q (q (q (w 0x1ed473f8b3f09ba 0x348c05280b1026a 0x324457084b31956 0xdd4010802f03aa) (w 0x2fa09ac99b007a 0x324427b843d1a9a 0xdd4010802f03aa 0x86c3098135007a)) (q (w 0x33ec0624ae1842e 0x1e6c01781d515c2 0x4d4392803d06ea 0xce461a818e95c3) (w 0x85c062843d070e 0x75464881450612 0xdd43cd8021005e 0x12cc09a899b007a))) (q (q (w 0xf3c0144b3f95c2 0x16403181ef0756 0x49c10b8211017a 0x394078802f03aa) (w 0x88c0318930986b 0x86c3094223817a 0x47c01182231263 0xbc0ea8c350286)) (q (w 0x3c457084b3026a 0xf8a111cb3f01ca 0x50c0f783ab004a 0x85c10d805900c6) (w 0x39411180c5017e 0x2b842598b3f01e2 0x392401781d5026a 0x88e1bd803c826b))))) (q (q (q (q (w 0x202c3e385250f69 0x2fc59fc57315c3 0x15420283ab0062 0x39426e884f046a) (w 0x1840c5819101e2 0xf409a88891922 0x303261ac1d5045e 0x3bc0c5818f0826)) (q (w 0x22240ea822f0e86 0x32ae61a803d026a 0x11fc179812d01c5 0x32ac01883ab0916) (w 0x104c02c884f0592 0x1d0c077818f0316 0xf409a8889186a 0x1d0a61ac1d5045e))) (q (q (w 0x30d40158061181a 0x8bc0c5818f0826 0xf409a888903aa 0x32fc26e8ae09957) (w 0x1d0c0308191017e 0x324465580f101de 0x8bc01e81351112 0x2b8661a802b03aa)) (q (w 0x64405f84dd167d 0x3c4077874300c2 0x2c5a59fc1d51922 0x63c0c5813d0826) (w 0x30d40158ae1167e 0x8bc01e81351112 0x3244641422f83aa 0x8bc0348e490e4a)))) (q (w 0x12cc0108e7e95c3 0x1d0c09e813b0622 0x62c26e80610146 0x22240ea8c91031e) (w 0x2b84117803d026a 0x15c3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,16241320050),(9,133605495595214),(10,515043509127709532471063355532),(12,1085486271412379846),(16,1572993),(19,1094487969752801310),(25,954875282531164297),(30,14362820694),(31,12175328513094859710491),(34,15638102220),(51,16980517057),(77,510079659085119510680716787846),(78,927837191354318991),(79,9335146994218279608473),(101,8966090515553747280019),(102,4243161012903637934105),(103,534854176828936409132123234440),(104,8117414157133615882380),(115,14563532854),(122,70729761370772379223457818),(125,1012654900665982928595003260938),(129,117570471175457090184601610),(130,66498926925102680015872140),(133,118477903405421912725274630),(149,864774697177841687),(154,7895967658206645330006),(167,1139543212648169648),(169,8855432564711244300430),(172,122407096840672632358789126),(173,133606233538741),(178,8855279415932480438384),(179,72543186845076880935141488),(181,102265185861787),(182,116010960453811),(185,47834259185689),(187,16241279009),(192,544756790596415182150296567953),(193,1135035762783256687),(195,72541379032613764014137376),(204,101716503879823),(205,6862837339606965542934),(206,17594266632206),(207,17594266599438),(208,17044175241230),(210,117657945956491),(216,1089984917264023607),(217,711654509071835169),(224,4722875449006535335984),(225,1103487474238554264),(226,105563586428961),(228,864770297587572761),(240,262466865186225998015146319882),(241,117658348617751),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,1139544308468514984),(255,1139543211372970062),(257,78617229123606),(260,95668787273862),(262,197919140020263),(266,39216688520812842345942549993809485964),(273,14362730582),(278,48383880863775),(279,7895913612811556733014),(284,1135009371282956318),(286,5132048863735433036899688067080306),(289,837765199746654346),(290,1053937981860438154),(291,1053944578930204810),(299,7674696810111240904840),(302,1089985470845526139),(308,644075225155715142),(311,67078129041473),(312,127558516859049),(314,71335294263840300300902575),(316,105561304514670),(323,9039926980311222476850),(324,1139543212782420168),(327,4612194984014454841361),(328,123616834470152191827386402),(329,851243555451494426),(330,4612194960923368480800),(350,1080969475564880016),(351,355810211166109718),(353,1139545412074086607),(354,58337054090517623562469515),(360,102266662445202),(361,133053390684339),(362,133052988022930),(363,9335147005213462683734),(364,133053390676114),(365,9335133493865228107976),(366,174245343525690887222909672204452575641666),(370,139102986346675),(378,35968457975834282608156703),(380,1139528360918695983),(383,132506990485670),(401,7600900817820719300686),(417,8965680619808069476383),(418,1099003116601573545),(419,1139544311153205436),(438,9335142501614037360754),(441,9039899997201130422428),(450,76171255945283500151103520),(457,792727004046802990),(458,12953460790),(464,8670987639222433071242),(465,292188004783453118573769383961),(471,1468216364308684806),(472,15571107879),(478,16980533483),(489,128107534688406),(496,1049431081818857606),(500,1135020364452995150),(509,15168299209),(510,11744493598),(511,914299450007707730),(512,1053963823269675215),(525,316949526390147162126323810330),(529,118761685459079),(530,495439944778072078),(531,495439944778039310),(532,8855301925679783215136),(534,114912589373578),(544,1085486271613731000),(558,131955422773392),(559,117112015798416),(560,8966176083396844109958),(563,211686776753045521),(573,1058460275534192779),(584,562999986703556637),(588,4390716948342334808090),(589,35737819283481),(590,531473140380483606),(591,1135039611745673331),(592,531472590289027094),(607,247614909629780805311978291224),(618,72542633375180877585530894),(619,833234654902837280),(620,549489738181591066),(621,549489187821797402),(623,869298093987987609),(635,70374650413088),(636,4353949565386219896854),(637,102266997989527),(638,517963990832963654),(639,67078129066063),(640,32437673631766),(641,62871780089971773629202519),(642,138554707157193),(643,465521373494125413362618785932),(644,129206173704365),(645,3210089279036695240729),(646,355810211233259542),(647,1139543211440201929),(648,576527830432489519),(649,869293696008462390),(650,355810211233259546),(651,62128312754193),(652,4058644027621698297887),(654,23757406307),(655,73148867100368276086997039),(657,16242262243),(658,62128581632032),(661,133605831139541),(668,50583440990240),(672,14497095849),(679,9335147008512132522172),(681,132505379643537),(687,486447588594638895),(688,576511335140163601),(697,132505379938449),(702,139102717935797),(708,50033282474013),(711,8892294512816187121750),(713,76171182140358783877128334),(715,72845455256526777952116878),(716,1135037413930442924),(724,14462751817976563482670),(727,535990485312413728),(739,517964540790104138),(741,1139544861915488429),(742,517946946456272922),(743,36876591447815424607707186),(746,9298212923638247186507),(753,3357699267022003896351),(754,139104060121269),(755,139104664256712),(798,114907555790880),(803,37783101309053013278023727),(807,105563317551137),(810,316948317427429553547925250073),(812,7896048723000072126550),(813,936862535235526815),(814,1094492369276207272),(815,563017031550378094),(817,927847086824210465),(819,549504033309073455),(821,124256492257385),(822,563012083009683516),(823,14315123789751604543522),(824,105563720744993),(825,4612194984015327404061),(826,1139544860908855453),(827,1139544312159510685),(828,1139544309005484189),(829,1139543208419901470),(830,139104530137272),(831,70126073332302553708904503),(832,711649014735487006),(833,14496899225),(834,3219811),(835,14647165200672710262850),(836,517963990832963606),(837,14942313105852063088706),(838,15052993570294320398402),(839,133055337062601),(841,114907555758112),(842,262473514573395310948597170186),(843,1089951383434608754),(845,896308694488260742),(846,133606502392010),(847,132506990485649),(848,1080944184179867760),(849,702641815480746012),(850,1053922586415644778),(851,114363102224523),(852,127556637892777),(854,3874140543242431954978),(855,562985691509096496),(856,391843406298734618),(857,134156727967970),(858,1058459725644046478),(859,355801964828868625),(860,1302574),(861,508942495175229478),(863,576527829895405623),(865,1090000867430719627),(866,1139544861982916817),(880,684627416971264024),(895,43432789884945),(896,1017932826690551977),(907,68725584363552),(908,1089954680358510679),(920,1085496717980852429),(921,139104060145845),(923,80273610948662),(924,13288988841),(925,837749804301860922),(926,864771402066083904),(927,927821796849270862),(929,963869287847886934),(931,80273610948698),(932,396364600662482975),(934,47833453879321),(935,535987736466440234),(936,103916332540050),(937,1135006073687965820),(939,1531950),(940,8892375600151817486536),(942,837755294745616406),(944,247715573772001294),(945,130306356682952),(946,132505581248717),(947,972895730904719498),(949,132505648242857),(964,963872585039945786),(984,71636972158769917806723212),(993,132504641470609),(1004,139101912604825),(1012,1080969473349263407),(1013,62127709175878),(1014,481935193209561105),(1015,113813011112078),(1016,4722659247634904252433),(1017,409860003831472150),(1018,6420237140058287759494),(1019,1085491769373212872),(1020,932357836364963985),(1021,133606435258566),(1022,119311441690777),(1023,118211795427475),(1024,139104395919573),(1025,972895730972352647),(1026,294663884419202946561789394975),(1027,977397681265098894),(1028,14564352151),(1029,116562259992721),(1030,71334740879533037279838348),(1031,954876934080757899),(1032,5903674262249538740366),(1033,968386083359547545),(1034,4722875425365424463904),(1035,131951865233501),(1036,3357699270320807403551),(1037,8855301932278463569979),(1038,517964540790063178),(1039,139104395919529),(1040,15704998011),(1041,16175087782),(1042,409860003831472142),(1043,409863304178294798),(1044,66497856761726133561598091),(1045,481917598943272974),(1046,1094477525801844870),(1047,113812808876118),(1048,7121294485151041167390),(1049,98968060395688),(1050,109962371203209),(1051,118211527385238),(1052,576525630872313947),(1053,68725584248858),(1054,102266997989522),(1055,139104596893867),(1056,4722929468561154310176),(1057,1139543212648366288),(1058,118211392749710),(1059,127557778735257),(1060,139104530088114),(1061,851266649557827642),(1062,12952387614),(1063,963850593868234838),(1064,8634008583232654786698),(1065,6973580914923319853086),(1066,9335137998013873062076),(1067,1062978719844016334),(1068,1094507216374456494),(1069,16912957563),(1070,576525631207882811),(1071,4722659247085215539225),(1072,707150362641645626),(1073,1134987379708313724),(1074,118211460325578),(1075,626470808561436212084492435488),(1076,65289853522526062886723734),(1077,117660630048832),(1078,117658348347422),(1079,138552827412599),(1080,134154848501913),(1081,1080977170870689822),(1082,1080977173152391232),(1083,10670784566),(1084,7084265876919165763648),(1085,139104530219186),(1086,133606502391978),(1087,941322697039339552),(1088,138554102481008),(1089,139104530268376),(1090,128107466850390),(1091,1139543210634641553),(1092,7896057746692873887830),(1093,8891893644063322628128),(1094,62871780463815627174445190),(1095,1080992564033478686),(1096,1053955573106466846),(1097,1134992872366907451),(1098,535964093543481376),(1099,9298212941231439749181),(1100,927847083804196911),(1101,927847088032440384),(1102,1135041812513890484),(1103,8670987641972487217325),(1104,68727396483163),(1105,132505111175335),(1106,132505715417264),(1107,131957100232815),(1108,8855365002463113904160),(1109,129206173802669),(1110,9335133493863080435884),(1111,131955691233424),(1112,114363102011527),(1113,7489927593560938135594),(1114,517946946456313882),(1115,6494024117452704669832),(1116,7084382987553988771984),(1117,9335147008512400982216),(1118,65289669010057027776749704),(1119,113812742193233),(1120,4353949547791886106646),(1121,4058765613814977445902),(1122,127557778923686),(1123,129206643695786),(1124,455612715245090992391564951686),(1125,936862532081139847),(1126,8892398120896384319656),(1127,4501523500931586908202),(1128,1139544311555875029),(1129,16174940333),(1130,8892389106002628772016),(1131,132505379938511),(1132,129207784136843),(1133,626464157735231702525732356240),(1134,66496823744058005491163275),(1135,1139543212648317098),(1136,3357663238224448061471),(1137,1053929179525505054),(1138,517946396499173414),(1139,1139544862318485724),(1140,644075223075119146),(1141,36876591447815424003498039),(1142,8744333213820420489264),(1143,4353683833214512390169),(1144,4353949547791953354774),(1145,139104060407989),(1146,8744306190573187645514),(1147,4501487489728901693519),(1148,529900905218949073967748866064),(1149,851250702679670816),(1150,133057081778345),(1151,1139544860908855483),(1152,139102516641949),(1153,1080959577744744497),(1154,1080943079768596527),(1155,114363102470286),(1156,563012083009585200),(1157,118211393175694),(1158,114363102093451),(1159,968390482010407111),(1160,7084252354570109820987),(1161,121510599164104),(1162,8117409665079062012051),(1163,1085485721589465289),(1164,15571026037),(1165,118211594494102),(1166,114363102126215),(1167,139102785249468),(1168,1089989317391147143),(1169,119311240364231),(1170,1099011914909532372),(1171,121510196510920),(1172,1135040162575352020),(1173,537328847096122237376208683148),(1174,8744779075131332714570),(1175,133604757168309),(1176,118759605280937),(1177,68724845707293),(1178,4501523518525920698442),(1179,5903674262249538699403),(1180,1044959372726902990),(1181,977398780709625990),(1182,7637843847213575487627),(1183,968386083359498375),(1184,133605831188693),(1185,116009685147786),(1186,16376332457),(1187,783705503623798799),(1188,131953878589552),(1189,2914833287466285522969),(1190,15704481846),(1191,47830836396057),(1192,4612235493320014839834),(1193,118761551569077),(1194,14027399334),(1195,1058460275534569670),(1196,139104597278893),(1197,4612194985665668907088),(1198,1135039612953796816),(1199,73752592532275843088703636),(1200,128656685785142),(1201,1085489020459876528),(1202,563012083009732682),(1203,109412682498185),(1204,64986588856281901023961222),(1205,16174940336),(1206,133606435119305),(1207,86865781112865),(1208,481939042305957930),(1209,309520977762821076142776508458),(1210,355801964828901393),(1211,1085418092093734944),(1212,118211594543254),(1213,531473140380385302),(1214,1022375945392742442),(1215,900821639964467334),(1216,576523981604872279),(1217,1139539913509298381),(1218,936862535235395729),(1219,62129655578703),(1220,563017029738184778),(1221,562985691509030944),(1222,495439394686361617),(1223,128653062004760),(1224,1085495067438227601),(1225,900812294585450633),(1226,698125018559299658),(1227,68725584314442),(1228,76171071410338254386724999),(1229,7895913613911605256278),(1230,932356186829086859),(1231,9298244508215508598956),(1232,562999987106488352),(1233,716158662817660982),(1234,55616491349509745386070151),(1235,1089999766509469807),(1236,95668787273871),(1237,50583440990237),(1238,76472675500278829288685715),(1239,16175169744),(1240,119311374639250),(1241,131955220496465),(1242,8966176068551625236614),(1243,4612235493320014839850),(1244,7896138805437308731478),(1245,562999985160208413),(1246,118761685926023),(1247,968386083560824967),(1248,132506319126575),(1249,1085497266461343889),(1250,8892199937224012447774),(1251,70374918848544),(1252,1053911039865626678),(1253,508966136822898735),(1254,414381199000559647),(1255,549504033107746847),(1256,549489738181656650),(1257,133606435012778),(1258,95668787273867),(1259,8966176093292985958600),(1260,1080950779503976473),(1261,576511335207542813),(1262,15168372905),(1263,1139543212648243404),(1264,124258706907271),(1265,1094498968627724434),(1266,16376537304),(1267,132505648406739),(1268,8929151943575593697393),(1269,16913350779),(1270,139104530301148),(1271,132506923172013),(1272,1062978719843991756),(1273,16913416315),(1274,70729872118832601561677962),(1275,977397131509285006),(1276,534855084408654759800486330503),(1277,968387729405624455),(1278,105563585986593),(1279,576508586428203033),(1280,64383048328715367900954771),(1281,114912455286918),(1282,58829174300726),(1283,563012081935450129),(1284,1085473625149415595),(1285,6973445782741283364896),(1286,1139543212648046761),(1287,391843957598208031),(1288,4612167953620597694493),(1289,1094493471136538771),(1290,14832705692),(1291,7932964730244871307328),(1292,391843957598109727),(1293,138549069062174),(1294,118761685926095),(1295,133605831123154),(1296,842208868204544017),(1297,1094498968695120058),(1298,837755294745616398),(1299,626471413245783518280064581830),(1300,17594266632214),(1301,563012083009781839),(1302,549489738181656602),(1303,265742616665235481),(1304,1058459725644292241),(1305,133605831123122),(1306,563014832191529019),(1307,576525630670856271),(1308,118760611709065),(1309,62871485144761566481203340),(1310,127556637827247),(1311,11879637135),(1312,1053956675907190982),(1313,9298244509318241714380),(1314,98967590600758),(1315,9335151511563212128460),(1316,128656685785135),(1317,53199119357155448965939336),(1318,133606837780693),(1319,1094507216374530222),(1320,869298643206905910),(1321,133606837780661),(1322,1053937981860438159),(1323,128655343706227),(1324,601692661014597148005957599258),(1325,73753440528493400023326749),(1326,133605831155925),(1327,118761685508231),(1328,576525631207882843),(1329,391843406298734606),(1330,70427603630808318149271692),(1331,576525630670594095),(1332,4612167954171159003215),(1333,139102986313901),(1334,3947959048583220944927),(1335,15168037033),(1336,1139544860908806301),(1337,9298240006267967611082),(1338,869296444452093982),(1339,70125667080590717694394423),(1340,927828394320977935),(1341,9335137998015013961932),(1342,133606435135701),(1343,576523981403381807),(1344,537329149327595157081480634511),(1345,481935193277063238),(1346,1139543212648235177),(1347,6862598652675005603862),(1348,316945898911707537637843927071),(1349,9002983955862879862816),(1350,1139543212648112304),(1351,698105774689484831),(1352,486447590205251631),(1353,1139543212648267957),(1354,64877025058838),(1355,544757697290793403921059741836),(1356,118211594018951),(1357,1062978719844114637),(1358,132506923147409),(1359,121510196502728),(1360,309520676490623888115099762719),(1361,8707921672962383143112),(1362,4501298320399321505818),(1363,972895731106177177),(1364,139103053611165),(1365,8375371313497579864114),(1366,132506319511759),(1367,70427898814747242860322966),(1368,1139544860908757149),(1369,851283145185796150),(1370,8966135552100313743546),(1371,1089989871509602502),(1372,133055404237001),(1373,132506319511753),(1374,8375371313497647243314),(1375,68725382758432),(1376,15168364745),(1377,118761685852310),(1378,833263246433067040),(1379,133605830910133),(1380,127557778874534),(1381,869298643206905995),(1382,62871706699349633019265160),(1383,8892199941622528737425),(1384,8929309628943226716335),(1385,7600896253739697168406),(1386,97318457368710),(1387,851282595832750218),(1388,133055471313042),(1389,129203220398110),(1390,15168250022),(1391,62128313196576),(1392,64683324320660270833868886),(1393,7969961829223145652376),(1394,118761685434503),(1395,133053592002706),(1396,544755278406032920444406988938),(1397,1058459725174284427),(1398,117655663566870),(1399,133055337078985),(1400,4243192539750297198647),(1401,1139543212648169673),(1402,1094506661450473502),(1403,4169256924873861890073),(1404,508963937866612783),(1405,127558516850856),(1406,1139544862318362829),(1407,14430052502),(1408,1139539913106628796),(1409,1135040163179331795),(1410,127558517194926),(1411,1085496718383489169),(1412,869296444452053046),(1413,133053860028530),(1414,14564384972),(1415,119302380855327),(1416,409845160357371918),(1417,121510599155912),(1418,1044959372928270542),(1419,14564294809),(1420,1135040163179372760),(1421,14832836817),(1422,1135040163179331785),(1423,127558517186767),(1424,508942495779250208),(1425,995362593965752394),(1426,127557845917849),(1427,132506319519918),(1428,4243043903368260165654),(1429,1139539913106481325),(1430,139102986395829),(1431,86871888756769),(1432,50029859676174),(1433,134706416558269),(1434,1135040163179331796),(1435,127556637827241),(1436,972895730904678534),(1437,1139543211641249949),(1438,1139539913106366621),(1440,119305602203680),(1441,1053956125748215946),(1442,562999986166915103),(1443,4612194960923368357905),(1444,1080994218401956011),(1445,968388282986668167),(1446,752161614132011022),(1447,1085481323207401670),(1448,1135039612953567401),(1449,134706416214162),(1450,74055635522307258066354322),(1451,972895730300936330),(1452,1089941486756053102),(1453,932325396946477102),(1454,36876296263881447094837295),(1455,941365585442832528),(1456,76171182131344440615600298),(1457,1139544310817661106),(1458,98416425255046),(1459,1094498968359354514),(1460,1135039612953370791),(1461,119310502117542),(1462,968361341193633882),(1463,124258102919302),(1464,968361341193633816),(1465,124259244040358),(1466,1017931727178678406),(1467,1139544860371943580),(1468,8596759261230744305712),(1469,576511335945928736),(1470,1134993977985957921),(1471,1053955575388168256),(1472,15167774855),(1473,4169459592354651783182),(1474,581900130410785320858819879050),(1475,119310904795302),(1476,4722659249833927507985),(1477,38689795687284129957158929),(1478,129207784546474),(1479,265729972281516046),(1480,130304208887976),(1481,64683361205121973517738066),(1482,864759853837975584),(1483,38690238422629056153649181),(1484,105563720646689),(1485,1085496717980688557),(1486,114912791191690),(1487,14362271834),(1488,932325396946477086),(1489,134154445988024),(1490,7600923336362504347663),(1491,1089970077414260850),(1492,837768498281513018),(1493,810742502202261534),(1494,864790096045736000),(1495,9298244509318241452204),(1496,139102986633397),(1497,128656685785178),(1498,977345996164481046),(1499,563008783400951834),(1500,133606434980006),(1501,133606435258534),(1502,121510397894802),(1503,1139539913509134509),(1504,1139539913509036205),(1505,950310105017442335),(1506,131955220938833),(1507,16912711773),(1508,102265051127866),(1509,1139543212648366256),(1510,139104530301116),(1511,435806883542358030672054009992),(1512,9335151511563211866284),(1513,8375371309099063795754),(1514,8855491084563197567006),(1515,7969961829221736317074),(1516,130307765969102),(1517,1139540462124204220),(1518,1085496716369961130),(1519,1139544311152943261),(1520,562982392370028573),(1521,35738154893344),(1522,72846451565380183056851030),(1523,132506319397033),(1524,133606435135689),(1525,65289410570967669760229521),(1526,133051511169054),(1527,1099005867662516396),(1528,35737886392352),(1529,1094498967956816050),(1530,16175169712),(1531,139104060137653),(1532,65288783476248604570755208),(1533,62265509529859517418168362),(1534,9335137998565172371644),(1535,86869405491230),(1536,7527100332376132321416),(1537,1139544862318485692),(1538,131955220422710),(1539,927828388281180175),(1540,1139545409590984885),(1541,86865042743313),(1542,7527086821577518686344),(1543,65288672696703320975310984),(1544,716156463526002742),(1545,119311374590104),(1546,1425454),(1547,4612235521359776063548),(1548,4501523517975896342554),(1549,576529477887721504),(1550,864776894657339417),(1551,8707921672960638042284),(1552,8966180598540001484974),(1553,127556033904821),(1554,932341339932188702),(1555,9298240006267967209642),(1556,9298244509318241714317),(1557,128103306305670),(1558,102264246067216),(1559,124806650757288),(1560,98967590600871),(1561,1135041812513841332),(1563,76171182126824894981734459),(1564,563012083009675324),(1565,896275155826376783),(1566,995413729243398294),(1567,7895918115853844078606),(1568,14027399352),(1569,8855148803289835233310),(1570,86869069873182),(1571,86869808209950),(1572,138554707026089),(1573,4612217506962810355762),(1574,8966135551000600477864),(1575,810742502202212376),(1576,1053941280395296874),(1577,98967590625448),(1578,927840490828922958),(1579,1139540463734718649),(1580,1085497268139204793),(1581,139104530268344),(1582,85765866643483),(1583,1085496716772851885),(1584,132506319175848),(1585,127558516801583),(1586,132504641462417),(1587,517963990765346838),(1588,517963990765592601),(1589,4501487489178541875226),(1590,517946396499173398),(1591,1053944571010342955),(1592,133606435012781),(1593,544755279439118145865691332752),(1594,711654509138894875),(1595,64683361169075581560815642),(1596,810742502202146832),(1597,70376932425838),(1598,1085495067438088337),(1599,4058639521273291726862),(1600,409860004838105105),(1601,83015275634702),(1602,4722659249834464370713),(1603,833265447470293131),(1604,9335142504913914495135),(1605,132505111232681),(1606,1581102),(1607,806192165813674015),(1608,14362001441),(1609,133055269232695),(1610,8855301948225745174700),(1611,102266662445195),(1612,4868293345967603203088656224075916),(1613,927843239607869518),(1614,211686776753012753),(1615,127557040537753),(1616,8744693534779314937998),(1617,4722659249833927499793),(1618,644064778452729887),(1619,7895918111459421577231),(1620,15053106169082238533698),(1622,914281307998478367),(1623,56825306493165181198278795),(1624,833228057832972320),(1625,16174784685),(1626,968387732895309958),(1627,8929215042900993204338),(1628,1044959370243588263),(1629,131948845293658),(1630,16376537272),(1631,4888456902748607697545472590856332),(1632,133606434791593),(1633,562985691509096480),(1634,131957100494959),(1635,1139539912234213546),(1636,1085496716705767594),(1637,14362878038),(1638,133605159870645),(1639,15637282870),(1640,67078129066031),(1641,576527830432210991),(1642,1098999819476074648),(1643,132505111175313),(1644,132505044066449),(1645,1139543212647907497),(1646,596752387165532642202975674513),(1647,35738154827808),(1648,1080912294382583840),(1649,139104530170044),(1650,73148683029291591172767830),(1651,138544371122208),(1652,8892168412026620747834),(1653,684615868742893592),(1654,139102717911193),(1655,16242262139),(1656,1085466478256726161),(1657,1135041812513890473),(1658,8854941606369753817102),(1659,72540272038815958806691888),(1660,131955220668463),(1662,39881221349444341421271402074963345544),(1663,138548129538064),(1664,4482848325663525781442146834940040),(1665,58034195135515950376542222),(1666,1080949679992332315),(1667,1135040161366630486),(1668,64685131984468859614314543),(1669,15571025977),(1670,58034268904477848517402656),(1671,129203220439070),(1672,133055336538247),(1673,927827291051507777),(1674,510089330454377565565942497311),(1675,16175005880),(1676,117653784223767),(1677,35737886392351),(1678,4095469949128779497487),(1679,76472675437228434505547921),(1680,4239479217460481894408915371786376),(1682,102265185853575),(1683,1094506666081501295),(1684,72845418363038630533013646),(1685,8707655931444491026493),(1686,837719562094108699),(1687,73148867073344479030681647),(1688,66498483964537087903039633),(1689,55617266144289887205113992),(1690,76472675473257231524511897),(1691,66496823753066854013345931),(1692,508942496047685664),(1693,8929282598544671334523),(1694,76473561092630749182853276),(1695,133053457252382),(1696,133605159772313),(1697,131957099815024),(1698,138554572234864),(1699,16241647739),(1700,977373488317800582),(1701,72845344589573134576918664),(1702,977367441071022221),(1703,66496823744058005826723980),(1704,810742502202245148),(1705,16376070313),(1706,16375947417),(1707,66498779238544706291048588),(1708,1080962878159519856),(1709,1080949679992610849),(1710,4058639521273291857951),(1711,70728027219221609805037674),(1712,138554169442397),(1714,105563586011200),(1715,139104395854029),(1716,133054732394574),(1717,98967926169768),(1718,128105185681579),(1719,1089970077414260855),(1720,8928778137106114813999),(1721,837755296490463263),(1722,133056611958907),(1723,1089999767046414422),(1724,1053948423999193194),(1725,9335142476323255894044),(1726,8892353066758370107560),(1727,995413729444724886),(1728,1139538814064664765),(1729,1053944577990287390),(1730,344405969359507304081959524785826971738144),(1731,73148682993262241847853145),(1732,65288156192370657376403591),(1733,98967590600794),(1734,138554170097787),(1735,563012083009314833),(1736,16913399937),(1737,8855491099955487432747),(1738,1135035759562022942),(1739,121509860958346),(1740,1089973375009251358),(1741,102265185591326),(1742,972895727079563411),(1743,1080969473886650401),(1744,16241868923),(1745,105563317084191),(1746,86871619674145),(1747,102264782938136),(1748,133051108515864),(1749,12483256374),(1750,86871888822305),(1751,711652309981650974),(1752,1135024764043100249),(1753,869293696008462448),(1754,86871620321313),(1755,9298240005716868702286),(1756,138552290582606),(1757,5111761502068839011908662646652988),(1758,977351496272928800),(1759,465519862336850895076083253388),(1760,869295894763380881),(1761,132505715531983),(1762,869298643206905946),(1763,7600409871577010921494),(1765,4381515510643743258064598974210183),(1766,76473450479738993033724076),(1767,563012081935835168),(1768,66800715464475091397607563),(1769,65289927079803932852248712),(1770,1135009369000501275),(1771,8892384604052268900528),(1772,8892384604052201676945),(1773,1089984369185931345),(1774,9298212957725321977899),(1775,8929305058264329347104),(1776,132506990575823),(1777,4340950692645365682779890639568982),(1778,118761685901462),(1779,977399330868158606),(1780,8929061863884383838235),(1781,7084234334675854352448),(1782,927825093705998360),(1783,8855504605810728960144),(1784,58337459990950886725853323),(1785,1080977170870444062),(1786,702593979610554390),(1787,1139543211373068488),(1788,1080981568514555993),(1789,105563317993505),(1790,355810761995796494),(1791,78617229123610),(1792,8633724803119682150415),(1793,1134986278518628433),(1794,56220363837385566910365728),(1795,4243142982560129671199),(1797,9298240006262598221958),(1798,105563720712225),(1799,864793393237540897),(1800,105561371533376),(1801,1058460275534078091),(1802,475421871420022898149662179361),(1803,837749804301860987),(1804,55616380669045303061651592),(1805,626446022704158281875865084041),(1806,936862535571259531),(1807,56825306493165181198278796),(1808,644064778855604255),(1809,105565599522880),(1810,927847086958428193),(1811,7084261373319203307553),(1812,864793393640726561),(1813,62871558931738411075223692),(1814,66497856869826268782346380),(1815,1085484072322023622),(1816,36557907971070132391120708948521549968),(1817,133605830647955),(1818,83572547919905),(1819,1085496716705276043),(1820,5756041752418271633441),(1821,8855274888140710928435),(1822,119311173255368),(1823,71335294236807155986841738),(1824,4243016880121228550169),(1825,1085495068042330281),(1826,76169189473097531070529568),(1827,7637672709877644050571),(1828,14362599510),(1829,8375758671996754477194),(1830,623994323983048618884050108481),(1831,38688024552121536008626193),(1832,8744815161659289624774),(1833,1085491769574605006),(1834,1135039612953837742),(1836,1017931727178555526),(1837,8634008583782410600586),(1838,131952066560058),(1839,4243142982560129671193),(1841,3948044634570407501871),(1842,3947959048583220944910),(1843,118761685377159),(1844,58034269075611884840026142),(1845,1053947876525031457),(1846,105563720204321),(1847,54408008319256844086534166),(1848,927847086018904097),(1849,105562780680225),(1850,1053921484755968033),(1851,247715573772009497),(1852,1022419930287661190),(1853,4169446081556575019022),(1854,1053947876122378273),(1855,70374918914080),(1857,3357573164031870754841),(1858,16913244361),(1860,8892195436922919960721),(1861,1085466478122246234),(1863,128656686456943),(1864,1085496717645291693),(1866,1085495615381930074),(1867,70728027169676516144496746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cfe21e843f1bc5 0xac04387b5138e 0x32444e34c359922 0x2ac01889629957) (w 0x32ac21f8b3f0f8e 0x30d442780810f6a 0x64426e83750042 0x394077874300c2)) (q (w 0x8bc4cd8ae101e2 0xf40ea81351112 0x1f14300877a826b 0x18342e98536845f) (w 0x153a427c217041e 0x213c6458baf123e 0xc7c306454f8e86 0x318446b85d30996))) (q (q (w 0xb2c2a781f511a6 0xdd444287c7066e 0x308a2a7c03d06f6 0x328c367484f85ce) (w 0x32cc427874319b2 0x22143e3864b0672 0x324463b48898e4a 0x24bc06f81f292c7)) (q (w 0x114c48688b10b1e 0x1f1c0a389631372 0x266e1bd8c1506fa 0x26c44dcc52d0c15) (w 0x295400480530876 0x24bc2f68ac7048a 0x1772029c37b03f2 0x152c2f5860b08fa)))) (q (q (q (w 0x8d43538c531016 0x146c33543338666 0xa342aec55d0b62 0x2fd443787c70af2) (w 0x7d4125824f179a 0x324c32886570c96 0x30541ba879b0eea 0xf4197822506f6)) (q (w 0x327417b88948cd7 0x91419986cf0516 0x324c64880530cd6 0x1e6c1be87250eea) (w 0xf41bd8c1506ea 0x316c3e54333845e 0x1d0c385854b069a 0xcdc36782cb026a))) (q (q (w 0xbdc19c86ef193a 0xe2c1c48309061e 0x1dd4649864b1922 0xdd43cd837d0e4a) (w 0xccc01e837b182a 0x1f2c1ad8bcc8cd7 0x192c2ae85770af2 0xdec64986510cae)) (q (w 0x15760fa8775007a 0x153c4698a4d11ad 0x19ac2ae87c71112 0x1e6c1be87751926) (w 0xf41bd8c1506ea 0x23e22aec333045e 0x2c9a335c2850516 0x153c19b89e50ba6))))) (q (q (q (q (w 0x1dd464987c71112 0x30541ba879b06fa 0x153e199803d06f6 0x1bba444cc911515) (w 0x15e45bc48f9826a 0x17a42e9886f160a 0x1e6c32b864b1112 0x324c01e837b06ea)) (q (w 0xd243564a558eea 0x16c448486310796 0x2bec437820b0af2 0x1d042f086030bd2) (w 0x324c32886570c96 0xdd43cd837b0eea 0x8a452e8925007a 0x324c19b8a550aba))) (q (q (w 0x19ac117854f0666 0xdd43cd837b182a 0x1832114c775007a 0x15e42d8853f1962) (w 0x19ac32b864b1922 0xdd43cd837b182a 0xc7c66a455d807a 0x2f442c881f5162e)) (q (w 0x15743e58bcd19c6 0xb2c52a82290ba6 0x30543358c93066e 0xf41ba879b06f6) (w 0x16ac199822f0eea 0x32442a78a0b0a9e 0x1e6c1bd8c150c96 0x1ab2114c03d06ea)))) (q (q (q (w 0x82c1a4834b0796 0x2e4431885b10b66 0xeac5518b8d0aee 0xfec3e385e10bd6) (w 0x21644378ac70d66 0x192c3a082d70a42 0x19ac64986510cae 0xdd43cd837b182a)) (q (w 0x2e7a105c775007a 0x19643858e4d09ce 0x18ac484843d1162 0x51c4b1822f0cd6) (w 0xdd43cd837b182a 0x8a44cd85ab06fa 0xf43ba8c930416 0x37c4d8888885af))) (q (q (w 0xb5c3e585e90bba 0x19ac1058229066a 0x1e6c3ba8c930c96 0xf41bd8c1506ea) (w 0x15cc5a08a4c8417 0xa2c4b586cf087a 0x2252114cc91050a 0x1f1c114828b85ea)) (q (w 0x305410587b5100a 0xdd41bd87250f36 0x192c648803d06fa 0xae2105c7751926) (w 0x1bba114c1f703f2 0x11244e342d795ee 0x56e189815a85eb 0x70e30581c30c25)))))) (q (q (q (q (q (w 0x197a199c61918f5 0x82c63d43358c32 0xd2e41c87c08693 0x271a16bcc9105ad) (w 0x139e64883cb89ca 0x31ea2a7cb170cf9 0x185c63d455d9aee 0x1c2c18788f88b23)) (q (w 0x1e6c16b87748cb3 0x1c2a16bc75f1996 0x324416b8135172e 0x1d7c665879b0042) (w 0x18941de87c4826b 0x16841058c7b0f82 0x1f2c3af8ccb0042 0x82c5304135826a))) (q (q (w 0x1d7c66580210b42 0x4d609a87c90f82 0xb5e3928c91187d 0xbd232fc6210f81) (w 0x324409a86cf09ba 0x328a335cccb0042 0x18b43e586450672 0x112417a85b30aee)) (q (w 0x4d43678c7b0cd6 0x332c010879b051a 0x82c6488e490e4a 0xf41bd875f0b42) (w 0xbd62ce8334826b 0x133a19ac1f91159 0x10ac22f462d890a 0x163c4aa853b0756)))) (q (q (q (w 0x151c66d820f1086 0x10141ab835b0e86 0x19ae2bf88e70c82 0x123c1e380250281) (w 0xeac21589df05ae 0x255429d8403194e 0x86410b88430b1e 0x7dc2a38cdb041e)) (q (w 0xf409a87c70cd6 0x1a7c4c686ce8b1f 0xd6c5ed82f903fe 0x2a3217cc5230afe) (w 0x17e45ed8573056e 0x277c17c874306ae 0x148c2bf875f0806 0x19ac2c789af07ca))) (q (q (w 0x15c41be83750e4a 0x15fc01e82230ebe 0xbe609a87c70a46 0x15fc32085f50e85) (w 0x14ea2c7c1350f8e 0x151c66d820f17fa 0x1f1c2bf832f0b1e 0x17e601e8237026a)) (q (w 0x15fc3228b1b103d 0x19ae29185471086 0xf43a183570b1d 0x148c2fc82f88b1f) (w 0x32f444e8d1685f3 0x324451086ce8bf3 0x1a7e01e8ccb0f36 0x1d7c34f8be51a11))))) (q (q (q (q (w 0x332c0108d070a46 0x4d43e3822305f2 0x1f1c2fc83090416 0xb5a2fcc2f9026a) (w 0x267c18a837d194e 0xf409a87c70a86 0x7e40fb82b705f2 0x332c111875f0bf2)) (q (w 0xe2c1a6865885af 0x1f2c3ba8c910712 0x332c3cd802105f2 0x2d044f242d785ae) (w 0x17144cf843d05d6 0x7e42a182d7050a 0xbe466580210bf2 0xb5e09a87c71922))) (q (q (w 0x88c3af820b1a11 0x17e621e8caa85f3 0x10f46488c1b0f81 0xbe422788550f96) (w 0x1d7c1a485a50f8a 0xbe609a87c70446 0xd743e584e30bf1 0xf43e084e70e16)) (q (w 0x1f2432f82f9087a 0x8dc10d858e85f3 0x341c46f814f1086 0xf416b81350f8e) (w 0xbe410584e798f6 0x88c3af87b50b4e 0x82c3da85a70aba 0xd222aec2230ebe)))) (q (q (q (w 0x1f121a4c7c90c3e 0xbe4105834909ce 0x318438089dc85f3 0xbe42d287c50e62) (w 0x88c3af81350f8e 0x31ea16bc55d05ae 0xdd401042f98b4a 0xb5e01e82d70693)) (q (w 0x1f1c184855118b5 0x2f32273c2d7026a 0x4d43e3835b0b1a 0xb5a2aec03d05ae) (w 0x37c239458f8bd2 0x82c1a545f988fe 0x1f142d28ccb0042 0x1f1c2c786410afe))) (q (q (w 0xf41bd875f026a 0x170445282888697 0x220c2ee821708fa 0x163e2f4855118b6) (w 0xd5c3a184e7070d 0x1e6c2ae834b0672 0xf46488ccb0042 0x139e30c82f88697)) (q (w 0x139c3e2455d8ebe 0x1f142908b9a8c3f 0x4d444246598b4a 0xcce19987c48cbf) (w 0xf41a482230ab9 0x1f14105834b0f96 0xb5c2908afa8abb 0x88e2ae82230cbe))))))) (q (q (q (q (q (q (w 0x88c290820f0a6d 0x88e2ae865f05ae 0x7e457d8521175d 0xf3c5f9455d83ee) (w 0xd2430f87fb0a42 0x17142e0840d0f96 0x19642c183328c3f 0xd2c3e583490416)) (q (w 0x1f1c2e082d7007a 0xcce111865f026a 0x266421589b50ae9 0x2ebc3fd85211272) (w 0xf4105861f0666 0x15742e285c1081a 0xd2c32f822304be 0x4d609a87c705ae))) (q (q (w 0xf409a837b0ebd 0x1e8c310879c826b 0x12d425b868c8417 0xf9c2d184248447) (w 0xcce41587dc85af 0x1a821a5c3390651 0x1c9a215c16102c6 0x157627e897b1a32)) (q (w 0x1dfc396817714c5 0x1f440ab87908c3f 0x197e2ff8c7a8cb3 0x1eb234fc9df03fd) (w 0x156e1cd839f0ab6 0x1a9c1278567048d 0xefc21c42478506 0x1ab60088278849f)))) (q (q (q (w 0x1c64367c31b1a2d 0x15cc46a47018966 0x1d066698c148e17 0x334a3a1c01106fe) (w 0x321437c475f8022 0x1dfc3a1872d0992 0x1da41bb87a30682 0x10844bd47758ebe)) (q (w 0x4463d861f0843 0x1f24396877f020e 0x1d0e25987430eea 0x1f7a3bac5811bc1) (w 0x16943de81ff06da 0x5dc1c2436d8b4e 0xde43d1837d0f26 0xdf46ba8b58870b))) (q (q (w 0x30541bc836d0042 0x210a1b6c38506fe 0x5dc2a1836d0d26 0x12cc1bc83850042) (w 0x322456285c086db 0xe141b685431a2e 0xde43d1802102ee 0xe16104853a86db)) (q (w 0x1e6e322824d0ad9 0xdfc60a836d1a5d 0x36841bc87a30022 0x21143e4436d86fa) (w 0x20942f180f700d2 0xdb439681770fe6 0xe0c01089e88f6b 0x1e4c3da877e8f83))))) (q (q (q (q (w 0x1f063e087b58fa6 0x91a3e5c1570fa5 0x270c21b84390a62 0x114c153808d18fa) (w 0x1be458b8d16848f 0x15d241cc309061e 0x345a442c3f1047e 0xe0c01083090e86)) (q (w 0x1f9c42087438fce 0x21061c1802102ee 0x215419c8839070d 0x2a340a785710806) (w 0x9ec13f88410afe 0x1ef41c1802102ee 0x20e41c5427b8efe 0x2f2c42182850806))) (q (q (w 0x150c1c1802102ee 0x9fe2bf877f0ae2 0x9fc139857f17e9 0x1cb43e5832884ff) (w 0x1f4a3e5c22506da 0x5dc0378839904a 0x2d12420c36d0e5a 0x14cc2ba87d307ca)) (q (w 0x3f437c87fd095e 0x286418287c901ee 0x1c2c14183a903fa 0x1d0c42086d7054e) (w 0x1dfc1b6872d0f96 0x9fc3f3834104f6 0x6213dc7bd0022 0x20dc37c83b90ffa)))) (q (q (q (w 0x187c07b80fd0f92 0x319436b806f0d6e 0x5dc3bf827b074a 0x1ef43f1836d0e5a) (w 0xe0c01080110e82 0x269c63d427b8f7a 0x843e087b504f6 0x9ee3c980110706)) (q (w 0xddc60a8b0b0ebd 0x3054008851e84ff 0x9ec3d18b0b06ee 0xeb438087488a3f) (w 0x114c12784390f92 0x1cb4034806d0dae 0xddc60a877f06da 0x9ec3d1827f0f7a))) (q (q (w 0x1cb40bb88390a3e 0x93e6d0879306da 0x145213dc65304d5 0x100c566427f82ee) (w 0x147e1ba824e8a2b 0x223230fc36d0e59 0x1fbc0408955076a 0x1f8c4e587bd07e2)) (q (w 0x190410485770afe 0xcdc16a8b5303ee 0x33bc69d82411552 0x1da41ba836d0f46) (w 0xc1ae816306f6 0x2faa1b6cda10012 0x86c421470183aa 0xe944df470b829e)))))) (q (q (q (q (q (w 0x2e9c3108d8a8e83 0x271c26884248e87 0x376c268c6530c92 0x2e9a3c9c6211ad2) (w 0x1c2c0a782ad17ee 0x368432487931b0a 0x15fc6b4807b0c42 0x82a3c9c9f319de)) (q (w 0x1e4c6ef47b586ea 0x1da23c9cd690c42 0xdd46d047c186f6 0x5dc57b877e8f97) (w 0x3052420cda91073 0xdec6d048898a1a 0x1cb66a3872c913b 0x1c4c21e84e513b5))) (q (q (w 0x19145d3835d0e16 0x3684324857f1656 0x22b63e98cef13e6 0x15dc2bf85b30fc5) (w 0x1f4c32483ca91ab 0x1be21e5c72d037e 0xe2c57b8309193e 0x16c429f877f0c92)) (q (w 0x6fc6b886530c92 0x33bc2bf87e30aee 0x361c29c48df93e6 0x2cac46f88f3174e) (w 0x13943c98cc71b42 0x305439687d3037e 0x10f467789f3113a 0x2a3c3e443cb8796)))) (q (q (q (w 0x1a5c5a98803066e 0x1f4c0df879306ba 0x1dfc4f9871306da 0x19546d448df9b42) (w 0x12b44d687c903aa 0xcdc5b280e101a6 0x1b5c46f800502c2 0x190c2bf87e30892)) (q (w 0x33bc328843d0c8a 0x27cc1b68da106ba 0x192444e8c15196e 0x1cb40df86530fa6) (w 0x23523e4c3cb0e26 0x33bc4f986530c92 0x19243e489c691ab 0x19123e4c72d037e))) (q (q (w 0x227460a8d7111aa 0x27cc1e5871306ba 0xedc1f148df9b42 0x2e9c34b85550062) (w 0x3c407780e50756 0x372c0598cfc876f 0x26b40c781950d2e 0x21041ae81d5076e)) (q (w 0xdb465b8d690dae 0x15fc3f1827f0892 0x33bc59586450b0a 0x1cb444e8c150706) (w 0x10f46d089f306ba 0x1f4c26988df0167 0x9fe3e483cb0e26 0x27cc5968d87174d))))) (q (q (q (q (w 0x33bc6d0827f046e 0x1f8c21f8d69087a 0x6fc3248e7e84ff 0x1394059871286db) (w 0x1f4c13f836d09a6 0x2a4c45640b38e5a 0x2ce0598cef13e6 0x23542728d7b0c89)) (q (w 0x27cc6d08649138e 0x227460a8d710fa6 0x1ed4059872d037e 0x35c43e040b39b42) (w 0x9fe6d087cb0416 0x2cc26e8649138d 0xede474843686db 0x272c6b4836d087a))) (q (q (w 0x15dc2bf85670fc6 0x9fc67789f30ca6 0xeda1e5c225182a 0x285427a8bdb080a) (w 0x36843298793047a 0x9fc26e87d319de 0x19042458225182a 0x8f639680b313e6)) (q (w 0x1f2c10583b78796 0x82a1e5cda106f6 0xe2410544d38f96 0x19241e5833906a6) (w 0xf2e6d089f304fe 0x219a2b3c64911f5 0x15341f1469789ba 0x122c1d58033076a)))) (q (q (q (w 0x331c0598697128a 0x35a4019ccef13e6 0x2e9c224843f0dae 0x10f40a7825d0fc6) (w 0x271c1e589f319de 0x97605984dd0c92 0x1be431b8b170c1d 0xe2c41c8bf70612)) (q (w 0xdec60a827f0c92 0x35a46638da10166 0x27cc12e836d087e 0x21521b6c3cb19de) (w 0xdb43f1814f151a 0x27cc6d0825d06ae 0x9766d087b519de 0x134c13f85670479))) (q (q (w 0x8f64f98cef0afe 0x1f4c3c9841903fd 0x3054269838309ba 0x15fc2b8840513be) (w 0x34fc67789f30166 0xe1211ecda1047a 0x202c2a483b51162 0xeac1be8bed0f26)) (q (w 0x19042b8848b080a 0x7d41ad82370b0e 0x1f4c67789f31b42 0xaf460a80b309ba) (w 0x9742698383047a 0xcc58d861284ff 0x2cc26e87d30f26 0x86c64a82bd182a)))))))) (q (q (q (q (q (q (q (w 0x8f413f82b9076e 0x34fc269825d0706 0x12cc30a40339b42 0xcc1ae83730a72) (w 0x2cc26e89f31b42 0x9fc15c821b192a 0x9742698383047a 0xce0bb8da106f6)) (q (w 0x36841ab835b0e85 0x10c429d40b393e6 0x19042b886051b2e 0x1d0c11b85870c8a) (w 0x33bc4f98da10166 0x30547368b20847b 0x18843e5820b113a 0x2f2c3e8837d0066))) (q (q (w 0x2411e8217043e 0x33bc4f98da105aa 0xb7c18480330c42 0x1f420ccc89d0332) (w 0xc3c477423d9642 0x4fc1ef891284bb 0x14fc306427f8276 0x66432986490b62)) (q (w 0x188460187d1051a 0x30543e5820b0066 0x2d4c3208577113a 0xdb64f98cef15ce) (w 0x2a60a080a9027d 0x2640508cc7162e 0x1400480d901a6 0x2fb412e8da906da)))) (q (q (q (w 0x227467789f30ca2 0x66416087cb0416 0xdf401986210eee 0x20c26a41419b42) (w 0x194c5a981e71806 0x1a444e8c1513e6 0x33bc12082250f96 0xdb66d081410662)) (q (w 0x1a460a86531705 0x1f2c0a082250416 0xb0c42b4373913a 0x15fc335870b1806) (w 0xb2400683730fa2 0xcc31089f306da 0x5041988cef046e 0x2e0c3e842c39b42))) (q (q (w 0x4ec057870b06db 0x34c00687f5005e 0x194c00282c901b2 0x66444e8c1513e6) (w 0x36840a08237044a 0x2fb412e8da919de 0xcc31087770586 0x1f2c10582c10ca2)) (q (w 0x300c1b640af80d2 0x89419880af16a6 0x27cc6d086530282 0x3054019862119de) (w 0x1f2c1058069113a 0x227413d8c14815f 0x1884736414180d2 0x67a0ccc7cb0066))))) (q (q (q (q (w 0x218400e89211a32 0xcdc024816900d2 0xc840a0c141044a 0x2bc01986211b42) (w 0x1f2c105828d17da 0x282c0cc889d182a 0x227460a86490332 0x10b213dc7cb0416)) (q (w 0xa1466d42c3809a 0xb0c2b8822504d6 0x305432980b30e16 0x33bc2bf8069113a) (w 0x235c04e42c393e6 0xa140a043318ae6 0x300c2458331029e 0x368419082c30c8a))) (q (q (w 0x15fc5f680af113a 0xcc310827b0fa2 0x2be0cc89f319de 0x3a2a0a0c1610315) (w 0x15fc4e1819997ee 0xcc31089f31b42 0x1400480a10132 0x8f4677889d015e)) (q (w 0x227460a80330c42 0x2a211ec7cb0416 0x2a607b8d190992 0x346405484c91b39) (w 0xc246d4819f01ee 0x1a43bb823d0ec2 0x14004809917da 0x22740198621015e)))) (q (q (q (w 0x1f2c01986211cda 0x33da04ccda106fa 0xf942b885770afe 0x27cc3298649084a) (w 0x2a6019862119de 0x602057c6491029 0x2f6c21b41818176 0x14ec2b28569076a)) (q (w 0x9ac03d8d690a6e 0x305467789f30ca6 0x351c5f68099113a 0x104c580423d844a) (w 0x184c48f8b171932 0x30546778af71b52 0x39b41058099113a 0x1f444f98d470f96))) (q (q (w 0x184a13dc0330c42 0xb0e30685f31246 0x2a2198ccc70872 0x227460a807b087e) (w 0x9ea054cd4717da 0x2a46b483310176 0x27cc11e809919de 0x18843e882bd192a)) (q (w 0xae410d820f0066 0x2a614287cb113a 0x2d5205dc80b120d 0x2ec6cb80090d86) (w 0x15b424584050756 0x161c53585090c82 0x368415e80a9046e 0x26444e8cef13e6)))))) (q (q (q (q (q (w 0xcc31087770f96 0xadc74883aa8153 0x192431e870b15e6 0x1f2c44e8cef13e6) (w 0x300c245819909ba 0x39b4054857f0c8a 0x351c67789f31b42 0x2a601986210f96)) (q (w 0xce41ae81b30711 0x368432482850152 0x1f2c1058d4713e6 0x1d0a054c0330c42) (w 0xc3c6d48683165a 0x368426e8b2b1642 0x227460a8cef13e6 0x1f2c6a38e6d0416))) (q (q (w 0x271c25980330c42 0x1f2c6a38e6d0c92 0x35a20ccc0330c42 0x26421e843f0872) (w 0x2640cc84f68133 0x1f2c6a386491cda 0x26601986210eee 0x2a3466d80b317b5)) (q (w 0x1f44059c57f029e 0x188467789f30132 0x27ca04cc0a90066 0x2a60548cef0166) (w 0x1f42059cbbf1b15 0xcc31080a9015e 0x227460a87cb0416 0x1f2c6a38e6c815f)))) (q (q (q (w 0x14620ccc0330c42 0x351c5f68653087e 0x2a43e88099075a 0xcc310889d182a) (w 0x184c29680b28153 0x34645da8ced0d06 0x2a46b483bf105e 0x2bc184830f1b52)) (q (w 0x1ddc04c83ad0332 0x33bc4f98da10ca2 0x351c5f680330c42 0x31a019c7cb0416) (w 0xcc63d409983b6 0x2be332872a8153 0x42059c4b90d79 0x6ce63d81998bfa))) (q (q (w 0x11d2105c1cb1bd9 0x884067423d8902 0xaf66f9895a84f7 0x19c45cc816311b9) (w 0x2f45cc4331835e 0xfc4291436d835e 0x1e2a1b9cb731216 0xe163c887951c0a)) (q (w 0x1cba1c4c0671b71 0x126424843b78cc2 0x124c43643cb8296 0x1fb43cc43cb8796) (w 0x10b62718a888827 0x281c3be887f11a5 0x132c18f449189c6 0x154c2f58a4d197a))))) (q (q (q (q (w 0xfa24cc1f503f2 0x274451685790d32 0x12d424a82dd0d0e 0x39fc2928445088e) (w 0x1dc42fe8651138e 0xfe27186010ef2 0x1b1c24c82dd8efa 0x180401081990922)) (q (w 0x32f418a8c3e888f 0x36f468b44918bda 0x2ebc248865d042e 0x148438d862b0a86) (w 0xb7430084930332 0x21644eb44918c02 0x1df472a89dd17d2 0x2b1c32e854b007e))) (q (q (w 0x664315837b0922 0x1dca01fc6010926 0x30544a3807b19b2 0x180416e449186f6) (w 0x396a16ec6010922 0x39e423983c30752 0xcda248c16302c2 0x1ec3b9849100a6)) (q (w 0x24bc1658069182a 0x2acc1bd8ac70a42 0x1c0c01f82dd148a 0x66430084930e36) (w 0x1db41e58021088e 0x2294267403f8c02 0x14e65e8d17090e 0x10e216ecbc71cfd)))) (q (q (q (w 0x1eea1e5c43b0806 0xaac62a43e987d2 0x12463248b88888f 0x30c060802b03b9) (w 0x776259849c8183 0x12561578317072d 0x127673686251cd5 0xdd4269c82106fa)) (q (w 0xdd441044d59042 0x6c62ff81b08a9b 0x7fa2b3c5e90bb1 0xe24010456980ce) (w 0x12560ed84948713 0x34da28cc5a70a31 0x169c6ae460583a2 0x18860db87608c2b))) (q (q (w 0x298231ec21d12d1 0x19c34f46878bfa 0x2ee1d380ba8d2f 0x19520ddc1bb0921) (w 0xfa46dd44918372 0x19560ea8cdc87d3 0x106a2aec4930ab9 0x75465f441b8c9a)) (q (w 0xe8e0dc83a28d33 0x289a2aec5fd0ab9 0xc44003469f91ce 0x12642cc470b862e) (w 0x1e7a24ccbf512d6 0x1cb61c385999c22 0x1d0e3d686270f09 0x30ba3bcc37d1041))))))) (q (q (q (q (q (q (w 0xcda3c9c35b06ae 0x2f342fc84111692 0x25142a187930c86 0x33bc43d85e91106) (w 0x1ed6410849313d6 0x10445e647c18966 0x1e4c1d587c98c86 0x1f2e2f4854b0a92)) (q (w 0x9142c789d50a75 0xdec41f8b4907a2 0x17e420883370756 0x17a42498643179a) (w 0x21ec3da847d0f96 0x17e667789eb1042 0x17e43c9831d1725 0x1ed423e87cb18b6))) (q (q (w 0x194423187c110f6 0x1de424989eb19de 0x33bc4f588491042 0x1de61bd88888bf3) (w 0x1c9a3c9c7930c85 0x2d2a3dac7290c4a 0xd4c39647c19016 0xc2441086490672)) (q (w 0x338c2788b768e5b 0x220c62d8b0d0e5a 0x208443d85e90f96 0x4d44f58b6309aa) (w 0x2d5a2fcccef0bf2 0x2e041df80031bce 0x10da396cb7516e6 0x12aa3b1c7ef0ec6)))) (q (q (q (w 0x3dc0d047cb8ba2 0x20565a68c148fdf 0x17721f9c40307e5 0x138c37844fb89f6) (w 0x13dc4e384b91b62 0x340c3ce482f8926 0x21062cd89f09073 0x215c2e18d6d0b7d)) (q (w 0x1dda430cb8d0b02 0x652433c6f101fa 0x5ae0b8816b0086 0x1cba43fcb690411) (w 0x1e1a444c71d1cd2 0x227639187b702ae 0x22963ce861b0f49 0x5c2456cc970485))) (q (q (w 0xb3c2ef48d591b2 0xf8c40642cf88de 0x237e0248170901b 0x20ca2eac5d50fa9) (w 0x21ec67189ed04b2 0x6bc0c8867091d3 0x23ee4308a7a91f3 0x27b2349c693082d)) (q (w 0x1ba2483cce304b2 0x248e3ce89219d06 0x1c7c39582970d81 0x43c70c48899112) (w 0x24be3fe8dd2924b 0x67c3b780fd0dd1 0x138c3df49478e3e 0x1dcc57b86ec92b7))))) (q (q (q (q (w 0x1cac03d87ba92c7 0x2666259871692d3 0x1e524cdc10f01c5 0x224e4498705069a) (w 0x1eda0b5c16b031d 0x7f45b9495b92b6 0xcc4f689ea934f 0x26b431c8944935b)) (q (w 0xb2c4f5835b1066 0x338c41080330bf2 0x272a165c03313d6 0x175c50e49ad8aee) (w 0xc04184867c8baf 0x17e44a682c10ca2 0x175c4d3803313d6 0xcc2fc82cb0026))) (q (q (w 0x27ac1968ce28597 0x4c41080330bf2 0xc3c264898e8baf 0x25342cc84d31642) (w 0x175c01945998596 0xcc67189ea8baf 0x2aa42f48b76931f 0x175c287898f090a)) (q (w 0xdec60a85991a86 0x27ac1ba82cb065a 0xb2e01988210bf2 0x16d42d8843f1b6d) (w 0x15ac5c885748b33 0x1db4311877e8b63 0x263e56b85708baf 0x142a4d3c5850c8a)))) (q (q (q (w 0x2c5c592450b8372 0x26fe5898508936b 0x1d662428b1b0eb1 0x275601983bd1041) (w 0x276e3d0843f0f31 0x1e424eac9d510b5 0x27742d849e9887e 0xa8464549f38a42)) (q (w 0x282e2f686b2940f 0x2886364861d0db1 0x289e382861d0e29 0x295601581d30279) (w 0x2122530ca0b0b61 0x369a545c0df01ba 0x1772546ce230396 0x17c62f882e51c7a))) (q (q (w 0x17c44198c2f17e5 0x2a3e5e284f68be3 0xecc46b8e1d122d 0xeac2c58644922f) (w 0xddc7064ac59552 0x5060728140959b 0x2c6256bc2c71375 0x9e2570c5430eb2)) (q (w 0xc441cb4ae786ee 0x1e442ce878e95e7 0x2c9e1be87289617 0x2cae0a182e90279) (w 0x1e2c0a58c750e09 0x17a44a2414b98ba 0x6660cc80a8965b 0x2bc259fc89b18f5)))))) (q (q (q (q (q (w 0xc3c3ce4b418a36 0x13420b4b458de2 0x2d36069818c9693 0x7ea5a9cd2d0eed) (w 0xa8466d4b55965a 0x110e2218b8a96b3 0x219421c804d1671 0x161c3cd4b699006)) (q (w 0x2fd4206896a8f37 0x1dd61d4877496ef 0x7ea5bcc06d171d 0x338c33e8b2d05ce) (w 0x2e262908e329707 0x2e2e23484c30959 0xee45f48b5715b9 0x13bc1a34add8a42))) (q (q (w 0x2e464308e54868f 0x383a5c9cb511af9 0x1abe010838b0d5e 0x2e5e115897318f5) (w 0x1ba2317c6610c5d 0x255a36dc6db038e 0x8459f4baf8896 0x2ed61bf889a967f)) (q (w 0x1c5a5dfc35d1601 0x241c5c14bc59c1a 0x15fc54d8a7a9707 0x2fd41078c609537) (w 0x153c66a4bd19046 0x8841f0454f8bd2 0x26761f8899c87c3 0xeaa5edcb39077e)))) (q (q (q (w 0x210a53eca7d17d2 0xac6c44be590aa 0x20c08881ac97d7 0x3cc176819097db) (w 0x136a5f9c00900b2 0x308e2328bfd82ae 0x1caa61ac47d0279 0x1caa61fc6d500da)) (q (w 0x17a43e44c5d837e 0x95e12b836e8f93 0xeaa63ac3eb0741 0x31de620860f091e) (w 0x232a4e7c9d5139d 0xa1469548cb803a 0x30d21c3c38b070e 0x186c37d438b8906))) (q (q (w 0x1a9c2b84c358de2 0x19846bc4c8987e2 0xfb47174c938042 0x325e25584410902) (w 0xfb402d86a700a9 0x1d3202dc081121a 0x16b431a46a7875a 0x36045f745ad8cc2)) (q (w 0x57c03e81ac921b 0x328e0458844993f 0x329e5b784a916cd 0x32ae36982970f3d) (w 0x297c527887f12a9 0x103458683ab1706 0x146c731487f88be 0x395265bc37f182a))))) (q (q (q (q (w 0x22ec2ab8cb706fe 0x17fc00884190026 0x180409a84c50982 0xdfc5058b90996f) (w 0x2e463f08521161a 0x2eec1bf83c515a9 0x26843cf4ad58ff6 0xaac6284cbf9cfa)) (q (w 0x2e4465f8b5102b6 0x12cc00988bb196e 0x2b5426084c9098a 0x4d42ff80110a86) (w 0x262a5c8c4190c02 0x32de142879d0c9e 0x2d440ad82ab1b15 0x4c45d87d5196e))) (q (q (w 0x132426284191722 0x442a18ad50982 0x2e4630081350bfe 0x150c5a8815b088d) (w 0x1e640e589a0888f 0x1edc45d87bf088e 0x131425986ed0eb2 0x150c56a84c10992)) (q (w 0x26865bb8b0c888f 0x2e444d04447888e 0x180409a8dc3088e 0x21fa223c5ff0022) (w 0x2fd44b5857306fe 0x1f2c55d487f8026 0x1f2e52183ab079e 0x2e4c2e88aa70385)))) (q (q (q (w 0x2b544418a5313ca 0x268668b82170a86 0x14dc72a829d1861 0x345c56a82171342) (w 0x26862a1888314a6 0x26844b588d710fd 0x180409a8447149a 0x1f2a223c5ff0022)) (q (w 0x279444183ab12da 0x150c5bb8b0d149a 0x30c461788228f97 0xa74155838090ff) (w 0x345c529821710fe 0x2aee19083809343 0x148455d815b1725 0x13042a187591176))) (q (q (w 0x111c3e589a1098a 0x4d42ff80110642 0x32e429b4abb8c02 0x1f2c2a18abb15ab) (w 0x180409a85ff0022 0x17742518a3c9577 0x21fc2f68cbd05be 0x268455d82a1053a)) (q (w 0x180409a85430f96 0x111c19085ff0022 0x2e3451183aa888f 0x1fcc17b8cc29343) (w 0x26a401189fa85ef 0xeaa51ecb7316ea 0x6e473b4abb8796 0x10045f48b129723))))))))) (q (q (q (q (q (q (q (q (w 0x4c1df843316d2 0x2c4e2648aa68803 0x305227dc4fb0c1d 0x13ec2564be99902) (w 0xeac27dc4690bd6 0x170c13a82429903 0x33241f5858118be 0x154472142758896)) (q (w 0x176c2378750996f 0x25e265cc5e90ace 0x192c16e4cbf822e 0x332e3258a8e85bb) (w 0x205c6b289871a25 0x15dc427853f1cfe 0x17a44f68ce31a7a 0xc84325801305ba))) (q (q (w 0x180409a84b3088e 0x33762ff801106f2 0x23c0f5846f197d 0x38b265fcde70126) (w 0x2a3a67bc2d10ea2 0x17742f680f30c0a 0x132425984470c96 0x17c0af8cf7094a)) (q (w 0x4c08b811903d6 0x130465f8b0d19ba 0x180409a85ff0022 0x111c6654cf78642) (w 0x33ee0e88c9e9997 0x32fc66e84b31996 0x4430081350982 0x2a3a67eccf70bfe)))) (q (q (q (w 0x183410e80290106 0x2f7c617854b040a 0x12cc223864b120e 0x130465f801319ba) (w 0x7ac1e284b10ba2 0x180409a8cf719fa 0x1a4a5efc5ff0022 0x74403180830b26)) (q (w 0x192c0f58bdf1996 0x4c66e84b3088e 0x130465f8cfd07f2 0x17fc0088b0d0a42) (w 0x1a4a5efc601026a 0x644075836f04b2 0x332c0e88063031a 0xde425983210c96))) (q (q (w 0x148467e83f90026 0x32fc5868cdd02ba 0x180409a8bdf0982 0x2a3a349c5ff0022) (w 0x1054069818d03a2 0x192c34989ed1092 0x57400984b3088e 0x130465f8b0d19ba)) (q (w 0x180409a8bdf08de 0x338a20ac5ff0022 0x2d342ef46939972 0xb425a6c46f02ba) (w 0x7c2ed80bd0452 0x14f45b78603106a 0x2d345b384a30a6a 0x13141908b0d00c6))))) (q (q (q (q (w 0x4c16e81d10992 0x12cc22385ff0022 0x10541bc8601026a 0x1cb4009869306fe) (w 0xc8420a84c106fe 0x180409a85ff0022 0x10541bf872d151e 0x130425984470c96)) (q (w 0x2aea00fc601026a 0x287423482dd877e 0x20d64dc84aa882b 0x26e61af83630019) (w 0x2a3e255852d1569 0x177429680d90961 0x14b41674ab58bb2 0x2ad430184ab151e))) (q (q (w 0x93e1bd824e951f 0x1f7a4c6c3e51319 0x446778abb85f2 0x1d7e3af8768969b) (w 0x147c0108b4d0ed1 0x114c0a78aba969b 0x443b485110fc6 0x126a0a7c51f0042)) (q (w 0x334c3de814f050a 0x443b484e30fce 0x53e28f80210f46 0x126e28f80210ebd) (w 0x1ab6019851f0d59 0x39fc259871919c9 0x114c35685a50fbe 0x1f8c0a7849b0f7a)))) (q (q (q (w 0x843b480110a22 0x147c3d186f90396 0x53e3bf87d30066 0xadc65e8cf31a2d) (w 0x150c46988431172 0x72c727449b92d6 0x1da428f80210f46 0x1be40a786d70efe)) (q (w 0x442d080a8829f 0x144628f80210ed2 0x2e9c30582eb0c25 0x1dd44698543162e) (w 0x169c3de845319b2 0x53c3b485a50fbe 0x53e35685110fc6 0x2d342d0849b0fc5))) (q (q (w 0x840a7803318f6 0x126e28f87690022 0x21541ae8de908cd 0x2cc43898c1b0fce) (w 0x1ef424d843d089e 0x31ec2d085a70fc6 0x1b45a680330fa6 0x1da4008814f0dae)) (q (w 0x187c28f81770042 0x15c0f04011849e 0xca426c82490076 0x150c49c403b82ea) (w 0xed45a7405791a6 0x5d610d8b36829f 0x5de1c180211909 0x20aa0f0ccb306dd)))))) (q (q (q (q (q (w 0x167c37b42498fd2 0xe9c48b424f8dda 0x14461df8b688937 0x147e2df85630a6d) (w 0x147c29685b90ad9 0x8241be80c50486 0x10dc2cb8cd912ce 0x261471b88b10116)) (q (w 0x1bb437a851f88a6 0x16842d385a50dee 0x70a30fc37f0dc6 0x2ee400846ad8966) (w 0x1be633486be8daf 0x2fca389cbf30c09 0x1c660af86050912 0xe0c6d2837d1519))) (q (q (w 0x1da63e480108ebf 0xa3400988ed13d9 0x1bbc37b80110416 0x19a430084470bfe) (w 0xdfc371826f0dca 0xdf470784191b4a 0xe0c36d875f0c3e 0x82e0d78e351b4a)) (q (w 0x8944b685211341 0xa3461c89730dea 0x111c2ff86f70022 0xd0437c86ef04de) (w 0xdf41bf8e0f0dc6 0x1b9430f820b0df6 0x38d46d283830db6 0x1052105c75f035e)))) (q (q (q (w 0x2dc405d83ed161a 0x6c437788451216 0x6c604586e50c02 0x28ea371cb0d1901) (w 0x1bbe22683cb00c6 0x202c1d583b31309 0x1bb40d88c7a8df3 0x187c334875f0416)) (q (w 0x38d46d283830db6 0x82e37881b1835e 0x1bec33280670ded 0xd0c008461f8cc2) (w 0x1b1c03787728687 0x19a6332877c80df 0xbca36dcc9d0da1 0x19943e8475f8626))) (q (q (w 0x1bdc080877c8eff 0x19c3328d928f47 0x199464947bd982a 0xafe0ab82be8f93) (w 0x843de86611bb9 0x1ef6010837504be 0x1b623e9c6610ea5 0x187c01047df8cc2)) (q (w 0x1f8e63487d48c3f 0x823f3c6610f01 0x10e453c47e980ce 0x2f4c2ec482b80d2) (w 0x17a45e680e10aee 0x192419a82d305a2 0x1f2401083750c9a 0x23b62bb8bd28bb3))))) (q (q (q (q (w 0x1ef401080670bb1 0x1f9c32588ee8bb3 0xb04184831b0c3e 0x17640108379076e) (w 0x32f42e9852291df 0x364412f88ef1caa 0x32cc1b845d38bb2 0x19843ca45d98642)) (q (w 0xd8c5a887d291df 0x1fa41a488ef0bb2 0xd262e982e10042 0x17a42b38345185d) (w 0xd943a882d301c2 0xb840108d9106a6 0x42070c5d30692 0x56c2914349919e))) (q (q (w 0x1c522e9c5431caa 0x23b42e045d98cc2 0x150c72a85d31726 0x1f24010864d0c92) (w 0x42330c7bd04be 0x2cbc51245df8bbe 0x8403386608fd3 0x233e33287908cc3)) (q (w 0x356248bc6650e21 0xd8419a49678cca 0x19963328c3e92e7 0x8415482af12cd) (w 0x764332819e9343 0x19840108379015e 0x28bc48b41d9835e 0xde405780fd03b2)))) (q (q (q (w 0x19840108375119e 0x245c3328b8e83b3 0x187c0eb81db122f 0xde405781af03b2) (w 0x19840108375119e 0x2684332826a83b3 0x25cc3de864d050a 0x9ae330802106f2)) (q (w 0xc2418d8e410c3d 0x440ec826b072e 0xde40578375119e 0x2f320ecc6610042) (w 0x19240ec887b11da 0x1f2407087bd0c9a 0x9ae330866883b3 0xde438d41d983b2))) (q (q (w 0x17a41a281fa8ccb 0x1924467834910f6 0xce433080e10f7a 0x7641a9836106ca) (w 0x19846c8826b0042 0x7661ba8c1e81c3 0x35ac2b884050089 0x18dc31d83970436)) (q (w 0x3840108d910bea 0x9ae68b860f0916 0x18e44b3821b072d 0x364407080210b0e) (w 0xd9c13d8966868b 0x17cc1a2864506ca 0x9ac68b8d910bea 0x8418d8b250c1e))))))) (q (q (q (q (q (q (w 0x44344877e84f7 0x259c2a58c5b068b 0x2bc08384b30636 0x132409a866906f2) (w 0xe5a1a4cd910042 0x18de1b28645137e 0x18dc1a483610e65 0x3846c88b170b0a)) (q (w 0x9ec26680210636 0xad40ca87e88693 0x841bc8375072e 0x2fbc178884f081e) (w 0x36e403d81f903b2 0x19c1db825f0eea 0x26bc2a1802106f2 0x231a31bc0e10b02))) (q (q (w 0x1d645fa86371412 0x2c5c2c08543135e 0x38413d84cd0692 0x2ba13dc0210636) (w 0xdd41bc88cf122e 0x9ec0eb81db035e 0x2de42ec43498042 0x19c1db88ef0fbe)) (q (w 0x6bc0ed81d70692 0x841ba837904f6 0x254c58e83aa83b7 0xe2213dc067199a) (w 0x1b403d87df08a6 0x1f4c15589ee8693 0x19c3b580e104f6 0x293c59a427b8042)))) (q (q (q (w 0x84033827b0752 0x2bea13dc0e104be 0x192c324860b050e 0x315a143c0210a82) (w 0x37d21c4c021071a 0x2c041358aa9035e 0xe242be896706ca 0xa1c2a083a50b0a)) (q (w 0x441ba88cf058e 0x3f46c880e1077a 0x76c30f8379015e 0x97c010827b0cd2) (w 0x254c2e5896684d7 0x9ac2a483ab0be6 0x150400882c7050e 0x3644070825f077a))) (q (q (w 0x9ec3348375119e 0x2af457d426b8042 0x180c2f48011058e 0x19244b385cb0bc2) (w 0x9ac070825f0c96 0x19a41ba88cf1b22 0x1614489427b8042 0x1834320864307ba)) (q (w 0x8418983610bea 0x192455e81d8850f 0xb1c070825f0c96 0x843348375119e) (w 0x2c341a2813483b3 0x17a400881d90b0a 0x2bc07e84b30bc2 0x76c30f866906f2))))) (q (q (q (q (w 0x3644143827b03ea 0x2be01080e104d6 0x354a0ecc8490021 0xa1c13d8319015e) (w 0x9ac07080211b22 0x1f4c1898cbc815f 0x2bc2c1806711fa 0x160453e802101c2)) (q (w 0x9ee05780e104d6 0xa1e0d78acf1b69 0x150c0108c590c19 0x67a13dc0af04f6) (w 0x16fc1c78349050e 0xde41db80fd0b82 0xd1630f87e70042 0x20ac13681fd0a75))) (q (q (w 0xa1415a85bb07a2 0x160c2c0899f0756 0x181c2438603068a 0x9ac057806704f6) (w 0x84326837903b6 0x4c4f640af81c2 0x76e543877681c3 0x4d2135cb0d0af9)) (q (w 0x2bc646427b8d62 0x2be63d80218042 0xd164698a5310fd 0x1ee21a4c02119a5) (w 0x30521b0c7bf0c32 0xddc6d14389940e 0x404105812a876f 0x82e10586e88257)))) (q (q (q (w 0xf7639e81cd001d 0x31ca2ddc0210d7d 0xba41738195081e 0xf6c4c9813e85d3) (w 0xf6e0fb8bf901de 0x67a2ecc3411169 0x195c07f84b90842 0x1866010865e8843)) (q (w 0x217230fc87d0021 0xde439146378042 0x282a324c6ed0372 0x842c8464b8a42) (w 0x193630c87728b23 0x42166c2cd0021 0x176c00845ed8bda 0x17762ee80108bb7))) (q (q (w 0x17ea290c5210021 0x20b400845fb8b92 0x148e2e485228cbf 0xb522e8c5d10021) (w 0x172423a42d58b92 0x13de01084f688eb 0x42330c0211cfd 0x17bc00845e98bd2)) (q (w 0x11a623480108bdf 0x11c2236c46d0021 0x172423b44718b92 0x11be237801088ef) (w 0x18d22d9c0210b65 0x8431846358042 0x19a601089c68c63 0xb62319c0210c65)))))) (q (q (q (q (q (w 0x172416942d98b92 0x17ae2f5801085a7 0x1b0a2dac0210b69 0x172449446bf8b92) (w 0x1cce4f680108d87 0x423b5c5c9156d 0x2344008477f949a 0x1f263fd80108f7b)) (q (w 0x28da04fc09f0021 0x250400847d38042 0x1f9e51980108fbf 0x2c62295c52b0021) (w 0x25b400847e98b92 0x20ae52780108ff7 0x2ae234ec69d0021 0x1724282482d8b92))) (q (q (w 0x21262e48aee8a0b 0x4242eca5d0021 0x172434740cb8196 0x21f60108b7a8d1f) (w 0x42359c6b30021 0x172459948cf958e 0x21ee43d801091a3 0x42476c0211301)) (q (w 0x2f3400848ef93ae 0x245e51180109227 0x42494c5c91891 0x2d9c008494198b6) (w 0x259e0108a6692a7 0x424b6cce30021 0x19e4008467d8cfa 0x25ce61080108cf3)))) (q (q (q (w 0x424c0c9e30021 0x424c9c02114b2 0x216400843bd877a 0x26864e9801090b3) (w 0x29fa4dfccc10021 0x9c00849c78042 0x274e57a8010804f 0x1fc24ebc0211511)) (q (w 0x349c00847f18042 0x1246010849093c7 0x424f6c5c91add 0x2d8c0084a0998e2) (w 0x28962e48d109447 0x1582517c5c91b31 0x4c00845618042 0x28ce52d80108027))) (q (q (w 0x4233bc6770021 0x284c0084a3794a6 0x29362e48ad09427 0x2c0a47ec5c911f9) (w 0x843434a4f8b92 0x197632e80108d0f 0x4242fc02110bd 0x159c0084a53989a)) (q (w 0x220e44180108acf 0x4245dc8bb0021 0x17246194a59999a 0x163e2c7801094b7) (w 0x27fa52ecbbb0021 0x840e049ff8042 0x56e0ad80108383 0x19aa273c02109cd))))) (q (q (q (q (w 0x840d9466b8b92 0x8421641b38b92 0x20be010882e885b 0x2b6224cc4990021) (w 0x17240194a678b92 0x29fe2e48cee8067 0x8f21b9c5c906e5 0x287c008423d8b92)) (q (w 0x241e4838010943f 0x42543ca8b0021 0x2d5400841fb83f6 0x27ce4f980109513) (w 0x42505ca0b0021 0x17242eb48e991d2 0x110e01084428baf 0x4217cc02105f1))) (q (q (w 0x17240cc4a8b965a 0xb3c00841998042 0x17c62f88010859f 0x422ccc0210b31) (w 0x1a4c0084a6194c2 0xd1e1a380108d27 0x4255bc0211835 0x153c0084ab995ba)) (q (w 0x100620080108a9f 0x4255dc5c915c1 0x2ad40084abd9712 0x29f653e8010956b) (w 0x42563ccbf0021 0x10540084acf994e 0x2b465c18010882b 0x4227dc4fb0021)))) (q (q (q (w 0x841c34ad99716 0x1f2e3e58010870f 0x2a256ec021172d 0x42010c0210b92) (w 0x118400840a9951e 0x1726371801088c3 0x42070c0e10021 0x35040084345868a)) (q (w 0x4632580108dc7 0x2ba325c81b0f21 0x72c0e4481b99f2 0x2a3e66280ae8393) (w 0x2a570c5a3015d 0x19a214fc29f0536 0x168c3c74aef887a 0x162c6044af58f0e))) (q (q (w 0x2ba581c6450c86 0x169460a4b199492 0x2cb622380ae963b 0x1f3a0a6c14d1549) (w 0x5c40c84aa59976 0x16743be4b3381a2 0x1a445f4b358ef6 0x2cde26e8660917f)) (q (w 0x2a0a0d8c1cb0361 0x2d360d8879913b6 0x2d3e38781b50e51 0x2ba5a8c0e7015d) (w 0x12cc59b4b55914e 0x1c0c272877696c7 0x4d42fe8b5096cf 0x1c6c1bc876e96a3)))))))) (q (q (q (q (q (q (w 0x2dee0da866496f3 0x2d9c38184b30cc2 0x2e0c4d5876e9707 0x2d9e5b387030966) (w 0xc6c5c1c395072d 0x6e40df86e50ede 0x2e2e01780989713 0x6241af8a510a26)) (q (w 0x2e24372876f0d8e 0x2d8c0dc81bf037a 0x62658d871b16ce 0x1a743bd8c390eed) (w 0x1df420684031252 0x2c5c0318d4b0132 0xbc1b387810672 0x150418d839714a2))) (q (q (w 0x1c6c0da870314a2 0x6bc18d839706f2 0x6e40e58b788133 0x2d8e6d580ae9253) (w 0x1dba494c9290dc9 0x2de25b3c1c716f6 0x1cda5bcc1bd039a 0x2dee64f870101ca)) (q (w 0x182c620863b0a0d 0x1f402c80bf07b2 0xc44d18b7b1822 0x5f438045079552) (w 0x2aa42838bed0222 0x2fc02c8c108a0f 0x13342834b7b835a 0xd9c5c444cd9552)))) (q (q (q (w 0x141e38d896f0ede 0x1c0c5bc86c7099a 0x13360d7892916ce 0x1cda283c1af0a0d) (w 0x1f404189a31a9e 0x4a449840a7814e 0x347c0d682b9192a 0x15cc053837906fe)) (q (w 0x32540a1412981e2 0x30441bf891f14d6 0x15cc094815f02f6 0x4ea094c37901e2) (w 0xdac6088a45042e 0x4a40ca860506d2 0x2952094c0a7017a 0x268c0bc817f123e))) (q (q (w 0x4a402c8c11035a 0x181c32140a7814e 0x5fc6088a550276 0x2dec02c89a302f2) (w 0x14ea053c0a7017e 0x87c03187fd1276 0x29140c6813d0422 0x347c69a80e51c32)) (q (w 0x20c60889a30e6e 0x29e053808b00fa 0x268c68f8d351489 0x141c053802b005e) (w 0x1c0a053c4cd035e 0x29e053812996ce 0x1b941bc81cb0edd 0x6e438d421f814e))))) (q (q (q (q (w 0x29e05386e5043e 0xde40538c0b0d8d 0x87c0e6876e843f 0x9fa053c0a70d8e) (w 0x1dba10fc3a9091a 0x4ec608896f072a 0x25bc3b742b9835e 0x5e42898b7b072b)) (q (w 0x31402c82b901de 0xae609481af017e 0x1cdc3b78bed12dd 0x6140bc80e5072e) (w 0x12360948059035e 0x2dc20781af1802 0x13361af8512816f 0x1dbc4b786051821))) (q (q (w 0x4ec58d8181099a 0x141e09481af028a 0x2956128837d06dd 0x64458d840b18ed) (w 0x38fa535c129035e 0x19b41d5877b081a 0xdfc0a184e307ae 0x57c6088777173a)) (q (w 0xdf43b6834114d6 0x1df43b7896f14aa 0x3bc40585730a26 0x2dc05e850701e2) (w 0x29c3c081af0572 0x20c39b42b98252 0x2643b7450780fa 0x2c4072850712de)))) (q (q (q (w 0x1cda058c1290572 0x295602480d7003a 0x2dc0588d210276 0x2c615c8129035e) (w 0x6bc06384cd1c3d 0x29404c40b78252 0x35c4b7876f016e 0x740588c110e6e)) (q (w 0x2de15c81af0276 0x16402481890319 0x6bc0a280b700fa 0xe5205bc2b90252) (w 0x123406341898a26 0x2c605b80b1035e 0x2c409480ef0311 0xae405b80e50a0e))) (q (q (w 0x34040ca40b18252 0xc4418b851314a2 0x4dc0988129035e 0x2fc2b98c94816f) (w 0xb9c12b4189817a 0x5740d68e1f1502 0x25bc09b813106fa 0x2c409480a7035e)) (q (w 0x9440c041318ede 0x2f405f81891636 0x4c44b7837f0a0e 0x4dc09481af0752) (w 0x353458b876f0162 0x18405b41318252 0x2c409481311612 0x5e45f68736816f)))))) (q (q (q (q (q (w 0x6bc608813d01ca 0x25bc0948059016e 0x4a40308b090ede 0x9441b741318162) (w 0xdf46078e1f02f3 0x304403e815f017a 0x29c0d7838312de 0x49c09880b70252)) (q (w 0x29540c542578162 0xc5c2898a51017a 0x49c09481af0622 0xae412b876e8573) (w 0x272212bc1310162 0x327c5ce85b30a12 0x1dcc3be896f0b3e 0x10f44058573148a))) (q (q (w 0x2f405f8285042e 0x4c405880a70f02 0x95c09e80f11656 0x4c609480b7035e) (w 0x394098850712dd 0x2dc0d78257027a 0xc6c3b740b78252 0x1df2058c0b1016e)) (q (w 0x22ac2e1877b1cf6 0x29a43bd40b784b2 0x104423884630d3a 0x9fc10f887101c6) (w 0x291418a82ef05c2 0x13746cb8777016e 0x21dc3b98e1f031a 0x268c08680e50eaa)))) (q (q (q (w 0x141c044807d0116 0x6bc04c876f12de 0xac09480a70f02 0x2ac0568069005e) (w 0x30a044c0b10146 0x29141d582510816 0x1d442ee82ef0bd6 0x264468860e8133)) (q (w 0x4343028059177a 0x4b409281131822 0x25bc4d181ad025e 0x6bc5288ab30ede) (w 0xbc01580310252 0x304204cc0890162 0x268c0d68125195e 0x2c40158129035e))) (q (q (w 0x1c6a044c0990112 0x22404c81af1712 0x2662bc81c08113 0x24a40448b790d8d) (w 0x3dc6f281e28113 0x2de1fe8754815b 0xb94321832d05a1 0x4be4ea80ae8253)) (q (w 0x3052098ca630269 0x1c120e0c37f1632 0x318210fc783038e 0x95e0fa8bf5053a) (w 0x142410480031739 0x2aa414e852305fe 0x10644698bf504ae 0x163448981f50ad2))))) (q (q (q (q (w 0x234a15ccb3b06d6 0xae659d82b91636 0x191217fc4b309ed 0x32cc2918be5142a) (w 0xae42c682570a86 0xe562c68bf48573 0xe5412882b91225 0xdfc58e42b98b1a)) (q (w 0xff61428bf0872b 0x31a246c43d13fd 0x19c2266c2ad00c2 0xac0a2450780ce) (w 0xc5c00545098e16 0x6d435145138622 0x1a760de800e8b67 0x2eb2351c7c31731))) (q (q (w 0x6fc35182b3181a 0x383401884cd09e2 0x15cc0d785071732 0x13bc0338b990756) (w 0x19ea351c50709e2 0x38342b98031099a 0x1a8c1d581af1732 0x19c28384ef09e2)) (q (w 0x1ed430c80a6899b 0x220a283c4cd111e 0x2bc4368b0d0a92 0x13bc27883ab0a0e) (w 0x141e266888f0f6a 0xdd4351cd9b015d 0x21323aacd0f13a6 0x343c3aa803319a2)))) (q (q (q (w 0x141e266872b0a0e 0x18623aac3d116d5 0x334437b48778b42 0xcc26681b91157) (w 0xddc60a80a70bfe 0x82a494c1971c1a 0x13324b7c6dd06f2 0x37e434449a386f2)) (q (w 0x168442649c98fa2 0x29c08089c9142b 0xcc4d180af1922 0x24a4648896f0bfa) (w 0x2d1409186889347 0x224648812b18da 0x268c494896f1c1e 0x268c1be8e0c8247))) (q (q (w 0xdfc59f41238246 0xf7c255412b8066 0x4aa1efc0bf1476 0x72437c80a70bfe) (w 0x13c42778e0d0416 0xde428341238246 0x72c091412b9252 0x3072091c12b0416)) (q (w 0x48c095c20b0396 0x48c1bc8dac8393 0x29fc30c41238392 0x141e40d8c148393) (w 0x6d4386492986fe 0x268e311887692df 0x6d43828711191a 0x53c375014e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,15772065906),(9,121510464962674),(10,515043509127709532471063355532),(12,1085486271412379846),(15,8006603065755599036448),(16,7919788142),(19,927828392308236318),(25,1007731),(29,1360489752121910333479434318603987711279972369),(30,14362820694),(31,475416732267682800230327599136),(34,15638102220),(41,1085485170289934488),(43,1085491769373212845),(45,936862535705043083),(51,16980517057),(55,927820691699654671),(68,442401),(76,4612194984014522212400),(77,510079659085119510680716787846),(78,927837191354318991),(79,9335020892325443477618),(83,76473413397061173592203295),(84,1049456924771377266),(86,972891329569947671),(87,8188248174),(88,689130466707947553),(89,684626314170916880),(91,3624255518),(93,113812943544462),(96,4219216619733198971018831429992583),(101,7969961827575354515570),(102,4243161012903637934105),(103,534854176828936409132123234440),(104,8117414157133615882380),(112,1139540462526906482),(115,14563532854),(122,70729761370772379223457818),(125,1012654900665982928595003260938),(129,117570471175457090184601610),(130,66498926925102680015872140),(133,118477903405421912725274630),(145,1139532211961094177),(148,1139544860908740754),(149,105563586494497),(151,12483215470),(152,963800558974787598),(154,1753174),(160,56826413324833400894414988),(165,837756402578743323),(166,4501415417289308979229),(167,132505044336841),(169,8855432564711244300430),(172,122407096840672632358789126),(173,127556302315634),(178,8855279415932480438384),(179,72543186845076880935141488),(181,544750443661998666759114227858),(182,116010960453811),(185,47834259185689),(186,13289005225),(187,292766964819157017),(188,9298023808194401697969),(192,66498631664601462463430801),(193,1135035762783256687),(195,72541379032613764014137376),(196,35228436569034580907816840072040382600),(204,7718420567),(205,6862837339606965542934),(206,17594266632206),(207,17594266599438),(208,17044175241230),(210,117657945956491),(216,83568991150113),(217,67077927714903),(221,4538191809096831983633),(224,1053955573173665910),(225,1044953873692033176),(226,105563586428961),(228,128650578870327),(236,139102315233394),(237,837699219652599830),(238,977345996164579350),(240,9298244486225611669684),(241,117658348617751),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,1139509673315336306),(255,1139543211372970062),(257,78617229123606),(260,95668787273862),(261,105563317084184),(262,197919140020263),(266,39216688520812842345942549993809485964),(271,864793393505976353),(273,15052993573043837698114),(276,1080969475833340078),(278,48383880863775),(279,128657222721642),(284,1135009371282956318),(286,134704335569011),(289,837765199746654346),(290,1053937981860438154),(291,1085481322133446801),(292,72542633375179229123436558),(295,1080977170468036632),(299,132506990690477),(302,4353724365611158724633),(308,644075225155715142),(309,1139528916916437173),(311,67078129041473),(312,127558516859049),(314,8892389103253648261258),(316,105561304514670),(317,963800558974787610),(319,66800678634040638034854036),(323,72844901921771755282825249),(324,1139543212782420168),(325,294653608033182348305372545055),(327,4612194984014454841361),(328,123616834470152191827386402),(329,851243555451494426),(330,4612194960923368480800),(335,810745251450986635),(348,16980517037),(350,4868288383929768548184116817625118),(351,3357663238224448053270),(353,1139538262765396152),(354,58337054090517623562469515),(357,15705235579),(358,99517816004722),(359,1017931725836279922),(360,102266662445202),(361,102266662445171),(362,98968060182643),(363,481935193277063182),(364,102266595065971),(365,9335133493865228107976),(366,968390482010374286),(370,139102986346675),(372,544756790485752738703819907216),(378,68727396507755),(379,309520978722078791772930310175),(380,67078129016879),(383,14563278880),(401,7600900817820719300686),(408,66498004470788910746787873),(409,72544182757539843632652302),(410,1139542662825083061),(417,4612199478816714219551),(418,1085486271412109426),(419,1139527816330846322),(420,67078128787503),(421,851247403742085146),(432,1135035762783248462),(438,58034933307062961994530849),(441,7933032288086968590451),(450,9298239979324428468256),(451,71333006696401531641987104),(452,132505111175214),(453,7859263322892843270280),(457,792727004046802990),(458,10671218795),(464,8670987639222433071242),(465,35667481052667617013391385),(471,1468216364308684806),(472,15571107879),(475,96217468248095),(478,16980467826),(485,113813212414094),(489,128107534688406),(493,534853270134576201759936684176),(494,7084207329024163233825),(495,4361238062473167932601977978077324),(496,128102769434758),(500,623994323983012571395333406780),(505,128656887890123),(509,15168299209),(510,97311141593120),(511,914299450007707730),(512,121510464979058),(521,62266763741812899168116753),(522,7969961827575287365746),(525,36876333089811752148008986),(528,4095569040963958726681),(529,118761685459079),(530,495439944778072078),(531,495439944778039310),(532,8855301925679783215136),(533,8855279414832968810608),(534,37782990556528776617132063),(544,1085486271613731000),(545,4169459615996299452433),(547,132499137585207),(558,131955422773392),(559,117112015798416),(560,8670933598224585375858),(563,211686776753045521),(564,118211795902578),(566,117112149532786),(567,118211661160562),(568,117661972979827),(570,116562393710707),(571,117661905338483),(573,1058460275534192779),(582,114904803835929),(584,4353927047388082724889),(586,869298093518168209),(588,76171219020313043743678578),(589,1085485721589457035),(590,1053947876525170721),(591,1135039611745673331),(592,531472590289027094),(607,247614909629780805311978291224),(614,1139543211708235809),(616,4538308913684407386126),(617,128655746359329),(618,15704481825),(619,833234654902837280),(620,549489738181591066),(621,549489187821797402),(623,869298093987987609),(627,68727396458543),(635,5906235424),(636,4353949565386219896854),(637,972895731307724914),(638,517963990832963654),(639,67078129066063),(640,32437673631766),(641,62871780089971773629202519),(642,138552492499059),(643,1080977171944521846),(644,534848433988481306033139097735),(645,391856601444900889),(646,355810211233259542),(647,1139543211440201929),(648,118761685909711),(649,869296444452053131),(650,7564079388915934544008),(651,62128312754193),(652,360331405596942367),(654,23757406307),(655,4888642608866848053558562954346641),(656,15772442738),(657,15705333875),(658,62128581632032),(661,124259244089458),(668,50583440990240),(672,14497095849),(678,15705055355),(679,9335047914476117885042),(681,132505379643537),(685,1053909390396850243),(686,711631968949428294),(687,486447588594638895),(688,50582836740113),(691,139103389237362),(692,139104395919438),(697,132505379938449),(702,139102717935797),(708,50033282474013),(711,1139543208822644850),(712,68727396524142),(713,76171182140358783877128334),(715,72845455256526777952116878),(716,623994323983012566448739254320),(724,14462751817976563482670),(726,37783433377478933802876977),(727,535990485312413728),(728,1058470170803470504),(729,5756041752418271371295),(730,508967238012370992),(733,67077591982135),(739,517964540790104138),(740,968386083493986418),(741,1139544861915488429),(742,517946946456272922),(743,36876591447815424607707186),(744,134705409843314),(745,9298244509315624247470),(746,1135035757279961163),(747,102262836715574),(748,4612203968122623287322),(749,134155586650226),(750,134154512908402),(751,124258908258418),(753,3357699267022003896351),(754,139104060121269),(755,139104664256712),(756,16980549746),(757,16443416690),(758,16443154546),(759,139104664330354),(760,626464158805286995980201558130),(764,15704932475),(765,1135041810500321395),(770,8117283551094550700171),(778,355825057190502431),(780,67077927714871),(783,129758144053362),(784,292764214429425678),(790,995414829023428760),(791,563017031416119388),(792,563017031416119356),(793,563017031415988284),(794,563017030879117372),(795,64878904459323),(798,7932933201199121899654),(803,37783101309053013278023727),(804,927847636311588897),(805,8855301948774091194429),(806,927808601166037070),(807,105563317551137),(810,72845750386416459283898513),(812,1080966172666748955),(813,936862535235526815),(814,963869287847886962),(815,842271545871089778),(816,6174736416),(817,927847086824210465),(818,12952453150),(819,549504033309073455),(820,6174670880),(821,9335137993614417010803),(822,563012083009683516),(823,14315123789751604543522),(824,105563720744993),(825,4612194984015327404061),(826,1139544860908855453),(827,1139539909952118898),(828,1139514072167063666),(829,1139543208419901470),(830,139102717935730),(831,70126073332302553708904503),(832,711649014735487006),(833,14496899225),(834,3219811),(835,63229301317719),(836,517963990832963606),(837,14942313105852063088706),(838,15052993570294320398402),(839,118211393167475),(841,9335070435773527834738),(842,262473514573395310948597170186),(843,1139543212648136782),(844,596734554919356978718689050764),(845,896308694488260742),(846,5387097863744825597983),(847,76473561187221736399716550),(848,1080944184179867760),(849,837756400029253662),(850,1053922586415644778),(851,109407245885465),(852,127556637892777),(854,1044940677941755993),(855,58035302214913487538683952),(856,391843406298734618),(857,134156191023218),(858,1058459725644046478),(859,355801964828868625),(860,1302574),(861,508942495175229478),(863,1062974317032202355),(865,1135034663943438451),(866,1139544861982916817),(871,132505648242841),(875,129205905178738),(877,5313067643035485200406),(880,684627416971264024),(881,118759403757682),(887,62569475050789542951002254),(892,7933054828629254725777),(895,43432789884945),(896,65289410557456870878118033),(901,869296444452053127),(905,4462655047742924050855373231497355),(907,68725584363552),(908,544759207414955676838015410315),(918,1017931727514493102),(920,1085496717980852429),(921,139104060407922),(923,80273610948662),(924,13288988841),(925,837749804301860922),(926,864771402066083904),(927,927821796849270862),(928,118210990121095),(929,128655343706179),(931,80273610948698),(932,396364600662482975),(934,47833453879321),(935,535987736466440234),(936,103916332540050),(937,1135006073687965820),(938,14564270246),(939,1531950),(940,1085495068377948360),(942,837755294745616406),(943,9002880406064584867988),(944,247715573772001294),(945,1067469673812541582),(946,132505581248717),(947,972895730904719498),(948,139101979770994),(949,972895731240714355),(954,132506923425997),(956,842216563175317526),(959,132505648406642),(964,963872585039945786),(969,9335151504415446753448),(973,1139539913509404845),(977,1080947480969535511),(984,71636972158769917806723212),(986,128653464657950),(990,1139534964968824946),(992,968390482009923719),(993,132504641470609),(996,129208187142258),(997,132505580994674),(1001,64878367432783),(1004,139101912604825),(1007,124259646742642),(1009,9297717522731165474841),(1011,124259109585010),(1012,1135039612081340531),(1013,62127709175878),(1014,481935193209561105),(1015,83015208484878),(1016,292764765259038737),(1017,409860003831472150),(1018,6420237140058287759494),(1019,1085491769373212872),(1020,932357836364963985),(1021,129207046316146),(1022,119311441690777),(1023,118211795427475),(1024,139104395919573),(1025,972895730972352647),(1026,294663884419202946561789394975),(1027,977397681265098894),(1028,14564352151),(1029,116562259992721),(1030,39216931939441972540383522010923368584),(1031,954876934080757899),(1032,5903674262249538740366),(1033,968386083359547545),(1034,783718151765753870),(1035,131951865233501),(1036,3357699270320807403551),(1037,1080977168454828079),(1038,517964540790063178),(1039,139104395919529),(1040,15704998011),(1041,16175087782),(1042,409860003831472142),(1043,409863304178294798),(1044,66497856761726133561598091),(1045,1085496717309493362),(1046,118761685852275),(1047,1134990674820202528),(1048,7121294485151041167390),(1049,98968060395688),(1050,1099003118145429714),(1051,118211527385238),(1052,7084252321032857444366),(1053,68725584248858),(1054,102266997989522),(1055,139104596893867),(1056,76171182131347189663367340),(1057,1139543212648366288),(1058,118211392749710),(1059,127557778735257),(1060,118211527385203),(1061,851266649557827642),(1062,12952387614),(1063,15570804917),(1064,8634008583232654786698),(1065,6973580914923319853086),(1066,9335137998013873062076),(1067,1062978719844016334),(1068,1085496716705513586),(1069,16912957563),(1070,124259378307186),(1071,292764215570325529),(1072,8892389113699075989684),(1073,1134987379708313724),(1074,118211460325578),(1075,83568923762711),(1076,65289853522526062886723734),(1077,117660630048832),(1078,117658348347422),(1079,138552827412599),(1080,134154848501913),(1081,1080977170870689822),(1082,1080977173152391232),(1083,549502384041549871),(1084,7084265876919165763648),(1085,139103388975218),(1086,50583642505248),(1087,132503232151720),(1088,138554102481008),(1089,139103791939698),(1090,1058470171138973835),(1091,1139543210634641553),(1092,623994322433396017005882245150),(1093,8891893644063322628128),(1094,62871780463815627174445190),(1095,1080992564033478686),(1096,1053955573106466846),(1097,1135009371148263485),(1098,535964093543481376),(1099,9298212941231439749181),(1100,927847083804196911),(1101,927847088032440384),(1102,927843788423544859),(1103,8670987641972487217325),(1104,68727396483163),(1105,132505111175335),(1106,138551351009344),(1107,131957100232815),(1108,8855365002463113904160),(1109,8855121769602073616408),(1110,6862999541770848927915),(1111,131955691233424),(1112,114363102011527),(1113,7489927593560938135594),(1114,517946946456313882),(1115,6494024117452704669832),(1116,7084382987553988771984),(1117,9335137989767737180274),(1118,65289669010057027776749704),(1119,113812741693455),(1120,4353949547791886106646),(1121,4058765613814977445902),(1122,127557778923686),(1123,129206643695786),(1124,455612715245090992391564951686),(1125,114363102060679),(1126,8892398120896384319656),(1127,124257364779122),(1128,134705007009907),(1129,16174940333),(1130,8670987630424460845202),(1131,132505379938511),(1132,129207784136843),(1133,626464157735231702525732356240),(1134,66496823744058005491163275),(1135,837756402512576655),(1136,3357663238224448061471),(1137,1053929179525505054),(1138,517946396499173414),(1139,1139544862318485724),(1140,9335070435771178877042),(1141,36876591447815424003498039),(1142,63229301448791),(1143,8671014667418609451122),(1144,4353949547791953354774),(1145,139104060407989),(1146,8744306190573187645514),(1147,4501487489728901693519),(1148,66498004475292510776819745),(1149,9335137998015013961908),(1150,132504104542323),(1151,1139544860908855483),(1152,139102516641949),(1153,1080959577744744497),(1154,1080943079768596527),(1155,139102986281074),(1156,563012083009585200),(1157,118211393175694),(1158,9335151504413634830508),(1159,968390482010407111),(1160,7084252354570109820987),(1161,139104060145778),(1162,8117409665079062012051),(1163,1017931727581429874),(1164,15571026037),(1165,118211594494102),(1166,114363102126215),(1167,139102785249468),(1168,475414917624327065700476911647),(1169,58034047439963423525568543),(1170,64986551913254707258335368),(1171,121510196510920),(1172,1080977170937888886),(1173,537328847096122237376208683148),(1174,8744779075131332714570),(1175,64987289796530653948436616),(1176,118759605280937),(1177,68724845707293),(1178,4501523518525920698442),(1179,5903674262249538699403),(1180,1044959372726902990),(1181,977398780709625990),(1182,7637843847213575487627),(1183,968386083359498375),(1184,139103791677554),(1185,116009685147786),(1186,16376332457),(1187,7084261376612771299342),(1188,131953878589552),(1189,2914833287466285522969),(1190,15704481846),(1191,47830836396057),(1192,4612235493320014839834),(1193,1017928976990093426),(1194,14027399334),(1195,1058460275534569670),(1196,139104597278893),(1197,138552290287694),(1198,1135039612953796816),(1199,73752592532275843088703636),(1200,128656685785142),(1201,62265288029301453409869856),(1202,563012083009732682),(1203,64878367170607),(1204,8855364983772758269967),(1205,16174940336),(1206,139102986403954),(1207,85767947034655),(1208,481939042305957930),(1209,8707921650969801506930),(1210,355801964828901393),(1211,1085418092093734944),(1212,118211594543254),(1213,531473140380385302),(1214,1022375945392742442),(1215,900821639964467334),(1216,1017931175476478066),(1217,1139539913509298381),(1218,936862535235395729),(1219,62129655578703),(1220,563017029738184778),(1221,562985691509030944),(1222,914291202797592593),(1223,71335294236808805858263178),(1224,1085495067438227601),(1225,53801811172330366824841242),(1226,698125018559299658),(1227,68725584314442),(1228,119305400967200),(1229,64987511238522682488291475),(1230,1058459725174530187),(1231,9298244508215508598956),(1232,129206173646962),(1233,517976083514449967),(1234,55616491349509745386070151),(1235,626468692387795519981942587530),(1236,95668787273871),(1237,50583440990237),(1238,1067415239395909679),(1239,16175169744),(1240,119311374639250),(1241,131955220496465),(1242,127557040611481),(1243,4612235493320014839850),(1244,869298643206906003),(1245,562999985160208413),(1246,118761685926023),(1247,129204361699442),(1248,132506319126575),(1249,1085497266461343889),(1250,8892199937224012447774),(1251,63229099958319),(1253,508966136822898735),(1254,414381199000559647),(1255,837734409259458591),(1256,549489738181656650),(1257,1080950779638833182),(1258,1523835),(1259,33248854650187263668125727),(1260,1080950779503976473),(1261,1080977173152145472),(1262,15168372905),(1263,1139543212648243404),(1264,124258706907271),(1265,1080988716816547951),(1266,16376537304),(1267,132505648406739),(1268,1080966170586767418),(1269,16913350779),(1270,810742502201942131),(1271,132506923172013),(1272,1062978719843991756),(1273,1058464673245331570),(1274,70729872118832601561677962),(1275,977397131509285006),(1276,534855084408654759800486330503),(1277,968387729405624455),(1278,105563585986593),(1279,47834124779545),(1280,64383048328715367900954771),(1281,114912455286918),(1282,58829174300726),(1283,132505111224489),(1284,129206173671538),(1285,129207784349810),(1286,1139543212648046761),(1287,391843957598208031),(1288,4612167953620597694493),(1289,972895727683526770),(1290,106110456291358),(1291,7932964730244871307328),(1292,391843957598109727),(1293,138549069062174),(1294,118761685926095),(1295,124259109847154),(1296,1135009370343432208),(1297,1139528917520367730),(1298,118207097659507),(1299,1135009371148738588),(1300,17594266632214),(1301,563012083009781839),(1302,549489738181656602),(1303,837756400364838942),(1304,1058459725644292241),(1305,73748681268522382959009821),(1306,563014832191529019),(1307,132505648144498),(1308,118760611709065),(1310,1017931727178678440),(1311,11879637135),(1312,1053956675907190982),(1313,9298244509318241714380),(1314,98967590600758),(1315,9335151511563212128460),(1316,128656685785135),(1317,53199119357155448965939336),(1318,8892393617848190492787),(1319,1135039611745755251),(1321,8338892208196751261810),(1323,128655343706227),(1324,118760209293426),(1325,1135041810433212531),(1326,129208186880114),(1327,118761685508231),(1328,1058470170803372146),(1329,391843406298734606),(1330,70427603630808318149271692),(1331,119311172780147),(1332,4612167954171159003215),(1334,3947959048583220944927),(1335,15168037033),(1336,1139544860908806301),(1337,9298240006267967611082),(1338,869296444452093982),(1339,70125667080590717694394423),(1340,927828394320977935),(1341,9335137998015013961932),(1342,129207180558450),(1343,15704481907),(1344,537329149327595157081480634511),(1345,481935193277063238),(1346,1139543212648235177),(1347,139098623991922),(1348,1139529465061539954),(1349,139102717812850),(1350,864793393238073377),(1351,1080992567254794358),(1352,486447590205251631),(1353,1139543212648267957),(1354,64877025058838),(1355,544757697290793403921059741836),(1356,118211594018951),(1357,9335137998015014084814),(1358,132506923147409),(1359,121510196502728),(1360,309520676490623888115099762719),(1361,8707921672962383143112),(1362,131957099716698),(1363,972895731106177177),(1364,139103053611165),(1365,8375371313497579864114),(1366,132506319511759),(1367,70427898814747242860322966),(1368,1139544860908757149),(1370,9003060564895032565874),(1371,68725584298016),(1372,1058464123422064754),(1373,1135039612081209459),(1374,129203019341938),(1375,68725382758432),(1376,15168364745),(1377,118761685852310),(1378,9335137985368885264541),(1379,68614547118448677620015218),(1380,127557778874534),(1381,869298643206905995),(1382,96217871876129),(1383,559613884382768675350587162738),(1384,139102986633330),(1385,7600896253739697168406),(1386,127558516875438),(1387,4612203982416274448413),(1388,968391028141899890),(1389,129203220398110),(1390,2535603291075452371180973009010735),(1391,62128313196576),(1392,67078129016911),(1393,7969961829223145652376),(1394,118761685434503),(1395,96215455678574),(1396,544755278406032920444406988938),(1397,1058459725174284427),(1398,117655663566870),(1399,14026506272),(1400,4243192539750297198647),(1401,7121289988699447361689),(1402,1053955574985515066),(1403,4169256924873861890073),(1404,508963937866612783),(1405,127558516850856),(1406,1139544862318362829),(1407,14430052502),(1408,1139539913106628796),(1409,9335137989766931775669),(1410,127558517194926),(1411,1085496718383489169),(1413,1080992565912526906),(1414,14564384972),(1415,119302380855327),(1416,409845160357371918),(1417,118211594150041),(1418,1044959372928270542),(1419,14564294809),(1420,1053955570690605103),(1421,14832836817),(1422,11677851755),(1423,127558517186767),(1424,508942495779250208),(1425,995362593965752394),(1426,127557845917849),(1427,128655410675742),(1428,4243043903368260165654),(1429,7969808679346279465096),(1430,1085434587788042295),(1431,86871888756769),(1432,50029859676174),(1433,544750443661998666759114162314),(1434,131957099716662),(1435,14831779872),(1436,972895730904678534),(1438,1139539913106366621),(1440,8375339773454902059063),(1441,1053956125748215946),(1442,864774697379110967),(1443,4612194960923368357905),(1444,71334740861516985543000203),(1445,968388282986668167),(1446,594273485620927015631884697633),(1447,1053929184693141537),(1448,977398775071793206),(1449,102258205515803),(1450,1080992565107310710),(1451,972895730300936330),(1452,1139543212647899305),(1453,932325396946477102),(1454,36876296263881447094837295),(1455,941365585442832528),(1456,76171182131344440615600298),(1457,102262501130294),(1458,98416425255046),(1460,972895730972352710),(1462,968361341193633882),(1463,124258102919302),(1464,968361341193633816),(1465,124259244040358),(1466,1017931727178678406),(1467,16174915760),(1470,1134993977985957921),(1471,1053955575388168256),(1472,15167774855),(1473,869298094524858422),(1474,581900130410785320858819879050),(1475,119310904795302),(1477,62871263855899622390243468),(1478,129207784546474),(1480,30238650351641),(1481,76171219020332286338302129),(1482,864759853837975584),(1484,105563720646689),(1485,1085496717980688557),(1486,114912791191690),(1487,14362271834),(1488,932325396946477086),(1489,134154445988024),(1490,7600923336362504347663),(1492,837768498281513018),(1493,810742502202261534),(1494,864790096045736000),(1495,1085496716705767622),(1496,139102986633397),(1497,128656685785178),(1498,927847087025807424),(1499,563008783400951834),(1502,121510397894802),(1503,9335110968169503088797),(1504,1139539913509036205),(1505,950310105017442335),(1506,7084261376616865423448),(1507,16912711773),(1508,102265051127866),(1509,1139543212648366256),(1511,435806883542358030672054009992),(1512,132506990690478),(1514,8855491084563197567006),(1515,7969961829221736317074),(1516,130307765969102),(1517,8670942610374394241158),(1518,1085496716369961130),(1520,562982392370028573),(1521,35738154893344),(1522,9335137998015416565948),(1523,132506319397033),(1524,783676366901207057),(1525,65288156192370657376477319),(1526,5903674260600472608903),(1528,35737886392352),(1530,16175169712),(1531,139104060137653),(1532,65288783476248604570755208),(1533,62265509529859517418168362),(1534,4501415426636164587551),(1535,86869405491230),(1536,7527100332376132321416),(1537,1139544862318485692),(1538,131955220422710),(1539,927828388281180175),(1545,119311374590104),(1546,1425454),(1547,4612235521359776063548),(1548,4501523517975896342554),(1551,8707921672960638042284),(1553,36876480659258542838472735),(1554,932341339932188702),(1555,9298240006267967209642),(1556,9298244509318241714317),(1557,128103306305670),(1558,102264246067216),(1559,124806650757288),(1560,98967590600871),(1562,138548666654744),(1563,76171182126824894981734459),(1564,563012083009675324),(1565,896275155826376783),(1566,995413729243398294),(1567,8855148803294063091727),(1568,14027399352),(1569,8855148803289835233310),(1570,86869069873182),(1571,86869808209950),(1573,4612217506962810355762),(1575,810742502202212376),(1576,1053941280395296874),(1577,98967590625448),(1578,927840490828922958),(1582,1080950779504238625),(1583,1085496716772851885),(1584,132506319175848),(1585,127558516801583),(1586,132504641462417),(1587,517963990765346838),(1589,4501487489178541875226),(1590,517946396499173398),(1591,1053944571010342955),(1593,544755279439118145865691332752),(1594,71032730763038616022532234),(1595,972892432168845461),(1596,810742502202146832),(1598,1085495067438088337),(1599,4058639521273291726862),(1601,83015275634702),(1603,833265447470293131),(1604,1062978718636040331),(1605,132505111232681),(1606,1581102),(1607,806192165813674015),(1608,14362001441),(1610,8855301948225745174700),(1611,606663465000429943683500408971),(1612,4868293345967603203088656224075916),(1613,927843239607869518),(1614,211686776753012753),(1616,8744693534779314937998),(1617,968387730009669777),(1618,644064778452729887),(1620,15053106169082238533698),(1621,8633940996796946661425),(1622,914281307998478367),(1624,833228057832972320),(1625,16174784685),(1626,968387732895309958),(1627,132505648365737),(1630,16376537272),(1633,562985691509096480),(1634,131957100494959),(1635,1139539912234213546),(1636,1085496716705767594),(1639,15637282870),(1640,67078129066031),(1642,1098999819476074648),(1643,132505111175313),(1644,132505044066449),(1645,1139543212647907497),(1647,35738154827808),(1648,1080912294382583840),(1651,138544371122208),(1652,8892168412026620747834),(1653,684615868742893592),(1654,139102717911193),(1656,1085466478256726161),(1658,8854941606369753817102),(1660,131955220668463),(1661,716158662482206859),(1663,138548129538064),(1664,4482848325663525781442146834940040),(1666,1080949679992332315),(1669,15571025977),(1670,58034268904477848517402656),(1671,129203220439070),(1674,510089330454377565565942497311),(1675,16175005880),(1676,117653784223767),(1677,35737886392351),(1678,4095469949128779497487),(1679,76472675437228434505547921),(1680,4239479217460481894408915371786376),(1682,102265185853575),(1684,72845418363038630533013646),(1688,66498483964537087903039633),(1689,55617266144289887205113992),(1692,508942496047685664),(1697,131957099815024),(1698,138554572234864),(1700,977373488317800582),(1703,66496823744058005826723980),(1704,810742502202245148),(1706,16375947417),(1707,66498779238544706291048588),(1708,1080962878159519856),(1709,1080949679992610849),(1711,70728027219221609805037674),(1712,138554169442397),(1715,139104395854029),(1717,98967926169768),(1721,837755296490463263),(1727,995413729444724886),(1729,1053944577990287390),(1733,98967590600794),(1734,138554170097787),(1735,563012083009314833),(1737,8855491099955487432747),(1738,1135035759562022942),(1739,121509860958346),(1741,102265185591326),(1743,1080969473886650401),(1750,86871888822305),(1751,711652309981650974),(1753,869293696008462448),(1754,86871620321313),(1759,465519862336850895076083253388),(1760,869295894763380881),(1762,869298643206905946),(1763,7600409871577010921494),(1766,76473450479738993033724076),(1767,563012081935835168),(1768,66800715464475091397607563),(1769,65289927079803932852248712),(1770,1135009369000501275),(1771,8892384604052268900528),(1772,8892384604052201676945),(1774,9298212957725321977899),(1778,118761685901462),(1779,977399330868158606),(1781,7084234334675854352448),(1783,8855504605810728960144),(1784,58337459990950886725853323),(1785,1080977170870444062),(1787,1139543211373068488),(1788,1080981568514555993),(1789,105563317993505),(1790,355810761995796494),(1791,78617229123610),(1792,8633724803119682150415),(1793,1134986278518628433),(1795,4243142982560129671199),(1797,9298240006262598221958),(1798,105563720712225),(1799,864793393237540897),(1801,1058460275534078091),(1802,475421871420022898149662179361),(1803,837749804301860987),(1804,55616380669045303061651592),(1805,626446022704158281875865084041),(1807,56825306493165181198278796),(1808,644064778855604255),(1810,927847086958428193),(1811,7084261373319203307553),(1812,864793393640726561),(1813,62871558931738411075223692),(1815,1085484072322023622),(1816,36557907971070132391120708948521549968),(1819,1085496716705276043),(1820,5756041752418271633441),(1821,8855274888140710928435),(1824,4243016880121228550169),(1826,76169189473097531070529568),(1827,7637672709877644050571),(1829,8375758671996754477194),(1832,8744815161659289624774),(1833,1085491769574605006),(1834,1135039612953837742),(1836,1017931727178555526),(1837,8634008583782410600586),(1838,131952066560058),(1839,4243142982560129671193),(1842,3947959048583220944910),(1843,118761685377159),(1845,1053947876525031457),(1846,105563720204321),(1847,54408008319256844086534166),(1848,927847086018904097),(1849,105562780680225),(1850,1053921484755968033),(1851,247715573772009497),(1854,1053947876122378273),(1858,16913244361),(1860,8892195436922919960721),(1863,128656686456943),(1866,1085495615381930074),(1867,70728027169676516144496746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13da382ccd11829 0x2c3409a49c9887a 0xcc07380af0bfa 0x29460198b509477) (w 0x28ec21f8d670ef9 0x148c3964a55887a 0x219451d83a907d6 0x294421e8a550ee6)) (q (w 0x22425984f70f02 0x295604484b3157e 0x3384535c2a716ed 0x2afe1bd8a549567) (w 0x379c3b98ab300dd 0x29441d4808900d2 0x29542598a3b0e36 0x1db438d8089104a))) (q (q (w 0x29541bf8777157e 0x28ee23e847080df 0x1e42528c2e105a5 0xc545d44a558b3e) (w 0x2afe2cf877c9567 0x1c42584ce390e79 0x4ea59dc7910b12 0xbac43f402d805a)) (q (w 0xa8414e8d1713ca 0x2cfe5a28c6c8543 0x1bd25a8c59d015d 0x127a5b3c6f70b3a) (w 0x1e923fbc7f71ca6 0x22d2488c8931222 0x2047134b6b82ae 0x274c0574b799732)))) (q (q (q (w 0x126c4078e2e93a7 0x20440584348937 0xdcc4aa8414886b 0x11c028818c86e7) (w 0x2dee101843a901f 0x2e2660a8b1d1c01 0x337a46ec1d511b9 0x36340574b8f9206)) (q (w 0x24444498782972f 0xea423f8ae89127 0x2e9e67f86689223 0x7401280031cb5) (w 0x2eee57788ca9773 0x9401186d71771 0x11cc1d48477023e 0x216c0574bb981b6))) (q (q (w 0x2f6c2908b6e979b 0x2ee425484a5022a 0x2f6e2718bba97a7 0x2f4c08d80230dad) (w 0x2f4e5dc84a901b6 0x1c725efc14b1451 0x1c7c38d86dd1652 0xddc0ef8ae917be)) (q (w 0x36d407b837b02e2 0x5c606d811b0006 0x1b62574ca1b1775 0x2ba436d8bdb193a) (w 0x22bc4738171182a 0x3dc08d8db51006 0x120c1d480db047a 0x12a45e9876b08fe))))) (q (q (q (q (w 0x2e9a0b8cbb9094a 0x30544468c9d087a 0x75c0c646db86f6 0x26743f9873a9007) (w 0x1b6e36d819b182a 0x1b6c3a383f116f5 0xfc457784328db7 0x10ce36d8a1b0d02)) (q (w 0x10ec02480411005 0x1a7434046db87e2 0x2e6459786db0d3b 0x1a40cf8c248db7) (w 0x239c4578439111a 0x5c408a86db0866 0x120c06d823d01ee 0x12a45e9876b08fe))) (q (q (w 0x15d20b8cbb9094a 0x45459c43ff87fe 0x1c12219cbb9094a 0x1e043ca85ff06f6) (w 0x3dc3f98bdb0fca 0x2cfc3c545758066 0x168460a837b06ee 0x1ddc3e885ff015e)) (q (w 0xcc07b8ae90aea 0x5c45a5845317a6 0x2ee406d84330236 0x2dcc2b1863e8aeb) (w 0x46c00e843b0aea 0x11fc06d823d0866 0x12942548bd30ed6 0x2f3a2bac9431772)))) (q (q (q (w 0x172c321838f06ce 0x46c7068017003a 0x19d47134017835e 0x5c08a86810b66) (w 0x1c740dc86e6802f 0x1cac50a88a0871f 0x38342ff8b6b0e5e 0x1c9c0dc86f08b67)) (q (w 0x16cc19c816a8b97 0x172c6d681af0642 0xd444ca818e8b67 0x36b42e585b3071e) (w 0x38340d784830066 0x114c00e843b07ca 0x5c219811b1696 0x36c11e847f02e2))) (q (q (w 0x12a43b585750112 0x118c5dc8bd3094a 0x2ee4254817115d6 0x1d9c4aa82dc802f) (w 0x12a42528b691286 0x2c7c2e8860a82e3 0xd4623482dd07b2 0x205429d853f0b69)) (q (w 0x1a46128c151886 0x202c447872b06a2 0x5c06d846911ae 0x12a42528b69087a) (w 0x223c57343519772 0x8c5ba8aad0596 0xd442918bff16e6 0x2ab21a8c0171772)))))) (q (q (q (q (q (w 0x1fcc55244338a46 0x8c1bd8b748aeb 0x2f7c1bb86708b67 0x14446e8b750b66) (w 0x10cc45780810876 0x2d5c011811b1482 0x148c06d835101ee 0x11fc24183a9002e)) (q (w 0x2ee425284a90ed6 0x6bc40786708867 0x148c2198b728b67 0x184200bc0171772) (w 0x10ce29782090422 0x1744219820306e5 0xc5b4837b16ea 0x12942548351002e))) (q (q (w 0x220a101c0f71772 0x102c1d584f307b2 0x2da21ecc46916d2 0xa64567443395de) (w 0x2964307800b0ba2 0x1e742a0831b1be2 0x2f1c3ea8cff168e 0x1f445b48ad11016)) (q (w 0x10cc234849b0f16 0x36c001811b07b2 0x129425480170406 0x2b443ca45b59772) (w 0x10cc2da87f309c6 0xd4400b820307b2 0x3dc5dc84a50952 0x11c71583aa8407)))) (q (q (q (w 0x202c040843507da 0x17441bb8b74808f 0x11c5cc831b0c1e 0xc08d8203035e) (w 0x11a425484a501b6 0x232a040cbb9002e 0x2040b8420391ae 0x5e5dc801708d2)) (q (w 0x20638389330f49 0x114c6fd80b309ed 0xdfc5b740b3887a 0x1343f8800e82e3) (w 0x196c21c8985182a 0xd444f388d686a3 0x36c08c84a50952 0x1fc435c4351802e))) (q (q (w 0x4d408e88cb0166 0x2ce00b80db06a2 0x80c1e5847d0881 0x36c08e8093004a) (w 0xc3c3704351802e 0x12a43078c970e6e 0xc241a88119094a 0x2ce00b80db0166)) (q (w 0x12a450b89e70935 0xd460598017094a 0x1dbc1a881730269 0x2ce23180b30dd2) (w 0xdfc39b8af71829 0x36c3508a1716e2 0x2e8a1a8c0170232 0x10541bf82090422))))) (q (q (q (q (w 0xdcc72c85230ba2 0xd441f8808f0a22 0x2cc00b8119094a 0xd461d484728167) (w 0x11dc21e8ad1105d 0x24c012843913ee 0x2cc09a811d177a 0x5c1bc801701b6)) (q (w 0x7bc0f9865c8167 0x36c1f8847703e2 0x5c05981130222 0x20844f28b54823b) (w 0x139419f8a3286e7 0x21ac5cf87030eda 0x68c40783730c02 0x12041bc837d06fe))) (q (q (w 0x11dc23983f70906 0xd445de81351012 0x36c00b80b30226 0x16ec09a40b3823a) (w 0x12a42508134823b 0xd4623180f7075a 0x17e46c682e505a1 0x23c577843686e7)) (q (w 0x2b443c0873709c6 0x11dc1a88b9f0c02 0x12a40128135177a 0x2024059801701b6) (w 0xf640d5843a87b3 0x2602059c0170166 0xdfc5ba81eb08ee 0x36c0f58b65002e)))) (q (q (q (w 0x11dc29083f687b3 0x4644a180db0a7a 0x24c01283cb0876 0x203a012c01707b2) (w 0x114437c8a9f0906 0xf2c1bc8dfb0256 0x694254843b0872 0x9404780b3035e)) (q (w 0x114c5aa41a5802e 0xdf41bf81c506e6 0x10ec1f8880f06f2 0x120c1a8808f035e) (w 0x9406d8473177a 0x69408981350c02 0xdce0598089002e 0x18041b983510871))) (q (q (w 0x23c0d28113026a 0x2cc0448017004a 0x129c2618806802f 0x1c6c04481da804b) (w 0x47c00b8a1c8167 0x46c08f84c90006 0xddc28341a58006 0x46c264811e86a3)) (q (w 0x17fc40d43738006 0x46c1b98b2487b3 0xfde11083ed8006 0xaea20ac4750025) (w 0x62c02e805906ee 0x4b41fb8df11596 0xfde001811b03ae 0xfdc0a282c50a25))))))) (q (q (q (q (q (q (w 0xdcc001811b03ae 0xeac4168012858b 0x2740c88055080a 0xa6402e824b1b82) (w 0x64204ec1d7072e 0x2c92125c05f1ba2 0x27400583f78436 0x6940eb811f072e)) (q (w 0x3c4077812706e6 0x276001811b058a 0x2741b985411595 0x1c9c450872e813b) (w 0x5141108b24858b 0xd8c565817b0a26 0xb2c547422183ae 0xc5c1fb83968867))) (q (q (w 0x8400943f783ae 0x323221ac12702d6 0x2824219444199f2 0x117420b83ab105a) (w 0x2fe40be80f10016 0x10c1f683e1028a 0x110421a83971bde 0x1441fb837703ae)) (q (w 0x58c0d28221023e 0xc08d8373013a 0x2e45fc800a82fb 0xfb60eb83971b82) (w 0x4b609683910179 0x5ac554885b06a1 0x2c05f80ef0062 0x5f40968dc107da)))) (q (q (q (w 0xfdc021804903ae 0xdcc04e81630442 0x4b6001811b034a 0x2c9420b85490b91) (w 0x2c12a8dc108ba 0x17fc009816b01de 0x5f60eb83971706 0x5f4001831b0235)) (q (w 0x10c11083f7025a 0xdcc04e805102c6 0x694001811b023e 0x2c2a1815a813b) (w 0xe5c5c182ab0bfe 0x4b618d8acb03ae 0x5f618b8551108d 0x13245fc412d825a))) (q (q (w 0x652110c00307c2 0x2fe43fe875900be 0x17e0778003006a 0x5141ea84150955) (w 0xe941d384c718e6 0x2c077822100be 0x75c6f882b50556 0x292421a405f9596)) (q (w 0x62c028804f17ba 0x49c289837500ba 0x4b40be8acb00be 0x69404e8377182a) (w 0xc08f811b03ae 0x17e08a81f080bb 0x218204ec3a90829 0x138c317412d8e62))))) (q (q (q (q (w 0x2c74622417d8aee 0x1dc417e80ae834b 0x18943d54221833e 0x2c74136822106a3) (w 0x25943d9422184be 0xa341ba879686e7 0x207c43f42218442 0x188437584c917ee)) (q (w 0x1ecc15c83750f2e 0x1ebc2bb8a630f52 0xe462ab855b0442 0x345c1848895015d) (w 0x1ea431086eb0992 0x174c5c943ed94c6 0xfb43cb8e5517ea 0x8843d7857704be))) (q (q (w 0xe4431585570ab6 0x1ea40838aec8443 0x305458e8b5c8723 0x155c3a1839f0736) (w 0x41c54a43ed8f0a 0x3792219c72107ef 0xfb221aca1d002e 0x2cb2228c37506ee)) (q (w 0x155c1bd87850e86 0x6fc11044778b46 0x1f2c390828500f6 0x18043c287a906fa) (w 0x1e5c57084470bfe 0x1e9c23b8c150b46 0x1854390422188a2 0x1d0c1be839b0732)))) (q (q (q (w 0x1e9c23b8c150442 0x2c3421a42218aae 0x1ea4240c76508ef 0x88413c849b8c02) (w 0xdec58e835108a2 0x129c1bf83ec894f 0x10ce110849b0866 0x6fc03488250f55)) (q (w 0x10d41df87fd0796 0x144603486208a0f 0x6dc07e87f30f55 0x10cc3d485070dd6) (w 0x1e5c11084a70f0a 0xdfc390422188a2 0x129c1f682210867 0x1eac27189cc8443))) (q (q (w 0x11461bd8785073a 0xa84463875508b5 0x26bc153827304ee 0x11443d9857f17ea) (w 0x9ce20c82210f5a 0x114624d84350721 0x129e290873114f9 0x129c283c03311d5)) (q (w 0x1eb41ce839f08a2 0x9cc3d3849b0442 0x11461bd878484e7 0xe7c283427384e6) (w 0x2ff43d54507873a 0x3732289c39d0736 0x18743d985518572 0x8843d685210a26)))))) (q (q (q (q (q (w 0x2ff2289c32104e6 0x144a2adc39d0736 0x1852289c4470a0e 0xfda2dac39b0732) (w 0x2f143d943f78936 0x2ebc25989df0ffa 0x1ea41df843506ea 0x65c11087ad07ee)) (q (w 0xfde3d585130f0a 0x1d6c1fb85b50f4d 0x14845e8427384e6 0x1c8411087ad06fe) (w 0x265c3d543f784e6 0xe6c1fb857f0f66 0x88611087ad073a 0x88611085ff0a0d))) (q (q (w 0x1c84110837d0f09 0x18a42ad422184e6 0x141c3c242738866 0xfde2f583aa873b) (w 0x1ebc2d08351015d 0x6fc39044338442 0x259224dc37d0f2e 0x8843d7839f0736)) (q (w 0x201421a87a68a0f 0xdf43b48721161a 0x1ebc24d85070f66 0x18043d487970442) (w 0x1aa44a0449b8866 0x2a240ec854b0946 0xd6c1ab832d03f6 0x1ea424d83730a0f)))) (q (q (q (w 0xe7c1cd84330c02 0xd4430c82210f5e 0xd4611087af0b42 0x1ebc1b9c5a10041) (w 0x10ce3ad85ff0442 0xef43d9861b0f55 0x1d6c1a887ad0866 0x1ebc668875a8937)) (q (w 0x81436b45138442 0x8dc0f38c53078a 0xb3c1d58b8d0482 0x1ea446787fb0a56) (w 0x1eb429085130c02 0x1d6c1a884330936 0xe6c1cc87ea840b 0xdd410243518f4e))) (q (q (w 0xe665ae87ac840b 0x106411083510f5d 0xe76102839c86a3 0x1d6c219c5a1025d) (w 0x126e10282210f5e 0x10d42608ac70e59 0x126c2ff86010f52 0xe6224dc3510f4e)) (q (w 0x10d4260872d0a42 0x19442ff86010f52 0x1d6c2d0839f0736 0x8143c282210f5e) (w 0x1cb2110c3510f4e 0xe66290843510ba 0xfb41ce87ad0722 0x1e9c24d87210442))))) (q (q (q (q (w 0x201a102c20506a2 0x1eaa110c0950782 0x814228820504e6 0x2b4457e8b0c840b) (w 0x2c6c43242738bd2 0x8143b84351886a 0xe462368a1e840b 0xe6e03a81550339)) (q (w 0x3e610280f901f5 0x170a07dc01304e5 0x6dc4a5439d8ae6 0x15943de83aa836f) (w 0xcc55c439f8b0a 0x24c4fd43c18482 0xcbc1cf891287db 0xe7e0198d450782))) (q (q (w 0x13ca1e0c46b1401 0x152c4a044519afe 0xefc3a4813488db 0x6e4397449b875a) (w 0x1efc42c87e08a27 0x156e12f85a7163a 0x16d61d58a7d1585 0xf143e486030d65)) (q (w 0x12b2301c52115ca 0x16d653e85b508d2 0x254c2518a0b13e5 0xfbc11f824116de) (w 0x16d45c686030012 0x7d445644a38a42 0x2974166827d0412 0x11bc16780a90bbe)))) (q (q (q (w 0x2e3430184a303ce 0x2042054c5210b6a 0xdf4395427d83a2 0x16d608386888947) (w 0x9a2308ca9b1525 0x2b446b0426987ca 0x117c361461d89ba 0x184447d462592d6)) (q (w 0x18ae1e98ac88c23 0x4c27a840b00b5 0x18be4058e1289eb 0x1b5431789691621) (w 0x19c43888d0508ce 0xdec19b8c1506ba 0xdd41be872b0fa2 0x25a43178c3e88cf))) (q (q (w 0x19c41bd8c151622 0x1cac233842b0e22 0x1f441cf837d06ea 0x11bc23486a11a8a) (w 0x119c0ec8d4488cf 0xa1406044678066 0x15c45ce840919be 0x1e8400181bb0daa)) (q (w 0x2a646a285850e56 0xd7431f86710ba2 0x35140098585171a 0x4543a08ad90756) (w 0x1cac3d081b70dee 0xcdc1be83750672 0x1df41bd8c15073e 0x1b5a060c7bb08ce)))))))) (q (q (q (q (q (q (q (w 0x6dc37b41bb878a 0xdec5808c15127e 0x1df4395816906ba 0x1e8423380050006) (w 0x1eec1be8d4506ea 0x5a20dbc0130182 0xeec1d5837d177e 0x35140098a23036e)) (q (w 0x30423380050006 0xcc1bd83988183 0x25b46a241699a86 0xcb401981690026) (w 0x350c01981690182 0x180c01181ba8183 0x5a6428890a8047 0x30541ba8e0d030d))) (q (q (w 0x4640b487bb06f6 0xf14001801d022a 0xdf44ec41b78046 0x138c33084c90dee) (w 0x205c33041bb8966 0x132447f8a711b3e 0x6ec3f284b30bd2 0x4c3e881b715ca)) (q (w 0x18843d041bb8832 0x1cac26483750dee 0x1eec42280690126 0x1df40db8ae50376) (w 0x1e84310872a836f 0xf2c1ba8ac700d2 0x130458683bf16ea 0x6ee3be84c90dee)))) (q (q (q (w 0x132439581bf030d 0x61e3d08c1506fa 0x1f1a1cfc4c90869 0x6d439544678d62) (w 0x284c3e346038e22 0x1ae232dc601003e 0x31743d0466199f2 0x128e0df84a28ceb)) (q (w 0x1d5a354c96919e9 0xccc60a46db8b4e 0x1b861878e408667 0x107e0cf841f09ed) (w 0x1bae19081cf1675 0x1c160e3837f171d 0x30540d6808b1035 0x1e84382837f03a6))) (q (q (w 0x192c4a4877d0c02 0xdf4086871106f2 0x14845c28b6e8e0b 0x1404589030666) (w 0xcce03487910012 0x33e4057837d1291 0x2e140b84707982a 0x1bac28d81ad0e43)) (q (w 0x1f741be879115e2 0x240028465138e 0x1f1c3be810d0fa2 0xccc0d646eb982a) (w 0x1e841be8705039e 0xcce3e3810d06f2 0x74e0e9808b0359 0x180438386eb0665))))) (q (q (q (q (w 0xcce1bf877d0f8e 0x284a375c37f0e0d 0x3792382c5ff0992 0x1c1437584c9021a) (w 0xcce3be83330dd7 0x2ba383c4651675 0x2af23a1c6011292 0x1f443a188a715ae)) (q (w 0x1bac3e347438f22 0x1c1c54346eb8efa 0x1bac1bf87430fca 0x1c4400281650fa2) (w 0x5963be833302ba 0x2dba199c1170151 0xccc3e3877d0d4e 0x141bf88a713c6))) (q (q (w 0x1df2353c1650dee 0x11940b286f702e6 0x5ce3e886a70f8e 0x25e45ba84631555) (w 0xb1c1bf86570ca6 0x1df4330837d0f22 0x143538173022e 0x17fc6cf865a82e7)) (q (w 0x2bc3be837902ca 0x39743e8862902e6 0x196e19c817682cb 0x1a9e3c8834102ed) (w 0x1bae2ff88f10f21 0x1c1e39589690341 0x51452c802f1ab1 0x17b43af47438636)))) (q (q (q (w 0x1d264dc8d59059a 0x11343a482af1715 0x1c1c3a18b1700c6 0x37040728377182a) (w 0x1bdc36a87110636 0x6e40de81b50f42 0x41c23381af037e 0x594395877d0f8e)) (q (w 0x1d0e06089488e0f 0x1bdc264810f0959 0x1df4383846f1722 0x266a383c1650e56) (w 0x814345474988de 0x1a36102868c8d17 0x32a2000c2050001 0x814081475b840a))) (q (q (w 0x56610281588207 0x88a25fc205097d 0x26ac3d04205840a 0xd741a98711102e) (w 0x88c59b896c8447 0x70a111c7170fca 0x9121a9c1f50a5a 0xdec19b83530a42)) (q (w 0x17842718c170672 0x7642ee80090fca 0x1e845718bd70bbe 0x10ac25580c106ea) (w 0x14343954245937a 0x2a447b87dc86a7 0xdf408d442b89c6 0x1f9423784630856)))))) (q (q (q (q (q (w 0x12cc20c801315a2 0x37e40db8df90182 0x30421a87ba8183 0x28a2060cdf90966) (w 0x1bdc07e86f70372 0x128e25187a08857 0x1d0c56889890fc9 0x2a43ee83e70026)) (q (w 0x12b423184350f76 0x88460a47438fa2 0x1d0c25982228443 0x1d0e3e883750946) (w 0x6ee21a81b70375 0x6ea3afc0910d41 0xdd40c341bb86f6 0x61e1bd81bb0f76))) (q (q (w 0xd4e07b811306a5 0x46c1228d050e0d 0x1eec1a980c10e56 0x61c0db84a30446) (w 0x1d0c0dd837b182a 0x3061be87d106ea 0x52a0c3c37b048d 0x2402e414b832e)) (q (w 0x6de2cf844280bb 0x2ef20ddc1bd0d6d 0x18041834223882a 0x91e0fc82e8848b) (w 0x1082174c0670ba5 0x17fc17c43538372 0x10d45338978882b 0x110e0d9803c8843)))) (q (q (q (w 0x174e3be8e450edd 0x120c1c5897f027d 0x41c460438b88fa 0x223c0838b348907) (w 0x1d962ce870e8e87 0x8e23b3c6190111 0x1ca23b8ca21037a 0x360c057478589ce)) (q (w 0x1e9e51780ae8f2f 0x6fc5be805d0f49 0x1c2c69947a98e5e 0x2f415782a90ea6) (w 0x1b643d2802b00c6 0x6bc5be81bd037e 0x218c3a083ab0e5e 0x1eae28986fb15b2))) (q (q (w 0x1eb623784c90959 0x1eae28986fb0f56 0x1eb628987ad0df5 0x1eb443184c91ccd) (w 0x144e28986fb0f56 0x183c09f82f114b5 0x1bec264831b095a 0x6bc0df81b90f4a)) (q (w 0x6b2178c5130e5e 0x175463f451391b2 0x160464482748bab 0x1a2c35542758896) (w 0x1aae58d89568d17 0x290a3d5c59f0fc9 0x1f842ce87e51102 0x29f427e87d48f5b))))) (q (q (q (q (w 0x1d4a27ec3ad0966 0x13f44f28cb70bee 0x13f646983b50756 0x26bc27e8e510a69) (w 0x13f63d687e51102 0x18962a182a10c49 0x1a823d6c3490f7d 0x4fc0a180e50056)) (q (w 0x3f437547af83aa 0x22d43c846eb861e 0x1ebc36a47b38cb2 0x40c264803900d6) (w 0x1ac4514803d01ee 0xc34337874b033a 0x19643a587d70612 0xcf419d86eb0dee))) (q (q (w 0x1e443d983830c96 0x2bc2d38c8c8073 0x4841bf8acc80d7 0x114c15a896a8207) (w 0x36d40cec7230e56 0x16842d381211c1a 0x40c1bc833b982a 0x147c73e433d8372)) (q (w 0xcf444d812b0f42 0x2c740e58121035e 0x40c19d8c150b42 0xde46fd433d8372) (w 0x6e4081833b067a 0x167c35041038242 0x6f4395433b8e7e 0xc6c6da433d8daa)))) (q (q (q (w 0x1940c5451f86f2 0x90c3408cc901ae 0x271407788c900ba 0x6bc28f83970556) (w 0x169c3918db506ea 0xddc58e8729182a 0x9fa032c3791062 0x3324639848b0406)) (q (w 0x271412180ef05e6 0xc6c00183970556 0x20c4032800505b2 0x169c3918db5035e) (w 0xdd460a8b1d0e52 0x23f41bb8379034a 0x1961bb8379034a 0x151c66d8317133d))) (q (q (w 0xde46da81f50562 0x80e1bb8b1d0da6 0xac61b1835f18f1 0xb6629088cd12e5) (w 0x255c465827f18e5 0x16e460f852d111a 0x1d64639448b8b7a 0x3bc225844f07b6)) (q (w 0x16fc2c089b487b7 0x31e4077848b07b6 0x36d40d783970556 0x1b34101831b0562) (w 0xcf403281bd0da6 0x2c746da85a70b42 0xddc1bc8375182a 0x1941bc8b2e80cb))))))) (q (q (q (q (q (q (w 0x80e2d086b880cb 0x80c36a42ab8f42 0x1945cc82ab039a 0xcf61bf8b988563) (w 0x4f40b8821d0d35 0xf6e2538521027e 0x1712227c37d0e41 0x10c42968c5f1172)) (q (w 0x150c29d448b885e 0x147e10488c90916 0x228c3aa83b50031 0x332448888d70756) (w 0x7d4169824301c6 0xf6c227851f03ee 0x4340ae80e5035a 0x1482007c37d001e))) (q (q (w 0x91200cc51b15e2 0x15ac16385b70762 0x32441d8c01912a6 0x6b448580f7002e) (w 0x57c23d83f11ce6 0x7140d78009011e 0x1b240448b1d0da6 0x30542d386cd06fa)) (q (w 0x1945cc82b1067a 0xf6e2a18534876b 0x24fc7398c910032 0x3c48e83c30896) (w 0xdf404486c9076a 0x2c742d386d30d9a 0x82c0d7833d182a 0x1940e28b990206)))) (q (q (q (w 0x2bc43ce400f8562 0xcf63c183ed1922 0x322c071891111ad 0x147c0fb817505a6) (w 0x7ac0ae80e5035a 0x224290851b067a 0x2e640d7893d06fe 0x2e645da837d038a)) (q (w 0x4ec10c8c8a82eb 0x6b428f848b085e 0x7141bf815d01ca 0xcf61e181af1732) (w 0xcf439e8879126d 0x2ed420c81750786 0x5d60e28b99035e 0x6b2047c08f0a25))) (q (q (w 0x23c39e815d089e 0x23e0d7837f0786 0xf6a19ecbb51731 0x2e640ba833d011e) (w 0xe543cf408f838a 0xdf41d8878282eb 0x5c23d83f10f3a 0x1cf46488bb501ee)) (q (w 0x44408681130112 0x3c0e68175011e 0x1941058b990562 0x2f9c1e3400f8206) (w 0xccc23081711352 0x150c583408f8a42 0x5c631587ff0756 0x11c470f8a5101c5))))) (q (q (q (q (w 0x5d607283a900c6 0x9fc173869703c1 0x38a13fce1f031a 0x4ec09e82df1476) (w 0x9fc03080a3001a 0x394104817102ea 0x322c540813c8147 0x23c05182b3005e)) (q (w 0x1c240ae80e504fa 0xdfc60a85a706fa 0x169c35c408f821a 0x32cc64d40a38e7e) (w 0x228a0b8c8d1197a 0x11843ef82090ae6 0x63408981710a42 0x16467d86990316))) (q (q (w 0x30542d3870902be 0x28c03e81af06fe 0x23e10581af011e 0x300c3df83410b99) (w 0x2cac09d860705ce 0xb6400382c701de 0x1e1c01582b3055a 0x26842ec87be82e3)) (q (w 0x5fc5ce824310aa 0x2f43e180c51496 0x169c3c3870902e2 0x2c460a837d028e) (w 0x444015837f17da 0x71c04780030106 0x3c081820b176a 0x14844a9408f835e)))) (q (q (q (w 0x23e04786608163 0x181400c84ef14e5 0x44c3e880f11922 0x22467d83f10c5e) (w 0x29f20b8c37d0f22 0x32443e883e51832 0x10ec0a380f117d6 0x2fb440580291026)) (q (w 0x22c41e181110056 0x16840b281710d42 0x1ad4329837f182a 0x356a0b8c1af0116) (w 0x82c15581710406 0x5c6047800f0206 0x51c55e86531831 0x27f4584810d03a6))) (q (q (w 0x2474081820b1c6e 0x3244045843707ca 0x5c42298985077e 0x9f20bac08f001e) (w 0x7bc43f417f821a 0x5d4694817f03e6 0x5c471b8453123a 0x3c0d7808f0116)) (q (w 0x389a047c1030416 0x5c671b84531162 0x4546488b410a79 0x81c04480291cda) (w 0x40c10583c30056 0x30541bd871d15b6 0x23c00786750b42 0x22400c88d482eb)))))) (q (q (q (q (q (w 0xefc73680551922 0x267411f805907e2 0xdec38e81750d02 0x19d42d08c150ce2) (w 0x5d6007808f02e2 0x41c73684f91341 0x389c648823f07e2 0x195c1d683c3077e)) (q (w 0x173c648417f811e 0x1e0c08a851b058e 0xdec36b80290a7a 0x389c736802b040e) (w 0x6fc044817f133a 0x82c32b865302ea 0x19d42d08c150206 0x2d6c047800f02e2))) (q (q (w 0x3c0b886750b42 0x21470a4029811e 0x130c48c8c4a810b 0x1e941638019026a) (w 0x82c32b81bf0f06 0x146c2b980890206 0x39b45e5837b0a42 0x30c11f82830a5e)) (q (w 0x19c404281af00b2 0x30542cf8675054e 0x3c0148e250b4e 0xb1c4a84171811e) (w 0x5c438f871d0e5e 0x2f2c2b18055028e 0x194c290852f0b82 0x8fc044828306f6)))) (q (q (q (w 0xa9c042867100b2 0x19d400785a7182a 0x23c0148e250b3e 0x215c5ec853482e3) (w 0x19c402c80c302e2 0x19d41538085035e 0x38942d38c150b3e 0x5c6007808f0052)) (q (w 0x114419c86350f51 0x23740c5857709ba 0x14cc46c885714f6 0x15cc0788171078e) (w 0xa0c061845508ae 0x6bc713823f00b2 0x19c4081820b0ca6 0x167c33a82a7010a))) (q (q (w 0x38942d38c15001e 0x208a0b8c08f0052 0x167c33a8171040e 0xa471285a7182a) (w 0x15945fa4175811e 0x5c4103828302ea 0x305433a82a7010a 0xa471285a70b3e)) (q (w 0x1c72014c08f001e 0x1e92042c783037e 0x6520b8c72f037e 0x30020bac06106d6) (w 0x17dc43f417f863a 0x1cfa101c9e50caa 0x132457242078692 0x38ec3be4243822a))))) (q (q (q (q (w 0x55c20d879884ff 0x167c3e842ab8682 0x167c3df42b18f6e 0x1eac4ad42d98fca) (w 0x2c0a19ec2b109c6 0x28a21cac3691552 0x1e0207cc39b01f2 0x85c40f8bf502fa)) (q (w 0x279468b81c30bc2 0x1e0a0bec77d199e 0x42a1cdc79d02ae 0x2cf43bd410b8002) (w 0xa6c14c8b988763 0x4540158b2a8533 0xf6e45a8088876b 0x2ba1f6cd730e39))) (q (q (w 0x32c5d0442f8206 0x31c06180151a92 0x130427d40159696 0x5600a880b0197) (w 0x7f421a86091189 0x184154801511ca 0x224184831914ea 0x560d78db506ea)) (q (w 0x2eac2f585550755 0x2c3452c860f0c26 0xb342f685dc889f 0x299410988c4859b) (w 0xb345d582af018e 0x18c3778ba108de 0x370430c844f089a 0xdd44ea838f002a)))) (q (q (q (w 0x2240d78db51b5a 0x561bc81b90206 0x2be2109c5ff0041 0xa145d5815b0a7e) (w 0xa1c6f986190e56 0x40c0448831072e 0x21341ba89d5002a 0x6e453a81af1b5a)) (q (w 0x178431842cd86f2 0x2f542a5860d089f 0x214c0578d0f088e 0xb3415783970672) (w 0x40c044838314ea 0x36b41ba838f13aa 0x6e40d783791b6a 0x32c0098a96859b))) (q (q (w 0x115e2ff863688a3 0x7e41b1806108a2 0x36b41ba838f059a 0x40c00a83791b6a) (w 0x22200ac089035e 0x27bc37b42cd9346 0x1b9c20a86f5059a 0xedc1ba82a9182a)) (q (w 0xa1a1dbc0330112 0x23f4627831306be 0xabc18c839688c3 0xdd416686e68633) (w 0x118437b8377182a 0xede36e8db5076e 0x1d3c324851b1479 0xbe42bc822b1456))))))))) (q (q (q (q (q (q (q (q (w 0x1bec37b80110dea 0x1b9c33c82870a7e 0xc4c1af815b13aa 0x36b41db81f706ea) (w 0x1bea0adcc15002a 0xce41b386e70686 0x56c627831906ea 0x36d437881af06ee)) (q (w 0x546d683b70dba 0x1a43f7863c82b7 0x202c3e080c3018e 0x1b9c0ab80cb08a2) (w 0xd8c03082a91b82 0xedc0ad81f906ea 0x36b46da86f1035e 0x323200ac0150dba))) (q (q (w 0x84c044415b859a 0x561bc8014850f 0x4a189c61b0c31 0xcec05743198c32) (w 0xede2908afa8687 0x7ba228c2cb015d 0x50a230c11500ba 0xc5c49284610992)) (q (w 0x11c60d78015005e 0x34409988df1495 0x2ea412d81751a3e 0x212c1cb83110c8a) (w 0xe0c3c584e30f2a 0x20dc1d5425b89ba 0x49c05e80c500c6 0xe5c0b580f10266)))) (q (q (q (w 0x3940ba800c8267 0xeac1d980a082eb 0x12bc0c8806300b2 0x4dc0938e6711be) (w 0x5d40b5813301e2 0xd9c1bb83970622 0xc4403087528143 0x1d4a093c3970322)) (q (w 0xbc20bac35f06c6 0x11ee46f8049021e 0x11ec03080d10265 0xe5c09383110ea6) (w 0x5423880a102ea 0x12409940a1835e 0x1840c88b3301a2 0x37141cb83111b16))) (q (q (w 0x6bc00a80a109c6 0x52024c4dd08e2 0x264a050c1af09be 0x5d45d4815716d6) (w 0x20c44dc8dc50ea2 0xce41b3835f06c6 0x11c404480490142 0x4544d2404986ea)) (q (w 0x49e264813e8143 0x49a099c0ef021e 0x28409981f300ba 0x177a050c31101de) (w 0x30bc3a984e31786 0x362c16681fb1066 0x2845d48db31756 0x11c40d7801506ea))))) (q (q (q (q (w 0x1241518c150552 0x35440da8baa8093 0x6bc15484de8143 0x12400a84950142) (w 0x12aa0bac38d0267 0x2c94438852d14b6 0x259c394856d0992 0x692238c5ff109a)) (q (w 0x14fc15e447b86ee 0x2c943958bd5086a 0x2bc68784470992 0x8e41f6847108f6) (w 0xd3c126825916fa 0x4cc00a808906ca 0x2a2a0bac1750092 0x3a43a842398992))) (q (q (w 0x33e06781451446 0xdd4074c23906e1 0x5d409980491756 0x168431b42bd802a) (w 0xdd442683ed0e56 0x22415e85ff0092 0x17fc4b38729141a 0xdc41f6884d057a)) (q (w 0x2240ba8bab06ea 0xdc20bac1330092 0x4cc0ba8375014e 0x10545a740a78092) (w 0xdc41698a0d0bf2 0x29c1bb8375182a 0x4cc02480890142 0x6d40358708814f)))) (q (q (q (w 0x2242ff81751386 0xcc02482590552 0x1c42035c133014e 0x1240da83ed02b6) (w 0x4cc053834f02ea 0x113c438406b80d6 0x187c5a785790636 0x93412c8b7d144e)) (q (w 0x1c4419c801506ca 0x3a405040a7836a 0x4cc0248015014e 0x29e1ba806b02ea) (w 0x11a448b852d0955 0x17042e185730986 0xad4035813304b2 0x3a600a80a706ea))) (q (q (w 0xc5c44387fd019d 0x3a40508371005e 0x1ac05382b506ea 0x12400a81af0266) (w 0xe5c177887080d7 0xc440d782b50143 0x282053c01500d6 0x540358311035e)) (q (w 0x1ac18888708143 0xb342f640cf802a 0x30540538603019e 0x1241f680a10546) (w 0x1324676404980d6 0x1261ba804880d7 0x2860de8b2d0d91 0x2240508b2d0e39)))))) (q (q (q (q (q (w 0x211401284348143 0x1dc426688da804b 0xaec1ba80650142 0xe5c07781f903ee) (w 0xc440248b2f06be 0x2861bb81af002a 0x454385802d000d 0x43c02e869c805b)) (q (w 0x29e0248b2f002a 0x49a067c3751a49 0x3c05740e9862e 0x131c1ea84ae824f) (w 0x4cc07480348267 0x29c0248015035e 0xd418d813a806b 0xd600a80a7035e))) (q (q (w 0xd8c12980cf0315 0x2cbc0d780a1005a 0x137c00a80350092 0x6bc01a802d06c6) (w 0x2840248b2f002a 0x1c005869c805b 0xc6c2308aae806b 0xf82053c4c9164a)) (q (w 0x6e0a184af0036 0xd400d805d00bd 0x132418d8b25014e 0xb407280a1035e) (w 0xde40248b2f002a 0x1e940e686d8802b 0x12bc53384b0805b 0x20f469982d0806b)))) (q (q (q (w 0x31420780bc8093 0x17e05482ca80bb 0x37ea050c4c914bd 0xf1401a40a78106) (w 0x3d2062c0050232 0x27ec10580150396 0x28400a81470352 0xf1425880a908c6)) (q (w 0x6b2062c0c50232 0x540d780c5014e 0x383a053c0a10232 0x29c02f862306fa) (w 0x2860508119002a 0xeac00383bb1179 0x27e2053c06300c2 0x28400a8b99035e))) (q (q (w 0x31605080151c1a 0x33e05080151c19 0x50c09e80f1014d 0x4545cc802b076a) (w 0x540d780c5019e 0x28400a86710142 0x31602f80ae814f 0x5470684c9014d)) (q (w 0x545cc40a78142 0xac70640cf8142 0x33e0508015019e 0x2424074c5711cd5) (w 0x10f4001864505e2 0x35ac142840d0a2a 0x50c10b800704a2 0x1d041d5805d076a))))) (q (q (q (q (w 0x3c42b986751cce 0x38340678115027a 0x545cc80a70ce2 0xeac04e80a1035e) (w 0x202c0028741137a 0x6bc08a813d01e2 0x2e643388e0d019e 0x132405380150142)) (q (w 0x1e00a80a11c1a 0x23740c880ef02f1 0x17fc1a4405d80b2 0x28638280ae813b) (w 0x37c00a8b130255 0x28458440a782de 0x74c04486630b4e 0xdfc60a8007014e))) (q (q (w 0x540958113038a 0x169c65186628143 0x44c0e2837f182a 0x3262053c0150256) (w 0xeac20b8ca1165a 0x1c52067c0bf0062 0x71c6ad870f1872 0x15c43998893186e)) (q (w 0x20dc2b983ab081a 0x186456c84f5019e 0xdfc10f89fd014e 0x13c02180510112) (w 0x714050807d035a 0x6bc00a812b0226 0xe9c2ff85c88087 0x2240e080518752)))) (q (q (q (w 0x2db40d88a168143 0x81a053c0150226 0x30542ff8aa708d6 0x1c1bf8ad90986) (w 0x63a067c0a70112 0x38c61e833314a2 0x1cf40ae846b01da 0x284067864f0362)) (q (w 0x1c00a81af014e 0x82a050c3a90086 0x1460898051085e 0x22400a80a119f6) (w 0x5402840a18086 0x1460508ca30112 0x29c405805b0df1 0x86401b40a19946))) (q (q (w 0x1c4a01bc0bf0186 0x102c01b40cf82be 0x4c09184f31d0a 0x29c03e8059019e) (w 0x29e00381af0226 0x5410581030631 0x162c5a68e7c819f 0x105c12c836f0b0a)) (q (w 0x35425883ad04d2 0x33c0c8818d05da 0x40c39e87990352 0x193c10581b1006e) (w 0x2240038015035e 0x14405080a719f6 0x33e0218063074a 0x7ea07ac15d1a9d))))))) (q (q (q (q (q (q (w 0x51c19c836f116a 0x2240d7818d032a 0x40e003873b002a 0xca4054822b0d49) (w 0x1cf443d88630682 0x305400381eb002a 0x18c07a81e906fe 0x4560038cfb035e)) (q (w 0x1cec08a84751625 0x33ec0d7806301ea 0x17fc2ed4115800e 0x1a9420b86390fa6) (w 0x6441b78b8d07f2 0x7a40f88115028e 0x7ac0f3873f03e6 0x540d780f50e8e))) (q (q (w 0x33ec0508089000e 0x259c352411580c6 0x7ac0f3873b0ade 0x17fc58c412b8bfe) (w 0x39470f898f0267 0x4c208812b02ba 0xdfc60a81151b2e 0x33ec0448007019e)) (q (w 0x18c02880a1014e 0x3d470740cf8086 0x305208ac1af0e76 0x3441bf898f0266) (w 0x1c2ff8343035e 0x4ae67d80a10112 0x218c0d6817b0c89 0xa347328add00d2)))) (q (q (q (w 0x40c628837f182a 0x7bc350833b0ade 0x79c39f81f303e2 0x540d7873d03d6) (w 0x40e67d8089000e 0x39f40ec8c390f49 0x263c32781b101a6 0x11bc1bf818d0672)) (q (w 0x57406880f502ca 0x103408a812b0206 0x33c20584030ae6 0x1c00a81af00c6) (w 0x14405080a719f6 0x171440d40cf8086 0x3542ff818d014a 0x20dc1e98c1508de))) (q (q (w 0x5741d5837f1236 0x34604481af04fa 0x1cfa069c91b0755 0xeaa081c007013a) (w 0x6c408ac8130772 0x5406887470e7a 0x29c67d80a1000e 0x33c02180510142)) (q (w 0x57470d892e81a3 0x48c1bf8c150206 0x33c068801309e6 0x6bc05080a719f6) (w 0x14602880430112 0x1ff2050c15f1c8d 0xefc23785230d56 0x1c4bc8b75086a))))) (q (q (q (q (w 0x2841ee80151bf6 0x44c00381af06fe 0x26a053c0151bf6 0xf7400381af02ba) (w 0x546fd8113000e 0x30542d387668137 0x29c0098e7106fe 0x27411c40a7802a)) (q (w 0x305412c836f0016 0xbb40448e7106fe 0x6b4020818d0322 0x29c00a8dfb0226) (w 0x6bc028809b02be 0x9cc22e409d8086 0x104026809d082e 0x44c0d7815f035a))) (q (q (w 0x29c04d80151bf6 0x2fd2067c0510086 0x6340c882ed02f2 0x13404e841708ba) (w 0x6bc0af81ad0082 0x26c00a8dfb0226 0x3460288043014e 0x2bf4067823d1625)) (q (w 0x27420b845d01a2 0x6b4020804d0012 0x29c00a8dfb0226 0x6bc028809b02be) (w 0x63407881150086 0x26c0af81ad0082 0x546fd8113035e 0x1060218051014e)))) (q (q (q (w 0x12b41d9838b0755 0x44c00381af1026 0x103c432409b8ffa 0x26c1ee80f50812) (w 0x44c05380410142 0x6bc02180511bf6 0x11d2020c007002a 0xea4205840f1a9e)) (q (w 0xdac1b4800a8087 0x26e5418e6a80a3 0x27600a84c91c19 0xeac22c85830405) (w 0x3c446e40a1881a 0xdb2053c5731576 0x237402e804b024a 0x29c22c840b118e))) (q (q (w 0x38340d788570d7e 0x2c45cc867100b2 0x28408784a91c4e 0x2e641e78007013a) (w 0x10400a8e0d0ce2 0x10c06f847480bb 0x2a452784590752 0x38340d7805d095a)) (q (w 0x5404e83cf0ce2 0x39b421e809b0082 0xeb402080151c4a 0x1762648ad08087) (w 0x26e00a8e0d0bfe 0x2cf43418c2f10ad 0x2865548ced0142 0x39aa053c59f0ce9)))))) (q (q (q (q (q (w 0x10f41d68a830142 0x2e641e78e6d1c4a 0x10400a8e0d0ce2 0x5405340a18086) (w 0x2842618573015e 0x2240218aa90136 0x2e643388e0d079e 0x10e02080151c4a)) (q (w 0x39aa050c0410139 0x10471285a30052 0x11a425540a7802a 0x222068c213019f) (w 0x321c5fc40f5965a 0x39aa05cc29f0172 0x13c26d83e70c3e 0x11640c6840d028e))) (q (q (w 0x2e405e8031024a 0x389470681af00fe 0x1fe5cc867100b2 0x311205cc0a7015d) (w 0x3052081ca1b14d2 0x5c408182bf00fe 0x1dac11180b90136 0x3d40448e251cda)) (q (w 0x2140038e27014e 0x12ac23184af01ee 0x10c00a80410142 0x28404480a701a2) (w 0x43c257407f8086 0x383402180a100fe 0x2dfa021c0150082 0x1ff421a407f8052)))) (q (q (q (w 0x547068b99089a 0x3052021c0430082 0x61c60a409b811a 0x43c23784ac8143) (w 0xeac06f8d30814f 0x43c07287ff095a 0x17fc3e980e88173 0xb9c006824d0112)) (q (w 0x4fc01780df0316 0x43c0d78dd3095a 0x547128e6d01ca 0xd4400984c90082) (w 0xeac0318411080a 0x131c38040d18ffe 0x34426480b881bf 0x39408781af01be))) (q (q (w 0x19c402080151732 0xf6a05cc041002a 0x2141a08e6d02ae 0x4c4168aa902e2) (w 0x540208671086a 0xa6014889081a3 0x3440148bff1141 0x2aa40b880b91cda)) (q (w 0x19c421a8013105a 0x1d9a014c0150082 0x2e4009802900fe 0x3892014c435002a) (w 0x10421a801509fe 0x5433a80890bfe 0x237c3d8407f8082 0x34615685970b86))))) (q (q (q (q (w 0x6340b581470525 0x3bc66b800a81bf 0x6bc03f80d101be 0x389c02c80850086) (w 0x2e6433880070172 0x22401480150082 0x33e4af80ce80ff 0x164c2af82a71829)) (q (w 0x33c1d584170aee 0xf9c17782e7027e 0x94473580510016 0x30c4d0802f0062) (w 0x5ac46f804f017e 0x10c0d7818d0b66 0x10d47128e6d010a 0x1c05c8e2700b2))) (q (q (w 0x540208b990ce2 0x39aa027c07f0052 0x12c60a89a11cca 0xa1414f8069009a) (w 0x6bc09280c7017e 0x10d471280850086 0x1c05c8e2700b2 0x13c077807f1732)) (q (w 0x1fe02080150ce2 0xbc06382170285 0x9645a480c2819f 0x33c028800b02f2) (w 0x1fc25783b90756 0x389c02c8043035e 0xa45cc80070172 0x19c402780f101de)))) (q (q (q (w 0x85203fc041002a 0xc400583ab04aa 0x237c05f80c3005e 0x3bc078807f11f2) (w 0x389c02c8029009e 0x540d786711732 0x2e40218041000e 0x540208e0d0992)) (q (w 0xa400a8a8c8053 0x44c02f80288063 0x38a401480330062 0x642014c0150052) (w 0x58c31780590026 0x1d22018c029035e 0x389c32f816101ca 0x19c47068029000e))) (q (q (w 0x62463b4041802a 0x10e5cc81af017e 0x1ff4021804d1341 0x18bc009833100b2) (w 0xd641aa800b005e 0xdec5cc8e0d0062 0x10412080150ce2 0xfbc4d040318052)) (q (w 0xa402082410062 0xfc471b8b608063 0xcc40c5801306b2 0x90401880f1013e) (w 0xa40b18e0d035e 0x2e64338804100b2 0xee44064031802a 0x105c10d87fd0756)))))))) (q (q (q (q (q (w 0xcc407881af018e 0xd641aa800b005e 0x1545bc801311f2 0x1640b18009000e) (w 0x383401486710082 0xb5a021c0151732 0x39b42ca8043087a 0x389403480311cd6)) (q (w 0x4c47c835d06b2 0x24003805516f2 0x2e64020805902c6 0x10e00a86710052) (w 0x10c2b982b3018d 0xd54078800b005e 0x4c47c833106b2 0x1c0d7805516f2))) (q (q (w 0xa40b180091c1a 0x2e64338804100b2 0xd540c54043802a 0x19b40b8404f81de) (w 0x1ec19c835d1436 0x38940098dfd11f2 0x128c69080f11016 0x2fc14282b3042e)) (q (w 0x3054005802f116e 0x89411a823b0096 0x16402780311cd6 0x19c402081631732) (w 0x6bc01480151c1a 0x202c0788d208097 0x2fc05e83f3042e 0x243c0234055805e)))) (q (q (q (w 0x62c125801301e2 0x15400583590322 0x13c0258043009a 0x1040b180590062) (w 0x19c47068029035e 0xcda018c0151732 0x58c11a804185aa 0x1841ac81411c4e)) (q (w 0xa400381af03f2 0x545cc86711c1a 0x13c02040438062 0x2a020c1af0052) (w 0xea42fd8043128a 0x6bc0bf404b8062 0x1365cc8e0d005e 0x2ba023c3b3008d))) (q (q (w 0xeac0238e250db6 0x17fc025804d01e2 0xd74019809d0112 0x240188b990082) (w 0x19c40b1804f0016 0x6bc01480151c1a 0x1d9c018400b8086 0x30547358a7f0b4a)) (q (w 0xa4005823b0482 0x3402005c031002a 0x340178925042e 0x43c072804f031a) (w 0x6bc0058e2702c2 0x19c47068029000e 0x2e02180151732 0xeac00682c90781))))) (q (q (q (q (w 0x43c0728701005e 0x389c3fe892f02c2 0x10c005805900c6 0x6bc70686711732) (w 0xdf40148007002a 0x262c43140078052 0x7cc0f7828d11d2 0x111c2ff86a10026)) (q (w 0x7ac39d8737000e 0xdfc60a80a3015e 0x2dd470b83790e7a 0x2e1bf837d03d6) (w 0x29241e280350151 0x3054057800d8232 0x2c08c808313f6 0xcc02f401586fe))) (q (q (w 0x560058119002a 0x1dea014c5850e65 0x1dcc011846318d6 0x7c03784b10eee) (w 0x543288a5f078a 0x6b40a389fb000e 0x2c04181d10232 0x2b7c1398790802b)) (q (w 0x118c51684e30f2a 0xf1400984b30962 0x1c32885ff14be 0x1e2c3c3876d0232) (w 0xf1401a80c48063 0x3400a80310232 0x4644fd81ad028e 0xdf40e8800b0106)))) (q (q (w 0x34c2005c37f182a 0x632006c3f51b2e 0xf4c1d580630822 0x562b9839d0b8a) (w 0x45c13e808b1251 0x2aea018c46f0066 0x294315818d1552 0x3540188015147e)) (w 0x5740e8846f08d6 0xc6005811704fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769933346462318598),(3,1761313),(5,7932816110357320966282),(6,510092655074587369089937842314),(7,9664585761),(8,15772065906),(9,121510464962674),(10,40047354616025151077097869991904182417),(11,14161666199),(12,8670992081792520380471),(13,576945348234175100076168495248),(15,8006603065755599036448),(16,7919788142),(17,129207045775474),(18,118211392774286),(19,927828392308236318),(20,1139539913106628722),(22,1135012668878323745),(24,64987548046444085717844086),(25,1007731),(27,515043508537341656271311437958),(28,4868238853331764740568018046943263),(29,1360489752121910333479434318603987711279972369),(30,14362820694),(31,475416732267682800230327599136),(34,15638102220),(36,460567799948254469769303048328),(40,1139514620849135755),(41,1085485170289934488),(43,1085491769373212845),(45,936862535705043083),(46,1139531666433450098),(50,106112536666145),(51,16980517057),(53,139102650802329),(55,14563565622),(64,9298023790045345349664),(66,864793393640194081),(68,442401),(71,1058451476219551777),(76,4612194984014522212400),(77,113809185431598),(80,132505043869742),(83,972895727280873586),(84,129207045898354),(86,972891329569947671),(87,8188248174),(88,1058461373636427890),(89,102265185026070),(91,3624255518),(93,113812943544462),(96,1080982120619196528),(101,118211795697778),(102,4243161012903637934105),(105,968390482211733654),(112,1139540462526906482),(115,14563532854),(124,1012662458112576001308914565145),(125,1139543211305975922),(130,66498926925102680015872140),(133,212942008510136900825406062598),(142,117655932354615),(147,79173025447969),(148,1139544860908740754),(150,1085496717980836020),(151,12483215470),(152,963800558974787598),(154,1753174),(165,102265050619931),(166,4501415417289308979229),(167,132505044336841),(169,8855432564711244300430),(172,14942272559708702466054),(178,131952066846832),(179,72543186845076880935141488),(180,8634044614228697006218),(182,116010960453811),(184,1135012669817847841),(185,1080951331609247855),(187,292766964819157017),(188,9298023808194401697969),(190,65289078493528500988502070),(191,7527032778381721763976),(192,66498631664601462463430801),(193,1135035762783256687),(204,7718420567),(205,6862837339606965542934),(206,7121154860915121307678),(207,17594266599438),(208,17044175241230),(210,783713204232380446),(217,67077927714903),(219,508966136822898705),(221,43432789852177),(225,1044953873692033176),(226,105563586428961),(228,128650578870327),(233,7637668203529170501777),(236,139102315233394),(237,837699219652599830),(238,977345996164579350),(240,9298244486225611669684),(241,117658348617751),(242,91819019944070),(245,124804368777350),(246,14905419600110310195234),(249,99515601338502),(253,1139509673315336306),(255,1139543211372970062),(257,596752388788900163884944662673),(258,1837523629521952844),(260,95668787273862),(261,105563317084184),(262,197919140020263),(265,7718420535),(272,8006855318471955243054),(276,1080969475833340078),(278,48383880863775),(279,128657222721642),(286,134704335569011),(289,14429659271),(290,391843407506751510),(291,66498631651092862805975184),(292,72542633375179229123436558),(295,1080977170468036632),(299,132506990690477),(301,262728895383986579546526755700281984131130),(302,4353724365611158724633),(309,1139528916916437173),(311,67078129041473),(312,127558516859049),(314,1085496716705767610),(316,105561304514670),(317,963800558974787610),(318,5866771763054372855950),(319,1080966172868739123),(323,7718420513),(324,1139543212782420168),(325,294653608033182348305372545055),(327,4612194984014454841361),(328,123616834470152191827386402),(330,4612194960923368480800),(332,797233352923136033),(336,132505648111791),(341,280424574350355423251900908750332842213407),(344,131955220668506),(348,16980517037),(353,1139538262765396152),(354,1134993975435706398),(357,15705235579),(359,1017931725836279922),(360,102266662445202),(364,1135039061318140015),(365,9335133493865228107976),(366,968390482010374286),(370,139102986346675),(372,1085496166010233006),(378,68727396507755),(379,309520978722078791772930310175),(380,67078129016879),(383,14563278880),(393,563013182722629687),(401,7600900817820719300686),(409,1058464120603566194),(410,1139542662825083061),(414,1135039061318033501),(418,1085486271412109426),(419,1139527816330846322),(420,67078128787503),(421,851247403742085146),(424,121510464970954),(425,499947392695787545),(432,1135035762783248462),(441,64878904483887),(450,9298239979324428468256),(451,71333006696401531641987104),(452,132505111175214),(455,837756402310529057),(456,124259109331058),(457,792727004046802990),(458,1139543210299138205),(460,1058464123825012850),(461,864793387331739675),(463,14430101657),(464,8670987639222433071242),(465,35667481052667617013391385),(471,1468216364308684806),(472,9335043388333347389494),(475,1058473467459207282),(478,16980467826),(485,113813212414094),(492,8855364963981750362159),(495,4361238062473167932601977978077324),(500,623994323983012571395333406780),(502,837756402578964513),(507,134703866249330),(509,15168299209),(510,97311141593120),(511,71032730596361443035799634),(512,121510464979058),(521,62266763741812899168116753),(525,36876333089811752148008986),(527,4095573544563586097174),(528,968387729405657203),(529,118761685459079),(530,495439944778072078),(531,495439944778039310),(532,8855301925679783215136),(533,8855121764100287488026),(534,37782990556528776617132063),(535,67078128410649),(537,102262501154863),(538,14497276111),(544,131955221340271),(545,963872583026892910),(547,132499137585207),(552,128657289822318),(555,63229301055543),(559,117112015798416),(563,72543444887774695153459226),(566,139100570329202),(567,118211661160562),(571,14430101708),(576,16174997711),(577,35667554821614120716255263),(582,114904803835929),(584,4353927047388082724889),(586,869298093518168209),(588,76171219020313043743678578),(589,932354530178687007),(590,1053947876525170721),(591,1135039611745673331),(592,531472590289027094),(595,1085496717376872562),(607,30226429398166602210934808),(616,4538308913684407386126),(617,128655746359329),(618,15704481825),(619,833234654902837280),(620,549489738181591066),(627,68727396458543),(635,5906235424),(638,623984651580322468283219304535),(639,67078129066063),(640,32437673631766),(641,62871780089971773629202519),(642,138552492499059),(643,1139528915909828722),(644,534848433988481306033139097735),(645,391856601444900889),(646,355810211233259542),(647,1139543211440201929),(648,644050484533125145),(651,62128312754193),(652,360331405596942367),(654,23757406307),(656,15772442738),(657,15705333875),(658,62128581632032),(661,124259244089458),(668,50583440990240),(672,14497095849),(678,15705055355),(679,9335047914476117885042),(680,9335137998015013798062),(681,132505379643537),(685,9298244448837182545967),(686,711631968949428294),(688,50582836740113),(691,139103389237362),(692,139104395919438),(697,132505379938449),(698,72544182753036242931408918),(702,139102717935797),(708,50033282474013),(711,1139543208822644850),(712,68727396524142),(716,623994323983012566448739254320),(724,14462751817976563482670),(726,37783433377478933802876977),(727,535990485312413728),(728,1058470170803470504),(730,4243161012903638130719),(733,67077591982135),(739,517964540790104138),(741,86871619878945),(743,36876591447815424607707186),(744,134705409843314),(745,76171181937670411291901984),(746,623992506535567084030265647118),(747,102262836715574),(750,134154512908402),(751,124258908258418),(753,3357699267022003896351),(754,139104060121269),(755,139104664256712),(756,16980549746),(757,16443416690),(758,16443154546),(759,139104664330354),(760,626464158805286995980201558130),(765,1135041810500321395),(776,1139543212648317134),(778,355825057190502431),(780,67077927714871),(782,1053961067711774813),(784,292764214429425678),(786,76171218939255946965287027),(790,995414829023428760),(791,1058462474557333643),(793,563017031415988284),(795,64878904459323),(803,37783101309053013278023727),(806,927808601166037070),(812,1080966172666748955),(813,851216067392167961),(814,963869287847886962),(818,12952453150),(819,549504033309073455),(820,6174670880),(821,9335137993614417010803),(822,563012083009683516),(824,105563720744993),(825,4612194984015327404061),(826,1080969474289303585),(827,1139539909952118898),(828,1139514072167063666),(829,1139543208419901470),(830,139102717935730),(831,70126073332302553708904503),(833,14496899225),(834,3219811),(835,63229301317719),(836,517963990832963606),(837,1625854446699905096),(838,1837523629186318408),(839,118211393167475),(841,9335070435773527834738),(842,262473514573395310948597170186),(843,1139543212648136782),(844,596734554919356978718689050764),(847,76473561187221736399716550),(849,837756400029253662),(850,1053922586415644778),(851,594267438519785069531676008473),(852,594273484366368263636470988831),(854,1044940677941755993),(855,58035302214913487538683952),(856,391843406298734618),(857,134156191023218),(858,1058459725644046478),(859,355801964828868625),(860,1302574),(861,508942495175229478),(865,1135034663943438451),(866,1139544861982916817),(871,132505648242841),(880,4243043903368260214809),(881,118759403757682),(895,43432789884945),(899,1080944732324888602),(907,68725584363552),(908,544759207414955676838015410315),(918,1017931727514493102),(920,1085496717980852429),(923,80273610948662),(924,13288988841),(925,837749804301860922),(927,927821796849270862),(929,8855491084562257862679),(931,80273610948698),(934,47833453879321),(936,103916332540050),(938,14564270246),(939,1531950),(940,1085495068377948360),(941,1837537374155546696),(942,837755294745616406),(943,72543186917134474973069424),(944,247715573772001294),(945,1067469673812541582),(946,1053928082295873564),(948,139101979770994),(949,972895731240714355),(954,132506923425997),(956,842216563175317526),(959,132505648406642),(962,8633787863964590661662),(964,963872585039945786),(969,9335151504415446753448),(971,8633913982896099409950),(973,1139539913509404845),(977,1080947480969535511),(979,6862900429039982198814),(982,9298086822850761506863),(985,72542411883648704261316639),(986,128653464657950),(996,129208187142258),(997,132505580994674),(1004,139101912604825),(1007,124259646742642),(1009,9297717522731165474841),(1011,124259109585010),(1012,1135039612081340531),(1014,481935193209561105),(1017,409860003831472150),(1018,6420237140058287759494),(1019,9298244504918987227251),(1020,932357836364963985),(1021,129207046316146),(1022,119311441690777),(1024,139104395919573),(1026,294663884419202946561789394975),(1027,977397681265098894),(1029,116562259992721),(1036,3357699270320807403551),(1037,1080977168454828079),(1038,517964540790063178),(1039,139104395919529),(1040,15704998011),(1041,16175087782),(1042,409860003831472142),(1043,409863304178294798),(1044,66497856761726133561598091),(1045,1085496717309493362),(1046,118761685852275),(1050,1099003118145429714),(1052,7084252321032857444366),(1053,68725584248858),(1054,102266997989522),(1055,139104596893867),(1056,76171182131347189663367340),(1057,1139543212648366288),(1058,118211392749710),(1059,127557778735257),(1060,118211527385203),(1062,12952387614),(1063,15570804917),(1068,1085496716705513586),(1069,16912957563),(1071,292764215570325529),(1074,118211460325578),(1075,83568923762711),(1076,65289853522526062886723734),(1077,117660630048832),(1078,117658348347422),(1079,138552827412599),(1080,134154848501913),(1081,1080977170870689822),(1082,1080977173152391232),(1083,549502384041549871),(1085,139103388975218),(1086,50583642505248),(1087,132503232151720),(1089,139103791939698),(1090,1058470171138973835),(1092,623994322433396017005882245150),(1093,8891893644063322628128),(1095,1080992564033478686),(1097,1135012671697158205),(1099,9298212941231439749181),(1100,927847083804196911),(1102,927843788423544859),(1103,8670987641972487217325),(1104,68727396483163),(1105,132505111175335),(1106,138551351009344),(1107,131957100232815),(1108,8855365002463113904160),(1109,8855121769602073616408),(1112,114363102011527),(1113,7489927593560938135594),(1116,7084382987553988771984),(1117,9335137989767737180274),(1119,113812741693455),(1121,4058765613814977445902),(1122,127557778923686),(1123,129206643695786),(1127,124257364779122),(1129,16174940333),(1131,132505379938511),(1134,66496713050082214595928203),(1136,3357663238224448061471),(1137,1053929179525505054),(1138,517946396499173414),(1140,9335070435771178877042),(1142,63229301448791),(1143,8671014667418609451122),(1145,139104060407989),(1146,8744306190573187645514),(1152,139102516641949),(1154,1080943079768596527),(1155,139102986281074),(1158,9335151504413634830508),(1161,139104060145778),(1162,8117409665079062012051),(1167,139102785249468),(1168,475414917624327065700476911647),(1169,58034047439963423525568543),(1171,121510196510920),(1173,537328847096122237376208683148),(1174,8744779075131332714570),(1176,118759605280937),(1178,4501523518525920698442),(1180,1044959372726902990),(1181,977398780709625990),(1184,139103791677554),(1186,16376332457),(1187,7084261376612771299342),(1189,2914833287466285522969),(1190,15704481846),(1191,47830836396057),(1194,14027399334),(1196,139104597278893),(1197,138552290287694),(1198,1135039612953796816),(1200,128656685785142),(1201,62265288029301453409869856),(1205,16174940336),(1206,139102986403954),(1207,85767947034655),(1208,481939042305957930),(1210,355801964828901393),(1211,1085418092093734944),(1213,531473140380385302),(1214,1022375945392742442),(1216,1017931175476478066),(1217,1139539913509298381),(1219,62129655578703),(1221,562985691509030944),(1222,914291202797592593),(1224,1085495067438227601),(1228,119305400967200),(1235,626468692387795519981942587530),(1238,1067415239395909679),(1239,16175169744),(1240,119311374639250),(1241,131955220496465),(1242,127557040611481),(1243,4612235493320014839850),(1245,562999985160208413),(1247,129204361699442),(1248,132506319126575),(1249,1085497266461343889),(1251,63229099958319),(1252,14026473504),(1253,508966136822898735),(1254,414381199000559647),(1255,837734409259458591),(1256,549489738181656650),(1257,8855148791199838388254),(1258,1523835),(1259,33248854650187263668125727),(1261,1080977173152145472),(1262,15168372905),(1264,124258706907271),(1265,1080988716816547951),(1266,16376537304),(1268,1080966170586767418),(1269,16913350779),(1270,810742502201942131),(1271,132506923172013),(1272,1062978719843991756),(1274,70729872118832601561677962),(1279,47834124779545),(1281,114912455286918),(1282,58829174300726),(1283,132505111224489),(1287,391843957598208031),(1288,4612167953620597694493),(1290,106110456291358),(1292,391843957598109727),(1293,138549069062174),(1298,118207097659507),(1300,17594266632214),(1303,837756400364838942),(1304,1058459725644292241),(1306,563014832191529019),(1307,132505648144498),(1308,118760611709065),(1313,9298244509318241714380),(1314,98967590600758),(1315,9335151511563212128460),(1316,128656685785135),(1318,8892393617848190492787),(1319,1135039611745755251),(1320,103916332540019),(1321,8338892208196751261810),(1322,1080966172600033338),(1323,128655343706227),(1324,118760209293426),(1326,129208186880114),(1327,118761685508231),(1328,1058470170803372146),(1329,391843406298734606),(1333,132504909897873),(1334,3947959048583220944927),(1335,15168037033),(1339,70125667080590717694394423),(1340,927828394320977935),(1342,129207180558450),(1343,15704481907),(1344,537329149327595157081480634511),(1346,1139543212648235177),(1347,139098623991922),(1348,1139529465061539954),(1349,139102717812850),(1352,486447590205251631),(1355,544757697290793403921059741836),(1358,132506923147409),(1360,309520676490623888115099762719),(1361,8707921672962383143112),(1362,131957099716698),(1363,972895731106177177),(1364,139103053611165),(1368,1139544860908757149),(1369,6863022055920292274234),(1370,9003060564895032565874),(1371,68725584298016),(1373,1135039612081209459),(1374,129203019341938),(1375,131948845064246),(1376,15168364745),(1378,9335137985368885264541),(1379,68614547118448677620015218),(1383,559613884382768675350587162738),(1384,139102986633330),(1385,7600896253739697168406),(1386,127558516875438),(1389,129203220398110),(1390,2535603291075452371180973009010735),(1391,62128313196576),(1400,4243192539750297198647),(1401,7121289988699447361689),(1402,1053955574985515066),(1403,4169256924873861890073),(1406,1139544862318362829),(1407,14430052502),(1410,127558517194926),(1411,1085496718383489169),(1413,1080992565912526906),(1414,14564384972),(1415,119302380855327),(1418,1044959372928270542),(1419,14564294809),(1420,1053955570690605103),(1421,14832836817),(1422,11677851755),(1424,508942495779250208),(1425,995362593965752394),(1426,127557845917849),(1427,128655410675742),(1428,4243043903368260165654),(1430,1085434587788042295),(1432,50029859676174),(1434,131957099716662),(1438,1139539913106366621),(1441,1053956125748215946),(1442,864774697379110967),(1447,1053929184693141537),(1448,67078129066091),(1449,102258205515803),(1450,1080992565107310710),(1452,1139543212647899305),(1455,941365585442832528),(1457,102262501130294),(1458,98416425255046),(1459,1080992563630825496),(1463,124258102919302),(1465,124259244040358),(1466,1017931727178678406),(1467,16174915760),(1471,1053955575388168256),(1472,15167774855),(1475,119310904795302),(1476,8633859932003519160335),(1478,129207784546474),(1481,76171219020332286338302129),(1482,864759853837975584),(1483,1135035761441030254),(1484,105563720646689),(1485,1085496717980688557),(1487,14362271834),(1490,7600923336362504347663),(1492,837768498281513018),(1493,810742502202261534),(1494,864790096045736000),(1496,139102986633397),(1497,128656685785178),(1499,563008783400951834),(1502,121510397894802),(1504,1139539913509036205),(1507,16912711773),(1508,102265051127866),(1509,1139543212648366256),(1510,138550948315246),(1512,132506990690478),(1514,8855491084563197567006),(1518,1085496716369961130),(1520,562982392370028573),(1521,35738154893344),(1522,9335137998015416565948),(1523,132506319397033),(1524,783676366901207057),(1528,35737886392352),(1530,16175169712),(1531,139104060137653),(1533,62265509529859517418168362),(1538,131955220422710),(1539,927828388281180175),(1545,119311374590104),(1546,1425454),(1548,4501523517975896342554),(1551,8707921672960638042284),(1553,36876480659258542838472735),(1555,9298240006267967209642),(1556,9298244509318241714317),(1557,128103306305670),(1558,102264246067216),(1559,124806650757288),(1560,98967590600871),(1562,138548666654744),(1564,563012083009675324),(1565,896275155826376783),(1567,8855148803294063091727),(1568,14027399352),(1570,86869069873182),(1571,86869808209950),(1576,1053941280395296874),(1577,98967590625448),(1578,927840490828922958),(1584,132506319175848),(1585,127558516801583),(1586,132504641462417),(1587,517963990765346838),(1590,517946396499173398),(1591,1053944571010342955),(1594,71032730763038616022532234),(1598,1085495067438088337),(1601,83015275634702),(1606,1581102),(1607,806192165813674015),(1608,14362001441),(1610,8855301948225745174700),(1618,644064778452729887),(1621,8633940996796946661425),(1622,914281307998478367),(1624,833228057832972320),(1625,16174784685),(1626,968387732895309958),(1627,132505648365737),(1630,16376537272),(1633,562985691509096480),(1634,131957100494959),(1635,1139539912234213546),(1639,15637282870),(1640,67078129066031),(1642,1098999819476074648),(1643,132505111175313),(1644,132505044066449),(1647,35738154827808),(1651,138544371122208),(1652,8892168412026620747834),(1653,684615868742893592),(1654,139102717911193),(1656,1085466478256726161),(1660,131955220668463),(1661,716158662482206859),(1669,15571025977),(1670,58034268904477848517402656),(1671,129203220439070),(1674,510089330454377565565942497311),(1675,16175005880),(1676,117653784223767),(1677,35737886392351),(1678,4095469949128779497487),(1680,4239479217460481894408915371786376),(1684,72845418363038630533013646),(1692,508942496047685664),(1698,138554572234864),(1706,16375947417),(1707,66498779238544706291048588),(1708,1080962878159519856),(1711,70728027219221609805037674),(1715,139104395854029),(1717,98967926169768),(1729,1053944577990287390),(1733,98967590600794),(1734,138554170097787),(1735,563012083009314833),(1737,8855491099955487432747),(1738,1135035759562022942),(1741,102265185591326),(1751,711652309981650974),(1759,465519862336850895076083253388),(1760,869295894763380881),(1762,869298643206905946),(1763,7600409871577010921494),(1767,563012081935835168),(1770,1135009369000501275),(1771,8892384604052268900528),(1772,8892384604052201676945),(1774,9298212957725321977899),(1779,977399330868158606),(1781,7084234334675854352448),(1787,1139543211373068488),(1788,1080981568514555993),(1789,105563317993505),(1791,78617229123610),(1793,1134986278518628433),(1795,4243142982560129671199),(1797,9298240006262598221958),(1798,105563720712225),(1799,864793393237540897),(1804,55616380669045303061651592),(1807,56825306493165181198278796),(1808,644064778855604255),(1810,927847086958428193),(1816,36557907971070132391120708948521549968),(1829,8375758671996754477194),(1833,1085491769574605006),(1834,1135039612953837742),(1839,4243142982560129671193),(1842,3947959048583220944910),(1845,1053947876525031457),(1846,105563720204321),(1847,54408008319256844086534166),(1850,1053921484755968033),(1851,247715573772009497),(1854,1053947876122378273),(1860,8892195436922919960721),(1863,128656686456943),(1866,1085495615381930074),(1867,70728027169676516144496746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c67882e10315 0x21fa00ac0d3002a 0x15cc4b585530566 0x171201ac0eb01da) (w 0x63452880a5156a 0x542428487031e 0x74401a80e31502 0x12b40ae827d06fa)) (q (w 0x2b7c3764015822e 0x5467c812e806b 0xdfc60a837d0062 0x2c08b827d0116) (w 0x1e1c00f87728063 0x1c25684b315be 0x1dec55489a68083 0x262c73283ab0f02))) (q (q (w 0x1db43b98aff051a 0x3542ff800d0ede 0x1c020846f08d6 0xdfc60a837906fa) (w 0x22c034815d03a2 0xc4005811704fa 0x26bc1448a4e801b 0x17fc2b9806f15fe)) (q (w 0x59400a846f08d6 0x2c08b8031001a 0x361ef80368017 0x70a00aca390955) (w 0x2f4018c2b30b7a 0x33ec089800d002a 0x744001807d00b2 0x74458d8718802b)))) (q (q (q (w 0x14464a8930806f 0x8a46df817904a2 0x1640af800903a2 0x2f2020ccfb0226) (w 0x12ac00a80411472 0xdf40e8800d006e 0x1f4001837f06f2 0x2c67d811300b2)) (q (w 0x184c10e81c2801b 0x10405e40159856 0xde41be81d1002a 0x16403e800306fe) (w 0x33ec00684a50226 0xc405f40378016 0x129401b8015017a 0xc1bc81d1001a))) (q (q (w 0x33ec089805900fa 0x8bc58c400b8016 0x1c26a837f182a 0xf0c4fa400d9cd6) (w 0x26040068e4b0063 0xdf402480830006 0x71c38781af000e 0x4443cf8e750056)) (q (w 0x22c201bce7d1cd6 0x84a001c0030062 0x20c01b80031492 0x39d41bf8c150ef6) (w 0x2572018ce6b0f3e 0x1a6462888dd072a 0x2ec2298cd91a52 0xde02c81af114e))))) (q (q (q (q (w 0x1d4416882e31c3d 0x49440580be8083 0x18cc3f0404381e2 0xce426e85e10c76) (w 0x11c01085dc808f 0xdc02188dd1c3e 0x8bc1bf800d002e 0x1640208cfb00fa)) (q (w 0xdf401886a502be 0x39ac0d7800709aa 0x1e7c73a81c70e1e 0x74c58c400d9cfa) (w 0x3054006810d02ba 0x71c387837f045e 0x1e7c7358e7d1cea 0x3482006c4d5000e))) (q (q (w 0xc60728e1901ae 0x7600e8e97023d 0x15cc3dc84ff0fb9 0x7409d80f11016) (w 0x135405e80c70062 0xabc0178007045e 0xd8c1af8c51062e 0x5fa018c1af001a)) (q (w 0xbc018818500c6 0x6bc1af836318a2 0xad45aa402f801a 0x314418883970546) (w 0x8bc26a81af00c2 0x340178495000e 0x7600e892a8063 0x2ac394849b0871)))) (q (q (q (w 0x1dec00e813b06f2 0x4fc6af811e803b 0x1ee201bcdc10a12 0x12cc58d801d09fe) (w 0x1f7470f8195006e 0xe5c62882b501de 0x8bc26a81af1b82 0x340178495000e)) (q (w 0x76006831b0062 0x12cc17986890bd9 0xc6c6e0813f18a2 0x35c39487cf020e) (w 0x39470f815d01ba 0xbc24a8031003a 0x1dec0038c91035e 0x10bc37a401d801a))) (q (q (w 0x1c11784d5003a 0x1c11784d5024e 0x2d3c1bc800c803b 0x20943e7400d803a) (w 0x341bb8c1500f6 0x10d43dc83750f1e 0xde4394822f0992 0xdd43c7401d815e)) (q (w 0x33146528024805f 0xc61bc8729001a 0x112c6eb82a517d1 0x10d46ec87fd0da6) (w 0x3a3c3e783790e52 0x1e3c00e87cf0062 0x1e3a00ec3750596 0x343e783750bc6)))))) (q (q (q (q (q (w 0x1ca43bd801d0f8a 0xf2427b401d86f2 0x13ac3ad820512f6 0x2b1c3b087288063) (w 0xf2c39680690a46 0x10d41df84770982 0x7437a877b001a 0xdd44ea403786ee)) (q (w 0xdc11780ae8083 0x2e4c246896a8087 0x229c0338e5505d2 0xddc00680410086) (w 0x7437a80370f8a 0x3054006850c806f 0x3f401b87b906ee 0x7600e86f50ef6))) (q (q (w 0xbe3bd8447005d 0x19a2020c01d164d 0x1043c7801f0c3a 0x1f7421f801d0e52) (w 0x1dec00685ff005e 0x153405780370f72 0xddc60a80371492 0x345c17589e4803b)) (q (w 0xde26b8d16805f 0x1e72020c7391829 0x10b401f40438d0e 0x1a243c54047832e) (w 0x1ddc594878a8093 0x12e07f80cd0f3a 0x1361878d1d033d 0xfda027c30f1985)))) (q (q (q (w 0x1c5c397405187d6 0x1dfc242810480ab 0x16603085531966 0x356202fc1990269) (w 0x18662a887f0b3e 0x337a031c2911315 0x138c1a0807d8b5a 0x178c552407f8f02)) (q (w 0x1e7c40c878e8107 0x275a04ec7cf0ef6 0x2e7c3b6870309ca 0x27e01e86010cae) (w 0x1c42051cb0b015d 0x16743f040a58eca 0x27ac05740ab8fca 0x2f62dd803c8173))) (q (q (w 0x2fe3bd82f50ef9 0x30e30086b70d8d 0x1dcc061849709ed 0x16ec64840c38c02) (w 0x31e271841a818b 0xf2066c89317c5 0x33e07b81070152 0x4fc01580db023d)) (q (w 0x7945b9402b828a 0x34e0cb8e2481a3 0xf206ac59f04dd 0x13fc3cc40d7886a) (w 0x5a4004811a81b7 0x2340018845004a 0x9604a875e8007 0x236226805b18e9))))) (q (q (q (q (w 0x1e6204acb510f3d 0x2afc3b940dd8692 0x36e06d87a081bf 0x38e2938529130d) (w 0x2b12072c8b3029d 0xcfc32187030bde 0x28d43d040e98672 0x3ae3c1879f0f4a)) (q (w 0x1e2c0a58bc909b1 0xcfc272803a81db 0x345a01dc6c70e06 0x160458686251172) (w 0x3be469896b135e 0x29341128bfb1829 0x116c1428b5f118e 0x18444218bcb1092))) (q (q (w 0x375437f40f58afe 0x1b0a07fc7bf0db2 0x3d4077845f00de 0x65c2ff85fd007a) (w 0xbfc36140ef8a86 0x3d62a1843d08be 0x3be4ea80ef015d 0x210c36285f30ae5)) (q (w 0x2c3401741038afe 0x26bc66b858110fe 0x3dc059402f91a6 0x1304082ca4f095a) (w 0x17f401e802f0ae6 0x150c08181970bfe 0x37da017c0ef025e 0x29e413640ef961a)))) (q (q (q (w 0x23cc618829d182a 0x162c2058285041e 0x2b040778b771ace 0x3be41181fd032e) (w 0x25ac68b82a11171 0x150c49c80571ca6 0x228c13b82b680af 0x3d4086c8d312d6)) (q (w 0x148c411805701de 0xa9c6304057805e 0x2002077c96b19ae 0x3bc2b989390982) (w 0x2f1c29c40ef8a86 0x1efc03d85d481eb 0x1edc53687ce821f 0x12cc08787170f16))) (q (q (w 0xa141538c15160a 0x150c29a83ad12d6 0xbc291805701de 0x13042ff8104821f) (w 0x1fdc0878573025e 0xbc291805701de 0x160c618402f832e 0x4b453e89f113ba)) (q (w 0x150c008852114ba 0x1d543ac85f080af 0x25ac6b3810d042e 0x150c4a0888311a6) (w 0x1b141eb8288820b 0x17a4441810508be 0x32dc1a2410d8a86 0x183418486ae821f))))))) (q (q (q (q (q (q (w 0x2a5c07a41118bda 0x25740ef811103c2 0xea44b582851852 0x150c08680571486) (w 0x1832088c10f0966 0xe0208ac5ed062a 0x44408a887f140e 0x150c0cb88d301fe)) (q (w 0xff43e54111821a 0x47e68b83090233 0x47c01e80c31799 0xbc088843d021a) (w 0xbc088843d161e 0x65c744896a8187 0x1449d410d8186 0x160ec869f0252))) (q (q (w 0x21fc04f884f0301 0x275415682b3015e 0x11f400284990a86 0x1dfc26084850912) (w 0x30c08685730bd6 0x9ba002c02f00ae 0x2d4c4ba402f8bfe 0x275430c86c70ee6)) (q (w 0x43630c806e8187 0x2754088c6191809 0xbc3be411f800a 0x18643b6412393aa) (w 0x49e30c8b52824b 0x19a427080f90d19 0xec207cc4bd0976 0x109438183e71552)))) (q (q (q (w 0x8c414141299662 0x12bc06485310e6e 0x1e43f980f70216 0xa6c094806900ea) (w 0x1b94035824313da 0x124c2ff873501f2 0x38c27b80af0a96 0x4ac30c87768257)) (q (w 0x20b44ea8125024e 0x12b4064823c824b 0x28a424980f70216 0x484094807500f2) (w 0x182c2fa81c313da 0x1d62ff87350eee 0xc7437280f90459 0x17fc3bb873500ea))) (q (q (w 0x2bc071882d0c26 0x48c4ea8125024e 0x193400280c3023e 0x4340cb838113aa) (w 0x1d64ea844313aa 0x1e2c03ccab70f29 0x1e54189876c8187 0x18643c040c98f16)) (q (w 0x2adc017877681c7 0x275403a811101c6 0x27a43c3402f800a 0x2b44264842a80eb) (w 0x1bb2071c4670026 0x25b4264833902ee 0x10fc05e801315a2 0x26cc03a815701c6))))) (q (q (q (q (w 0x172071c9d5180a 0x24b4349405d8026 0xf9c4ea801301c2 0x1e3c05e878b0f0e) (w 0x2b4207cc9d50eda 0x436009810b85fe 0xf44eb84dd0215 0x1bc207cc0f9021a)) (q (w 0x4c02e896d0cb6 0x4365cf80d48217 0x1edc3bb87d10216 0x27541de80e301f2) (w 0x209c20e883a81c7 0x3e60ab843f0fca 0xd043f980cf07d1 0x1d407c895b0f7e))) (q (q (w 0x1dea07ccc051366 0x138c336803d0152 0x1df407b8341085a 0x2ce0cb80b30f02) (w 0x12ba085c2f71141 0x1f8437d84c91876 0x1fcc07b80cf01fa 0x21bc06a41118216)) (q (w 0x1efc08589d50222 0x1e4059810b0fca 0x1e64ea80e301f2 0x1d1c5b2846f0bbd) (w 0x14ac1d58b8d047e 0x14843fd80a90046 0x5dc2d784be8167 0x13ac274822d0682)))) (q (q (q (w 0x2cc3e785790cd2 0x275406a8805182a 0x124c3c587d10f9a 0x1f543e8810d0eee) (w 0x275407c80790f6e 0x16002802f01c6 0xbe55d84c50fd1 0x127a03cc49f0755)) (q (w 0x148c07740b3898a 0x291206ac5430206 0x70c18a8bf50b1a 0x1bc40f8d170542) (w 0xdc3c040e38a86 0x23bc24c403780de 0x3be2a182a718ca 0x1dcc3b688e11919))) (q (q (w 0x143464640f98eee 0x241c486410b9b8e 0x4362f4869312da 0x74646807b1185) (w 0x75c6e0801a8223 0xc6c3848b2518aa 0x2f8426486e30d06 0xbec08887bf0dda)) (q (w 0x3dc06780fd05fa 0x6e009810d0216 0xaa43e580750cd1 0x1d652c85411752) (w 0x1e1c0dd86c91332 0x4343ca878b09c6 0x1d4364410b8026 0x7437387ed0992)))))) (q (q (q (q (q (w 0x138c08580cf01fa 0x4343c587870f2a 0x6c05740758026 0x275405e89d500ea) (w 0x1d61b386788037 0x3e4109801b01f1 0x3460f580d08037 0x3e60cf88bf09ed)) (q (w 0x1a443388250dcd 0xf421a88450992 0x42e07b810701fa 0x44621a84c105b9) (w 0x175c03784350885 0x48600d8213023f 0x2d8c3c08075013d 0x78c18d8777085a))) (q (q (w 0x1db40908197007a 0x21145a98dfe80eb 0x76c00d80f700ea 0x27e4ea80bd00eb) (w 0x67c00d810b00e9 0xefc23b83cb00d2 0x2c7200dc01b013e 0x7f4241407586ee)) (q (w 0x15145f383b6813f 0x42e52a8786817b 0x48600b8b650bbd 0xe3441e8abd031d) (w 0x5c06c80b08247 0x3c4091813e824b 0x14843ef87e703ae 0x3c409287e681e3)))) (q (q (q (w 0x2c741cc801c81e3 0x1a3c6ff81108247 0x1f443c885e3007a 0x30542d0877d0cb2) (w 0x6c220801b06ee 0x148c1bb8e54824b 0x78c0cd412780ce 0x26440cb8775136a)) (q (w 0x49c1bb8c150902 0x2c92093c1250a86 0x3f401e86ed0992 0x169c3b98ad3020e) (w 0x4942a18127191a 0x196423341258036 0x30542d081230efa 0x11041bb801b024a))) (q (q (w 0x216400e41238036 0x49400d8377163a 0x15c52441278246 0x49c1bb8c150253) (w 0x6e00d81250246 0x224062c0070189 0x180431b41238036 0x49e143801a824b)) (q (w 0x912095c9d50245 0x196408381a104ce 0x324409585a104fe 0x305400d8089000e) (w 0x324409280888267 0xddc0994125800e 0x4ee58e800c8267 0xc24132834b072d))))) (q (q (q (q (w 0x172a09ecc6d0906 0x55c6c58dc515e6 0x4f209fc1af032e 0x32440838601035e) (w 0x4f60448623000e 0x160c09e813f0295 0x305466c82b51386 0x6c09981250276)) (q (w 0x6c0078124827f 0x4fc44e813c8283 0x30542d38141056a 0x6c0998125032e) (w 0x12cc367412586ee 0x96c281878a827b 0x169c3c3845319b2 0x305415a813d024e))) (q (q (w 0xe3c0de83770d92 0x6bc0cb812507da 0x4cc00d80071922 0x49e132832a824b) (w 0x4ce09186270039 0x21e043843116dd 0x2ea078c52101e1 0x18bc1d583a1010e)) (q (w 0xd9c1a38087811a 0x153442d896f0a42 0x49400d81230c52 0x48c0de8c2c827b) (w 0x4f61bb801b027a 0x2c441e82e30055 0x1c1c53e898105a2 0x19437b8659011a)))) (q (q (q (w 0x278c45385a10372 0x1c0d78197182a 0x4f41bb81250036 0xac220812a8057) (w 0x19629080bc8057 0x4cc29085511799 0x1c64880890c02 0xddc01581250036)) (q (w 0x52c07885ca811b 0xeac253819702ae 0x4ec03285210e62 0xac092801b011a) (w 0x2f40938306817b 0x1cc41d587e70582 0x324404481070c02 0x148460a8653000e))) (q (q (w 0x6c046813b00ca 0x4ec02b81250056 0x23401581250036 0x2084091402b86ee) (w 0x16ea032c01b0276 0x1e444ea808d8b42 0x1c6488089017b 0x48e60a801b0056)) (q (w 0x148425380f1010d 0x494032812300ae 0xfb41c781bd0d92 0xddc015801b032e) (w 0xae1a487868037 0x19600d83791b35 0x21e086840b0801 0x12cc00d80550e4d)))))))) (q (q (q (q (q (q (q (w 0x11dc0438379086a 0x15630085ff007a 0x6c043ca150e55 0x1d603a801c81e3) (w 0x36ba033c06701e1 0xf43ba887d136a 0x21c39384810a86 0x2bc0338a1b0036)) (q (w 0x1d400d806500aa 0xde40328055015e 0x1bc2fe80d680ab 0x6c02a866480cb) (w 0x1c8c1a4884c80ab 0xde451785ff00aa 0xd2439140678036 0x343c01386a280eb))) (q (q (w 0x432043c3790036 0x9c057886d0026 0x191c39740d78036 0x1c8c395872701ae) (w 0x6c38e801d1b06 0x1c740438d83165a 0x19c1bc884d004e 0x6c33280550036)) (q (w 0x9e3478110803b 0x15643d816d0acd 0x822033c7e30df5 0x8cc60a408784be) (w 0x3c612f87f481af 0xe02086c25f056d 0xa0460a412384be 0x2460488c14824b)))) (q (q (q (w 0x305204bc0971829 0x97c45341278536 0x4ce44f8c148257 0x305209ec25f1171) (w 0x97c415413f8ff2 0x50e12f8b048283 0x2dd20a2ca311829 0x97c60f414b84be)) (q (w 0x56e4df8c14829f 0x30520aec25f1ca9 0x2f0460a415f94de 0x58e4428c1482c3) (w 0x1cb20b4c2711829 0x97c5e8416b84be 0x5be12f8ace82db 0x2b520bac25f18e9))) (q (q (w 0xa8460a417984be 0x5fe4f08c1482f7 0x2e220c0ca6b1829 0x97c0d2418584be) (w 0x62612f8398830f 0x30520c5c6251829 0x97c1db418d8532 0x6665ac8c148323)) (q (w 0x305209dc25f0275 0xc60a4025804a 0x3be0778c148007 0x3242071c0e31829) (w 0x179c307419b800e 0x1e9c56d41a18a92 0x740cd86010036 0x169c0ce800e834b))))) (q (q (q (q (w 0x323400e81a50b42 0x4ec3cb400f8036 0x66c300801b001e 0x3e1bc8c8d003a) (w 0x3e00780890039 0x12cc25c84350269 0x760ac81ec8037 0x566007839b0d61)) (q (w 0x67633b86e31511 0x67458b84f10051 0x6761878e5e8053 0x56600781590e3d) (w 0x69614a8aa10fa1 0x10da0d4cdf90e2d 0x17dc74a41b18ac6 0x1bc458b860f0c26))) (q (q (w 0x178c3788b1700f2 0x41c3708c6d0612 0x1e24080804880f3 0x4d20dac1350dce) (w 0x1ae45cc415982b2 0x1b2a0ddc0a10373 0x1ae438e41bd8016 0x70e66887a08383)) (q (w 0x4260848201060d 0x8c054833302dd 0x89c00e416f8a42 0xc2c0848325064e) (w 0x2ba00eccc3061a 0x20f44344109811e 0x71e29087e70162 0x4d407e806b0dd1)))) (q (q (q (w 0x17fc1cd86b10606 0x7460078783058e 0x2c5c09a804b0dd1 0x2b7c3cc898308ee) (w 0x744184857d0966 0x3c0af8161175a 0x1e642cf861883a3 0x3f437484c9086a)) (q (w 0xe6c3588303026a 0x1e0c16385ff13aa 0x14b43b541d3801e 0x132443888470be6) (w 0x76e3ce892103af 0x76c0f2c0190269 0x7440e983090f3a 0x48c3c1871f0f42))) (q (q (w 0x17fc4e741d1801e 0x76e4c1847683a7 0x1ac163825d049d 0x76c00280610216) (w 0x4ba030c5ff001e 0x178c6c541e78bfe 0x16d415841e99752 0x1f6467689830966)) (q (w 0x1e2402586e683d7 0x31b4025c135001e 0x41c0f381e903d6 0x5840af8061026a) (w 0x1b740f18c6683d3 0x260c0ed87d9026a 0x2eac393863710e6 0x7442ff81e90e3a)))))) (q (q (q (q (q (w 0x3c091816102be 0x7b67378ba883d3 0x7ac25985b51689 0x41c0e981ed0afa) (w 0x57c0078061026a 0x1c8a030c30902c2 0x1f64259898315be 0x1cac5d586dd0afa)) (q (w 0x7a4184830f00c2 0x3c091815f02c2 0x249c41a406183a2 0x17d4586882d1762) (w 0x1ecc0bb803483a7 0x15f419c83510966 0x23cc2f28641080a 0x17d403581d30b0a))) (q (q (w 0x256423f8834806b 0x2c3441683ab0be6 0x1ac204838680d7 0x7a62c380d70ae2) (w 0x97412784c90d05 0x1041df810b058e 0x75c12741eb8bfe 0x7a46638309061e)) (q (w 0x7ac61780d700d6 0x2ac201ac1e7006a 0x12c3ec875d09e2 0x2aa455841d78bea) (w 0x12cc2a485b50e1a 0x283c184857d0c1a 0x17d40eb82c70a02 0x18401a8135020e)))) (q (q (q (w 0x75e007812303a2 0x3b42328b231679 0x275470380ed8f16 0x161c2b883e5026a) (w 0x744030803501ae 0x184a0f4c00f0246 0x1c220d0cb170342 0x7ae6638405167a)) (q (w 0x7ac0d087f31689 0xe42cf80ed0a02 0xf940f381e90612 0x27542c380d70ae2) (w 0x18401a8135020e 0xe6007812303a2 0x12c23281dd0d05 0x4d408385ff0f16))) (q (q (w 0xd409a810718da 0x184c259855c8097 0x1041d6804b0612 0x75c01c8c2f0a96) (w 0x3c0918035026a 0x21ca01ac06103a2 0x23cc31b840506a2 0xe62ff81d30b0a)) (q (w 0x1041df88730c6d 0x21cc13740418bfe 0x30bc06b806b198e 0xe62ff80390082) (w 0xda43ec85850c81 0xe40f240418bea 0x18401a871d0e4e 0x3c09189d503a2))))) (q (q (q (q (w 0x21fc2fa86c4806b 0xae42bf81991086 0x3c09180350a86 0x275400781c2806b) (w 0x152c58a89dc8073 0x1ae40ed881a8097 0x844161406193aa 0x1ae2a585370a6a)) (q (w 0x1f646fc87a30d11 0x79c2d08d590fa2 0x4d40a7858500d6 0x15242f3883e80d7) (w 0x16c4631856d080a 0x7e40fa85870f36 0x1ae42ff806100d6 0x6ac2104061806a))) (q (q (w 0x168467c8173004e 0x17fc4ea80af0d72 0x1e4457887d080d7 0x4d428d81e70b42) (w 0xd403086b900d6 0x4f417f8d1680c3 0x2f2c4218103087a 0x1ae403085430572)) (q (w 0x48a01ac00f006a 0x6fc5d540618212 0x38343388041175a 0x10635c815f02c2) (w 0x27542ff800f00c1 0x10601a800f0082 0x214035c0191cd9 0xd40cd800f0d72)))) (q (q (q (w 0x2754007804100c2 0x1e7201ac0350bfe 0x10600787830032 0x3c3c180050e39) (w 0x30ba030c00f010a 0x1a0c68b89e505d6 0x41c20f86e70966 0x1e1c38e808506a6)) (q (w 0x138c49a40ed801e 0xd44ea87950f16 0x1f546ea8c188207 0x3c68689b70e5e) (w 0x40c163803513aa 0x309c11286b9026a 0x173c3ea4109806a 0x18c018807c8333))) (q (q (w 0x1d1468c8be30616 0x17fc3e887cd0e4e 0x64018c341026a 0x17fc6868199026a) (w 0x18e28d82c7026a 0x275400781090d72 0x4d41f28103006a 0x55c50d89d08213)) (q (w 0x1ae473684651832 0x3c1f281030212 0x42609a803513aa 0x55434a84450cd1) (w 0x55620c81071452 0x21f425b84b50382 0x138c3c8878d0aae 0x4d43c580350f2a))))))) (q (q (q (q (q (q (w 0x1ae4042415788ee 0x3c0818157010b 0x18a0abc477026a 0x15ac0ab86b900d6) (w 0x11dc09a81e70212 0xd42cd89d5001e 0x32608580c880d7 0xcf4155807d0f65)) (q (w 0xac416c887510e6 0x3244ea800f03ce 0x1ac03ec6b9006a 0x6fc04788728193) (w 0x1ac06481e710ea 0x3c444406b801e 0x219425989c88193 0xc43ea4109886a))) (q (q (w 0x4d468680318bc6 0x3c0f380c90212 0x5141c283eb13aa 0x6e435c803500d6) (w 0x1ae035800f028a 0x10e00788750085 0x10c30c81bf10e5 0x1862021c19b13aa)) (q (w 0x10e0218157811e 0x2754007806b00fa 0x1e442d081e680d7 0x1f44550872a8357) (w 0x79c2d087a10fca 0xd42ff800f0356 0xb1c2ff801c8387 0x24c0b3401d8682)))) (q (q (q (w 0x1f4400e8135004e 0x1f5c3d081650fca 0x6ac30c85a10e96 0xd44ea800f0386) (w 0x18642d086748127 0x24c0ab89d5001e 0x206c049c9d5001e 0x5962ff89d502af)) (q (w 0x17fc4ea815700d5 0x345c3418ab280d7 0x12043ba81b5162e 0x286c445415780d6) (w 0x1a1428e819900f2 0x3c0f38d0d0b52 0xd42ff89d50aae 0x4d43ba84190b56))) (q (q (w 0x55c163806b0902 0x3c05081b90d72 0x2d40c7407980d6 0x62c4b5848f0326) (w 0x2c341d5817b13ca 0x1b0a017c0b3005e 0x150c01783a91332 0x138c4bb88930672)) (q (w 0x3b43fb402f801e 0x106c0a3802f026a 0x1e0c03589d500c2 0x138c03c8787001e) (w 0x1ae43c580350f2a 0x1e641cd80c6805f 0x3c38f87a50f3a 0x62c10186c280c3))))) (q (q (q (q (w 0x60407f40b38a86 0x2f1c37d80b3162e 0x1f546ea841b04ba 0x1ac2ff872f0f7e) (w 0x79c030802f058e 0x2d64ea803500f2 0x12cc2648d19083d 0x1b8438686f10166)) (q (w 0xb1c39387b717c2 0x3b6271888a818f 0x79c03080b5018e 0x1e4035803513aa) (w 0x2ca017c6b9005e 0x38343388181162e 0x1e401786b91732 0xbe0358035001e))) (q (q (w 0x345c341831510fd 0x37ac3ce4061962e 0x1bcc36f801c80f3 0x19c03c819d0de2) (w 0x1dd40ab813500c2 0xd44ea800f0902 0x12b200ec02f00d6 0x13240898067949e)) (q (w 0x17fc4ea87ac8167 0x2d600e802f006a 0x31e3ce88991141 0x18426483a90d85) (w 0x275401540ff8a86 0x169c4ad888a8057 0x2d4063802b015e 0x17fc4ea800f003a)))) (q (q (q (w 0x76017806b006a 0x22c0bc81b1135d 0x38346fd8c7d08a6 0xae2a1877500c2) (w 0x18642d3808f1c49 0x1ac017801d0056 0x42200ec9d5001e 0x3432015c47707d6)) (q (w 0x1e0c01581350d72 0x12d40aa402f801e 0x4d443e8103096e 0x51435c84770e3a) (w 0x1e543c5838509c6 0xd42ab878d0f22 0x1f542f1872e80d7 0xc60188134816b))) (q (q (w 0x1c9c50d846507fd 0x7406b80b50062 0xbc0578063026a 0xd4015806b0bfe) (w 0x24c35c800f13aa 0x10f401a80c28057 0xbe00e802b11a6 0x1044c580190fa9)) (q (w 0x95c1428135005e 0xac2c189ef0902 0x1f200cc01d006a 0x102015c01902ca) (w 0x4dc09a819501ea 0x32f418f84c90272 0x117c36185fb0966 0x95c15682531576)))))) (q (q (q (q (q (w 0x160c4f78cb30a0a 0x64015854311a6 0x7d40fc8035001e 0x273438f4019803a) (w 0x1e7435c84e308ca 0xd400787830f4a 0x212015c0190336 0x342c472402f801e)) (q (w 0xe4c0fe83ff0a5e 0x11940a2809b162e 0x2e640b8818d1436 0x6fc06b819b1cda) (w 0x115a018c1cb0416 0xac0178031011e 0x6400e8035001e 0x37ec6ab81c48057))) (q (q (w 0x235c22982531576 0x234c4f78cb30a0a 0xd4007802b0126 0xae00c81af003a) (w 0x644ea800f0085 0x4dc65e402f8056 0x117c0ca85fb0d86 0x94c55d8dfb038a)) (q (w 0x27bc6598505055a 0xac017854311a6 0x740fc8019035e 0xeaa00cc035001e) (w 0xe1439d81450722 0xfec1de817f02c6 0x47200ec0190a42 0x1e4400e85a10312)))) (q (q (q (w 0x298200ec01913aa 0xeaa015c6b300a2 0x2a41c88a530266 0x5fc0b18e0b0242) (w 0xbe29083fb02b6 0x62409a86010071 0xc600c83bd005e 0x69401accd10fc9)) (q (w 0x62409a86010062 0xef44ea801d005e 0x7600c8557188a 0x3c3c1810b0009) (w 0xe63f9879c8063 0xe400287f30561 0x7401880cf001e 0x7600c8557188a))) (q (q (w 0x1e843ce85a11141 0x73c38840398f4a 0x26c416089bb038e 0x2c44c0801708e6) (w 0x1f943e881730352 0x4d405e85bb0b42 0xef44ea802f02de 0x10600e80190a42)) (q (w 0x472021c6b90039 0x104021816f19f2 0x7600c89d5003a 0x241c881750755) (w 0xea42cd814e8083 0x2604168847303f2 0xfec01780410162 0x36a020c521077a))))) (q (q (q (q (w 0x1040cd860113aa 0x64007801d000e 0x642ab8c45037e 0x10440d86b9003a) (w 0x18044ea8019000e 0x43a00ec01d0336 0x17ac53e83ab079e 0x4435987c9025a)) (q (w 0x64290801d0a86 0x12cc04d84288023 0x1e8200cc4350222 0x17fc007801d812a) (w 0x2d9a021c01114ae 0x44404b888f04ba 0x33141fd85ff073e 0x15d444740518a46))) (q (q (w 0xb1c02881350e86 0x440f380431616 0x6fc44740518d72 0x10c02881e70d72) (w 0x16743cf40438022 0x20c09a40518f42 0x167435c867480c7 0x4ac057406b801a)) (q (w 0x17fc52b804300fb 0xb8419a40438022 0x10c008887b00aa 0x275400880a2810b) (w 0x1da432d86e6811f 0xc421a84770992 0x180409a86b90e3a 0x3c3c18043011e)))) (q (q (q (w 0x23c6c680a2811f 0x144437340938022 0xefc26484c1100e 0x3c3c18031086a) (w 0x2560498601026a 0x28e1df83cb08ed 0x30e43c54097812e 0x2c0db86c88163)) (q (w 0x25c3c380b11126 0x3c3c180950e3a 0x1e4404787950af2 0x180409a80110f1e) (w 0x3c091408f8126 0x25656384348127 0x34e419c89ad1225 0x24c04a8787012f))) (q (q (w 0x10cc30081350196 0x3c3c18043010a 0x1e2a04ac08f0f22 0x10d4058c4b30e2e) (w 0xc46688601026a 0x4404a8d8d0f2a 0x5aa018c791011e 0x11dc21a83a9158e)) (q (w 0x2d44e58786816b 0x1c746688601026a 0x36343ca85790062 0x443c78043012a) (w 0x23c3c8800f0f06 0x4400784d28063 0x18040088b0b015e 0x1caa018c0310336))))))))) (q (q (q (q (q (q (q (q (w 0x101c09f408f8d72 0x2ec5548a470c7e 0x39dc37440958136 0xe9400c405d80ba) (w 0x21ac1cd805d08ee 0x10c4ea800f003a 0xda462840198022 0x250433c854b06d6)) (q (w 0x16746558bf10612 0x17a40078095025e 0x1200ec0430022 0x9ea02ec00f198a) (w 0xcfc0bb86f5073e 0x4bc2ce80a50292 0x44018805d003a 0x11bc55a401d8032))) (q (q (w 0x24409280d1118a 0xefc21a82210796 0x4d4065800508ee 0x6400e86570c02) (w 0x6602185e9001e 0x1b0200ec6b913a5 0xc25986dd0a2e 0x1ae41df8435073e)) (q (w 0x38447188f48123 0x7443680910e46 0x275400c888f0e52 0x4404286b90a36) (w 0x1c1c01240198086 0x32c21a8de70cb2 0xc200ec6b90e56 0x17400e81350106)))) (q (q (q (w 0x1ae4395800f0f42 0x4bc02180110032 0x17400e81350c02 0x3c00c87a10e56) (w 0x6602180110d72 0x6400ec06b0189 0x6600889d5001e 0x6400781970245)) (q (w 0x4d43008278804b 0x27540078123016a 0x4400c812b0086 0x1cac04b872280d7) (w 0x4c56840838e3e 0x7e300801f026a 0x364c3dd89710fa1 0x20c00f8cd10fba))) (q (q (w 0xc4007802500d6 0x21428d804313aa 0x4ac06280110032 0x6600889d50032) (w 0x3c00c801101d5 0x961cf8922803f 0x1e643ce839b176d 0x1ae4435871f004a)) (q (w 0x443cf8031003e 0x7e00780190f4a 0x96003886b015d 0x440288d8d003e) (w 0x2e5200fc00f0032 0x65c68a84350966 0x1e9400f80af10d6 0x4400c8d8d00a2))))) (q (q (q (q (w 0x202035c00f0062 0x1e644ed828f037a 0x21ac035871f016a 0x1e846c68043015e) (w 0x1e9400880510f3e 0x9400f800f0032 0x646c6800f00a2 0x2ac057401f8022)) (q (w 0x9600880191b1a 0x44028c019172d 0xe7c02786f480d7 0x3c04e404f998a) (w 0x13c09a859d0022 0x7c012806b0b3a 0x3112027c0110062 0x10c2ce804f0d72))) (q (q (w 0xe7c031404f80d6 0x440358cc50062 0x1ae35386f680c7 0x13c012801f00c6) (w 0x1b42012c04f011e 0x11247018865195a 0xc25984f7087a 0x3c00283bf086a)) (q (w 0x195c00f80190022 0x9435c8601026a 0xc064404f8062 0x4d400c8011077e) (w 0xe01286b90c02 0xc3918a1b0a49 0xe35c8019009e 0x1cac002839f00d5)))) (q (q (q (w 0x180409a80030fca 0x3c01286570d72 0x142001c01f0032 0x9600180110256) (w 0x1bec39785110795 0xe7c05a8477077e 0x1aec345820c809f 0x14942bd83cd08f2)) (q (w 0x1efc2cc89cb15be 0x1f843ed8ddd009e 0x4409580190086 0x4d4001801f051a) (w 0xa344c580250c02 0x96001801f0062 0x2d437b86a70e55 0x1f9400f8043073e))) (q (q (w 0x28443e840438032 0x174395800b0e22 0x180409a80430f76 0x1f7456e890504f2) (w 0xc400780250fca 0x4ac00f80191b1a 0x72001c0110006 0x646c6800f00fa)) (q (w 0xc0cd86010022 0x2bc00888208007 0x126c08380f88033 0x7fc24084b3026a) (w 0xc38e80050832 0x7635c800f0f06 0xb943b4826b0a9d 0x21ec02a82df05c2)))))) (q (q (q (q (q (w 0x6845868052803f 0x5e42c5881f0422 0x150c29b816d1382 0xc624080fa804b) (w 0x148c0578601026a 0xc008801d004a 0xc2465e401d93aa 0x21fc0fe85f511ca)) (q (w 0xae4291815f0a6e 0x2cb400e40438a86 0x1b9a00ec9d50006 0x2c3409a80430e9a) (w 0xc543ac88f30b16 0x17d44f28cbd07a2 0x14d40b483ad10fe 0xae40088523004a))) (q (q (w 0x22ea021c0030a86 0x7643aa847d0eb2 0x283c50c82c103fa 0x150c4a083091106) (w 0x1ae433d8031026a 0x14600180430572 0x2504184826117e1 0xc540fd40538a86)) (q (w 0x40416086f50b1e 0xc2415c83050602 0x1442d2879f00a6 0x10c4a08031026a) (w 0x3c00e86570a86 0x2bf200ec0030022 0x3832028c3a50eb2 0x184062813b0d72)))) (q (q (q (w 0x10c2f4888300a2 0xae44ea801d0a86 0x760018011001e 0x1e0a021c0a101dd) (w 0x3634001800f165a 0x702029c011003a 0x111c09a8481000a 0xc00780190c02)) (q (w 0x10c0dc405580a6 0x3c0f38055000e 0xc7a003c003003a 0x28dc10b85d1154e) (w 0x2c43e58d1713ca 0x1e5424080050e3a 0x643008447026a 0x5742918053001e))) (q (q (w 0x4400e8003000e 0x1b2467484988033 0x3c70781cd022a 0x57429180530a86) (w 0x4400e8003000e 0x18410540438032 0xb40e582ad08aa 0x26bc5fa828515ba)) (q (w 0x340218a910aee 0x1c0ae851b0032 0x746c68003001e 0x562003c0530022) (w 0x29da00cc0030902 0x138c23285c70ab2 0x41c024878b0966 0x36343c787950e3a))))) (q (q (q (q (w 0x120409a8007003a 0xb600185430022 0x10e291809f1045 0x10c39780ed0e4d) (w 0x4d40038657005a 0xc00e80190902 0x13b44bb402d8022 0x21fc08a8c128087)) (q (w 0x234c08783891486 0x7d471840498a86 0xc12381e1063e 0x33400781df003a) (w 0x132c2448cbd0612 0x235c3bf85eb090a 0x6401680490896 0x7400784810142))) (q (q (w 0x2eca00cc0030022 0x60c5bf8af501da 0xc008800f0032 0x6635c8007003a) (w 0x64001800f0375 0xb435c8e24805b 0x3c00c800d0b46 0x1f3a006c0070022)) (q (w 0x1e7c3c787e101da 0x3c00685a50276 0xc003801d0022 0xc2417f867c8007) (w 0x1b1c14b844917e2 0x2b451440078136 0x14bc1c9400d862a 0x291406b8161024e)))) (q (q (q (w 0x183c3058945001a 0x51405d83ab0be6 0x2ec452240118e36 0x57c1fd81611552) (w 0x1db44ea8c228033 0x10d409a87770e36 0x1b9200ec00300de 0x253c3098a45063a)) (q (w 0x10ec0a9852d167a 0xec00c801d07ca 0x16745a981350022 0x1ddc02f8b350efa) (w 0x1db438d84350832 0x1bc4ea800f0ede 0x342be40118006 0x347108010801b))) (q (q (w 0x1c6c037877716a6 0xc007876f0eda 0x10d43bb805f00fe 0x1dbc3b6877d00de) (w 0x1ae44ea8003001e 0x461de802e801b 0xda432e8d551825 0x2b444838a470e06)) (q (w 0x275c26e84e512da 0x1db4051803d0eee 0x1c2f48003166a 0x443be800f0ede) (w 0x174a003c003001a 0x1dda00cc003001e 0x26c051803d008e 0x1c3c080bf0032))))))) (q (q (q (q (q (q (w 0x340088b35001e 0x22400180b70006 0x15a401b40078006 0x1dbc003841900de) (w 0x36001876d001e 0x2c5c21e89ff0dc9 0x7fc2f4810500a2 0x16ac667800d0832)) (q (w 0xc240803d0142 0x1dda006c007001e 0x34008c78101da 0xc3b6876f000e) (w 0x1e0018089001e 0x36034808b0491 0xcd200cc1890081 0x24c003401d8ea2))) (q (q (w 0x331c65a80f0805b 0x9e23b802707d6 0x2b42017c5a10885 0x1a5a01dc9b1177a) (w 0x1a5a020c4190eea 0x502023c41904ea 0x3c3b74049894e 0x262c3c040518006)) (q (w 0x1df42d0811e80a7 0x1c00c80070006 0x7600e82d08033 0x2d400e803b03b1) (w 0x291a00ec007005a 0x2aa40e78ad11826 0x17a40d6814d0e06 0x5c06c81d88077)))) (q (q (q (w 0x1ddc5a1803a802f 0x245438017001a 0x1e0403280b5003a 0x31bc3bd8295015e) (w 0x3c3b7876d0efa 0x4ac01689d50006 0x42004c0070032 0x1db4007876f008e)) (q (w 0x3a45f1400d8006 0x150c65e87590612 0x17a400f851b01ca 0x275420c856900de) (w 0x31bc3b6800f0ede 0x1c001877b0b4a 0x1dbc3b6800d0022 0x2240048003001e))) (q (q (w 0x37c00240078006 0xc007876f0e36 0x3635c8009800e 0x2c38185890eed) (w 0x118c21380710d8e 0x1db425784ad075a 0x2e00180070ee6 0x280c2a483b907c5)) (q (w 0x2404079401194be 0x1c0c2be8aa9031e 0x2c8419c833f0612 0x69c00a80111a72) (w 0x2c08b81130346 0x1dbc037876d14be 0x33e40298003001e 0x1c602828d0eda))))) (q (q (q (q (w 0x34007876f0efa 0x3342004c0030012 0x24017400b8bfa 0x34001877d0bae) (w 0x262c04b87808013 0x1c001876d0ee6 0x34028828d0012 0xc04480030efa)) (q (w 0x1c00780048013 0x36001876c800b 0x24001800f01c5 0xc0068051006e) (w 0x169c3b9400d8012 0xc0068051000a 0x39c0bd400d800e 0x2582008c0090006))) (q (q (w 0x25ac3e589390a42 0xc02880050022 0x460048543000e 0x4409480050edd) (w 0x1c001800f001a 0x32cc48f40058012 0x150c33d888311a6 0xc002871a801b)) (q (w 0x1ae4002c0030112 0x2f9405983c68023 0x234c659853b12aa 0x50c43f80870a46) (w 0xbac2a180070d06 0xc0378d1713ca 0x5f43bb40158012 0x27542d5800f002a)))) (q (q (q (w 0x1bc00480050022 0x297c01e40158006 0x540d9800300de 0x1c00187730b4e) (w 0x16008800513aa 0x14004800700ad 0x1e044be8024800b 0x143bd8c6f01da)) (q (w 0x1dbc00487770022 0x1dcc044876d001e 0xc84001c003000e 0x1e1ba8002800b) (w 0xa004c3570005 0x1d5c001400f846e 0x561be80028023 0xa00bc32d0005))) (q (q (w 0xd6c0014019865e 0x7e48a8002803b 0xa016c8cf0005 0xc8c001402f97ee) (w 0x16002803e806f 0xa01dcb9b0005 0xb3c001403d8f26 0x11e2838002807f)) (q (w 0xa028c0c10005 0x104c3ce40038ef2 0x2e7a029c79f0d96 0x1609a886f000a) (w 0x940954055815e 0x17629180110392 0x440518b810295 0xeb4502861480bf)))))) (q (q (q (q (q (w 0x92031c011095e 0x42032c0110a46 0x1bc031406b85f2 0x4d464187730ef6) (w 0x29fc3bd806b0bfa 0x17c005813480c7 0x44032877d00c6 0x17438d8a7f0a46)) (q (w 0x10d4476813480bf 0x1dec2d2805f180e 0x176008805d00de 0x21da02fc2b90cf5) (w 0x4402f872b0066 0xeac00c88c680c7 0x4f42f9866b1882 0x150c06a86c5021a))) (q (q (w 0x15fc0128bf5135e 0x17400380110572 0xcc40d80108033 0x6600c80658bfe) (w 0x440518a25004d 0x441b987a0804f 0x346a035c041000e 0x217c37b81a10612)) (q (w 0x30fc35a861904c6 0xcc098806910ee 0x44013804100d6 0x6403185ff00ba) (w 0xeb421f85188033 0x1bc00180f7095e 0x32c40d040278022 0x4d42fe83728083)))) (q (q (q (w 0x9e0088773004e 0x35ac363898d0ae1 0x2fd406a8a85005e 0x169c013877d0afe) (w 0x1bc02e80110ee6 0x1df2013c0190e36 0xcc0ff81350016 0x440138419086a)) (q (w 0x2e003801900de 0x19a00ccc47015d 0x3dc07e86ed0992 0x4410985a7033e) (w 0x9e032800b0262 0x169c2ff800b0589 0x9e00880270e46 0x1862017c61707b1))) (q (q (w 0x2c03d87bf0c2e 0x18202ec011004e 0x98c42f86ed153a 0xbc2a18b0700ba) (w 0x1efc53c80070f32 0x2c013801100f6 0x1c8c6238348804f 0x2c00880270e5e)) (q (w 0x2c6400840278bfe 0x9e0138a7f0bfe 0xcc2ff80350021 0xe7c31086f6805f) (w 0x18642d081310f42 0x9a01ac0330022 0x128202ec0690146 0x138c43e84b7075e))))) (q (q (q (q (w 0x17fc0a880010d22 0x1d2c008807700e6 0x28a43e88465020e 0x16840518135020e) (w 0xbc20c80110426 0x2c013803500d2 0x9c2408001800e 0x114c36c402f8262)) (q (w 0x234a01ac5ab09fa 0x1b2c031c06108a6 0x18c378406580f2 0x1ab443e40638da2) (w 0x19e35e84e319b2 0x18458b867f0075 0x217c031846500ce 0x150c3ba803500ca))) (q (q (w 0x98c02e81350066 0x44017806d0426 0x1c00580270002 0x44291815c805f) (w 0x6017800b0002 0x4439585a10031 0x42ff800b0e5e 0x6424080268033)) (q (w 0x20741f28bdc805f 0x1b7401ac061001e 0x286c43e801b0eea 0x119400c800b004e) (w 0x4393802f0e4a 0x17fc000872f0f0a 0x1dda000c00b0022 0x1dcc3be87811b9e)))) (q (q (q (w 0x27bc156845e8033 0x5f407f86c311a6 0x17f400381350a86 0x1e0430b806f0b22) (w 0x169c00c87770b56 0x62013c0110ee6 0x44013852302ba 0x1df200cc00b0002)) (q (w 0x1e0430b801119a2 0x10d409a85fd0016 0x9e000806f0032 0x6c3ba80350dc9) (w 0x1ddc271846510fa 0x1bc21a81350f02 0x6c4e3877a8037 0x6421a8135004e))) (q (q (w 0x44005800100de 0x2600483348003 0x66c2fe80dd0021 0x2e00380010066) (w 0xe0c06985a70041 0x66c2fe80110016 0x334433a400b8002 0x40cd85fd0022)) (q (w 0x7ca00cc0070066 0x21fc02d8411003e 0x33644d788d300c2 0x383400dc4531162) (w 0x6bc0058b990ce2 0x2e00380010032 0x6c0cd85fd00e9 0x19c470680110066)))))))) (q (q (q (q (q (q (w 0x40d780191732 0x19ca000c0070016 0x940ae400b89da 0x5400040198022) (w 0x2a401f811a8003 0x1eda00dc0230a42 0x1e6200fc6ed0922 0x1ba438f876f1296)) (q (w 0x9659086a88043 0x9e3cc850b0dd1 0x1dca012c0250269 0xc017c6ed061e) (w 0x2b6c0088027004a 0x400d81e3026a 0x394c0a040259c1a 0x6c2908011004a))) (q (q (w 0x84008401b8002 0x25c02840219c1a 0x96008800101f6 0x9e0088a4908a1) (w 0x11b466a803d11d1 0xc00f40338bd2 0x2924013813503c6 0xe70680110036)) (q (w 0x44028802512c5 0x7e00080fb0002 0x963008c07033d 0xc00f813503c6) (w 0xe0108e0d0022 0x1dec3c08c050131 0x4028828d100a 0x26640be401f8022)))) (q (q (q (w 0xa1414587810eee 0x4432880010f96 0x7e013801f0b56 0x40088af700a1) (w 0x1dcc37680211c1a 0x6c00f802f0232 0xc00080211c1a 0x14341b0826e803f)) (q (w 0x78c01280111492 0x6c001801f026a 0xe0108e0d0022 0x7e39484e70e5d) (w 0x400880fb0105 0x2f544e58050804b 0x1cbc08c80010022 0x383400d8001004a))) (q (q (w 0x8438d830f0e46 0x1caa012c0030dba 0x21b457b801f00be 0xc36e871b004a) (w 0x4400d8e0d0042 0x152c4774003802a 0x3c4208c53074a 0x1e72007c521005a)) (q (w 0x1ba43d0886b0746 0x6e09a80110e3e 0x1da200fc0010779 0xc0008477008e) (w 0x304c31682da8043 0xc7c1088a8b170e 0x400480030066 0x76200fc01f0042))))) (q (q (q (q (w 0x1d6423e896d002e 0x7fc2a1850f099e 0x7c00084190042 0x169424840178006) (w 0x13c3108cea803f 0x28c03480010022 0x12cc67384350966 0x2bdc38d4021886a)) (q (w 0x1a44a380210dba 0xc00880a300a2 0x3512010c0170002 0x96008826f15ee) (w 0x440128c351155 0x1df41d18776804b 0x13437b40278dca 0x6c01380250b42))) (q (q (w 0x78c09a801115b6 0x400b8021000a 0x6c09580b88037 0x5c0088021000a) (w 0x1e7c00f879c8037 0x1dea00fc71f0dd2 0x2bc2d286f5009a 0x27ac00080110092)) (q (w 0x8600080110092 0x7c0108187015d 0x4d40f1800513d6 0x4400d80490902) (w 0xe00b80010006 0xa00bc1870589 0xe00380151c1a 0xeac70583ef14c1)))) (q (q (q (w 0x1fec011803f0d06 0x429080030992 0x2e3402281908037 0x6c008800f0096) (w 0xef429086b30bd6 0x298c673400f8002 0x1a0c3b184b300d2 0x2a8c1d5802b080e)) (q (w 0x6c09a800f07f6 0x14841de86b30bd6 0x3e000800315b6 0x1ec668843f09a1) (w 0x15a00dc7d50f7e 0x7e00080110092 0x29c001400f801e 0x401440218002))) (q (q (w 0x8e00786710006 0x19d4452808d0335 0x3c01180890022 0x5c00781bf003e) (w 0x4404486010046 0x3e007819b0002 0x156c38788970085 0xd344bb40178b4a)) (q (w 0xacc617401f89da 0x6424c81d500b2 0xc0008543022a 0x76464781348047) (w 0xeac3ef847f106a 0x68444183090a92 0x744898411162e 0x17a46aa81fb120e)))))) (w 0x9600080030012 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,152),(2,9298122889033591742496),(3,193),(4,139104328958133),(5,563012083009462301),(6,1139543207480016926),(7,15772156062),(8,46),(9,121510464962674),(10,159),(11,5111763977947072845205397580406816),(12,16175153378),(13,623984044054865829113215844383),(14,16980091053),(15,1085436234035363869),(16,14497276051),(17,9298244509315556941969),(18,1139542662823993375),(24,139104395911282),(27,927827845304074318),(28,9298239982621218570287),(32,76472085051320238554341408),(40,131955824672880),(41,8634004073582088945695),(42,76170222706963183756492832),(65,5132043903209493571299729561878558),(68,442401),(87,8188248174),(92,138554169540718),(135,132505648365682),(138,127555496779890),(149,131957099716655),(152,963800558974787598),(154,1753174),(157,128650309918753),(194,8633724805868461219855),(195,711631420736790558),(205,704545),(207,17594266599438),(253,1139509673315336306),(311,67078129041473),(325,294653608033182348305372545055),(348,16980517037),(463,14430101657),(529,118761685459079),(590,1053947876525170721),(688,50582836740113),(697,132505379938449),(744,134705409843314),(756,16980549746),(814,963869287847886962),(819,549504033309073455),(822,563012083009683516),(927,927821796849270862),(948,139101979770994),(959,132505648406642),(986,128653464657950),(1014,481935193209561105),(1044,66497856761726133561598091),(1052,7084252321032857444366),(1078,117658348347422),(1108,8855365002463113904160),(1190,15704481846),(1197,138552290287694),(1253,508966136822898735),(1266,16376537304),(1269,16913350779),(1293,138549069062174),(1340,927828394320977935),(1490,7600923336362504347663),(1514,8855491084563197567006),(1601,83015275634702),(1640,67078129066031),(1706,16375947417),(1735,563012083009314833),(1738,1135035759562022942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574519 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x9e001839f1151 0x138c01380050071 0x9e008879d0f4a 0xa3400d828b0f7d) (w 0x1c2400587b88037 0xa3400d86670516 0x4001839f00a2 0x9ba005c9eb0022)) (q (w 0x4ac0058029800a 0x3c01289eb0022 0x2e0078025004e 0x19b436683391051) (w 0xdc3dc873f1b1e 0x6c057828b12b6 0x1442118013051a 0xc264839f0042))) (q (q (w 0x27ac008812b0002 0x27ac008812b0052 0x9c005800f004a 0x1972005c00f004a) (w 0x17a401882b91aaa 0x42a18013822a 0x2e9441c401b8006 0x961cf80548043)) (q (w 0x16944f580030042 0x86008800f0f3e 0x1b2c1cf806d0261 0x44010802300a6) (w 0x3c005801b0006 0x12b453c8c828043 0x279408785d10ae6 0x44264839f0efe)))) (q (q (q (w 0x9ba013c0010006 0x140008011002e 0x27ac00c8021004e 0x5e007800b0036) (w 0x8c05c8185033d 0x4d40028107002e 0x2c00c801b004e 0x102005c00f0022)) (q (w 0x35540fd801d0ed2 0x400180090bd2 0x1dca004c0110efa 0x272c002c005073e) (w 0x243c08579015e 0x25343b780030efa 0x44007877b0b4a 0xc00080128013))) (q (q (w 0x1fb400280ae8027 0x7c38180230d8e 0x242a180130f02 0x1ddc4a6876f0006) (w 0x44007877b0b4a 0x21b433340058016 0x44041839f0f6a 0x1c7c000800f0006)) (q (w 0x1c8a004c0050e56 0x2f54436839f1396 0x246ca872f19a2 0x1c7c00880030e56) (w 0x1c8a004c00f000a 0x1b0450d8561004a 0x1cbc00f86fd0046 0xc004800d1b2a))))) (q (w 0x1c7c0008011030e 0x1272000c00f000a 0x4ec0578001001e 0x224300800f0022) (w 0x1c00a80010336 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h91 h95 h97 h109 h112 h114 h115 h124 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z934,(R u34 Z1911 34),(R u63 Z3037 63)⟩,⟨Z330,(R u95 Z1172 95),(R u98 Z2151 98),Z3613⟩,⟨Z522,(R (R Z1363 u31 31) u155 155),(R u63 (R u48 Z2392 48) 63),Z3943⟩,⟨Z706,(R u95 (R Z1600 u91 91) 95),Z2782,(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1012 82),Z1977,(R u63 Z3136 63)⟩,⟨Z352,Z1215,(R Z2196 u171 171),Z3756⟩,⟨Z565,Z1447,(R u115 Z2525 115),Z3967⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 Z1719 34),(R u63 Z2815 63),Z4075⟩⟩,⟨⟨(R u65 Z221 65),Z1069,(R u48 Z2020 48),(R (R Z3225 u125 125) u128 128)⟩,⟨Z402,Z1235,(R u124 Z2252 124),Z3897⟩,⟨Z615,Z1504,(R (R Z2671 u51 51) u60 60),Z3995⟩,⟨Z789,Z1790,(R (R Z2907 u119 119) u128 128),(R Z4114 u109 109)⟩⟩,⟨⟨Z287,Z1136,(R Z2063 u112 112),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),(R u48 Z2331 48),Z3921⟩,⟨Z650,Z1539,(R Z2726 u181 181),(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z2965,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z964 u91 91),(R u98 Z1938 98),(R u124 Z3117 124)⟩,⟨Z334,Z1189,(R u98 Z2158 98),Z3637⟩,⟨Z532,Z1394,(R u63 Z2399 63),Z3949⟩,⟨Z717,(R (R Z1630 u31 31) u160 160),Z2789,Z4054⟩⟩,⟨⟨Z139,Z1027,(R Z1984 u167 167),(R u63 Z3140 63)⟩,⟨Z384,Z1222,Z2211,Z3774⟩,⟨Z595,(R (R Z1471 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),Z3976⟩,⟨(R u95 Z764 95),(R u98 Z1739 98),(R Z2829 u51 51),Z4081⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1082 18),(R u48 Z2031 48),(R u63 Z3232 63)⟩,⟨Z406,Z1267,(R u124 Z2259 124),Z3902⟩,⟨Z621,Z1513,(R u124 (R u115 Z2681 115) 124),Z4008⟩,⟨(R u48 Z795 48),(R u34 Z1800 34),Z2912,Z4121⟩⟩,⟨⟨Z300,(R (R Z1151 u31 31) u151 151),Z2093,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z489,(R u82 Z1328 82),(R u48 Z2341 48),Z3925⟩,⟨(R Z666 u109 109),Z1545,Z2745,Z4031⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,(R u124 Z2992 124),(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z998 82),(R u98 Z1948 98),(R u124 (R Z3121 u123 123) 124)⟩,⟨Z342,Z1197,Z2166,Z3644⟩,⟨Z543,Z1432,(R (R u48 Z2456 48) u176 176),Z3957⟩,⟨Z721,(R u95 Z1637 95),Z2799,Z4061⟩⟩,⟨⟨Z185,Z1052,Z1997,(R Z3199 u190 190)⟩,⟨Z389,Z1226,(R (R Z2222 u111 111) u123 123),Z3823⟩,⟨Z601,Z1478,(R u115 Z2630 115),Z3981⟩,⟨Z778,(R Z1770 u51 51),(R Z2881 u184 184),Z4097⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),Z2044,(R u63 Z3237 63)⟩,⟨(R u65 Z437 65),(R Z1282 u91 91),Z2284,(R Z3908 u109 109)⟩,⟨Z631,Z1529,(R u124 Z2691 124),Z4012⟩,⟨Z805,(R u98 Z1827 98),Z2946,(R Z4129 u109 109)⟩⟩,⟨⟨Z310,Z1156,(R (R Z2111 u97 97) u109 109),Z3325⟩,⟨Z498,(R u82 Z1334 82),Z2375,(R Z3930 u109 109)⟩,⟨(R Z670 u109 109),Z1551,(R (R Z2750 u119 119) u125 125),(R Z4036 u91 91)⟩,⟨(R u82 Z902 82),Z1894,Z2998,(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1008 82),Z1958,(R u63 Z3126 63)⟩,⟨Z347,Z1210,Z2186,Z3665⟩,⟨Z556,(R u124 Z1438 124),(R (R u48 Z2460 48) u176 176),Z3963⟩,⟨Z725,(R u34 (R u1 Z1663 1) 34),(R Z2804 u114 114),Z4067⟩⟩,⟨⟨Z194,Z1059,(R (R Z2009 u111 111) u119 119),Z3221⟩,⟨Z398,Z1230,(R u48 Z2230 48),Z3866⟩,⟨Z610,Z1500,(R (R u115 Z2644 115) u123 123),Z3985⟩,⟨(R u48 Z784 48),(R u115 Z1780 115),Z2898,Z4109⟩⟩,⟨⟨Z275,(R u82 Z1120 82),(R Z2058 u112 112),(R u63 Z3242 63)⟩,⟨(R u65 Z446 65),(R Z1287 u91 91),(R Z2300 u173 173),Z3917⟩,⟨Z637,Z1534,Z2712,Z4019⟩,⟨Z817,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z4147⟩⟩,⟨⟨Z318,Z1161,(R u34 Z2128 34),Z3488⟩,⟨Z513,Z1356,(R (R Z2379 u109 109) u112 112),Z3937⟩,⟨Z702,(R u127 (R u95 Z1589 95) 127),Z2755,(R Z4042 u91 91)⟩,⟨(R u82 Z910 82),(R (R Z1904 u97 97) u109 109),Z3010,(R u82 Z910 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u115 Z950 115),(R u98 Z1932 98),(R u124 Z3111 124)⟩,⟨Z331,(R Z1178 u119 119),(R u98 Z2152 98),Z3632⟩,⟨Z524,(R (R Z1364 u31 31) u155 155),(R u63 Z2394 63),(R Z3944 u91 91)⟩,⟨Z713,Z1606,Z2783,Z4050⟩⟩,⟨⟨(R u65 Z128 65),Z1021,(R Z1979 u167 167),(R u63 Z3137 63)⟩,⟨Z380,Z1216,Z2198,Z3767⟩,⟨Z584,Z1455,(R (R Z2539 u97 97) u114 114),Z3969⟩,⟨(R u95 Z756 95),(R u34 (R Z1729 u2 2) 34),(R u63 Z2820 63),Z4076⟩⟩,⟨⟨(R u65 Z225 65),Z1070,Z2021,(R (R Z3226 u125 125) u128 128)⟩,⟨Z403,Z1236,Z2253,Z3899⟩,⟨Z616,Z1507,(R u124 (R u115 Z2678 115) 124),Z3996⟩,⟨(R u48 Z790 48),(R u115 Z1791 115),(R (R Z2909 u119 119) u128 128),Z4116⟩⟩,⟨⟨Z288,Z1139,Z2064,(R u63 Z3268 63)⟩,⟨Z455,(R u82 Z1322 82),(R u48 Z2332 48),Z3922⟩,⟨Z652,Z1540,Z2732,Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2971,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z970,(R u98 Z1942 98),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z335,Z1190,(R u98 Z2160 98),Z3639⟩,⟨Z536,Z1395,(R u63 Z2401 63),Z3950⟩,⟨Z718,(R (R Z1631 u31 31) u160 160),Z2793,(R Z4055 u109 109)⟩⟩,⟨⟨Z172,Z1038,Z1985,Z3177⟩,⟨Z385,Z1223,(R (R Z2217 u111 111) u123 123),Z3799⟩,⟨Z597,(R (R Z1473 u31 31) u157 157),(R u34 (R u18 Z2561 18) 34),Z3977⟩,⟨(R u95 Z767 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1103 82),Z2040,(R u63 Z3233 63)⟩,⟨(R u1 Z417 1),Z1268,(R u124 Z2265 124),Z3903⟩,⟨Z622,Z1515,(R u124 (R u115 Z2682 115) 124),Z4009⟩,⟨(R u48 Z796 48),(R u34 Z1811 34),(R Z2933 u185 185),Z4123⟩⟩,⟨⟨Z302,(R (R Z1153 u31 31) u151 151),Z2094,Z3317⟩,⟨Z491,(R u82 Z1329 82),(R u48 Z2343 48),Z3926⟩,⟨(R Z667 u109 109),Z1546,(R (R Z2747 u119 119) u125 125),Z4033⟩,⟨(R u82 (R u65 Z866 65) 82),Z1881,(R u124 Z2994 124),(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z999 82),(R u98 Z1949 98),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z344,Z1199,Z2170,Z3651⟩,⟨Z545,(R u124 Z1433 124),(R (R u48 Z2457 48) u176 176),Z3958⟩,⟨Z722,(R u95 Z1638 95),(R Z2800 u114 114),Z4062⟩⟩,⟨⟨Z186,Z1053,(R (R Z2005 u111 111) u119 119),(R Z3200 u190 190)⟩,⟨Z391,Z1227,Z2223,Z3847⟩,⟨Z605,(R u95 Z1484 95),(R u115 Z2636 115),Z3982⟩,⟨Z780,Z1777,(R Z2883 u184 184),Z4101⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1114 82),Z2047,(R u63 Z3238 63)⟩,⟨(R u65 Z440 65),(R Z1283 u91 91),Z2286,Z3913⟩,⟨Z632,Z1530,Z2692,Z4016⟩,⟨Z808,(R u98 Z1828 98),Z2947,(R Z4130 u109 109)⟩⟩,⟨⟨Z314,(R u95 Z1157 95),(R (R Z2112 u97 97) u109 109),Z3327⟩,⟨(R Z509 u66 66),Z1337,(R (R Z2376 u109 109) u112 112),Z3932⟩,⟨Z674,Z1552,(R Z2751 u125 125),(R Z4038 u91 91)⟩,⟨(R u82 Z903 82),(R (R Z1899 u97 97) u109 109),(R u124 Z3003 124),(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1009 82),Z1961,(R u63 Z3127 63)⟩,⟨Z349,Z1211,(R Z2191 u171 171),Z3670⟩,⟨(R Z559 u91 91),(R u124 Z1439 124),Z2488,(R Z3964 u91 91)⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 (R u1 Z1666 1) 34),(R Z2805 u114 114),Z4068⟩⟩,⟨⟨(R u1 Z200 1),Z1063,(R (R Z2010 u111 111) u119 119),Z3222⟩,⟨Z399,Z1231,(R u48 Z2236 48),Z3868⟩,⟨Z612,Z1501,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3986⟩,⟨Z785,Z1781,Z2901,Z4110⟩⟩,⟨⟨Z277,(R u82 Z1121 82),(R Z2059 u112 112),(R u63 Z3244 63)⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),(R Z2302 u173 173),Z3918⟩,⟨Z638,Z1535,(R Z2721 u181 181),Z4020⟩,⟨Z820,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z4151⟩⟩,⟨⟨Z320,(R u95 Z1163 95),(R u34 Z2131 34),Z3495⟩,⟨Z517,Z1357,(R u63 (R u48 Z2385 48) 63),Z3939⟩,⟨Z703,(R u127 (R u95 Z1594 95) 127),Z2756,(R Z4045 u91 91)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1905,(R Z3016 u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u115 Z953 115),(R u98 Z1936 98),(R u124 Z3112 124)⟩,⟨Z332,Z1182,(R u98 Z2154 98),Z3633⟩,⟨Z529,(R (R Z1366 u31 31) u155 155),(R u63 Z2396 63),Z3945⟩,⟨Z714,(R (R Z1628 u31 31) u160 160),Z2787,Z4051⟩⟩,⟨⟨(R u65 Z129 65),Z1023,(R Z1982 u167 167),(R u63 Z3138 63)⟩,⟨Z382,Z1217,Z2200,Z3769⟩,⟨Z593,(R (R Z1469 u31 31) u157 157),(R u34 (R u18 Z2551 18) 34),Z3970⟩,⟨(R u95 Z758 95),(R u98 Z1735 98),(R u63 Z2821 63),Z4078⟩⟩,⟨⟨(R u65 Z226 65),Z1072,(R u48 Z2025 48),(R (R Z3227 u125 125) u128 128)⟩,⟨Z404,Z1247,(R u124 Z2257 124),Z3900⟩,⟨Z617,Z1509,(R u115 Z2679 115),(R Z3997 u109 109)⟩,⟨(R u48 Z792 48),(R u115 Z1792 115),(R (R Z2910 u119 119) u128 128),Z4119⟩⟩,⟨⟨(R Z296 u66 66),Z1142,Z2076,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z486,(R u82 Z1323 82),(R u48 Z2333 48),(R Z3923 u91 91)⟩,⟨Z656,Z1541,Z2733,Z4029⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R Z2989 u60 60),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z974 18),(R u98 Z1943 98),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨Z336,Z1191,(R u98 Z2161 98),Z3641⟩,⟨Z539,Z1399,(R u63 Z2402 63),(R Z3951 u109 109)⟩,⟨Z719,(R u95 Z1633 95),Z2794,Z4057⟩⟩,⟨⟨Z175,Z1046,Z1988,Z3185⟩,⟨Z386,Z1224,(R (R Z2219 u111 111) u123 123),Z3800⟩,⟨Z599,(R u95 Z1474 95),(R u115 Z2623 115),Z3978⟩,⟨(R Z772 u111 111),Z1746,Z2863,Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1107 82),Z2041,(R u63 Z3234 63)⟩,⟨(R u1 Z424 1),Z1271,(R u124 Z2269 124),Z3906⟩,⟨Z628,Z1516,(R u115 Z2683 115),Z4010⟩,⟨(R u48 Z797 48),(R u34 Z1813 34),(R Z2934 u185 185),(R Z4125 u109 109)⟩⟩,⟨⟨Z308,(R (R Z1154 u31 31) u151 151),Z2100,Z3318⟩,⟨Z492,(R u82 Z1331 82),(R u48 Z2345 48),Z3928⟩,⟨(R Z668 u109 109),Z1547,(R (R Z2748 u119 119) u125 125),(R Z4034 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R u124 Z2995 124),(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1000 82),(R u98 Z1950 98),(R (R u124 Z3123 124) u128 128)⟩,⟨Z345,Z1200,Z2173,Z3661⟩,⟨Z547,(R u124 Z1436 124),(R (R u48 Z2458 48) u176 176),Z3960⟩,⟨Z723,(R u95 Z1640 95),(R Z2801 u114 114),Z4064⟩⟩,⟨⟨(R Z190 u66 66),Z1057,(R Z2006 u111 111),(R Z3201 u190 190)⟩,⟨Z394,Z1228,(R u48 Z2224 48),Z3848⟩,⟨Z606,(R u95 Z1485 95),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3983 u91 91)⟩,⟨(R u48 Z781 48),(R u115 Z1778 115),(R Z2884 u184 184),Z4103⟩⟩,⟨⟨Z244,(R u82 Z1115 82),Z2053,(R u63 Z3239 63)⟩,⟨(R u65 Z441 65),(R Z1285 u91 91),(R Z2297 u173 173),Z3914⟩,⟨Z633,Z1532,(R u124 Z2693 124),(R Z4017 u91 91)⟩,⟨Z814,(R u98 Z1829 98),Z2948,(R Z4132 u109 109)⟩⟩,⟨⟨Z315,Z1158,(R (R Z2115 u97 97) u109 109),Z3328⟩,⟨(R Z510 u66 66),Z1350,(R (R Z2377 u109 109) u112 112),Z3935⟩,⟨(R Z695 u142 142),(R u127 (R u95 Z1583 95) 127),(R (R Z2752 u119 119) u125 125),(R Z4039 u91 91)⟩,⟨(R u82 Z906 82),(R (R Z1900 u97 97) u109 109),(R u124 Z3004 124),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1010 82),Z1962,(R u63 Z3128 63)⟩,⟨Z350,Z1212,(R Z2193 u171 171),Z3703⟩,⟨(R Z562 u91 91),(R u124 Z1440 124),(R Z2511 u51 51),Z3965⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1064,Z2011,Z3223⟩,⟨Z400,Z1232,(R u48 Z2241 48),Z3895⟩,⟨Z613,Z1502,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3988⟩,⟨(R u48 Z786 48),(R u115 Z1782 115),Z2904,Z4111⟩⟩,⟨⟨Z281,Z1126,(R Z2061 u112 112),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2329,Z3919⟩,⟨Z645,Z1536,(R Z2722 u181 181),Z4022⟩,⟨(R Z826 u112 112),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4158⟩⟩,⟨⟨Z328,(R u95 Z1166 95),(R u98 Z2145 98),Z3496⟩,⟨Z518,Z1361,(R u63 (R u48 Z2388 48) 63),Z3940⟩,⟨Z704,(R u127 (R u95 Z1595 95) 127),Z2761,(R Z4046 u91 91)⟩,⟨Z917,(R u34 Z1906 34),(R u63 Z3030 63),Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u115 Z962 115),(R u98 Z1937 98),(R u124 Z3113 124)⟩,⟨Z333,Z1186,(R u98 Z2157 98),Z3635⟩,⟨Z531,(R (R Z1367 u31 31) u155 155),(R u63 Z2398 63),Z3946⟩,⟨Z716,(R (R Z1629 u31 31) u160 160),Z2788,Z4053⟩⟩,⟨⟨(R u65 Z130 65),Z1025,(R Z1983 u167 167),(R u63 Z3139 63)⟩,⟨Z383,Z1218,Z2205,Z3773⟩,⟨Z594,(R (R Z1470 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),(R Z3971 u109 109)⟩,⟨(R u95 Z762 95),(R u98 Z1736 98),(R u63 Z2826 63),Z4079⟩⟩,⟨⟨(R u65 Z227 65),Z1074,(R u48 Z2028 48),(R Z3229 u128 128)⟩,⟨Z405,Z1248,Z2258,(R Z3901 u91 91)⟩,⟨Z618,Z1510,(R u115 Z2680 115),(R Z3998 u109 109)⟩,⟨(R u48 Z793 48),(R Z1794 u97 97),(R Z2911 u128 128),Z4120⟩⟩,⟨⟨(R Z298 u66 66),Z1148,Z2088,(R u63 Z3273 63)⟩,⟨Z488,(R u82 Z1325 82),Z2339,Z3924⟩,⟨Z658,Z1542,Z2736,Z4030⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R Z2991 u60 60),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z997 82),(R u98 Z1944 98),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨Z341,Z1192,(R u98 Z2163 98),Z3642⟩,⟨Z542,Z1400,(R u48 Z2448 48),Z3956⟩,⟨Z720,(R u95 Z1634 95),Z2795,Z4060⟩⟩,⟨⟨Z184,Z1051,Z1991,(R Z3198 u190 190)⟩,⟨Z388,Z1225,(R (R Z2221 u111 111) u123 123),Z3820⟩,⟨Z600,(R u95 Z1475 95),(R u115 Z2624 115),Z3980⟩,⟨Z777,(R Z1769 u51 51),(R Z2880 u184 184),Z4095⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),Z2043,(R u63 Z3235 63)⟩,⟨(R u65 Z434 65),Z1280,(R Z2271 u112 112),Z3907⟩,⟨Z630,Z1528,(R u124 Z2690 124),Z4011⟩,⟨Z804,(R u98 Z1826 98),(R Z2938 u185 185),(R Z4128 u109 109)⟩⟩,⟨⟨Z309,(R (R Z1155 u31 31) u151 151),Z2106,Z3319⟩,⟨Z497,(R u82 Z1332 82),Z2374,Z3929⟩,⟨(R Z669 u109 109),Z1548,(R Z2749 u119 119),(R Z4035 u91 91)⟩,⟨(R u82 Z901 82),Z1888,Z2997,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1007 82),Z1955,(R u63 Z3125 63)⟩,⟨Z346,Z1202,Z2180,Z3663⟩,⟨Z551,Z1437,(R (R u48 Z2459 48) u176 176),Z3962⟩,⟨Z724,(R Z1658 u128 128),(R Z2802 u114 114),Z4065⟩⟩,⟨⟨(R Z191 u66 66),Z1058,(R (R Z2008 u111 111) u119 119),Z3220⟩,⟨Z395,Z1229,(R u48 Z2228 48),Z3854⟩,⟨Z607,(R Z1498 u125 125),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3984 u91 91)⟩,⟨Z783,Z1779,Z2897,(R Z4104 u109 109)⟩⟩,⟨⟨Z262,(R u82 Z1119 82),Z2056,(R u63 Z3241 63)⟩,⟨(R u65 Z443 65),Z1286,(R Z2299 u173 173),Z3915⟩,⟨Z634,Z1533,Z2700,Z4018⟩,⟨Z815,(R u98 Z1836 98),Z2958,Z4145⟩⟩,⟨⟨Z317,(R u95 Z1160 95),(R (R Z2116 u97 97) u109 109),Z3424⟩,⟨Z512,Z1351,(R (R Z2378 u109 109) u112 112),Z3936⟩,⟨Z701,(R u127 (R u95 Z1588 95) 127),Z2753,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u82 Z907 82),(R (R Z1903 u97 97) u109 109),(R u124 Z3007 124),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1011 82),Z1968,(R u63 Z3135 63)⟩,⟨Z351,Z1214,(R Z2195 u171 171),Z3726⟩,⟨(R Z564 u91 91),(R Z1441 u91 91),(R Z2512 u51 51),Z3966⟩,⟨(R (R Z749 u31 31) u143 143),(R u34 (R u1 Z1669 1) 34),(R u63 Z2814 63),Z4074⟩⟩,⟨⟨(R u1 Z212 1),Z1065,(R u48 Z2019 48),(R (R Z3224 u125 125) u128 128)⟩,⟨Z401,Z1233,(R Z2247 u60 60),Z3896⟩,⟨Z614,Z1503,Z2647,Z3994⟩,⟨(R u48 Z787 48),(R u115 Z1789 115),(R (R Z2906 u119 119) u128 128),Z4113⟩⟩,⟨⟨Z282,Z1129,(R Z2062 u112 112),(R u63 Z3266 63)⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),(R u48 Z2330 48),Z3920⟩,⟨Z646,Z1538,(R Z2724 u181 181),Z4023⟩,⟨(R Z828 u112 112),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z4159⟩⟩,⟨⟨Z329,(R u95 Z1169 95),(R u98 Z2148 98),Z3525⟩,⟨Z519,(R (R Z1362 u31 31) u155 155),(R u63 (R u48 Z2390 48) 63),Z3942⟩,⟨Z705,(R u127 (R u95 Z1599 95) 127),Z2781,(R Z4047 u91 91)⟩,⟨Z922,(R u34 Z1910 34),(R u63 Z3031 63),Z922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
