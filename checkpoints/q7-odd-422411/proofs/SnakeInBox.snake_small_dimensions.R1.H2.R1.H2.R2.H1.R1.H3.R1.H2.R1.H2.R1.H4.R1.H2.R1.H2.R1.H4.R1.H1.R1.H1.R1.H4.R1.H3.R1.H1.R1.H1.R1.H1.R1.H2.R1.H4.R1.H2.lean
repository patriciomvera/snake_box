import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2538190 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 13893165199) (lf 3391869) (lf 141838208024582)) (node (lf 120409073868947) (lf 12765570287955624935450) (lf 2064508) (lf 120409073868947)) (node (lf 925745) (lf 1892559) (lf 925745) (lf 925745)) (node (lf 139100906021037) (lf 210015311609918) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 11275411590) (lf 12470404365078758055954) (lf 131953073193006) (lf 11275411590)) (node (lf 96218610196615) (lf 14832853205) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089971177462849682) (lf 133605898215603) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1745097) (lf 3326245) (lf 1745097) (lf 1745097))) (node (node (lf 13892968591) (lf 16443416787) (lf 131953878499386) (lf 13892968591)) (node (lf 12416524425) (lf 1982691) (lf 12416524425) (lf 12416524425)) (node (lf 100617327796375) (lf 139104933028021) (lf 100617327796375) (lf 100617327796375)) (node (lf 1646665) (lf 3178821) (lf 1646665) (lf 1646665))) (node (node (lf 14429642899) (lf 118761685827734) (lf 136353804124246) (lf 14429642899)) (node (lf 8707709976289488486540) (lf 136905372803241) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136351858458792) (lf 136904768684216) (lf 136351858458792) (lf 136351858458792)) (node (lf 113263389532298) (lf 3162467) (lf 113263389532298) (lf 113263389532298)))) (node (node (node (lf 9799024774) (lf 5436465225) (lf 3408255) (lf 9799024774)) (node (lf 1269903) (lf 121510733439131) (lf 136355683172466) (lf 1269903)) (node (lf 1466419) (lf 13577380161132188991536) (lf 1466419) (lf 1466419)) (node (lf 138551150149804) (lf 1056889) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 11476787339) (lf 133605361361107) (lf 113261912113206) (lf 11476787339)) (node (lf 127005875364007) (lf 16980353237) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416622771) (lf 133605831098546) (lf 12416622771) (lf 12416622771)) (node (lf 56630687948871) (lf 3277107) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10403111059) (lf 1761367) (lf 117661569302606) (lf 10403111059)) (node (lf 102816082665643) (lf 15638257863) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 1135043461982617780) (lf 101167352037526) (lf 101167352037526)) (node (lf 14564335817) (lf 3162451) (lf 14564335817) (lf 14564335817))) (node (node (lf 14429905047) (lf 5973401673) (lf 131956025983066) (lf 14429905047)) (node (lf 11142112670088899641358) (lf 1117024664621220008) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 103916399583387) (lf 14020102025498824769596) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738507) (lf 3539313) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 11208351879) (lf 16174948559) (lf 3539327) (lf 11208351879)) (node (lf 160532187676712) (lf 990912328639266970) (lf 160532187676712) (lf 160532187676712)) (node (lf 102816619602099) (lf 16175145169) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228309039) (lf 3350935) (lf 4228309039) (lf 4228309039))) (node (node (lf 13624500363) (lf 133605092909203) (lf 1490998) (lf 13624500363)) (node (lf 3825541159) (lf 6376087631) (lf 3825541159) (lf 3825541159)) (node (lf 16443187381) (lf 68727597867093) (lf 16443187381) (lf 16443187381)) (node (lf 118210990497927) (lf 3359035) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 14161240211) (lf 12617996333166656798742) (lf 131955220676686) (lf 14161240211)) (node (lf 102266259726474) (lf 1908841) (lf 102266259726474) (lf 102266259726474)) (node (lf 8120639543) (lf 13872528070709319761976) (lf 8120639543) (lf 8120639543)) (node (lf 14564270217) (lf 3490135) (lf 14564270217) (lf 14564270217))) (node (node (lf 1261056277933637640) (lf 14564384969) (lf 1884262) (lf 1261056277933637640)) (node (lf 11745452175) (lf 139104396091597) (lf 11745452175) (lf 11745452175)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842)) (node (lf 1695823) (lf 3473779) (lf 1695823) (lf 1695823)))) (node (node (node (lf 13356032135) (lf 1728595) (lf 117659421818926) (lf 13356032135)) (node (lf 12081004712) (lf 1810525) (lf 12081004712) (lf 12081004712)) (node (lf 133603213631667) (lf 1666395641519816786) (lf 133603213631667) (lf 133603213631667)) (node (lf 1441222253663944752) (lf 3383707) (lf 1441222253663944752) (lf 1441222253663944752))) (node (node (lf 11745222795) (lf 1089990970819895442) (lf 138550679928886) (lf 11745222795)) (node (lf 15637749927) (lf 1777873) (lf 15637749927) (lf 15637749927)) (node (lf 11437260579666835849238) (lf 136905641320629) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1035945575865450695) (lf 3440961) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 1237015) (lf 119311441649815) (lf 119861129461846) (lf 1237015)) (node (lf 15906218155) (lf 136905372803303) (lf 15906218155) (lf 15906218155)) (node (lf 136901614297257) (lf 136904835801273) (lf 136901614297257) (lf 136901614297257)) (node (lf 50033081278475) (lf 3440987) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 14698111123) (lf 16711885001) (lf 138553901154406) (lf 14698111123)) (node (lf 401455) (lf 131957301805228) (lf 401455) (lf 401455)) (node (lf 499771) (lf 1139544861982818492) (lf 499771) (lf 499771)) (node (lf 14027448523) (lf 3449251) (lf 14027448523) (lf 14027448523))))) (node (node (node (node (lf 1138823) (lf 936862535504150670) (lf 3416479) (lf 1138823)) (node (lf 120409073868939) (lf 12765561280206010400794) (lf 133057014022256) (lf 120409073868939)) (node (lf 97318457409704) (lf 1892527) (lf 97318457409704) (lf 97318457409704)) (node (lf 103916332548268) (lf 8658067577) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 13422895238) (lf 120410953392339) (lf 133052584837166) (lf 13422895238)) (node (lf 100616656707719) (lf 14832853197) (lf 100616656707719) (lf 100616656707719)) (node (lf 1089973376486105234) (lf 134156727894226) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1745101) (lf 3359023) (lf 1745101) (lf 1745101))) (node (node (lf 927837190347636870) (lf 14832836821) (lf 133053390143546) (lf 927837190347636870)) (node (lf 15637881001) (lf 1892455) (lf 15637881001) (lf 15637881001)) (node (lf 828762948696850582) (lf 1135043461982863540) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14027399367) (lf 3293509) (lf 14027399367) (lf 14027399367))) (node (node (lf 118209782145171) (lf 118211594469526) (lf 138552827412566) (lf 118209782145171)) (node (lf 1433647) (lf 136904835670185) (lf 1433647) (lf 1433647)) (node (lf 1531963) (lf 2072701) (lf 1531963) (lf 1531963)) (node (lf 119860459298954) (lf 3359079) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 1105927) (lf 7583965263) (lf 3441023) (lf 1105927)) (node (lf 1237135) (lf 121510733373595) (lf 138555109113976) (lf 1237135)) (node (lf 63225878470707) (lf 13577380161132188794928) (lf 63225878470707) (lf 63225878470707)) (node (lf 516155) (lf 1056881) (lf 516155) (lf 516155))) (node (node (lf 13624270987) (lf 120410819158163) (lf 117659958689846) (lf 13624270987)) (node (lf 127005875298439) (lf 16980353229) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685058227) (lf 2007157) (lf 12685058227) (lf 12685058227)) (node (lf 118211393167559) (lf 3359031) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 12013723795) (lf 12617996333166656897094) (lf 119860592590926) (lf 12013723795)) (node (lf 102815948431499) (lf 15504007367) (lf 102815948431499) (lf 102815948431499)) (node (lf 100617260679318) (lf 66528306077785) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638077641) (lf 3359063) (lf 15638077641) (lf 15638077641))) (node (node (lf 118209782145159) (lf 8120901719) (lf 133055537627226) (lf 118209782145159)) (node (lf 11879702695) (lf 1941613) (lf 11879702695) (lf 11879702695)) (node (lf 102816351084699) (lf 14020102025498287898684) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906480331) (lf 3359091) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 13355835527) (lf 16174948557) (lf 100067235512366) (lf 13355835527)) (node (lf 1417385) (lf 120960977617050) (lf 1417385) (lf 1417385)) (node (lf 133602945179827) (lf 132507057856721) (lf 133602945179827) (lf 133602945179827)) (node (lf 1441185969646010416) (lf 3449251) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 13691363466) (lf 133605361344659) (lf 131953610063926) (lf 13691363466)) (node (lf 11879653543) (lf 6376054863) (lf 11879653543) (lf 11879653543)) (node (lf 16443220149) (lf 68727597867061) (lf 16443220149) (lf 16443220149)) (node (lf 127007083520135) (lf 3522875) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 14161436819) (lf 12617996332616565440534) (lf 133054732320846) (lf 14161436819)) (node (lf 4094009387) (lf 66528037642343) (lf 4094009387) (lf 4094009387)) (node (lf 8120639543) (lf 136905641238745) (lf 8120639543) (lf 8120639543)) (node (lf 8560262142083443769480) (lf 3539287) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1269787) (lf 16711885015) (lf 131956831289446) (lf 1269787)) (node (lf 11745419407) (lf 139104396091565) (lf 11745419407) (lf 11745419407)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306)) (node (lf 43435743043599) (lf 3506547) (lf 43435743043599) (lf 43435743043599)))) (node (node (node (lf 7305658333200028598407) (lf 63228026200147) (lf 119858445107246) (lf 7305658333200028598407)) (node (lf 1368103) (lf 6241869909) (lf 1368103) (lf 1368103)) (node (lf 133602945163411) (lf 1666395641519816754) (lf 133602945163411) (lf 133602945163411)) (node (lf 1441222253529727024) (lf 3522841) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 13892706443) (lf 1089990970954113170) (lf 113262180548666) (lf 13892706443)) (node (lf 12416589993) (lf 14765719760) (lf 12416589993) (lf 12416589993)) (node (lf 101717107957927) (lf 139104664576213) (lf 101717107957927) (lf 101717107957927)) (node (lf 963883583378350214) (lf 3473729) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 5838659603) (lf 118211661586583) (lf 126458199326806) (lf 5838659603)) (node (lf 12685025453) (lf 136904835915977) (lf 12685025453) (lf 12685025453)) (node (lf 101717040857256) (lf 136905574121688) (lf 101717040857256) (lf 101717040857256)) (node (lf 120410416455883) (lf 3490139) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 12550627467) (lf 1117012018962530504) (lf 1966192) (lf 12550627467)) (node (lf 7583703087) (lf 1974503) (lf 7583703087) (lf 7583703087)) (node (lf 8389107771) (lf 1056863) (lf 8389107771) (lf 8389107771)) (node (lf 14027448519) (lf 3539321) (lf 14027448519) (lf 14027448519))))) (node (node (node (node (lf 1204359) (lf 1712209) (lf 3359103) (lf 1204359)) (node (lf 981886983751221386) (lf 12765570287405265141786) (lf 136355548954736) (lf 981886983751221386)) (node (lf 131953275027628) (lf 1695919) (lf 131953275027628) (lf 131953275027628)) (node (lf 138551150198964) (lf 1056893) (lf 138551150198964) (lf 138551150198964))) (node (node (lf 13423149193) (lf 133605092925651) (lf 136351119769646) (lf 13423149193)) (node (lf 127005875314855) (lf 16980353243) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074931) (lf 134156727894194) (lf 4094074931) (lf 4094074931)) (node (lf 14228750536) (lf 3457327) (lf 14228750536) (lf 14228750536))) (node (node (lf 3422740499) (lf 16443449557) (lf 136351925076026) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 1612345848116068390) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101167352135846) (lf 1117027414004367540) (lf 101167352135846) (lf 101167352135846)) (node (lf 14564270279) (lf 3342661) (lf 14564270279) (lf 14564270279))) (node (node (lf 12282159239) (lf 1777753) (lf 126458467762266) (lf 12282159239)) (node (lf 11142112670088899674150) (lf 1117024664621465800) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051482) (lf 68727329366077) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755211) (lf 3375473) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 13355786375) (lf 14027448525) (lf 3473791) (lf 13355786375)) (node (lf 10403111055) (lf 120410684874907) (lf 10403111055) (lf 10403111055)) (node (lf 63225610002451) (lf 13577380161131920359472) (lf 63225610002451) (lf 63225610002451)) (node (lf 516151) (lf 3162371) (lf 516151) (lf 516151))) (node (node (lf 11476885643) (lf 133605361377491) (lf 119858981978166) (lf 11476885643)) (node (lf 1035923583082487942) (lf 1135028616763703500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16443154611) (lf 68727597867123) (lf 16443154611) (lf 16443154611)) (node (lf 113812943986823) (lf 3424567) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 14161207443) (lf 12617996333166656897046) (lf 126457662455886) (lf 14161207443)) (node (lf 102816082649227) (lf 15504007335) (lf 102816082649227) (lf 102816082649227)) (node (lf 1515577) (lf 13872528070710125199416) (lf 1515577) (lf 1515577)) (node (lf 14027399305) (lf 3408215) (lf 14027399305) (lf 14027399305))) (node (node (lf 963870385950048390) (lf 14564384981) (lf 136354072559706) (lf 963870385950048390)) (node (lf 96218744414351) (lf 68727060930637) (lf 96218744414351) (lf 96218744414351)) (node (lf 846779546229620890) (lf 139104664527069) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15906513101) (lf 3391859) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11208417415) (lf 16174948553) (lf 102266258800686) (lf 11208417415)) (node (lf 1482921) (lf 120960977551514) (lf 1482921) (lf 1482921)) (node (lf 133603213615283) (lf 1085497268139327664) (lf 133603213615283) (lf 133603213615283)) (node (lf 1441222253663977528) (lf 3482023) (lf 1441222253663977528) (lf 1441222253663977528))) (node (node (lf 1171471) (lf 981902380739747986) (lf 133053121708086) (lf 1171471)) (node (lf 12416524455) (lf 1810649) (lf 12416524455) (lf 12416524455)) (node (lf 11437260579666835947558) (lf 139104933028083) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 118211393151111) (lf 3375425) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 172051) (lf 119311441748167) (lf 136353267253326) (lf 172051)) (node (lf 11879686315) (lf 66528037642313) (lf 11879686315) (lf 11879686315)) (node (lf 991289) (lf 136905641238713) (lf 991289) (lf 991289)) (node (lf 1663051) (lf 3359067) (lf 1663051) (lf 1663051))) (node (node (lf 6107389979) (lf 136903762043081) (lf 133056342933606) (lf 6107389979)) (node (lf 792729753094504590) (lf 139104127393965) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102816283967642) (lf 139104597278908) (lf 102816283967642) (lf 102816283967642)) (node (lf 12322848423588720590862) (lf 3375481) (lf 12322848423588720590862) (lf 12322848423588720590862)))) (node (node (node (lf 73735) (lf 63228026216531) (lf 126455514972206) (lf 73735)) (node (lf 56628540203047) (lf 8389369947) (lf 56628540203047) (lf 56628540203047)) (node (lf 133603213598867) (lf 1666395641519685682) (lf 133603213598867) (lf 133603213598867)) (node (lf 178126521466952) (lf 3260709) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 11745222791) (lf 14564368595) (lf 126456320278586) (lf 11745222791)) (node (lf 11879653513) (lf 23757373539) (lf 11879653513) (lf 11879653513)) (node (lf 101717107957911) (lf 139104664576181) (lf 101717107957911) (lf 101717107957911)) (node (lf 1035941177416278150) (lf 3522881) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 5838921751) (lf 118761685926086) (lf 1753174) (lf 5838921751)) (node (lf 15906250925) (lf 136904835915945) (lf 15906250925) (lf 15906250925)) (node (lf 136351858475188) (lf 136905574121656) (lf 136351858475188) (lf 136351858475188)) (node (lf 120410282221707) (lf 3318163) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 14698111115) (lf 1794139) (lf 1982578) (lf 14698111115)) (node (lf 7583703085) (lf 1974479) (lf 7583703085) (lf 7583703085)) (node (lf 1024061) (lf 1056831) (lf 1024061) (lf 1024061)) (node (lf 113813078204559) (lf 3187075) (lf 113813078204559) (lf 113813078204559))))) (node (node (node (node (lf 1204363) (lf 5436465229) (lf 3383707) (lf 1204363)) (node (lf 1269911) (lf 121510733439179) (lf 138554572243056) (lf 1269911)) (node (lf 131953275027624) (lf 131956832059566) (lf 131953275027624) (lf 131953275027624)) (node (lf 138551150198956) (lf 8658034801) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 10403029131) (lf 118211795902611) (lf 138550143057966) (lf 10403029131)) (node (lf 100617059360903) (lf 139103053766861) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852204085) (lf 134156727763122) (lf 7852204085) (lf 7852204085)) (node (lf 1630279) (lf 3522863) (lf 1630279) (lf 1630279))) (node (node (lf 5570453523) (lf 16443482325) (lf 138550948364346) (lf 5570453523)) (node (lf 1400875) (lf 15638257891) (lf 1400875) (lf 1400875)) (node (lf 101167352135830) (lf 1135041812513849524) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638012103) (lf 3490127) (lf 15638012103) (lf 15638012103))) (node (node (lf 14429642887) (lf 5973401685) (lf 1785946) (lf 14429642887)) (node (lf 11142112670088899674126) (lf 1080992019110232232) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 103916399648923) (lf 14020102025498824900668) (lf 103916399648923) (lf 103916399648923)) (node (lf 14027432139) (lf 3457393) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 10134610055) (lf 14027448521) (lf 3506559) (lf 10134610055)) (node (lf 10335993998) (lf 120960977617098) (lf 10335993998) (lf 10335993998)) (node (lf 11289920815357093109778) (lf 16175177937) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 516143) (lf 3285391) (lf 516143) (lf 516143))) (node (node (lf 13624369291) (lf 120410953375891) (lf 126456051843126) (lf 13624369291)) (node (lf 1035927981128999046) (lf 6376087639) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12685090997) (lf 66528306159701) (lf 12685090997) (lf 12685090997)) (node (lf 127008023060679) (lf 3522871) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12013756563) (lf 12617969311018801217558) (lf 1687630) (lf 12013756563)) (node (lf 95669055742090) (lf 1044962122311188646) (lf 95669055742090) (lf 95669055742090)) (node (lf 466999) (lf 13872528070710125068344) (lf 466999) (lf 466999)) (node (lf 15638143177) (lf 3424599) (lf 15638143177) (lf 15638143177))) (node (node (lf 1261056277933637652) (lf 136903762043093) (lf 138553095848026) (lf 1261056277933637652)) (node (lf 11745452199) (lf 68727060930605) (lf 11745452199) (lf 11745452199)) (node (lf 103366643826858) (lf 139104664395965) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906611405) (lf 3424627) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13355901063) (lf 1080978823360118984) (lf 113261375242286) (lf 13355901063)) (node (lf 1482925) (lf 120410617757850) (lf 1482925) (lf 1482925)) (node (lf 102816619585683) (lf 1990771) (lf 102816619585683) (lf 102816619585683)) (node (lf 1441222253663977520) (lf 3547567) (lf 1441222253663977520) (lf 1441222253663977520))) (node (node (lf 5301985295) (lf 1089988771796639890) (lf 136351656640566) (lf 5301985295)) (node (lf 11342766217) (lf 1810641) (lf 11342766217) (lf 11342766217)) (node (lf 11437260579666835947542) (lf 136905641320661) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 127008023044231) (lf 3408193) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 696341) (lf 119311441748119) (lf 138552290541646) (lf 696341)) (node (lf 12684992683) (lf 66528037642281) (lf 12684992683) (lf 12684992683)) (node (lf 136901614297269) (lf 136905641107641) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033081294923) (lf 3391835) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 12550627475) (lf 16711885013) (lf 136354877866086) (lf 12550627475)) (node (lf 1450033) (lf 138554573168844) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 139104060407996) (lf 1548349) (lf 1548349)) (node (lf 114912858300615) (lf 3424633) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 598025) (lf 63228026183699) (lf 1425454) (lf 598025)) (node (lf 100617059377319) (lf 8389369941) (lf 100617059377319) (lf 100617059377319)) (node (lf 837769598330101906) (lf 134706483585203) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1679561) (lf 3309861) (lf 1679561) (lf 1679561))) (node (node (lf 13892706439) (lf 14832804051) (lf 1523770) (lf 13892706439)) (node (lf 15637815465) (lf 1884387) (lf 15637815465) (lf 15637815465)) (node (lf 101717107859607) (lf 139104933028053) (lf 101717107859607) (lf 101717107859607)) (node (lf 1035945575462789254) (lf 3547567) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 12282159251) (lf 118761685926038) (lf 131955757547606) (lf 12282159251)) (node (lf 15906349229) (lf 136905372803273) (lf 15906349229) (lf 15906349229)) (node (lf 136351858475176) (lf 136905573990584) (lf 136351858475176) (lf 136351858475176)) (node (lf 120410416439435) (lf 3514795) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 14698373275) (lf 12765570287955625000986) (lf 2031736) (lf 14698373275)) (node (lf 7583703081) (lf 1974447) (lf 7583703081) (lf 7583703081)) (node (lf 139100906021045) (lf 778303) (lf 139100906021045) (lf 139100906021045)) (node (lf 13893197967) (lf 3375485) (lf 13893197967) (lf 13893197967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed21f1c40707c5 0xe5c1de448d880e 0xfde1fc83f6877b 0x4040cc448f8772) (w 0x124e20383a28923 0x104e0c7818d0825 0x12561cc84050701 0xec224bc4070809)) (q (w 0x125c1fa43b1880e 0xe8e24683a2892f 0x66224cc02b0011 0x103c1c0449b81f6) (w 0x127608e8008881f 0x4d224fc069011d 0x4c41a444a182a2 0x70c0e482608947))) (q (q (w 0x35c06c8372894b 0xec61d883b4894f 0x45c254c0cd0011 0x65a255c17102e6) (w 0xf7c1e344ad8316 0xe4e1c983ac878f 0xeb62008403076d 0x101c1ea44af832e)) (q (w 0x6741c883c48963 0x83c0d243918742 0x102c1c043a18546 0xaac15481a4878b) (w 0x12ce116825c8817 0x12d615882b308b1 0x3a41d2c3950749 0xec00444b78776)))) (q (q (q (w 0x12ee10681a48973 0x1e425ec07d0011 0x130620383aa897f 0xed2261c48f069d) (w 0x131e09c84c58982 0xf2a1e7c3f9079d 0xe5c1d343cb880e 0x13261e980e9074f)) (q (w 0x1002265c1af057d 0x2e404c44018806 0x133603d80088173 0xe74087838f0751) (w 0xe3e1e0819c821f 0x1ec1cec0770011 0x133e19a835e8753 0xd7c1b083390171))) (q (q (w 0x5c4016816e8173 0x134e014817489a3 0x97a26ac07f011d 0x7a40f044d7845e) (w 0x136e01c808e89b3 0xea404744dd80f6 0x1386020808e89bf 0xc92271c1df0011)) (q (w 0xb400444e5866a 0x13a608b800889cf 0xf341ebc40307ad 0xaea276c27f09d7) (w 0xb7c20581a50426 0xd7c1b084ef867e 0x13ce19a835a89e3 0x119227ac1df051d))))) (q (q (q (q (w 0x101227bc475043a 0x10161c08197091a 0x5e421e44f982fa 0x13f60be842689f7) (w 0xb1227fc17d0901 0x45c0a342c585a6 0x140e1ca83e68a03 0x5760af809502b9)) (q (w 0x6620afc0f90331 0xdfc1bd80f9096e 0x5cc0278120896f 0xfe41f7450582de) (w 0xfae20383ea87df 0x136414b43f9876a 0x2ec08144078526 0xeb61d6819489b3))) (q (q (w 0x12e225bc09d096d 0xfd41a844b9807e 0x4a409781708a0f 0xec61d881648a13) (w 0x35c067450b832a 0xe32286c17102ea 0x100c1f6438d87fa 0x100e1f583f487db)) (q (w 0x65a287c15108fd 0x22288c0e70746 0xc72289c06500be 0x1fc1494515865a) (w 0x146602480088a2f 0x6621cbc3970765 0xb4c1a843b382a2 0xe561ca83ba8a37)))) (q (q (q (w 0xdfc1bd81790a15 0xe561ca83e68a17 0xcac1f3c17706e9 0x147e085850a8a3b) (w 0x4da290c2450689 0x14960ca8523898a 0xdc2293c0810525 0xd12294c3770266)) (q (w 0x14ae1bb83710266 0xdda296c241046d 0xff41e4452f848e 0x14c619684568793) (w 0xaea1d0c2a10741 0xf400445338422 0xdfc1bd84908a6b 0x14e607c84208a6f))) (q (q (w 0x14e229dc0e301f6 0xdec28d45398202 0x14fe1e583e48a7b 0x97c0d5826d0349) (w 0x7140de454184c6 0x1516131825f0a87 0x151e13881ab04c1 0x51a2a4c22d052d)) (q (w 0xa8c0d2454b8246 0x5400c82628a9b 0x154612181a48a9f 0x154e00880190405) (w 0x155613682710349 0x6922abc1b504c5 0xaec13081e70386 0x156e13c81a48ab3)))))) (q (q (q (q (q (w 0xc722aec09302c1 0x100e196834f0806 0xd1a2afc55504c1 0x15861ad83610262) (w 0xbe22b1c2a10a99 0xdc42b2c37501be 0x41c04981048acf 0x41e0fb825c820b)) (q (w 0x56a0fbc0bb02b5 0x30c17345698252 0x12ea2b5c35b06be 0x2d405644bb841e) (w 0x15be0a5856d828e 0x15c622782b108cd 0x674000838d0781 0x15400f801d0003))) (q (q (w 0x76037807100ae 0xd2200fc303057d 0x11b202ac36f0266 0xc9202bc4550562) (w 0x8540d2406f803e 0x10b4158842880e3 0xf0608c814a871b 0x12d422582af0891)) (q (w 0x15ce1578466896b 0x113a2bac11902e9 0xe4404845778566 0x15e617d82be8723) (w 0xdc22bbc57708b9 0xacc20c457b848a 0xacc2284419882e 0x274211445f88be)))) (q (q (q (w 0x4dc09c810b08ea 0x6641da83990756 0x10621ccc37f06f6 0xeae29c82fd01f2) (w 0x14e417e80f9082d 0xdbc09981888833 0x6ee0e281ba8afb 0xa4c2bfc2470645)) (q (w 0xec425645818452 0x12b615283748763 0x160e1ad80c306bd 0x131609b84c50331) (w 0xa4a087c10f0121 0xca22c2c29703d2 0x125c1a745878232 0xf5c20444978702))) (q (q (w 0x75c0ec80008b13 0x1636139825e8b17 0x7822c7c0df06e1 0x1646149828f005e) (w 0x164e1c2817d0329 0x1656096831f0689 0x130e1c484c30329 0x156a2cbc07f02e1)) (q (w 0x84c038455b84ee 0x4b4099816e80e3 0x166e08c83248b33 0xd6a204c4090701) (w 0xf7c1e8459d8626 0xe5e1cb841087a3 0x10441d7c3bf075d 0x97a2cfc381026e))))) (q (q (q (q (w 0x9722d0c25d002e 0x15aa2d1c5a1037a 0x9cc15d45a584e6 0x16a600a80ac8b4f) (w 0x16a22d5c145028e 0x16a60a28147012a 0x16b60f781ed0575 0xd6a2d7c04d028d)) (q (w 0xcd41b845b18482 0x6761e1819c8b67 0xc8c194812d0691 0x16d613985a28787) (w 0xa5a1edc3df07b5 0xe5c1c043df8106 0xf5624683d4872f 0xdc20b2c39702c9))) (q (q (w 0x162413f43978552 0x102c1b8448d8702 0x16de0a781988b13 0x16e60a380150289) (w 0x128202ac24700a9 0xe1427c44a1831a 0x2461cf809089f3 0xe021cfc4110701)) (q (w 0xefc1cd4381881a 0xefe1fe83e08737 0x16520cec3dd0339 0xc441ad43dd8482) (w 0xff6008814a87c3 0x15ba206c02d019d 0x1432208c005009a 0xed22cac00700a2)))) (q (q (q (w 0x77414a45bb892a 0x15fe11f857e8b7b 0x16fe19282410651 0xe5a275c4eb0509) (w 0x140c18543978aca 0x170602682348acb 0x6622e1c0530469 0x123c1a845c58b76)) (q (w 0x86419345c78332 0x172e05981448b93 0x98a2e6c1e7051d 0x87c2c545cf836e) (w 0x17461de8194843f 0x12e22e9c5bb0329 0x12bc1b444b980be 0x12be196829d02fa))) (q (q (w 0xe422eac32d084d 0x16c2177c2ef05da 0x159a1c8c5910622 0xe5418645d7867e) (w 0x65a2ecc199072b 0x14c2084395872a 0x1cc08481708823 0x17761f783d88bb7)) (q (w 0x15ea2efc01304c5 0x8e22bdc52b0486 0x1786130825d009a 0x2219ec33d0649) (w 0x11c11045e3809a 0x173a023c31b0632 0x6bc12e422180d6 0x5d40c080ce8633))))))) (q (q (q (q (q (q (w 0xdd418f81708637 0xd2425185a88b9f 0x17960db82608b53 0x5d40b9812b0241) (w 0x17a60d881a48bcf 0x6622f5c0b50131 0x14411b45ed876a 0x6a412545ef852a)) (q (w 0x165602985948be3 0x70c2f045f3846e 0x6bc2f045f58342 0x78414a45f78342) (w 0x8dc00380510bf3 0x4bc2f545fb8b22 0x17f608c81448bd7 0x147624b851d0329))) (q (q (w 0x15822ffc0670bc9 0x6c41304601838e 0x181617883708c07 0x52c0a481290245) (w 0x9d413781a48c0f 0x179603585e484df 0x1582304c2470ac1 0xa3a305c1a105be)) (q (w 0x72c2b045ef8bde 0x45c0a5460d8342 0x184609983468c1f 0xd82309c1590131) (w 0x185e16e861582b2 0x169a081c0d50205 0xd1a30cc1e703d2 0x87a30dc2e7012a)))) (q (q (q (w 0x5c0dd421b8436 0x17c610e85f0843f 0xa3a30ec3ad06d1 0x16ca30fc1ef03d6) (w 0x187c13742a7854e 0x4640b84621845a 0x9bc31082a68c47 0xa9e179837284df)) (q (w 0x18860d282f10b65 0x170e19185c30649 0x15aa312c1db0bdd 0x2b2313c1a1067e) (w 0x692314c2e105b2 0x12c0b845d78bae 0x6840d585e08c57 0x18be19683688c5b))) (q (q (w 0x18c6118806304bd 0xa42319c23104bd 0xa4a31ac26303fa 0x8f411c422b8456) (w 0x18e6178852a8c6f 0x68c17c463b8346 0x18fe10e824c8c7b 0x130a320c21d0495)) (q (w 0x6ac12e4643865a 0xd041af4645845a 0x1926106855a8c8f 0x9fa122c245068d) (w 0x542f1464b80ea 0x19360da82608bc7 0x8bc13181fd052d 0x193e0aa843683fb))))) (q (q (q (q (w 0x5d2328c17d0871 0x1942329c1730256 0x8f411a46558556 0x190410e84ec8caf) (w 0x90e121854c89db 0x153614a8051051d 0x141a2e0c23d0b81 0x13ac2f845078796)) (q (w 0xb4c2e344eb843a 0xce419245c781f6 0x13c0b74641822a 0x304012465982e6) (w 0x1826304835a8183 0x186e2b0861b0ad5 0x178e12e85e304c1 0xdfc1bd814f0a49))) (q (q (w 0x196e09581888a4b 0x5e4292465d81b6 0x19860a081748cbf 0x662262c14f0989) (w 0x18dc13044c7898e 0x199602580088cc7 0xca4191812d023d 0x199e1178544823f)) (q (w 0xca2334c22d0651 0x19ae1168323025a 0x1312336c0cd0bcd 0x10fa262c37f06f6) (w 0x53c263466f82f2 0x155c11e82608ce3 0x42c2924673836a 0x19d60ff82968a4b)))) (q (q (q (w 0x152a33bc1af0349 0x181c0568095016a 0x19e61f6831c8a97 0x4d233dc3a701c9) (w 0x3ec2db467d8216 0x3961d180e48b6f 0xe8e0e781c704c1 0xafa33fc1dd0011)) (q (w 0x4bc0ad46818596 0x1842341c35f0b06 0x4c2a1468586de 0x181a2a1c26304be) (w 0x982343c54b0022 0xe8c1724689835e 0x7f60fe80088d17 0x1a3603c804d011d))) (q (q (w 0xa5218dc31b02e1 0xf7c347c237047e 0xc003806c87bf 0x1a4e289808e8d23) (w 0x5240a280650cc9 0xdec02e86708d2b 0xbd41bb467186fe 0x11ac196846e8d2f)) (q (w 0x197e085865e8d33 0x6fa34dc1e903c5 0x7140df469d838e 0x664247853c837f) (w 0xdfc1bd815504d6 0x1a7e19a859a891f 0xc32350c1a903e9 0x1fc0ba46a38416)))))) (q (q (q (q (q (w 0x3d418180ae8d4b 0x14d601c8534815f 0x8e2353c0c90131 0x128a354c289047e) (w 0xa5a355c3250b7e 0x4bc0b746ad80a6 0x1ac60c085048d5f 0xd12359c23f0469)) (q (w 0x62c21f452f8a5e 0x1ade01e808e8d6b 0x1aba35cc2c1059d 0x2d407a46af8252) (w 0x14bc1a146bb8176 0x14be03d843e8687 0x14bc0048077087d 0x1af60c7841e8a5f))) (q (q (w 0x58235fc0c9083d 0x2a402146c184e6 0x13cc15640a98a86 0xe8c1ad44f38b4e) (w 0x150e0b086c10b4a 0x56c094812f02d9 0x6433146c38d76 0x63421846c58a9e)) (q (w 0x1ade03386b68d8f 0x1b2603080f1011d 0x1ad406686b70012 0x1b36053814a8d97) (w 0x21c066839d0d8e 0x1b2e35a86cb02d6 0x98400d81d10181 0xe424f86c28d9f)))) (q (q (q (w 0x1abc0ad46c380f6 0x1ad436585350d76 0xb9c2d882388a6b 0xc0c17f81b104be) (w 0x46436786c102c2 0x29c35786bb00fe 0x2401e86b70d9a 0x1b2c361853500d2)) (q (w 0x2a430745358d6a 0x9cc0ae40a9800a 0x1b2c361825f0152 0x1ad403b808f0082) (w 0x5d2020c53500c2 0x14d403b804100a6 0x692020c6b50d96 0x10435e40a9844e))) (q (q (w 0x89e03f81728083 0x14d60338013011d 0x114a2d8c2cf060d 0xcb423e45318a62) (w 0x1b0619a83728d5f 0xdd41b981ef05f1 0x1b0e0bf816e83df 0x1722365c18d085d)) (q (w 0x63421645c98656 0x1b460c684388d9f 0x1b4e0cf81a10559 0xdda36ac2df0629) (w 0x1c415d46d78816 0x30c0e782e88db3 0x25c0c342e986b2 0xc041734185830a))))) (q (q (q (q (w 0x9ac21b418785fa 0x1b6e032800886b3 0xf403280a70035 0x6840d182168dbb) (w 0xa8c0ee82908dbf 0x9740e385a28dc3 0x51402581228dc7 0xea424f404b8292)) (q (w 0x9740e383608dcb 0x140602f85008dcf 0x5c40b980cd0cc9 0x1ba613882428ccb) (w 0x1a122e0c2570b81 0x1443544685848e 0x18be1c1862e8d53 0x1b3231fc2af0c7d))) (q (q (w 0x7242fa46cd80d6 0x17c615885f08beb 0x16da373c2750dcd 0xe0c25745b7831a) (w 0x12be1c2861c8707 0x1442275c2b109d5 0x63c2e34511831e 0x9d613a862c8b8f)) (q (w 0x16da30ec0070cd9 0xabc27645b78716 0x171e1c585c689db 0x78a279c27309e5) (w 0xc92336c02f0516 0x177a375c5bf0692 0x5f425745df801e 0x51a377c4470ddb)))) (q (q (q (w 0x13c09146f18256 0x1bce17f841e8247 0x52237ac1bd04c1 0x55c30946f7801e) (w 0x51c09681228c27 0x144c0a54123811e 0xb4c2838250825b 0x141e1bf837d0352)) (q (w 0x68c11f82170575 0xb3419246f98342 0x1bf605681488df7 0x1bfe34a80a70011) (w 0x1c0623882d308fd 0x11c2381c05f011d 0x1040a347058606 0x1c2608c86aa8e0f))) (q (q (w 0xa9e1798343054d 0xbde17b803301c1 0x1c2e07a813b02dd 0xd1a386c1110131) (w 0xcb4241470f8482 0x156c15d4711890e 0xcb421b471383b6 0xd642154435886a)) (q (w 0x1c56123861a86b3 0x5c238bc2d30699 0xc8a040c0810d5a 0x8b42d046ad845a) (w 0x1c6e08c816e8e33 0x4642fe8015028d 0x28c38681468e3b 0xd0c1b9471f802a)))))))) (q (q (q (q (q (q (q (w 0xf7435483748687 0x98c0e285508e43 0xb44351455184be 0x1c96135863e8e47) (w 0x7bc1a1863d0689 0x1bde00886f68c7b 0x1c9e0e581c906c1 0xd1a0d6c1ad0405)) (q (w 0x51a394c1190222 0x17241b4472b80c6 0x12541ed83ff04fe 0x9141b043ff881e) (w 0x9042d045c986ba 0x5c21a3c245068e 0xc42a4472d82fe 0xdec2634549805a))) (q (q (w 0x4041ca44c786fe 0xe561bf837b02fa 0x51a2c7c58f06e9 0xd72397c14b0bd6) (w 0xdb436c4731866a 0x10fa399c35b067e 0xdc22947358216 0x19f60c5867c8e6f)) (q (w 0x11da33dc67b073d 0x12ca39cc437013a 0x59239dc1c30392 0x45419e41658316) (w 0x2c409380908e7b 0x7d40d484708123 0x49e04e84708163 0x7d61c583890909)))) (q (q (q (w 0xc9a2e2c1510b89 0x148c2db43278232 0x7c0674523829e 0x157604b855c8e7f) (w 0x1a8a3a0c2d906b9 0x16fc11a46a38202 0xa8c31242358652 0x12ec15d46258346)) (q (w 0x1d16178855a8e87 0xcf23a3c33506e9 0x4bc0a241138226 0x1bac23e47498256) (w 0xece07c83b28e97 0x5c40ba80d70311 0x1d3e08c847c8e9b 0x1ca2254c4a9083d))) (q (q (w 0x1a141af4247848e 0x193e0a7864e8d0b 0x11f23a8c0fb0809 0xcd42e14753866a) (w 0x1d5e0be84868eab 0x5220b2c10902c9 0x3a40cc809b029a 0xb6616c83608eb3)) (q (w 0x22396c72d0131 0x1c34396475b8156 0x65424d87568e5b 0x1d7e0be848a8ebb) (w 0x17123b0c33f06bd 0x1d422e2c38901f6 0x1ca41af47518716 0x1d6e3ad82be8e53))))) (q (q (q (q (w 0x11c423d871708fd 0x1d8e09983248e2f 0x6b2323c1570c8d 0xdc22541ad83c6) (w 0x12e3a4804a8ecb 0xc1a3b3c2cd057d 0x1704191476981c6 0x16422e0c335099e)) (q (w 0xddc1a282f50482 0x9640dd42f586ea 0x64056476b802e 0x2ac34a476d8292) (w 0xc84167476f8012 0xfdc1a8847e8643 0x1dce01580428ee3 0x19b23bac03b011d))) (q (q (w 0x1a4383466d83d2 0x1a8615986a08e0f 0x126a351c38b0d45 0x63c0af449b8716) (w 0xe5e154839682bf 0xa9a378c12f0de1 0x8f437c42a7812e 0x1cbe06b872e8df3)) (q (w 0x17121d9c18f0765 0x64429145c58322 0x2c615780b08323 0x126a157c18b0a5d) (w 0xcec1cb449b831e 0x7260e4860c8677 0xf7a1cbc3890765 0x28c04c43b38056)))) (q (q (q (w 0x8fc0d185f88a47 0x1b92297c407046e 0x1a4044807f0d8a 0x177c00986628bf3) (w 0x183615282ba8bbf 0x1192331c20b0875 0x1b16128863f0352 0x11923bbc26b08b9)) (q (w 0xc0c20f477980ea 0x1df6135845a8ef7 0x1b923bfc6af0699 0x52437f80a70072) (w 0x1a43838041022e 0xba4190814a8e0f 0x1a2634481a48643 0x1e061eb827f08cd))) (q (q (w 0x112a18cc3190349 0x172c2d54783853a 0x1cae08b872a8b97 0xa5226bc06309ad) (w 0x183a3c2c1df00fa 0x3bc2cc478780be 0x1bc38486eb0bfa 0xf02077c119003e)) (q (w 0xc1a2b6c1190ada 0x18c2b746eb83be 0xdbc14a4789822e 0xafc018859b046a) (w 0x1cb23c5c17102ea 0x1e2a3c6c1730302 0x45c18d478b8232 0x1e34065872c8637)))))) (q (q (q (q (q (w 0x1e2e003878a8e5b 0x107c23881550b8d 0x31c0bb85108b8f 0x5c2288c17502e2) (w 0x3940cb478d89d2 0x1e3e26b800881cb 0x13823c8c039093d 0x8cc194479380be)) (q (w 0x6a422942338236 0x63c2dd815e8f2b 0x68411e86f48b77 0x1e5423a46f58472) (w 0x151231fc63f04a2 0xed428e46f58dea 0x1c1ef451d892a 0x1e36113878d0062))) (q (q (w 0x1e560b98029093d 0x23a2d7c0530b5d 0x144194402b8056 0x1e543c64797809e) (w 0x1e6613985e48f2b 0x1e6e3cc83010969 0x424159850b0875 0x1940a6814b08ba)) (q (w 0x1e6c03f83010ede 0x1400180ab0f32 0x48c1af443b80e6 0x6160c282f68247) (w 0xa942eb820f0575 0x48c0ab8099030a 0x28c00180d10ab6 0xfc08280050c0e)))) (q (q (q (w 0xbf4312830500ca 0xa3425d855281a3 0xafc194814b0b7e 0xdec1d841058876) (w 0xdd2091c17906fe 0xcd4152858f0306 0x424091843e830b 0x34420c81050247)) (q (w 0xc140f8807300ca 0x1b5a068c07f0aee 0x1b640d2861b0b5a 0xbde0028606820b) (w 0x41417b81670295 0xa2411180190362 0x9cc12f871904c2 0x34621d80d100d6))) (q (q (w 0x344082c57308b9 0x14001808485ef 0x9041f085a4810b 0xf0435482390b4e) (w 0x98400c81b1010a 0xbdc035827304be 0x346002843b01a2 0x194047803f0aed)) (q (w 0x76c2ad42f781a2 0xec6389829483b7 0x9cc13080130d25 0xc06882f700d6) (w 0x11c4247847a8027 0xeac17e80d188fe 0xc042bb801308ba 0x1c7217bc577060a))))) (q (q (q (q (w 0x15740c143ab8e12 0xd2430f83770d2a 0x9b413885550486 0x19ac35685870a9e) (w 0x4c001822d0e32 0x88c2f4424385ee 0x10ee2aa85a104c2 0x127c15c828d0405)) (q (w 0x6d42ab803f04c2 0x127a0dac2f700d6 0x29c01e860700fe 0x982146c06b000a) (w 0xa34183448f8032 0xafc12182f7036a 0xa360be8642836b 0x111a221c50b0885))) (q (q (w 0x110c201850b8a16 0x1202201c15506f6 0x110e1bf847d051a 0x108c21384fd0c85) (w 0x51c0a6844289fb 0x18ec23f84030212 0x1cc14482650876 0x6424f821904c2)) (q (w 0x1430386870a9e 0xafc121806b0026 0x90e17b81b505fe 0x30c0f081eb0629) (w 0xad415c8161052a 0x9842ae84d90a12 0x1fc04785350dee 0x6d417e82ff0486)))) (q (q (q (w 0xbdc03580130006 0xbec1748148836b 0x6dc11682c1059e 0x6d405582210bca) (w 0x17a20dac2f700d6 0x15542d08261044a 0x157419e85228487 0x1c7408c83ab0782)) (q (w 0x4c01f849f010a 0xba617b806b036a 0xbdc0da8085093d 0x1194158844c810b) (w 0xba40da85708757 0x8e42ab42e9857e 0xc1c201c0050ce6 0x10ee0da82f700d6))) (q (q (w 0x26226cc0050bbd 0x1574088816b0d76 0x21421d86ff0d9a 0xc17484d9093e) (w 0x1ac0da8013000a 0xac4228443b85ee 0xac434c450988d2 0xfe428a45358a62)) (q (w 0xdec237846b02be 0x115c20c838287f3 0x1c841fc82b108a6 0x155420f85a10432) (w 0xe0e084805706fe 0xd3c1fd83bd02bd 0xbc4132853509fa 0x84c11c83150b42))))))) (q (q (q (q (q (q (w 0x2ec17f83830346 0x4440b380990186 0x1a540a5855d029a 0x15c24f80850bf2) (w 0xdec174840309b2 0x4c002800306fe 0x10ec17b806b036a 0xc190876e8027)) (q (w 0x8e40db80ab00d6 0x140da85e504da 0xbec17b80130442 0xec10140138026) (w 0x9ec00481c503be 0xdfc377408586ae 0x5e425784808187 0x15d2061c37f0186))) (q (q (w 0x2404c80c30196 0xa6415284a302b2 0x4c404282bb010e 0x12ec02f8013029a) (w 0xafc192832b0b7e 0xad405c8348810b 0x2540498295054a 0x51427185ab097e)) (q (w 0x16fc02f8013010a 0x342042c2bf064a 0x14e418f82b506be 0x1f40ef8297052a) (w 0x214004813d08ba 0x216182805f0026 0x2205cc07d0ee9 0x8cc04280b90026)))) (q (q (q (w 0x692042c577057e 0xa8c15083c30dce 0x4f4271828f054a 0x8b419482330026) (w 0x2415184f48187 0x8cc00980c30a82 0x1a42a240c3845a 0xafc11680130186)) (q (w 0x1a40824085810a 0x5542ec40c3810a 0xdfc1bd81b585a6 0x71620582ba836f) (w 0x46e08d82310651 0xc142b785390245 0xec24f80730dca 0x214082811b0012))) (q (q (w 0x48e15f80c30026 0x14f41fd83bd0a6d 0x9cc02b81550443 0x41428483ab04ca) (w 0x582119c0850246 0xb1404d81490d76 0x55429b83b507c6 0x13cc016811300ae)) (q (w 0xc1c01c84db0da6 0x89428483ab0576 0x69c2a282310012 0x9840de83a3033e) (w 0x41400981230466 0x982089c0c3010a 0x44c25281bd0466 0x48c00980c3020a))))) (q (q (q (q (w 0x159a042c2bf010a 0x20c1ef40c38a5a 0xc142a54113800e 0x8ce34782968247) (w 0x2a62a380a90a81 0xa3c11182570e85 0x41e083828e84f7 0x48a162c3050821)) (q (w 0x77c13d82950106 0x9ee15280070026 0xbe404b80df05e9 0xa942c882230a56) (w 0xbd60ee828e85d3 0x12b217bc2710c59 0x15ec04b80df0a42 0x15ec17c8321854a))) (q (q (w 0x8aa194c625054a 0x7f4349422b80f2 0x4c03484bf04f6 0x8ac00441fd810a) (w 0x4c19482bb0976 0xa943c281fd010a 0xaec0fc85ee84f7 0x189413d855b0c4e)) (q (w 0x7f6152808503fa 0x9ee0d181eb0bdd 0xca62a684bd0465 0x15ec190827b05f1) (w 0x17ea13dc085054a 0x9ec15d81e70dbe 0x21415281fd0652 0x8bc24c427b8026)))) (q (q (q (w 0x12fc2a2808f052a 0x16bc203432180d2 0xdc4004835700f2 0xca42ad81eb03ba) (w 0x17ea1a4c013054a 0xd2415d862703ce 0x7f4190832904f6 0x7f60428013054a)) (q (w 0x404068c0d108b9 0x104433a427b88f6 0x1f40ef82328653 0xad431a42338012) (w 0x23c004841109ae 0x1a425f80b909c2 0x15dc13dc01304f6 0x24c2ae86fc8693))) (q (q (w 0x152c2b787950cb6 0x151411780090f22 0x9ec1a48069097e 0x9ee0fe80850026) (w 0x8ce04280130465 0x1e43c98329011d 0x1e3a119c23300be 0x8cc03482730172)) (q (w 0x15dc119c27b0026 0x88c30081bc8653 0x1a4139854504c2 0x7f413d82330652) (w 0x4140fec0850026 0x804027849e8467 0xb1418282630ade 0x190a027c0690026)))))) (q (q (q (q (q (w 0x80623c847509f6 0x8cc009804f0011 0xec3728122809f 0x8cc034804f000e) (w 0x127a027c0850026 0x1044028814b01e6 0x1a42a286f500a6 0x2140fe804f096a)) (q (w 0x21617e804f8026 0x1f42de41238aee 0x8ce0be84c283fb 0xa52031c0630ccd) (w 0x6f213dc1dd0106 0x98406f8315038e 0xa9415a865b0cba 0x1a1c113856f0642))) (q (q (w 0x127c00480290072 0x13c25f8063045a 0x48c00980690a8a 0x18e0428571010a) (w 0x37e23782b108ad 0x84c0de80690abd 0x2140918063042a 0xc04027c013009e)) (q (w 0x149a042c57700c7 0xbd42c84123845e 0x8560be81968427 0xac618187730529) (w 0x18c04284bf093e 0x1a22009c013009e 0x4c15182a1056a 0x4e042804f00d2)))) (q (q (q (w 0xc2c027c20b089d 0x4c2b8408585d6 0x1ec269401380c6 0x15ea031c6e50232) (w 0xb16139855503da 0xdfc1bd83ad06cd 0xc862e6859085eb 0x1c429585ad05d1)) (q (w 0xca6009843085d3 0x5460a8809d098d 0x17621a4c1df0225 0x90412e43678202) (w 0xc821c1c1fb0ace 0x8b413985a7020e 0x155432281a4875b 0xf8e143820287bf))) (q (q (w 0x80a1fcc7150ad5 0x80423b41e383c6 0x53c221847e8403 0x55426143fb8652) (w 0x10e421b843502fa 0x11e2208c01306fe 0xfea146c475051a 0xfee13285550c76)) (q (w 0xdfc38887570985 0xcb408584468877 0xca41bd834f08fa 0x11f4196850a8217) (w 0xfdc23f834f0216 0xca40a781990772 0xdfc1bd807300fe 0x1dc41dc410b8a72))))) (q (q (q (q (w 0x1044168814f0332 0x9541588011059e 0x14e40858585011e 0x9941bf837b060e) (w 0x88421d410b8582 0x122428f84448443 0x53c10082210563 0xdfc039807f0862)) (q (w 0xf433f42018026 0x16140478295045e 0x99408583030402 0x95c04384068217) (w 0x19f4331830a8403 0xdec074873708f6 0x19f420a441186fe 0x1212208c4110846))) (q (q (w 0xb3c16883510612 0xfdc28184110136 0xee41dd84930982 0x10c40a78199076a) (w 0xdfc1bd83070a72 0x6da208c2c10026 0x10dc21781010416 0x105600984330852)) (q (w 0x10ee241851f0881 0x111623a851f0879 0xfdc222853d0561 0x53c21d85370772) (w 0x1fc2088303082a 0x187c14a825500e6 0x42c29582eb03d6 0x9942aa81fd0402)))) (q (q (q (w 0x47a085c3fb04da 0x1fc03c82630d02 0x8b410984070402 0x8ca03cc0130216) (w 0x42e1bf80df0a6a 0xeec28180850a55 0x18e428481010a6e 0x9b4132837b0216)) (q (w 0x4c1c6814f00ae 0x1282085c0790aaa 0x107c1d58109013a 0xbfc17d8579064a) (w 0x130c1da832b0982 0xdfc06f817d0b26 0x130a100c013071a 0x18141bb832b02ee))) (q (q (w 0x8061bf820105e2 0xc2c1b5820b0f05 0xcc419982ef06f6 0x1622119c10102fa) (w 0xcac11980df010a 0xd441a782d705aa 0xeec20083f70a06 0x40429b83b70772)) (q (w 0x155408582010a12 0x1e41c68057029e 0x15e132801306f6 0xeec10581010ac9) (w 0xdec26181950a62 0x1ba42b8407986fe 0x1abc261405780ae 0x11f2042c37f02fa))))))))) (q (q (q (q (q (q (q (q (w 0xefc1e482bd008e 0x11e1a582d3071e 0xaea06fc37b0efd 0x14c202bc56300ae) (w 0x1e417a834b0d46 0x15dc02b857080f3 0x42e159845680af 0x1c5a093c1270941)) (q (w 0x806009864f06f6 0xc9408481270861 0x13041fb82010656 0x14e40cc83b50772) (w 0xc0418282bf083e 0x15c1bf837b05fa 0x164a093c0130c9e 0x806009837f0c9e))) (q (q (w 0x15a093c12708fd 0x1abc376423385fa 0xa64240826386fe 0x882158c0130c9e) (w 0x994180828d0466 0xdfc32782b10576 0x11fc09380570026 0xc142e3847e824f)) (q (w 0x99418082fd08f6 0x15e0938057038a 0x98a093c0610c65 0x8862438469053a) (w 0x2a2119c1270011 0xc0415f40a980c2 0x160403f811e84c7 0x90a146c0130452)))) (q (q (q (w 0x10f2121c19f00ce 0xa0c084877902ea 0x1194239841d0322 0x10c2141c013085e) (w 0x546009841f02a2 0x10dc2128739098d 0x12c414181510026 0x7540cc8031076a)) (q (w 0x86410184190012 0x164043808b0532 0x151c15d825d0486 0x9c40d580a905ee) (w 0x7c40cf837f06f6 0x15c4182830105fa 0x117400980570c9e 0x1c441b440a98ae6))) (q (q (w 0x11020a8c4870eae 0x108a121c4830cbe 0x1a8c22742838baa 0x10040a882d30563) (w 0x6641dd8503076e 0x12da0a8c37f06f6 0x4040db42bd806e 0x42e0858462836f)) (q (w 0x8b425984cb0785 0x1bb216bc2710342 0x11d2177c37f0a62 0x1bb41968283057a) (w 0x10d4376428386fe 0xa0a17ac01306fe 0x1a8a141c2ff05f6 0xeec1a587110a06))))) (q (q (q (q (w 0x5f41008443095e 0xdfc17782f50506 0x11e2141c0130c9e 0xbfc17d8427057a) (w 0x8215ec0130872 0x9840e98015016e 0x11e416881af059e 0x40410581510bb2)) (q (w 0xa0c22b82bd090e 0x193c1bf837b0582 0xaec16b82990026 0x15c05482710c1a) (w 0xf8a00ac57708fe 0x151c12e82bb0116 0x540d582710152 0x174262402180ae))) (q (q (w 0x7c420c80d080af 0x5417e8301060a 0x169c2bb40158042 0x15dc33b84b28043) (w 0x1524113811e8153 0x24c0048189057e 0x1b9c1ad833902b6 0x1c6409385b50dc6)) (q (w 0xa840548013045a 0x12ba054c2b50546 0xd841ad814d0656 0x13c1ca40b786fe) (w 0x2dc16882df08be 0x2a408581a502fa 0xa6415a82a30542 0x2a601b8510809f)))) (q (q (q (w 0x4c21582b30851 0x15c40278020816f 0xdfc376404f802a 0x3440a7843081a3) (w 0x120414c80d18026 0xbf4180856b0656 0x5415a86d3009e 0x42c2d3845c8217)) (q (w 0xf7a085c0150ae6 0xc920a8c2a10546 0x74e1af85830ad2 0x109c113c09d0ce1) (w 0x34421c846308f2 0x106415f81d30656 0xa6415a81510602 0x42c18281f10026))) (q (q (w 0x10c2068c04f002a 0x4c1e5824f00ba 0x5441da821482a3 0x11e20a8c37f06f6) (w 0x69c0a88439044e 0x80c18082190832 0x76c044828f08ba 0xaec132841f0762)) (q (w 0x42c18280d10b4e 0x4c00a804f03e2 0x25c16f82f8809f 0x1a0c0ad83730816) (w 0xaac267858306b6 0x34619a8013056a 0x4bc18482d10e61 0x1fc1dd81850a06)))))) (q (q (q (q (q (w 0x117c14a81950202 0xbc40f58177029e 0x12d405b855b05d6 0x169c15d85b30e8e) (w 0x541bf837b01a2 0x98c0e940b7809e 0x5419a8013056a 0x1392068c0b7009e)) (q (w 0x1fc13181850256 0x169c3a381050762 0x5402780b701a2 0xeec28182b0809f) (w 0x4c21882430a6e 0x3463088682816f 0x1994218814f016d 0x1640338087060e))) (q (q (w 0x158c30582db0746 0xa84068860905a2 0x4c15a8571054a 0x1a8c21940b78aee) (w 0x2dc00a410b8852 0x8600a8021009e 0xc041fc40b785fa 0x13c13a81c5016e)) (q (w 0x117400a82b50042 0xf8c12e40b78ae6 0x158c2a381ab0116 0x4ae05b82b50042) (w 0x117402e8399087d 0xfc01d80090102 0x71c09580d10406 0xca40a786090c36)))) (q (q (q (w 0xa8400982fd0602 0x5415a80b7054a 0xc140f88419009e 0x5c421f40818042) (w 0x16426283990212 0x2040ff828b011e 0xc1420c8329029e 0x5400980d10602)) (q (w 0xad401081f1009e 0x20605b82a1054a 0x5404085a70209 0x840ed85ee816f) (w 0x20415d82770b4e 0x5605b804f002a 0x8600a8205036d 0x13e19a86830e8d))) (q (q (w 0xcfc341859d06f1 0x20600a801300e2 0x1212010c02108e1 0x542b882110442) (w 0x34615b8014816f 0x972010c02108fd 0x1554112812b83f6 0x15c400a820d0976)) (q (w 0x193c01080b6825f 0x15c409783010026 0x4be108847a816f 0x15c4108820d0705) (w 0x5415c80d1016e 0x11742b880150976 0xc042b840b78ae6 0x15ac120812a81a3))))) (q (q (q (q (w 0x12ec108820f01a2 0x542b880b704e6 0x84c11940b7820a 0x5415b82b9045a) (w 0xae405b8719016e 0x88c19040d1802a 0x5415b847b00e2 0x70c12e4105816e)) (q (w 0xbb414f80468257 0x21403c862f05aa 0x5f405b827d01be 0xed41f5847d08fe) (w 0xee41fb83b70802 0x193c10083bb0a06 0x34408282490026 0xb1417440478902))) (q (q (w 0xa94190822d0446 0x11e05b8015008e 0x41a03cc3a10029 0x8340d285550446) (w 0x1e603c8015041e 0x722023c0b7008e 0x5415285630e76 0x186417d8216810b)) (q (w 0x16d412f80870522 0x9cc0428079002a 0x79c043829481a3 0x7240688223034a) (w 0x2dc04283ad002a 0xb2413040df808e 0x1c430d856101be 0x540e480d10446)))) (q (q (q (w 0x9cc05b8085075a 0x1aec2d840d1808e 0x1c9c1a0815b016a 0xc410b85670396) (w 0x96c14a861903c2 0xb0400980870116 0x3441908081075a 0x2141398079002a)) (q (w 0xd8206fc0b7008e 0x240ad85ff05ce 0xdc409981830126 0x7b40fe807f0dae) (w 0x12942ac85d7052a 0xc8436f822f01be 0x1e404280d10102 0x54009804704e6))) (q (q (w 0x1e62bb8047816e 0x82040c015025e 0x8603c80810602 0x1492040c1f90529) (w 0x11043ab848300ba 0x15a042c0130866 0x11c22e81010e6a 0x214009847d0862)) (q (w 0x15aa02bc04708ba 0xcdc146835b058e 0xadc15c84bb0456 0x541078211016e) (w 0x84402b40858042 0x15e03c8085002a 0x21600a83a1016d 0x79c0f086910055))))))) (q (q (q (q (q (q (w 0x5400982b7052a 0x4e05b807f008e 0x4c04280810029 0x4e05b805700fe) (w 0x834108820f0bad 0x2dc1528021002a 0x1e04009c01300f2 0x62c0b283fe802b)) (q (w 0xb8430a40218026 0x1d40bd80208057 0x120423383850532 0x11e009864a8043) (w 0x49c12f8069023d 0x10241eb804680af 0x119c03cc0130316 0xafc02b80818432))) (q (q (w 0x2160b1829905f6 0x1a8a040c0810631 0x11b4232846905a6 0x62c24a807907ca) (w 0xafc02b82190026 0x2140b1844f0102 0x8415482ab0532 0x1e61c4847e80af)) (q (w 0x15a040c38908d9 0x1ac301405780f2 0xc9409e81d2810b 0x102c16d83a3057e) (w 0x2de19a835b099e 0x102a02bc02100ae 0x8402b80d184e2 0x15e32781988043)))) (q (q (q (w 0x10c206fc0130809 0xef420f847f072e 0x4160098413073e 0x41e1c283890915) (w 0x4142cd81190b51 0x41c17d82bf05fe 0x168a082c021087e 0x1b4c082823f05f6)) (q (w 0x193c2e94105856a 0x4be083811f8026 0x1d5c32a85c50ebd 0x4be209812f0026) (w 0x17940a8c0630011 0xab4097815b8c62 0x8421f8303083e 0x47a097c105056a))) (q (q (w 0x124208fc1070d8e 0x1d5c0c6839f077a 0x41c327811f0caa 0x4bc18380ef0026) (w 0x84082843f055a 0x97416585a281df 0x3bc11f857f04da 0x123c2b640ef8da6)) (q (w 0x8421f41058782 0x1d34039848c820f 0x86413981d3063e 0x16d400982bf0c82) (w 0x101208fc2ff0826 0x47c237817d01f2 0x4c17f841f0826 0x1d340438104823f))))) (q (q (q (q (w 0xbfc320811f0232 0x9cc17d82bf087e 0x1b4c07782990042 0x47e1c28480820b) (w 0x1c8c1ad4105820a 0x140c1b4832b08f6 0x65c1db83bb0802 0x113c1c2853b02fa)) (q (w 0x10fc0a884130902 0xc0c13981270bfe 0x8414c8303083e 0x1022097c0ef020a) (w 0x1b1c2408013070a 0x9841eb81bd0d9a 0x1d34039808704fe 0x8641398013087e))) (q (q (w 0xc7c19c83070b6a 0x119c2da82730ad6 0x1b4c0108299025e 0x1a9a010c10501de) (w 0x3be0b98171022a 0x416055806b0781 0x46430980a50289 0x5461dc8396825f)) (q (w 0x6c4004805509a1 0x42402c832504c2 0x5441c984a10272 0x49c15f8471013a) (w 0x344205814f08fe 0x104c17d841f0042 0x49e218810705fe 0x3ec0c881090151)))) (q (q (q (w 0x17fc004847b00f6 0x98402c8303083e 0xc6411881f5035e 0xaa4155840b01a2) (w 0x840838127089e 0x82c1b340a98862 0x11fc238847b05a6 0x113c09381f5029e)) (q (w 0x2a636384310152 0x2da093c0130919 0x2a601080a904e6 0x188c38d808509cd) (w 0x166c02a840b01a2 0x3440ad40b78236 0x2a401080b7057e 0xb438d40b7820e))) (q (q (w 0x4bc04c40d18c46 0x24068817f0302 0xcd41938231020a 0x2dc083869f057e) (w 0x92a010c0210152 0x4c14040a98026 0x416009827e816f 0x94a083c01304a1)) (q (w 0x4c126411b8026 0x5460098284825f 0x167a0adc01309f1 0x4c24a41658026) (w 0x616009849682f7 0xf120c8c013073d 0x4c20441998026 0x6ae009840e834f)))))) (q (q (q (q (q (w 0x19ea0d7c0130701 0x4c3a841b78026 0x72600986c4837b 0x18fa0e9c0130b75) (w 0x4c28e41e18026 0x7b63a283148027 0x41a0fac0710db2 0x188408f41f987a2)) (q (w 0x132408341fb84f2 0x2761be805d013a 0xaea0fdc1fb0db1 0xcdc1f081fb04ee) (w 0x7ee23e81fb04ee 0x170a0fbc1f70629 0xcd415482a50af2 0xd6c16f840a83fb))) (q (q (w 0x47c19a81fd04e6 0xe420fdc47d03f6 0xbf436c82bb0346 0x2c6058845c83fb) (w 0x2c423286a108b1 0x7fe34282ba8163 0xb7430b81bb059d 0x806035864c8377)) (q (w 0x334041866101e9 0xef41d38758841b 0x6f60c781bc842b 0x88604c870d0d85) (w 0x5d2113c3fd0add 0x13a2115c1170092 0x8b60a48147014e 0x622117c65d01e9)))) (q (q (q (w 0x84a118c6230f16 0x30e0c482a50186 0x188c0a380d70bd5 0x84e08c83c10aea) (w 0x522119c66d0405 0x19c03b871d0bf2 0x197404980ae8487 0x9bc26740af8cb6)) (q (w 0x87409342498b82 0x93610e81508497 0xd6a127c38b08f5 0xbf41274251867e) (w 0x97613b807884a7 0x17ea131c55b00f1 0xaac31d426d854a 0x10c40a7819284df))) (q (q (w 0xfb418e81090b96 0xdf41e983cd077a 0x524214427981ee 0x16404c80b300ba) (w 0x1740a4842e84ff 0x9fc2f880990166 0x87413c81e100b2 0x9e622e82ff04a6)) (q (w 0x17cc0b3858508cd 0x172c04c80b30096 0x274216404b81b6 0x17cc28b409d8eca) (w 0x107c04e81838306 0x36c13c804b01ee 0xd5c1a981f502ee 0xddc17f86050656))))) (q (q (q (q (w 0xbec17882ab0a52 0x1e41398263023e 0x94c132825d08fa 0x94c227404b8352) (w 0x1e4139845d0096 0x12c0c184648097 0x5dc0fa80db04f2 0xbfc195835306ae)) (q (w 0xbc4302852906ee 0x47c13182fb0556 0x9cc23e825d04ca 0x7ec03c404b80f2) (w 0x93c0258317013b 0xd041b681f68097 0x47c03c84f106b6 0x1b8c15d824f0096))) (q (q (w 0x12c12985a30bea 0x1a412782fb04fa 0x86422e804b04be 0x93c04e821d062e) (w 0xaec0f38590813b 0x47c04082a5051e 0x119a040c04b04a6 0xa940fe4183854a)) (q (w 0x20408f804b08ce 0x2061278219013a 0x1ccc16f83130389 0x27608f804b049e) (w 0x4120f3c2510db1 0x424039831d0bba 0x64a0fac16f02e6 0x10fc0bc804707aa)))) (q (q (q (w 0x2ec081846703ea 0x534038831501ee 0x2041be836105fe 0xa9414c825103f6) (w 0x2740f3836f0656 0xd6c08f804b049e 0x13bc2c440478096 0x47c04e804705be)) (q (w 0x11e03c824f0096 0x1cb2025c17b0bd9 0x874082407980f6 0x27610e811a8103) (w 0xc2a05dc2fd089d 0xf4408d41038202 0x64e33c81a6823f 0x87c1b041e7843a))) (q (q (w 0x17440c841f58292 0x7ee03d851283ef 0x43a0fec0530241 0x4d409c8125008a) (w 0x3f41de83af032a 0x116025819101fe 0xaec1ba833f0975 0x1d0412282d881fb)) (q (w 0x5c4206816e81ff 0x25c2bc8763021f 0x146c2174115822a 0x37a092c437070e) (w 0x4e60bc8135808e 0x5e60d481f90355 0x18aa0fcc29d0901 0xbc34a40498092)))))))) (q (q (q (q (q (q (q (w 0x1ca2017c1730a0a 0x172417381a1039e 0xbfc18181110232 0x8f41af41a1827a) (w 0x119a0e7c70f046e 0x6a404e421f843a 0x12ec3248626813b 0x93e0c08696848b)) (q (w 0xb6c04c840b0bae 0x93a128c6b905ba 0x194274424f8556 0x3140e8802284a7) (w 0x5e427b812e8047 0x6641e7844f08ba 0xbf40bcc41f031e 0x99402381a50dc2))) (q (q (w 0x73c03d805904ee 0x1a417f82df022e 0x44407f85c904a6 0xaea07fc119027a) (w 0x3fc1af82470622 0x4f408881190b92 0x145c023817881ff 0x15f417e876b0d72)) (q (w 0x994034805902e6 0x39c01b80ba82f3 0x107c0c78191074e 0x14b407b8179018e) (w 0xac023835d0046 0x3fc03c809305c2 0x46417f806900f6 0xc0a0813d022e)))) (q (q (q (w 0xae4101402384a6 0x37c0bb81730062 0xec023818f0a76 0xc0df802300f6) (w 0x1d5a015c06904a6 0xf9406f8245061a 0x11c0c7817b0a76 0xba07fc2d1040a)) (q (w 0x3fc101803103fe 0x1a74011803b0222 0xc1420f802b06c2 0xc09e81190282) (w 0x6aa015c06904a6 0xaa017c047031e 0x14fc351402b8602 0x3fe22781c90077))) (q (q (w 0x114c235803b03c1 0x87c18e403b81fe 0x7840e4844a81ff 0x11f407f83f307a2) (w 0x99419586b908ba 0x5e61b0835d03ea 0x3d405f80790341 0x2fe1298141019a)) (q (w 0x63c05f86a3082d 0xfc41f68503034e 0x11c19580ff0116 0x1a4015817905a2) (w 0x42402c813d0282 0x99401d40bf8232 0x5e416880bf06be 0x4f4015814100d2))))) (q (q (q (q (w 0x11ec084811900b2 0xee08c847d0046 0x37a05fc1bd083d 0x11c2108539031e) (w 0x5cc0bb80bf817e 0x6ec18180990196 0x1ec16080030076 0x94c01180690056)) (q (w 0x117408c81110282 0x158c28b402b80d2 0x1e42e481cf05b6 0x44408b86eb0376) (w 0x8c0018141027a 0x1a41a481130582 0xee129802b0232 0xec10680db0185))) (q (q (w 0xecc089834903ba 0x1a403d802b0f1a 0xc08881170232 0x8e2011c02304a6) (w 0x32c070402b8482 0x30e13b87608077 0xb8c0e382330e59 0x17408340cb8e4e)) (q (w 0x113c18286bc8227 0x3cc307800882f3 0x9640df40f3807a 0x68601181488333) (w 0x69600c80170781 0x6ee11580d70091 0x161a0dfc0490011 0x8ac02681bb0e7e)))) (q (q (q (w 0xb342b641bb800e 0x52c1098797003e 0x6ee08c80050376 0x73e08c87670295) (w 0x74608c807f0469 0x744100835702c1 0x84c0dd80ab060e 0xc94098814b016a)) (q (w 0x2ec2668119028e 0x2ee0e782130376 0x84c05d80a70999 0x2ee0dd81190296) (w 0x6043a6807b0db5 0x4c60dd8119012e 0x1d2403786fb0159 0x113a099c0950266))) (q (q (w 0x8c400441cf8602 0x1a409981cf099a 0x4c40dd811900ca 0x1940df41318176) (w 0x2ee05d813101a2 0x6da098c5190add 0x1940a5809b0a76 0x113c17e83010262)) (q (w 0x5c40b780c7005a 0xb60bc841f008e 0x9b2098c53b0095 0x4ce152855b01fa) (w 0x5d20dfc0970d61 0x9ec018856707ba 0x20c1528293052a 0x6860d08144839f)))))) (q (q (q (q (q (w 0x23a0e8c03f011d 0x6820eec03d00ca 0x7fe05181f582b2 0x23a100c0a7083d) (w 0xcd419140498092 0x45617f8114841b 0x1e220d1c1a30675 0xc031421f800a)) (q (w 0x8ae003831a80c7 0x4e2118c50702f1 0xe1c0da41398316 0x3960c780e4836b) (w 0x852123c18f0eb9 0xe240094215831e 0x65e02381968027 0x3ca0ccc0170331))) (q (q (w 0x28407a40f38072 0x7ac2b34253807a 0x96604f841e83d7 0x37a07fc3ed01fd) (w 0x6a4054425d8202 0x98e182841e8153 0x10ba13bc0850011 0x2a6054812f00ba)) (q (w 0x1c6a06fc53901bd 0x49213cc0d1019e 0x11c025412586b2 0x36c06e837684f7) (w 0xa0637f841e84ff 0x5cc0c7835500f6 0x1b1c21f83730cb2 0x5cc21f42838316)))) (q (q (q (w 0x92a03ac07300ea 0xa0c03a8285808e 0xa6406d80dd01aa 0x9fc152846704fe) (w 0x36c06e86c108fa 0xa0c2f0845c8507 0x1b04154840b038e 0x9fc15280db01ba)) (q (w 0x374360847c8507 0x534025428b81b6 0x3dc0c5804706c2 0x60c13f418b8506) (w 0x4240b7843e8307 0x1d4082428d863a 0xf641f7828c80eb 0x3540c1821d00ea))) (q (q (w 0x9fc1ad832b0532 0xa2c0c5828301b6 0x10413d407588ba 0xa0c03a8361029a) (w 0xcd42c1407581ee 0x112c0f3845281ab 0x82c08140db8892 0x36c2ad80fc8207)) (q (w 0x4ec00d40fd82f2 0x1c9c0e181cd0012 0x156c15d8089042e 0x163403c80fd03e2) (w 0x93c02380930056 0x1964179858f0656 0x5bc01181730212 0x3f60c0837701b2))))) (q (q (q (q (w 0x4cc2eb855b04ed 0x93c19f80fd0106 0x5cc32c82f30b1e 0x20e0c0837701b2) (w 0x11ea07ec3050dbd 0xc1c0f884190616 0x1b7a099c205008e 0x6bc28181330602)) (q (w 0x11c07e841f031e 0x6041bb82f305d6 0x20c29082bb068a 0x8ca041c0970b1e) (w 0x21c1ad855d0eda 0xc1404982b50112 0xc2416880830602 0x6bc281847b01f6))) (q (q (w 0xc1420f836d008e 0xbac06c818102e6 0x12ec0f881790106 0x78a043c0830552) (w 0xd840c381c70196 0x126c10a814d006a 0x3ec1de82a5008e 0x64423d8305083e)) (q (w 0x12ec0f881790126 0x156c02380830552 0x60404b80870686 0x8c0164089849e) (w 0x21c1a183050112 0xb60f88181012e 0x9c2ad80750075 0x682013c181049e)))) (q (q (q (w 0x38403a80eb06ae 0x3240b980270066 0x25c1a18373060e 0xce0168181049e) (w 0xee37f80f30e15 0xec0a0808d01e9 0x5cc0b78659060e 0xcc06e80d900f2)) (q (w 0xce0498181005a 0x36a01dc5550bed 0x5c425381090656 0x1124125807302e6) (w 0x112c229840b0076 0xa640c0824f02f2 0x176c0c94087854a 0x60435e821d0496))) (q (q (w 0xcac02383030532 0x22622e80830066 0x4ec0d982510ab9 0x196403c876f0012) (w 0x25c04484a702de 0x102c01981810126 0xd0a044c47d0106 0x36405581b304a2)) (q (w 0x5cc396822b0012 0xc0c0c08093012e 0x236041840b0066 0x24e063876501cd) (w 0x2409d81b304a1 0x156c16d802706c2 0x60412780970686 0x234041840b0066))))))) (q (q (q (q (q (q (w 0x9c1758102804f 0xe94049816f0cb2 0x3ec0c781af0a06 0x60404484690836) (w 0xcc0438303054a 0x9e0238083005a 0xcc013803b0815 0x9e04182a5049e)) (q (w 0xaa420580710da9 0xa9c179855b00ea 0x6041278083004e 0x1b042ae871c804f) (w 0x3440dd80d90012 0x9e0c080270e36 0x1fc019c06503a1 0x1d62a981488077))) (q (q (w 0x1d2041c17d08f1 0x14e2043c203002e 0x7c40bc804b060a 0x2260a6804705fa) (w 0xc0cf81cb0359 0xb940ff82e6811b 0xc0417e86f7011a 0x11ba044c03b0112)) (q (w 0x4c2046c24d02b6 0x5340f8804702f2 0x3fc0d3409384c6 0x5dc01681ee8157) (w 0xb60f880bb037a 0x3e043800f00e9 0x6d41b2835d0915 0x75400782050616)))) (q (q (q (w 0x1cc0de808d0106 0x2ac195802d0066 0x107c049808908ba 0xf940d583db0a72) (w 0x5e4182847b02f6 0x7c401d8301008e 0x3e0f880bb08fa 0x24c00781090b71)) (q (w 0x14e4025400f85fa 0xce34d82ba805b 0x84a01dc1010271 0x161c11a8051009a) (w 0xe420f404b8232 0x1d609585a280a3 0xea2043c18f0ef5 0x8ba044c14b014e))) (q (q (w 0x1ec25581750282 0x144c0328039019a 0x1cbc0b8408d86c6 0x2341ce84e902ea) (w 0xedc10e80148127 0x5340cd845d08fa 0x5ac07a80f70292 0xdf413e80730112)) (q (w 0xf040be829d0e0e 0x234049803d014e 0x234049803d011e 0x1ad4363808d09ba) (w 0x9ac11840158d7a 0x9ac089408d82aa 0x32401381be8127 0x18f404f81f48193))))) (q (q (q (q (w 0x7bc0b785990e1a 0x34615282948197 0xaec36c822500e9 0x19a423e40758a66) (w 0x36e02e843281b3 0x46c10e826b08d9 0xa9414940dd820e 0x3ae080848481c3)) (q (w 0x11ea079c0470355 0x1640b240fd8e02 0x127423e40ff808e 0x41e023819a8207) (w 0x8e2089c3170241 0x11c1a84119862e 0x486023834c8237 0x8da095c22908f9))) (q (q (w 0xc5c11d4131862e 0x59618f847c8267 0x65208ec11d08f9 0xc5c296416f808e) (w 0x60e2c3847c82fb 0x11f20c3c3c308f9 0x68c23e418b8782 0x5ee023817a8327)) (q (w 0x6420c2c0470309 0x11c0d74191808e 0x66e2df847c832b 0x9d20cfc5cf08f9) (w 0x1a7c23e41a3862e 0x6ae320847c834f 0x11f20d6c3170c39 0x139423e41af8d56)))) (q (q (q (w 0x1be037847c8367 0x11f20dac59b08f9 0xcf423e41bd8bfa 0x70e18b8346837f) (w 0x11f20e3c3170c79 0x1d1c23e41cb8e7a 0x74611a847c839b 0x57a0dbc047036d)) (q (w 0x11c0e9415f808e 0x75618b81e083a7 0x3920f0c56d08f9 0xc5c20140e5808e) (w 0x79e18b86f483c7 0xd22031c06308f9 0x8423e41f5862e 0x15e02380568043))) (q (q (w 0x49a077c0ef08f9 0x13c23e4127808e 0x89618b826e809f 0x9b2114c3170a5d) (w 0xc5c282422f862e 0x85602382148463 0x11f2119c75508f9 0x92423e420d841a)) (q (w 0x1160238044846b 0x11f211bc62308f9 0x2ec23e4115822a 0x8e618b85c88177) (w 0x179a109c21308f9 0xc5c31b423b862e 0x6ee0dd847c8493 0xaa123c047048d)))))) (q (q (q (q (q (w 0x69423e402b862e 0x92e13c847c834b 0x97206fc04701bd 0x11c0fb4251808e) (w 0x35606a847c83ef 0x2aa016c0470059 0xc5c0fe4047808e 0x12e025847c8157)) (q (w 0x32a064c3170191 0x1d423e40cb862e 0x1b3c00a86d080eb 0x10b4022846883fb) (w 0x1140fc8104808b 0x1160fe80f307b6 0x72c04c824f0aa9 0x924139864f008a))) (q (q (w 0x2842f1854f0432 0x58c04d80a70032 0x7c03980050006 0x6635b807f05fe) (w 0x1b1c0c280eb04f5 0x3d40b5806f0656 0x193c00d8025017a 0x994139827104aa)) (q (w 0x1b1c13d401b85fe 0x93c04c80c501ee 0x574345864f042e 0x13c15d81b1001a) (w 0x840e5801b04c2 0x7c00286f90232 0x1fc182830305fe 0xf403380190d6e)))) (q (q (q (w 0x9ec00980ea801b 0x99415a864f0d8e 0xbfc00685a10b1a 0x5ac065400d80ce) (w 0x62c366802702ce 0xbfc03386b7001a 0x1aec2a1400d8032 0x1b34094816b0386)) (q (w 0xbfc35b81490316 0xf403380190606 0x13fc0fb4013801a 0x6e0fe864f0033) (w 0xd840a782d10215 0x5ec00c83e5029a 0x4c0fe801b04e6 0x1fc18282ff001a))) (q (q (w 0x54240400d8d6e 0x341d4401388ce 0x660068008802b 0x5dc00dc14f03ed) (w 0x9600c818d0cb2 0x9400c80150d91 0x9619681208033 0x3b40b6817703ed)) (q (w 0x1c1c08b860f029a 0x18404784310e56 0x5400680190012 0x5d401c80ae8033) (w 0x643c880cd02e6 0x41a006c00d002a 0x404022c3e9077a 0x1b2c21982d30216))))) (q (q (q (q (w 0x11fc32781f7031a 0x7c04c86bb046a 0x194c0d683050606 0x137401c82ff02ee) (w 0x5cc00681810f22 0x3600a8019019a 0x107a00ac64f04f5 0x1ec0d64019807a)) (q (w 0x13e07c8138807b 0x78a033c15503a5 0x7d4099406b80d6 0xaea037c1f10176) (w 0x47c07940a187c6 0x88c25d80a0814f 0xce01982028143 0x15ac016c64f0059))) (q (q (w 0x5e4120820f0602 0x844182823d03e2 0x13403640af8976 0x7c40bc802c817b) (w 0x3542b48234805b 0x7a4156802d0366 0x28415f811905fa 0xc04182823f0406)) (q (w 0x95c12d82bb0116 0xca016c0af009a 0xce10182bb050e 0xf4c1de853b00ad) (w 0x99432b81db025e 0x80c20f82fd0066 0xc01f8017060a 0x5e4016845d017a)))) (w 0x13410c805903e2 0x17815e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099395317538511470598),(6,14429937839),(7,963884132261617799),(9,16913219647),(10,136351656165424),(11,116012369756311),(12,9597673518),(13,4161241143),(14,10330573039829757640714),(15,1859759),(16,995415378846400626),(17,1121499123834839191),(18,13872514559911175979064),(19,139100771770541),(21,1103501769634365555),(23,3506223),(29,925755),(30,842273197621600371),(32,14429921343),(34,202863922315312),(35,8043302896921897058354),(36,846779544618819726),(37,8338910223695779127410),(39,483375),(40,9597706286),(42,136355885326525),(43,1441288232414724144),(49,968376736503914610),(51,991279),(53,8043748803868984664179),(55,64685316807729705762570379),(56,16174973137),(58,8892366592403075424370),(60,1139513522344231051),(64,12765664863547799822362),(65,138553900974141),(66,972895730502393991),(67,1892415),(68,6899906540167461298326),(70,4464621029226292174870),(72,1819518574713471015),(73,1540297598853234743),(78,103367400792108542871592982),(83,391858252256100374),(84,103371643899028217363316815),(85,950359589014364275),(88,100953792421997814362005518),(91,1558296054712582170),(92,120410416005259),(93,102816619053134),(95,16107552828),(96,13423288457),(97,139104932765880),(100,1139513521807401075),(104,139102919409818),(108,1017933926738837618),(109,1080963973643952151),(110,103372308143959300899389462),(111,131953072783420),(112,139102919475354),(114,270242369075757094),(119,6936818041063652671602),(121,3506238),(126,136355549855849),(127,680077632351952946),(129,842271545871089778),(131,175925887434800),(135,846779546229653676),(137,819754100241612915),(138,132503701987442),(140,981901281160478835),(141,1693419987324829752),(142,102816350888050),(145,990912328974688403),(146,931005871429888218022766116918),(147,414381199000584218),(149,120410819158130),(150,100617260679306),(151,1540279456911474710),(152,963886882650996851),(154,4161241136),(168,1558295504352788506),(173,8389115952),(175,21475295279),(178,134704335839346),(183,175926021685304),(188,639039),(189,3383358),(190,1103499570611110003),(193,1017928977057505394),(195,9298276030116244635762),(197,842273746773524594),(200,3539006),(201,139104328786034),(202,3473470),(203,175926021685296),(204,126458401448087),(205,124259109585010),(206,222656742391880),(207,76472675608380615521681522),(208,1121499123901980838),(209,9187460451637516640371),(210,896319142465953906),(211,9335174021861613166706),(213,1121520564580032626),(214,6899902034917157068915),(215,9298276030114432434290),(217,1139547610090455154),(218,1099002566443196530),(219,279249568330498086),(221,102816619323506),(222,842274297670320242),(223,1139534962686836850),(226,139102718132424),(227,76473708756653131980701811),(228,846820508149126327687409426454),(230,1139547609687883890),(231,9335169525960714707083),(232,8338910223695174844530),(233,458799),(234,846820507706404471567714803734),(238,100617059254407),(240,69520134534379144305754226),(243,569518312461471699435135221875),(245,9335151511563413455051),(246,76473745654669070766309552),(247,1139544862250991788),(251,4161241144),(252,16912195675),(253,102816619389079),(255,1121499123834757255),(256,100616522227758),(262,1139547610090717298),(265,842273745968218226),(266,15975704609030874193934),(269,34759974995184208725999622),(271,8486470650642897944723),(272,9334894775044209459368),(274,1139547061341495411),(275,8486326530506415587471),(276,66196584758190690435940467),(277,9334894775044343546003),(278,6899911046515867697290),(279,76472638728416462399701107),(280,6936818044912748806259),(281,76473745587107379573063794),(283,846779546565034098),(284,9298280537012527595635),(285,6899902032168378056819),(289,7932942225992777425031),(290,9335174029561080455375),(291,1441290435330244655),(293,6936818045462101983346),(294,12765664862997775466522),(295,139101979762861),(296,7583809596),(297,792729753094529159),(300,100616656707630),(305,1695790),(317,4161208368),(320,828762946549137454),(322,4243165518152533000218),(343,10402971711),(461,3547417),(466,3481903),(467,3547439),(468,12550627462),(471,3547447),(478,3547457),(483,3514703),(485,3383639),(488,3514711),(491,3416411),(493,3514715),(499,139104597278781),(515,986403780940742794),(517,16980353224),(591,118209782169742),(596,842267148361449518),(604,113811735634063),(618,120409073827982),(622,102816082477195),(623,102814404690054),(625,986402131471908998),(628,842273747645841542),(629,284757342233196325944452268058),(630,34760011924706101771681818),(632,1139547611097399480),(639,2064445),(640,102816686727315),(646,842270998531358858),(647,16643465271),(649,12282159242),(657,824257699399393415),(669,16106528815),(680,995413729243398294),(682,14564384972),(686,16644513965),(700,1974499),(705,136905573990569),(706,120410617782426),(709,27506161805062804009533446),(713,175930249560120),(714,116011027513491),(715,120409141239986),(716,134702725243050),(723,136903963369680),(731,175929444196399),(753,972895730300936330),(775,842273746773524627),(788,9187564044322335940742),(803,1139547609419407541),(807,16644489273),(808,138550679412790),(809,102816485294234),(811,981904030141407378),(814,138551150141617),(818,6936818041062713122950),(823,1523773),(833,1121530462130905270),(838,120410684416142),(840,117659959222411),(841,100615649869962),(849,202317723664463),(850,120409074057386),(857,995415378779332754),(858,1523775),(862,1425471),(863,102815948431406),(867,1491007),(878,891813343278465159),(888,103916131229846),(889,1974318),(897,100615649910926),(898,1433702),(911,6899911046515666509959),(914,12618117945200271351830),(932,103916131229862),(933,9298276030114096889970),(934,1135009922515615898),(935,102816619585650),(937,139104933027954),(941,1022417731935420554),(948,131956832059439),(954,113809789468811),(955,14362288217),(957,1892398),(958,1035945570160394329),(963,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2538190,get4 s2538190 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2538190 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7c40bc82fd01bd 0x4c405d83050cde 0x1340f882bb047e 0x80a016c01700d2) (w 0xc040cc84e30972 0x194026802d0cae 0x19ba016c01700d2 0x5e406f800900de)) (q (w 0xb4182821103e2 0x13400b806500d2 0xb607a841e802f 0x682010c1190041) (w 0xce04b81570e3e 0xcc01fc1ff0131 0x136006841e8067 0x3635a800d0d79))) (q (q (w 0x1ad435e84dd0459 0x4a045c51300df 0x22c06680790d4a 0x50435e809f0d6a) (w 0x7ec037409f80de 0xf2c0e440a18d6a 0x41c32e83b5039e 0x5e4046877d02aa)) (q (w 0x2360bb80f70d6a 0xb4c0aa80450d45 0x19940bb808d08b6 0xbfc23f80f708f6) (w 0x22c066803901ea 0x6840de81450142 0x21c35a8179013e 0x19402c86bd001a)))) (q (q (q (w 0x7ec35a400d80de 0x11fc323803e8073 0x1ad40098777004e 0x4e132800d0082) (w 0x7040dc80c10db9 0x13b4275829b0b16 0x1cc020801300b6 0xb0c157800b0352)) (q (w 0x5e40f886b500fe 0x4c00e403f801a 0xf5c0a881d703b2 0x2741e983cd0736) (w 0x1cc0a6821d007e 0x5e435a807f055e 0x1ad403f8467001a 0x4c3a780888027))) (q (q (w 0x63c20f86b50072 0x4c38286bc8027 0x4e006804108ba 0x1e1c35a401d83ba) (w 0x1ad4066801d0012 0xb4c08d40398d7a 0x4f426e84e8807f 0x1ad401c800d02ea)) (q (w 0xe635e801d0026 0x7426f80ed02e9 0x3401c813f0276 0x1b1c35e80130d6a) (w 0x642009c0f3001b 0x3400d401d801a 0xe60a7815e8037 0x1060d981bf02c1))))) (q (q (q (q (w 0x39a022c00d01d1 0x340cb405b801a 0x21e006813680df 0x56a044c00d02dd) (w 0x342c9408b801a 0x27e006817a811b 0x4d2050c00d0329 0x340db40af801a)) (q (w 0x15e0068056817b 0xa12060c00d024d 0x3413d40c5801a 0x35600682508197) (w 0x11a06fc00d03ed 0x3407f4047801a 0x56006801481cf 0x1aca006c00d014d))) (q (q (w 0x84412240218042 0x2e400b8296814f 0x16a00bc1df00fa 0x2c203ec0f9006e) (w 0x55424540b98416 0x3ae0a9845481d3 0xb2079c5790e95 0x53406f40f581ee)) (q (w 0xcac084804681ff 0x41e0a680ca820b 0x27623b809d08d9 0xfc085c26b08a9) (w 0x1144226845501d6 0x24e049847e807f 0x33a021c0e30085 0x33420f40cf81c6)))) (q (q (q (w 0x3ae078841e819b 0x2b2076c0ed083d 0x7c20f40ad81c6 0x3c60718594803f) (w 0x18a208cc1ad083d 0x38c0f0411b81c6 0x486071821e823f 0x107a093c4dd083d)) (q (w 0x38c28640ef81de 0x4c607182268253 0x43a099c0e30455 0x94c20f410f81c6) (w 0x4de071824a826b 0x107a05fc0e3017d 0xf420f40c98192 0x38e08080ca807b))) (q (q (w 0x27c1da85b708f5 0x11ec07d80568203 0x2fa02bc09f076a 0x29c0e240fb82ee) (w 0x752053c2730346 0x72209cc44b0216 0x4e40d4809d0efa 0xec21f409d81ba)) (q (w 0x64c119403b88f6 0xee379803a81bb 0xee01d804f087d 0x120407e850f0049) (w 0x27c1fa843108fe 0x4640558406804b 0x13e01d865302ea 0xea055c1110075)))))) (q (q (q (q (q (w 0x40c01d40fd82fe 0x1fe03f803a8207 0xea03dc07b0075 0x59c01d411182d6) (w 0x1de03b803a8273 0xea09dc1730075 0x5d401d413d82e2 0x5160b6803a827f)) (q (w 0xea0a8c74f0075 0x33401d41538d7e 0x47608e803a819b 0xea08bc1170075) (w 0xea401d415b82d2 0x57e0c1803a82bb 0xea0b1c18b0075 0x3c401d41678b32))) (q (q (w 0x5a60cf803a81e3 0xea0b5c1a70075 0x46401d416d8356 0x5be307803a8233) (w 0xea0b8c71f0075 0x6f401d4173836a 0x47e08f803a82eb 0xea090c1210075)) (q (w 0x140401d4127824e 0x3be077803a82f3 0xea0bdc74d0075 0x8c401d41298252) (w 0x606121803a82ff 0xea099c1330075 0x43c01d407980f2 0x60e11b803a821f)))) (q (q (q (w 0xea08ac1150075 0x48c01d4185849e 0x2ee05d803a8247 0xea0c5c1a10075) (w 0x12401d40238046 0x636109803a8093 0xea0c7c23b0075 0x69401d41918b2e)) (q (w 0x9e013803a8327 0xea09bc1370075 0x3c01d404b8096 0x326064803a801f) (w 0xea031c0630075 0x12a401d41958d4a 0x136026803a832f 0xea01ec03d0075))) (q (q (w 0xcc01d419989d2 0x67e26a803a8067 0xea0d0c2210075 0x354219403b8376) (w 0x4e414481cc81ab 0x56412c818a8273 0x696084813c8347 0x3b404c81570315)) (q (w 0x65a0abc1a302a6 0x1a320a9c1530066 0x101c027822901d6 0x13401e807f04c6) (w 0x19400c808e807b 0x8c0938198809f 0x3340ab869281d7 0x5e60bc828082af))))) (q (q (q (q (w 0x4ae150812b0525 0x1bcc1b881eb0529 0x59c0f741a3854a 0x4e4106416782fe) (w 0x5dc0d241398366 0x4f408281ee82ff 0x1d4c09c81a2820b 0x5dc06f401f803e)) (q (w 0x13422e80c9020a 0x963278025007a 0x81405881f30125 0x93414c82bb007e) (w 0x940398431018a 0xf6c1e883c708ba 0x119c04f83f50026 0x96026803d04c6))) (q (q (w 0x99421880a9007d 0xfd4233821d004a 0x1174009809f07a2 0x1bcc026803d04c6) (w 0xf60bb8088804b 0xef415280e102d2 0x174092403f803a 0x27c1fa845d01b6)) (q (w 0x37c0d480828127 0x24c006812f0216 0xf4401f81870432 0x193c15f812b0026) (w 0x1174012807f04c6 0x10ca006c6f3009a 0xf409e403f824a 0x24c01f80870212)))) (q (q (q (w 0xef41d783f50c9e 0x1bcc026801d013e 0x21c08481d0807b 0x741d7845d00ba) (w 0x27c1fa864f007e 0xafc0068025009a 0x36379803d00ee 0x14c09e81770035)) (q (w 0x46420382290862 0x1a0c0774025809a 0x16409782650b06 0x8640b28019033e) (w 0x13422e84070206 0x1343488126807b 0x7c01e817a807f 0xafc006802502da))) (q (q (w 0x98c00983d1007e 0x6c0bf80e6803f 0x10c400c808f029e 0x352012c18f032e) (w 0xf602481770036 0xf401a80b9089d 0x4c1e3802508f6 0x960268263003e)) (q (w 0x35201ec14f01cd 0x64047803d0ca2 0xfc0e881090206 0x3415f802501ba) (w 0x5ea01ec04d003e 0x5b406e803d023a 0xafc00f804d004a 0x6a00fc6f3001a))))))) (q (q (q (q (q (q (w 0x7e4062401b89fe 0x11a40a780e2804b 0x9a41338000807b 0x93405481e503b2) (w 0x113c01e821d018a 0x2c1958047021a 0x1dc0ad819703de 0x4c1ed843107a2)) (q (w 0x7c131807f00e6 0x6064804d08ba 0x26400480f70269 0x59c0bb80fd00de) (w 0x324000801d077a 0x600f807700f6 0x94237814f0119 0x201ec01d077a))) (q (q (w 0x1174218803d0de6 0x13400f807f00e6 0x1bcc06e801a8003 0x1fc00682bf0002) (w 0x6218804d003e 0x1122006c2010011 0x2dc06081c10436 0xf6c14c840b0102)) (q (w 0x9422e401b8026 0x3b40b7401f88ce 0x3342898197011e 0x37a012c001009e) (w 0x11fc0a2817702aa 0x5dc09d403d804a 0x50401680f7015e 0xf40cc812700a2)))) (q (q (q (w 0x96000804f004a 0x1dc00681110259 0xf6000802500f6 0xb407b81070291) (w 0xf40ae80650032 0x9403d8077001a 0x3ac00040258002 0x13c0ab813f004a)) (q (w 0x3d2016c001004a 0x52c0cc80cb0032 0x54c006814d0a26 0xb403d807702f2) (w 0x63bd8001004a 0x3605083a500b5 0x6623787250915 0x960ac80a50315))) (q (q (w 0x222016c1710291 0x534015840b07ce 0x79c016825f010a 0x8e2015c0270aaa) (w 0x62c08d80ad012a 0x5c0cc8128805b 0x2ac0e3403d8002 0x3201fc027021e)) (q (w 0x4ec02480c7006a 0x25c067400d82ee 0x126094818f0226 0x91a006c00d015d) (w 0xc04090404d829e 0x403487750012 0x3e035800e809f 0x1400180490001))))) (q (q (q (q (w 0x1463788144800b 0x18409185850aa1 0x400b804901e2 0x10e021808e802f) (w 0x741de80390861 0xef402640398002 0x74a024c01d0862 0x193c0e9404d829a)) (q (w 0x7407c821480a7 0x16e034849f006a 0xb84059807103d9 0x1da40c580c309e2) (w 0x96000802502b2 0xdc201fc0fb007d 0x5f411e82bb061e 0x17607082a5045e))) (q (q (w 0x2ba030c06708c1 0x19e09d817701f2 0x27402c808f0052 0x89417d805d00c2) (w 0x9400983d1007e 0x512012c00100f2 0xd4063808f0046 0x62c04d8045017a)) (q (w 0x32c1d38177029a 0xa629d801d017e 0xa417d804d0059 0x22a016c0010053) (w 0xd60e980e901f2 0x16c0048025005a 0x10a012c0010072 0xe4012800700be)))) (q (q (q (w 0x29c00a40258002 0x5618082fd0a76 0x9400082fd0091 0x940008017002a) (w 0x1b43ba8008802b 0x3200ac025002a 0x9400082fd0a76 0x31c05e400d802a)) (q (w 0x62c29d813f0136 0x1dd40ac82fd0046 0x4099800900f2 0x71a00ac0010052) (w 0x1e404a82fd01f6 0x401381330012 0x5e012800d002a 0x14ec045801900c1))) (q (q (w 0x16417e801307a2 0x5c01e80090eea 0x94006804f002a 0x33c02840138002) (w 0x4c4052855d02c2 0x1c0c02f816f028e 0x540098007022e 0x1e0008025001a)) (q (w 0x1340c54005800a 0x36032808f0022 0xd401380cf00cd 0x1c0018005001a) (w 0x160ae80038002 0xc013803302b9 0x60400f40078072 0x1fc03981d3029a)))))) (q (q (q (q (w 0xc01c8007000a 0x14c00040078002 0xcbc236400d800e 0x824103801b033a) (w 0x2c406983750122 0xdc03e832b008a 0x50c084844f008e 0x74c037814d02ee)) (q (w 0xe9c015806101f2 0xbc00e83c7077a 0x28c01f82fb044a 0x1400580650342) (w 0x1cc0068027019e 0x403f807700f6 0x1c01a8003000e 0x3c002400b8002))) (q (q (w 0xc03f800100ae 0x2c17e80070016 0x58c291811e8007 0x155412b80f3030a) (w 0x8403880750b4e 0x4540af80d90336 0x401d82fb0af2 0x632002c00302a2)) (q (w 0x1e001807f0a26 0x102005c0ff02e9 0x51c03b875b016a 0x18c034812902c6) (w 0xc01c81510002 0x2e166800a801b 0x64401880550529 0x5ac03f8007032a)))) (q (q (q (w 0x3415f81730096 0xc01c815105f6 0x6bc1ab85e2801f 0x243ad819302e6) (w 0x4a40b1814700ee 0x544000806300d2 0xc406840098006 0x54403f8007032a)) (q (w 0x2c02540078006 0x1da409b8177000e 0xc01c8027001a 0x26c3a440078002) (w 0x5dc29d818901ca 0x6540c880c701ae 0x2e000800302a2 0x400180fb0305))) (q (q (w 0x144c3ad8162801b 0x12c006807b00ee 0xc00380090016 0x1fc0bd40078072) (w 0x3c2bc81150096 0xc01c8151000a 0x1e17e8005800e 0x2ec21881010001)) (w 0x1c002800303e2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h61 h79 h80 h95 h112 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3913 u53 53) u72 72) u117 117)
  have u12 := (R (R (R Z3935 u53 53) u76 76) u117 117)
  have u14 := (R (R (R Z3956 u53 53) u78 78) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u32 := (R (R (R Z4074 u53 53) u96 96) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2538190 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u119 Z2003 119),Z3874,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z663,(R Z2300 u61 61),(R (R Z4161 u53 53) u117 117),Z663⟩,⟨(R u32 (R u8 Z1202 8) 32),(R u127 (R u119 Z2849 119) 127),(R u32 (R u8 Z1202 8) 32),(R u32 (R u8 Z1202 8) 32)⟩,⟨Z1535,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1535,Z1535⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z2086 u33 33),Z4030,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z949,(R u112 Z2356 112),Z949,Z949⟩,⟨(R Z1285 u81 81),Z2958,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1736 98),Z3496,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z2151 98),Z4061,(R u79 Z346 79)⟩,⟨(R u82 Z1010 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1381,Z3004,Z1381,Z1381⟩,⟨Z1799,Z3632,Z1799,Z1799⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2221 u111 111) u123 123),Z4122,(R u79 Z551 79)⟩,⟨Z1126,Z2691,Z1126,Z1126⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z3122 u123 123) u128 128),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R (R Z1901 u97 97) u117 117),Z3765,(R (R Z1901 u97 97) u117 117),(R (R Z1901 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u8 Z2018 8),Z3882,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2309,Z4165,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1235,(R Z2881 u55 55),Z1235,Z1235⟩,⟨(R (R Z1552 u78 78) u96 96),(R u63 (R u32 Z3271 32) 63),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z2096,Z4038,(R u65 Z232 65)⟩,⟨Z961,(R u112 Z2367 112),Z961,Z961⟩,⟨(R u82 Z1316 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1763,Z3559,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z443 65),Z2170,Z4103,(R u65 Z443 65)⟩,⟨Z1051,(R u119 Z2626 119),Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3017 u114 114),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3697,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z557 79),(R u12 Z2232 12),Z4129,(R u79 Z557 79)⟩,⟨(R Z1154 u55 55),(R Z2699 u114 114),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1481,(R Z3200 u61 61),Z1481,Z1481⟩,⟨(R u98 Z1936 98),Z3832,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z2045 112),Z3886,(R u65 Z126 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2324 u111 111),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1262,(R u119 Z2891 119),Z1262,Z1262⟩,⟨(R u63 Z1571 63),Z3328,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z239 65),Z2106,(R (R Z4045 u53 53) u117 117),(R u65 Z239 65)⟩,⟨(R u18 Z972 18),(R u63 Z2396 63),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z2977,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1781,Z3589,Z1781,Z1781⟩⟩,⟨⟨(R u65 Z450 65),(R Z2195 u59 59),Z4110,(R u65 Z450 65)⟩,⟨(R (R Z1075 u81 81) u117 117),Z2647,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u32 Z1401 32),(R Z3096 u59 59),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u98 Z1840 98),Z3722,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R u112 Z2254 112),(R (R Z4153 u53 53) u117 117),(R (R u12 Z590 12) u16 16)⟩,⟨(R u119 Z1171 119),Z2793,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1958,Z3839,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2064,Z4023,(R u65 Z130 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2329,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1274,(R (R Z2933 u59 59) u61 61),Z1274,Z1274⟩,⟨(R u32 (R Z1631 u16 16) 32),Z3341,(R u32 (R Z1631 u16 16) 32),(R u32 (R Z1631 u16 16) 32)⟩⟩,⟨⟨(R u79 Z340 79),(R Z2115 u97 97),Z4049,(R u79 Z340 79)⟩,⟨(R u82 Z1000 82),(R u112 (R u80 Z2479 80) 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1366 u59 59),Z2995,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R Z1793 u97 97),Z3616,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩,⟨⟨Z512,Z2205,Z4114,Z512⟩,⟨(R u82 Z1109 82),Z2678,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1429,Z3117,Z1429,Z1429⟩,⟨Z1867,Z3737,Z1867,Z1867⟩⟩,⟨⟨(R u79 Z657 79),(R u112 Z2266 112),Z4157,(R u79 Z657 79)⟩,⟨(R u32 (R u8 Z1190 8) 32),(R (R Z2802 u114 114) u117 117),(R u32 (R u8 Z1190 8) 32),(R u32 (R u8 Z1190 8) 32)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z3229 u128 128),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u119 Z1987 119),Z3861,(R u119 Z1987 119),(R u119 Z1987 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2006 u111 111),Z3875,(R u65 Z24 65)⟩,⟨Z664,(R Z2301 u61 61),Z4162,Z664⟩,⟨(R (R Z1229 u72 72) u96 96),(R u127 (R u119 Z2850 119) 127),(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R u63 Z3265 63),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z2091,Z4031,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z951,(R u112 Z2357 112),Z951,Z951⟩,⟨(R Z1286 u81 81),(R (R Z2959 u123 123) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u98 Z1739 98),Z3536,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z2154 98),Z4062,(R Z349 u72 72)⟩,⟨(R u82 Z1011 82),Z2594,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1388 u95 95),(R Z3013 u114 114),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1826 98),Z3639,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z554,(R (R Z2222 u111 111) u123 123),Z4123,Z554⟩,⟨Z1129,Z2693,Z1129,Z1129⟩,⟨Z1447,Z3177,Z1447,Z1447⟩,⟨(R (R Z1903 u97 97) u117 117),Z3784,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R u8 Z2021 8),Z3883,Z88⟩,⟨(R u80 (R u79 Z755 79) 80),Z2311,Z4167,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1248,(R Z2883 u55 55),Z1248,Z1248⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z2097,Z4039,(R u65 Z233 65)⟩,⟨Z963,(R u112 Z2369 112),Z963,Z963⟩,⟨(R u82 Z1319 82),Z2965,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1777,Z3572,Z1777,Z1777⟩⟩,⟨⟨(R u65 Z446 65),(R Z2191 u59 59),Z4104,(R u65 Z446 65)⟩,⟨Z1057,(R u119 Z2632 119),Z1057,Z1057⟩,⟨(R (R Z1393 u95 95) u123 123),Z3085,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3716,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z558,(R u12 Z2233 12),Z4130,Z558⟩,⟨(R u119 Z1162 119),Z2753,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨Z1490,(R Z3201 u61 61),Z1490,Z1490⟩,⟨(R u98 Z1937 98),Z3833,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u112 Z2051 112),Z4017,(R u65 Z127 65)⟩,⟨(R u82 Z906 82),(R (R Z2325 u111 111) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1265,Z2897,Z1265,Z1265⟩,⟨(R u32 (R Z1627 u16 16) 32),Z3333,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z2109,Z4046,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z997 82),(R u63 Z2399 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2978,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1782,Z3596,Z1782,Z1782⟩⟩,⟨⟨(R u65 Z452 65),(R Z2196 u59 59),Z4111,(R u65 Z452 65)⟩,⟨(R u18 Z1081 18),Z2652,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u12 Z1404 12),Z3111,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z1850,Z3724,Z1850,Z1850⟩⟩,⟨⟨Z618,(R u112 Z2255 112),Z4154,Z618⟩,⟨(R u119 Z1174 119),Z2794,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z1971,Z3840,Z1971,Z1971⟩⟩⟩,⟨⟨⟨Z139,Z2070,Z4024,Z139⟩,⟨Z917,(R u14 Z2336 14),Z917,Z917⟩,⟨Z1277,(R (R Z2934 u59 59) u61 61),Z1277,Z1277⟩,⟨(R u32 (R Z1632 u16 16) 32),Z3439,(R u32 (R Z1632 u16 16) 32),(R u32 (R Z1632 u16 16) 32)⟩⟩,⟨⟨(R u79 Z341 79),(R Z2116 u97 97),Z4053,(R u79 Z341 79)⟩,⟨(R u82 Z1007 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1369,Z2997,Z1369,Z1369⟩,⟨(R Z1794 u97 97),Z3617,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u12 Z516 12),Z2211,Z4118,(R u12 Z516 12)⟩,⟨(R u82 Z1113 82),Z2681,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z3118 u123 123) u128 128),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z1880,Z3739,Z1880,Z1880⟩⟩,⟨⟨(R u79 Z658 79),(R Z2273 u76 76),(R (R Z4158 u53 53) u117 117),(R u79 Z658 79)⟩,⟨(R u32 Z1191 32),(R u127 (R u119 Z2837 119) 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u32 Z1504 32),(R u63 Z3235 63),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u119 Z1990 119),Z3864,(R u119 Z1990 119),(R u119 Z1990 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2011,Z3880,(R u65 Z25 65)⟩,⟨(R Z669 u78 78),(R Z2302 u61 61),Z4163,(R Z669 u78 78)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u127 (R u119 Z2852 119) 127),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R u63 (R u32 Z3268 32) 63),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z2093,Z4032,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z952,(R u112 Z2358 112),Z952,Z952⟩,⟨(R u18 Z1293 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3540,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z2157 98),Z4063,(R u1 Z420 1)⟩,⟨Z1021,(R (R Z2619 u55 55) u59 59),Z1021,Z1021⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3015 u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3641,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z555 79),Z2223,Z4127,(R u79 Z555 79)⟩,⟨(R Z1151 u55 55),(R Z2694 u114 114),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1470 u61 61),Z3195,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u34 Z1910 34),Z3826,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u112 Z2039 112),Z3884,(R u65 Z118 65)⟩,⟨(R u79 Z761 79),Z2320,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1251,(R Z2884 u55 55),Z1251,Z1251⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3317,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z2102,Z4040,(R u65 Z237 65)⟩,⟨(R Z966 u81 81),(R Z2380 u78 78),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u82 Z1323 82),Z2966,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1779,Z3575,Z1779,Z1779⟩⟩,⟨⟨(R u65 Z447 65),(R Z2193 u59 59),Z4108,(R u65 Z447 65)⟩,⟨Z1063,(R u119 Z2633 119),Z1063,Z1063⟩,⟨Z1394,(R Z3093 u59 59),Z1394,Z1394⟩,⟨(R u98 Z1838 98),Z3718,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R Z562 u76 76),(R u112 Z2250 112),Z4131,(R Z562 u76 76)⟩,⟨Z1167,Z2767,Z1167,Z1167⟩,⟨(R Z1494 u95 95),Z3220,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u98 Z1943 98),Z3835,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u112 Z2054 112),Z4018,(R u65 Z128 65)⟩,⟨(R u82 Z907 82),(R (R Z2326 u111 111) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1268,(R Z2911 u128 128),Z1268,Z1268⟩,⟨(R u32 (R Z1629 u16 16) 32),Z3335,(R u32 (R Z1629 u16 16) 32),(R u32 (R Z1629 u16 16) 32)⟩⟩,⟨⟨Z300,(R Z2112 u97 97),Z4047,Z300⟩,⟨(R u82 Z998 82),(R u112 (R u80 Z2474 80) 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1363 u59 59),Z2992,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1790,Z3614,Z1790,Z1790⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z2198,Z4112,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u82 Z1103 82),Z2664,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z3112,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨Z1852,Z3733,Z1852,Z1852⟩⟩,⟨⟨(R u14 Z628 14),Z2257,Z4155,(R u14 Z628 14)⟩,⟨(R Z1176 u95 95),Z2799,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z1983 u55 55),Z3858,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z2076,Z4028,(R u12 (R u8 Z146 8) 12)⟩,⟨Z935,(R u14 Z2339 14),Z935,Z935⟩,⟨Z1280,(R (R Z2935 u59 59) u61 61),Z1280,Z1280⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3493,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z2145 98),Z4059,(R u79 Z343 79)⟩,⟨(R u82 Z1008 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1370,Z2998,Z1370,Z1370⟩,⟨(R Z1795 u97 97),Z3619,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z2217 u111 111) u123 123),(R (R Z4119 u53 53) u117 117),(R u12 Z522 12)⟩,⟨(R u82 Z1115 82),Z2682,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z3119 u123 123) u128 128),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z1887,Z3756,Z1887,Z1887⟩⟩,⟨⟨(R u79 Z659 79),Z2276,(R (R Z4159 u53 53) u117 117),(R u79 Z659 79)⟩,⟨(R u32 Z1197 32),(R u127 (R u119 Z2840 119) 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R u63 Z3236 63),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z1997,Z3866,Z1997,Z1997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u8 Z2015 8),Z3881,(R u65 Z28 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2307,Z4164,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u119 (R Z2855 u117 117) 119),(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R u63 Z3269 63),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z225 65),Z2094,Z4033,(R u65 Z225 65)⟩,⟨Z960,Z2363,Z960,Z960⟩,⟨(R u18 Z1303 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1746,Z3543,Z1746,Z1746⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2160 98),Z4064,(R u1 Z426 1)⟩,⟨Z1023,(R u119 Z2621 119),Z1023,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3016 u114 114),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3686,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u79 Z556 79),(R u12 Z2227 12),(R (R Z4128 u53 53) u117 117),(R u79 Z556 79)⟩,⟨(R Z1153 u55 55),(R Z2696 u114 114),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1479,(R Z3199 u61 61),Z1479,Z1479⟩,⟨(R u98 Z1932 98),Z3829,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u112 Z2042 112),Z3885,(R u65 Z125 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1260 u17 17),(R u119 Z2888 119),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3324,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u65 Z238 65),Z2103,Z4044,(R u65 Z238 65)⟩,⟨(R Z967 u81 81),(R u63 Z2394 63),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u82 Z1325 82),Z2968,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1780,Z3579,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z449 65),(R Z2194 u59 59),(R (R Z4109 u53 53) u117 117),(R u65 Z449 65)⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2644 u123 123),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R Z3094 u59 59),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u98 Z1839 98),Z3719,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z2252,Z4132,(R (R u12 Z588 12) u16 16)⟩,⟨(R u119 Z1168 119),Z2768,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3222,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3837,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2060 u72 72),Z4022,(R u65 Z129 65)⟩,⟨(R u82 Z910 82),(R (R Z2328 u111 111) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1273,Z2912,Z1273,Z1273⟩,⟨(R u32 (R Z1630 u16 16) 32),Z3339,(R u32 (R Z1630 u16 16) 32),(R u32 (R Z1630 u16 16) 32)⟩⟩,⟨⟨(R u8 Z310 8),(R Z2114 u97 97),Z4048,(R u8 Z310 8)⟩,⟨(R u82 Z999 82),(R u112 (R u80 Z2476 80) 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1364 u59 59),Z2994,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1792,Z3615,Z1792,Z1792⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z2200,Z4113,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u82 Z1107 82),Z2665,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1424,Z3113,Z1424,Z1424⟩,⟨Z1854,Z3735,Z1854,Z1854⟩⟩,⟨⟨(R u79 Z656 79),(R u112 Z2261 112),Z4156,(R u79 Z656 79)⟩,⟨Z1182,(R (R Z2800 u114 114) u117 117),Z1182,Z1182⟩,⟨Z1500,(R (R Z3227 u125 125) u128 128),Z1500,Z1500⟩,⟨Z1985,Z3860,Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z2083,(R (R Z4029 u53 53) u117 117),(R u12 (R u8 Z159 8) 12)⟩,⟨Z948,(R u14 Z2348 14),Z948,Z948⟩,⟨(R Z1282 u81 81),Z2948,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1735 98),Z3495,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z2148 98),(R (R Z4060 u53 53) u117 117),(R u79 Z344 79)⟩,⟨(R u82 Z1009 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1375,Z3003,Z1375,Z1375⟩,⟨(R Z1796 u97 97),Z3620,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2219 u111 111) u123 123),Z4120,(R u79 Z550 79)⟩,⟨(R u82 Z1120 82),Z2690,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z3120 u123 123) u128 128),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z1893,Z3763,Z1893,Z1893⟩⟩,⟨⟨(R u79 Z660 79),(R Z2299 u61 61),(R (R Z4160 u53 53) u117 117),(R u79 Z660 79)⟩,⟨(R u32 Z1200 32),(R u127 (R u119 Z2841 119) 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1533,(R u63 Z3246 63),Z1533,Z1533⟩,⟨(R u119 Z2000 119),Z3873,(R u119 Z2000 119),(R u119 Z2000 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
